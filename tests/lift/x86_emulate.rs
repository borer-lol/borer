//! The x86 emulator: the imports it answers, the memory it hands out and the
//! thread block it lays out.

#![expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]

/// An anti-debug query is answered the way an unwatched process would, and
/// the answer is recorded.
///
/// Every emulation feature dies the moment a target checks for a debugger:
/// the run takes the detection path and reports on code that never executes
/// in anger.
#[test]
fn anti_debug_queries_are_answered_benignly() {
    use borer_engine::emulate::Emulator;
    use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};
    // ASM: mov rcx,0; call qword [rel slot]; ret
    let code: Vec<u8> = vec![
        0x48, 0xc7, 0xc1, 0x00, 0x00, 0x00, 0x00, 0xff, 0x15, 0xf7, 0x0f, 0x00, 0x00, 0xc3,
    ];
    let mut bytes = code;
    bytes.resize(0x1000, 0);
    bytes.extend(std::iter::repeat_n(0u8, 0x1000));
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
            Section::mapped(".idata", 0x2000, 0x1000, 0x1000, false, false),
        ],
    );
    p.symbols = vec![Symbol {
        name: "KERNEL32.dll!IsDebuggerPresent".to_owned(),
        addr: 0x2004,
        kind: SymbolKind::Import,
    }];
    let mut emu = Emulator::new(&p, 200).expect("emulator");
    emu.install_imports();
    emu.run(0x1000);
    assert_eq!(emu.neutralized(), vec!["IsDebuggerPresent"]);
}

/// A pointer the modeled allocator hands out reads as zero and keeps what
/// the run wrote, instead of faulting where the OS would not.
#[test]
fn an_allocated_pointer_is_backed_memory() {
    use borer_engine::emulate::{Emulator, Stop};
    use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};
    let code: Vec<u8> = [0xff, 0x15, 0xfa, 0x0f, 0x00, 0x00, 0x8a, 0x00, 0xc3].to_vec();
    let mut bytes = code;
    bytes.extend(std::iter::repeat_n(0u8, 0x1000));
    let mut p = Program::raw(
        bytes,
        Arch::X86_64,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
            Section::mapped(".idata", 0x2000, 0x1000, 0x1000, false, false),
        ],
    );
    p.symbols = vec![Symbol {
        name: "ucrtbase.dll!malloc".to_owned(),
        addr: 0x2000,
        kind: SymbolKind::Import,
    }];
    let mut emu = Emulator::new(&p, 200).expect("emulator");
    emu.install_imports();
    let run = emu.run(0x1000);
    assert_ne!(run.stop, Stop::Fault(0));
    let at = emu.last_alloc().expect("an allocation");
    assert_eq!(emu.byte_at(at), Some(0), "reads as zero");
    assert!(emu.api_names().contains(&"malloc"), "malloc serviced");
}

/// A 32-bit call through an import slot reaches the API stub, as a 64-bit
/// one does.
///
/// The stubs were 64-bit addresses written as eight bytes, so a four-byte
/// slot held the zero low half and the call went to address zero; and the
/// call read eight bytes from its slot, so the next slot's stub rode along
/// in the high half. Two adjacent slots catch both.
#[test]
fn a_32_bit_call_through_an_import_slot_reaches_the_api() {
    use borer_engine::emulate::{Emulator, Stop};
    use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};
    // ASM: call dword [0x2004]; ret
    let code: Vec<u8> = vec![0xff, 0x15, 0x04, 0x20, 0x00, 0x00, 0xc3];
    let mut bytes = code;
    bytes.resize(0x1000, 0);
    bytes.extend(std::iter::repeat_n(0u8, 0x1000));
    let mut p = Program::raw(
        bytes,
        Arch::X86,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
            Section::mapped(".idata", 0x2000, 0x1000, 0x1000, false, false),
        ],
    );
    p.symbols = vec![
        Symbol {
            name: "KERNEL32.dll!IsDebuggerPresent".to_owned(),
            addr: 0x2004,
            kind: SymbolKind::Import,
        },
        Symbol {
            name: "KERNEL32.dll!GetTickCount".to_owned(),
            addr: 0x2008,
            kind: SymbolKind::Import,
        },
    ];
    let mut emu = Emulator::new(&p, 200).expect("emulator");
    emu.install_imports();
    let run = emu.run(0x1000);
    assert_eq!(run.stop, Stop::Returned, "{run:?}");
    assert_eq!(emu.api_names(), ["IsDebuggerPresent"]);
    assert_eq!(emu.neutralized(), vec!["IsDebuggerPresent"]);
}

/// A 32-bit image's allocations come back as pointers its four-byte
/// registers hold, and a write through one reads back.
///
/// Allocations started at a base above 2^32, so `eax` held only the zero
/// low half and the write landed at address zero; and `malloc` answered
/// its size as the pointer, because the first argument was taken as the
/// address asked for, as only `VirtualAlloc`'s is.
#[test]
fn a_32_bit_allocation_returns_a_pointer_the_image_can_hold() {
    use borer_engine::emulate::{Emulator, Stop};
    use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};
    let code: Vec<u8> = vec![
        0x6a, 0x04, 0x68, 0x00, 0x10, 0x00, 0x00, 0x68, 0x00, 0x20, 0x00, 0x00, 0x6a, 0x00, 0xff,
        0x15, 0x04, 0x20, 0x00, 0x00, 0x89, 0xc6, 0xc7, 0x00, 0x44, 0x33, 0x22, 0x11, 0x8b, 0x08,
        0x6a, 0x10, 0xff, 0x15, 0x08, 0x20, 0x00, 0x00, 0x83, 0xc4, 0x04, 0xc3,
    ];
    let mut bytes = code;
    bytes.resize(0x1000, 0);
    bytes.extend(std::iter::repeat_n(0u8, 0x1000));
    let mut p = Program::raw(
        bytes,
        Arch::X86,
        0,
        Some(0x1000),
        vec![
            Section::mapped(".text", 0x1000, 0, 0x1000, false, true),
            Section::mapped(".idata", 0x2000, 0x1000, 0x1000, false, false),
        ],
    );
    p.symbols = vec![
        Symbol {
            name: "KERNEL32.dll!VirtualAlloc".to_owned(),
            addr: 0x2004,
            kind: SymbolKind::Import,
        },
        Symbol {
            name: "msvcrt.dll!malloc".to_owned(),
            addr: 0x2008,
            kind: SymbolKind::Import,
        },
    ];
    let mut emu = Emulator::new(&p, 200).expect("emulator");
    emu.install_imports();
    let run = emu.run(0x1000);
    assert_eq!(run.stop, Stop::Returned, "{run:?}");
    assert_eq!(emu.api_names(), ["VirtualAlloc", "malloc"]);
    let block = emu.register("rsi").expect("rsi");
    let heap = emu.register("rax").expect("rax");
    for ptr in [block, heap] {
        assert!((0x3000..1 << 32).contains(&ptr), "{ptr:#x}");
    }
    assert_ne!(block, heap);
    assert_eq!(emu.register("rcx"), Some(0x1122_3344));
    let written: Vec<Option<u8>> = (0..4).map(|k| emu.peek(block + k)).collect();
    assert_eq!(written, [Some(0x44), Some(0x33), Some(0x22), Some(0x11)]);
}

/// An image's thread segment reads the thread block its system lays out.
///
/// On x86-64 Linux `fs:[0x28]` reads glibc's stack canary, one fixed word
/// with its low byte zero, and on i386 `gs:[0x14]` its low half; on 64-bit
/// Windows `gs:[0x30]` reads the block's own address, which holds itself.
#[test]
fn the_thread_segment_reads_its_systems_block() {
    use borer_engine::emulate::{Emulator, Stop};
    use borer_engine::program::{Arch, BinaryFormat, Program, Section};
    let ran = |arch: Arch, format: BinaryFormat, code: &[u8]| {
        let mut bytes = code.to_vec();
        bytes.resize(0x1000, 0xcc);
        let mut p = Program::raw(
            bytes,
            arch,
            0,
            Some(0x1000),
            vec![Section::mapped(".text", 0x1000, 0, 0x1000, false, true)],
        );
        p.format = format;
        let mut emu = Emulator::new(&p, 16).expect("emulator");
        let run = emu.run(0x1000);
        assert_eq!(run.stop, Stop::Returned, "{run:?}");
        (emu.register("rax"), emu.register("rdx"))
    };
    let elf64 = [
        0x64, 0x48, 0x8b, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00, // ASM: mov rax, fs:[0x28]
        0xc3, // ASM: ret
    ];
    let (canary, _) = ran(Arch::X86_64, BinaryFormat::Elf, &elf64);
    let canary = canary.expect("rax");
    assert!(canary != 0 && canary & 0xff == 0, "{canary:#x}");
    assert_eq!(ran(Arch::X86_64, BinaryFormat::Elf, &elf64).0, Some(canary));
    let elf32 = [
        0x65, 0xa1, 0x14, 0x00, 0x00, 0x00, // ASM: mov eax, gs:[0x14]
        0xc3, // ASM: ret
    ];
    let (low, _) = ran(Arch::X86, BinaryFormat::Elf, &elf32);
    assert_eq!(low, Some(canary & 0xffff_ffff));
    let pe64 = [
        0x65, 0x48, 0x8b, 0x04, 0x25, 0x30, 0x00, 0x00, 0x00, // ASM: mov rax, gs:[0x30]
        0x48, 0x8b, 0x50, 0x30, // ASM: mov rdx, [rax+0x30]
        0xc3, // ASM: ret
    ];
    let (teb, own) = ran(Arch::X86_64, BinaryFormat::Pe, &pe64);
    assert!(teb.is_some_and(|t| t != 0) && teb == own, "{teb:?} {own:?}");
}
