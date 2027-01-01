//! The programs the scenarios run on, each built from a size.

use borer_engine::analysis::{Analysis, EnumSource, Overlay};
use borer_engine::num::from_usize;
use borer_engine::program::{Arch, Program, Section, Symbol, SymbolKind};

use crate::shapes::{ENTRY, computed_load, image, le32, slots_and_computed_loads, store_rdx, wide};
use crate::{dwarf_unit, elfgen, machogen, pegen};

/// Bytes each function of [`family`] and [`readers`] takes.
const STRIDE: usize = 64;
/// Bytes each function of [`tiny`] and [`noreturn_chain`] takes.
const SHORT: usize = 16;
/// Where the code of the built files starts, past their headers.
const FILE_CODE: usize = 0x1000;

/// A program with its analysis, every memo of it cold, and the names the
/// `decompile` tool reads.
pub(crate) struct Ready {
    /// The program.
    pub(crate) p: Program,
    /// Its analysis.
    pub(crate) a: Analysis,
    /// The names in force.
    pub(crate) o: Overlay,
    /// Every function's entry, in address order.
    pub(crate) entries: Vec<u64>,
}

/// Analyzes a program.
///
/// # Arguments
///
/// * `p` - The program.
pub(crate) fn ready(p: Program) -> Ready {
    let a = Analysis::compute(&p);
    let entries = a.functions.iter().map(|f| f.entry).collect();
    let o = Overlay {
        enum_source: EnumSource::Binary,
        ..Overlay::default()
    };
    Ready { p, a, o, entries }
}

/// Builds a session ledger with interleaved questions and findings.
///
/// # Arguments
///
/// * `n` - The number of comments.
///
/// # Returns
///
/// The overlay to page without a loaded image.
pub(crate) fn comments(n: usize) -> Overlay {
    let mut o = Overlay::default();
    for k in 0..n {
        let text = if k.is_multiple_of(4) {
            "? check name"
        } else {
            "name confirmed"
        };
        o.comments.insert(family_entry(k), text.to_owned());
    }
    o
}

/// Returns `n` as the 32-bit field a file format holds.
///
/// # Arguments
///
/// * `n` - The value.
fn word(n: usize) -> u32 {
    u32::try_from(n).expect("the field fits 32 bits")
}

/// Returns the address of function `k` in an image of [`exported`].
///
/// # Arguments
///
/// * `k` - The function.
/// * `stride` - The bytes each takes.
pub(crate) fn nth(k: usize, stride: usize) -> u64 {
    ENTRY + from_usize(k * stride)
}

/// Names function `k`.
fn name(k: usize) -> String {
    format!("f{k:06}")
}

/// Lays `n` functions `stride` bytes apart, `int3` between them.
///
/// # Arguments
///
/// * `n` - The functions.
/// * `stride` - The bytes each takes.
/// * `body` - Function `k`'s code.
fn laid(n: usize, stride: usize, body: impl Fn(usize) -> Vec<u8>) -> Vec<u8> {
    let mut code = Vec::with_capacity(n * stride);
    for k in 0..n {
        code.extend(body(k));
        assert!(
            code.len() <= (k + 1) * stride,
            "function {k} fits its stride"
        );
        code.resize((k + 1) * stride, 0xcc);
    }
    code
}

/// Exports the first `n` functions of `p`, `stride` bytes apart, so each is
/// discovered though nothing calls it.
///
/// # Arguments
///
/// * `p` - The program.
/// * `n` - The functions.
/// * `stride` - The bytes each takes.
fn exported(mut p: Program, n: usize, stride: usize) -> Program {
    p.symbols = (0..n)
        .map(|k| Symbol {
            name: name(k),
            addr: nth(k, stride),
            kind: SymbolKind::Export,
        })
        .collect();
    p
}

/// Returns an x64 image of `code` with `data` in a read-only section behind
/// it, at [`data_va`].
///
/// # Arguments
///
/// * `code` - The bytes of `.text`.
/// * `data` - The bytes of `.rdata`.
fn with_data(mut code: Vec<u8>, data: Vec<u8>) -> Program {
    let (at, size) = (from_usize(code.len()), from_usize(data.len()));
    let sections = vec![
        Section::mapped(".text", ENTRY, 0, at, false, true),
        Section::mapped(".rdata", data_va(code.len()), at, size, false, false),
    ];
    code.extend(data);
    Program::raw(code, Arch::X86_64, 0x40_0000, Some(ENTRY), sections)
}

/// Returns where [`with_data`] maps the data behind `code` bytes of code.
///
/// # Arguments
///
/// * `code` - The code's length.
fn data_va(code: usize) -> u64 {
    ENTRY + from_usize(code).next_multiple_of(0x1000)
}

/// Returns the code of `n` small functions that form a binary call tree.
///
/// Function `k` tests a field against `k`, calls functions `2k+1` and `2k+2`
/// where there are any, and returns `k`. The code runs at any address.
///
/// # Arguments
///
/// * `n` - The functions.
fn family_code(n: usize) -> Vec<u8> {
    laid(n, STRIDE, |k| {
        let children: Vec<usize> = (2 * k + 1..=2 * k + 2).filter(|&c| c < n).collect();
        let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp, 0x28
        code.extend([0x81, 0x79, 0x08]); // ASM: cmp dword [rcx+8], k
        code.extend(le32(wide(k)));
        code.push(0x74); // ASM: je past the calls
        code.push(u8::try_from(10 * children.len()).expect("two calls"));
        for c in children {
            code.push(0xb9); // ASM: mov ecx, k
            code.extend(le32(wide(k)));
            code.push(0xe8); // ASM: call the child
            code.extend(le32(wide(c * STRIDE) - wide(k * STRIDE + code.len() + 4)));
        }
        code.push(0xb8); // ASM: mov eax, k
        code.extend(le32(wide(k)));
        code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]); // ASM: add rsp, 0x28; ret
        code
    })
}

/// Returns an image of [`family_code`].
///
/// # Arguments
///
/// * `n` - The functions.
pub(crate) fn family(n: usize) -> Program {
    exported(image(family_code(n), Arch::X86_64), n, STRIDE)
}

/// Returns the address of function `k` of [`family`].
///
/// # Arguments
///
/// * `k` - The function.
pub(crate) fn family_entry(k: usize) -> u64 {
    nth(k, STRIDE)
}

/// Returns 200 small functions of [`family`] and one straight function of
/// `steps` steps behind them.
///
/// # Arguments
///
/// * `steps` - The steps of the large one ([`straight`]).
pub(crate) fn one_huge(steps: usize) -> Program {
    /// The small functions.
    const SMALL: usize = 200;
    let mut code = family_code(SMALL);
    code.extend(straight(steps).0);
    exported(image(code, Arch::X86_64), SMALL + 1, STRIDE)
}

/// Returns `n` functions of a load and a return.
///
/// # Arguments
///
/// * `n` - The functions.
pub(crate) fn tiny(n: usize) -> Program {
    let code = laid(n, SHORT, |k| {
        let mut code = vec![0x8b, 0x81]; // ASM: mov eax, [rcx+4k]
        code.extend(le32(4 * wide(k)));
        code.push(0xc3); // ASM: ret
        code
    });
    exported(image(code, Arch::X86_64), n, SHORT)
}

/// Returns `n` functions that each add up six words of one shared table.
///
/// # Arguments
///
/// * `n` - The functions, and the table's words.
pub(crate) fn readers(n: usize) -> Program {
    let table = data_va(n * STRIDE);
    let code = laid(n, STRIDE, |k| {
        let mut code = vec![0x31, 0xc0]; // ASM: xor eax, eax
        for j in 0..6 {
            code.extend([0x03, 0x05]); // ASM: add eax, [rip+the word]
            let next = nth(k, STRIDE) + from_usize(code.len() + 4);
            let slot = table + from_usize(4 * ((7 * k + j) % n));
            code.extend(word(usize::try_from(slot - next).expect("fits")).to_le_bytes());
        }
        code.push(0xc3); // ASM: ret
        code
    });
    exported(with_data(code, vec![0x11; 4 * n]), n, STRIDE)
}

/// Returns `n` functions that each call the one before and never return,
/// since the first loops for ever.
///
/// # Arguments
///
/// * `n` - The functions.
pub(crate) fn noreturn_chain(n: usize) -> Program {
    let code = laid(n, SHORT, |k| {
        if k == 0 {
            return vec![0xeb, 0xfe]; // ASM: jmp itself
        }
        let mut code = vec![0x48, 0x83, 0xec, 0x28]; // ASM: sub rsp, 0x28
        code.push(0xe8); // ASM: call the one before
        code.extend(le32(-wide(SHORT + code.len() + 4)));
        code
    });
    exported(image(code, Arch::X86_64), n, SHORT)
}

/// Returns one block of `n` steps: load a word, change it, store it.
///
/// # Arguments
///
/// * `n` - The steps.
pub(crate) fn straight(n: usize) -> (Vec<u8>, Arch) {
    let mut code = Vec::new();
    for k in 0..wide(n) {
        code.extend([0x8b, 0x81]); // ASM: mov eax, [rcx+4k]
        code.extend(le32(4 * k));
        code.push(0x35); // ASM: xor eax, k+1
        code.extend(le32(k + 1));
        code.extend([0x89, 0x82]); // ASM: mov [rdx+4k], eax
        code.extend(le32(4 * k));
    }
    code.push(0xc3); // ASM: ret
    (code, Arch::X86_64)
}

/// Returns `n` `if`s in a row, each around one addition.
///
/// # Arguments
///
/// * `n` - The `if`s.
pub(crate) fn blocks(n: usize) -> (Vec<u8>, Arch) {
    let mut code = vec![0x31, 0xc0]; // ASM: xor eax, eax
    for k in 0..wide(n) {
        code.extend([0x83, 0xb9]); // ASM: cmp dword [rcx+4k], 0
        code.extend(le32(4 * k));
        code.push(0);
        code.extend([0x74, 0x05]); // ASM: je past the add
        code.push(0x05); // ASM: add eax, k+1
        code.extend(le32(k + 1));
    }
    code.push(0xc3); // ASM: ret
    (code, Arch::X86_64)
}

/// Returns `depth` `if`s inside each other, each with an addition behind
/// its body.
///
/// # Arguments
///
/// * `depth` - The `if`s.
pub(crate) fn nested(depth: usize) -> (Vec<u8>, Arch) {
    let mut code = vec![0x31, 0xc0]; // ASM: xor eax, eax
    let inner = 2 + 13 * wide(depth);
    for k in 0..wide(depth) {
        code.extend([0x83, 0xb9]); // ASM: cmp dword [rcx+4k], 0
        code.extend(le32(4 * k));
        code.push(0);
        code.extend([0x0f, 0x84]); // ASM: je this level's addition
        let close = inner + 2 + 5 * (wide(depth) - 1 - k);
        code.extend(le32(close - (wide(code.len()) + 4)));
    }
    code.extend([0xff, 0xc0]); // ASM: inc eax
    for k in 0..wide(depth) {
        code.push(0x05); // ASM: add eax, k+1
        code.extend(le32(k + 1));
    }
    code.push(0xc3); // ASM: ret
    (code, Arch::X86_64)
}

/// Returns a `switch` over `n` cases through a table of addresses.
///
/// # Arguments
///
/// * `n` - The cases.
pub(crate) fn switch(n: usize) -> Program {
    /// Bytes before the first case.
    const HEAD: usize = 25;
    /// Bytes of one case.
    const CASE: usize = 6;
    let table = data_va(HEAD + CASE * n + 3);
    let mut code = vec![0x81, 0xf9]; // ASM: cmp ecx, n-1
    code.extend(le32(wide(n) - 1));
    code.extend([0x0f, 0x87]); // ASM: ja the default
    code.extend(le32(wide(HEAD + CASE * n) - (wide(code.len()) + 4)));
    code.extend([0x48, 0x8d, 0x05]); // ASM: lea rax, [rip+the table]
    let next = ENTRY + from_usize(code.len() + 4);
    code.extend(word(usize::try_from(table - next).expect("fits")).to_le_bytes());
    code.extend([0x48, 0x63, 0xc9]); // ASM: movsxd rcx, ecx
    code.extend([0xff, 0x24, 0xc8]); // ASM: jmp [rax+rcx*8]
    assert_eq!(code.len(), HEAD);
    for k in 0..wide(n) {
        code.push(0xb8); // ASM: mov eax, 3k+7
        code.extend(le32(3 * k + 7));
        code.push(0xc3); // ASM: ret
    }
    code.extend([0x31, 0xc0, 0xc3]); // ASM: xor eax, eax; ret
    let targets = (0..n)
        .flat_map(|k| (ENTRY + from_usize(HEAD + CASE * k)).to_le_bytes())
        .collect();
    with_data(code, targets)
}

/// Returns stores to `n` frame slots, each followed by a load that may read
/// any of them, so every slot stays a variable.
///
/// # Arguments
///
/// * `n` - The slots.
pub(crate) fn locals(n: usize) -> (Vec<u8>, Arch) {
    slots_and_computed_loads(n, |code| {
        for k in 0..wide(n) {
            store_rdx(code, k);
            computed_load(code);
        }
    })
}

/// Returns `n` doubles loaded, multiplied and stored.
///
/// # Arguments
///
/// * `n` - The doubles.
pub(crate) fn floats(n: usize) -> (Vec<u8>, Arch) {
    let mut code = Vec::new();
    for k in 0..wide(n) {
        code.extend([0xf2, 0x0f, 0x10, 0x81]); // ASM: movsd xmm0, [rcx+8k]
        code.extend(le32(8 * k));
        code.extend([0xf2, 0x0f, 0x59, 0xc1]); // ASM: mulsd xmm0, xmm1
        code.extend([0xf2, 0x0f, 0x11, 0x82]); // ASM: movsd [rdx+8k], xmm0
        code.extend(le32(8 * k));
    }
    code.push(0xc3); // ASM: ret
    (code, Arch::X86_64)
}

/// Returns [`straight`] in arm64, with an addition for the change.
///
/// # Arguments
///
/// * `n` - The steps, at most 4,095.
pub(crate) fn arm64(n: usize) -> (Vec<u8>, Arch) {
    let mut code = Vec::new();
    for k in 0..word(n) {
        for insn in [
            0xb940_0008 | (k << 10),       // ASM: ldr w8, [x0, #4k]
            0x1100_0108 | ((k + 1) << 10), // ASM: add w8, w8, #k+1
            0xb900_0028 | (k << 10),       // ASM: str w8, [x1, #4k]
        ] {
            code.extend(insn.to_le_bytes());
        }
    }
    code.extend(0xd65f_03c0_u32.to_le_bytes()); // ASM: ret
    (code, Arch::Arm64)
}

/// Returns an image of `kib` KiB of bytes with no pattern and no code.
///
/// # Arguments
///
/// * `kib` - Its size.
pub(crate) fn noise(kib: usize) -> Program {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let bytes: Vec<u8> = (0..kib * 128)
        .flat_map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()
        })
        .collect();
    data_only(bytes)
}

/// Returns an image of no code whose `n` data symbols have mangled names.
///
/// # Arguments
///
/// * `n` - The symbols, at most a million.
pub(crate) fn mangled(n: usize) -> Program {
    let mut p = data_only(vec![0; n * size_of::<u64>()]);
    p.symbols = (0..n)
        .map(|k| Symbol {
            name: format!("_ZN3app7c{k:06}3getERKNS_6StringEi"),
            addr: nth(k, size_of::<u64>()),
            kind: SymbolKind::Data,
        })
        .collect();
    p
}

/// Returns [`family`] with every function named as a method of one class.
///
/// # Arguments
///
/// * `n` - The functions.
pub(crate) fn one_class(n: usize) -> Ready {
    let mut r = ready(family(n));
    let method = |(k, &entry): (usize, &u64)| (entry, format!("app::Big::m{k:06}"));
    r.o.names = r.entries.iter().enumerate().map(method).collect();
    r
}

/// Returns an image of `n` messages and no code.
///
/// # Arguments
///
/// * `n` - The messages.
pub(crate) fn messages(n: usize) -> Program {
    data_only(
        (0..n)
            .flat_map(|k| format!("error code {k}: the file could not be read\0").into_bytes())
            .collect(),
    )
}

/// Returns an image of one read-only section.
///
/// # Arguments
///
/// * `bytes` - Its bytes.
fn data_only(bytes: Vec<u8>) -> Program {
    let size = from_usize(bytes.len());
    let section = Section::mapped(".rdata", ENTRY, 0, size, false, false);
    Program::raw(bytes, Arch::X86_64, 0x40_0000, None, vec![section])
}

/// Returns a PE file of [`family_code`] that exports every function.
///
/// # Arguments
///
/// * `n` - The functions, at most 65,535.
pub(crate) fn pe_file(n: usize) -> Vec<u8> {
    let code = family_code(n);
    let rva = word((FILE_CODE + code.len()).next_multiple_of(0x1000));
    let (functions, names, ordinals) = (40, 40 + 4 * n, 40 + 8 * n);
    let mut out = vec![0u8; 40 + 10 * n];
    let library = rva + word(out.len());
    out.extend(b"T.dll\0");
    for k in 0..n {
        let at = rva + word(out.len());
        out.extend(name(k).bytes().chain([0]));
        pegen::put32(&mut out, functions + 4 * k, word(FILE_CODE + STRIDE * k));
        pegen::put32(&mut out, names + 4 * k, at);
        let ordinal = u16::try_from(k).expect("an ordinal fits 16 bits");
        pegen::put16(&mut out, ordinals + 2 * k, ordinal);
    }
    let header = [
        library,
        1,
        word(n),
        word(n),
        rva + word(functions),
        rva + word(names),
        rva + word(ordinals),
    ];
    for (i, v) in header.into_iter().enumerate() {
        pegen::put32(&mut out, 12 + 4 * i, v);
    }
    let size = word(out.len());
    pegen::pe(
        &[
            pegen::Sec::sound(".text", word(FILE_CODE), code, pegen::CODE),
            pegen::Sec::sound(".rdata", rva, out, pegen::DATA),
        ],
        &[(0, rva, size)],
    )
}

/// Returns an ELF file of [`family_code`] whose symbol table names every
/// function.
///
/// # Arguments
///
/// * `n` - The functions.
pub(crate) fn elf_file(n: usize) -> Vec<u8> {
    let code = family_code(n);
    let mut symbols = elfgen::sym(0, 0, 0, 0);
    let mut strings = vec![0u8];
    for k in 0..n {
        let value = from_usize(FILE_CODE + STRIDE * k);
        symbols.extend(elfgen::sym(word(strings.len()), 0x12, 1, value));
        strings.extend(name(k).bytes().chain([0]));
    }
    let symbols_at = from_usize((FILE_CODE + code.len()).next_multiple_of(0x1000));
    let strings_at = symbols_at + from_usize(symbols.len());
    let (code_at, kind) = (from_usize(FILE_CODE), elfgen::PROGBITS);
    elfgen::build(
        elfgen::ET_EXEC,
        elfgen::EM_X86_64,
        code_at,
        &[
            elfgen::Sec::new(".text", kind, elfgen::AX, code_at, code),
            elfgen::Sec {
                link: 3,
                info: 1,
                entsize: 24,
                ..elfgen::Sec::new(".symtab", elfgen::SYMTAB, 0, symbols_at, symbols)
            },
            elfgen::Sec::new(".strtab", elfgen::STRTAB, 0, strings_at, strings),
        ],
    )
}

/// Returns an ELF file of `n` compiled functions, each in a DWARF unit of
/// its own under a name of its own.
///
/// # Arguments
///
/// * `n` - The functions.
pub(crate) fn dwarf_file(n: usize) -> Vec<u8> {
    /// Bytes each function takes.
    const EACH: usize = 32;
    /// Where the unit and its function state their address.
    const LOW: [usize; 2] = [30, 43];
    /// Where the function states its name.
    const NAME: usize = 57;
    let code = laid(n, EACH, |_| dwarf_unit::TEXT.to_vec());
    let mut strings = dwarf_unit::STR.to_vec();
    let mut info = Vec::with_capacity(n * dwarf_unit::INFO.len());
    for k in 0..n {
        let mut unit = dwarf_unit::INFO;
        for at in LOW {
            let low = from_usize(FILE_CODE + EACH * k);
            unit[at..at + 8].copy_from_slice(&low.to_le_bytes());
        }
        unit[NAME..NAME + 4].copy_from_slice(&word(strings.len()).to_le_bytes());
        strings.extend(name(k).bytes().chain([0]));
        info.extend(unit);
    }
    let code_at = from_usize(FILE_CODE);
    let info_at = from_usize((FILE_CODE + code.len()).next_multiple_of(0x1000));
    let abbrev_at = info_at + from_usize(info.len());
    let strings_at = abbrev_at + from_usize(dwarf_unit::ABBREV.len());
    let abbrev = dwarf_unit::ABBREV.to_vec();
    let kind = elfgen::PROGBITS;
    elfgen::build(
        elfgen::ET_EXEC,
        elfgen::EM_X86_64,
        code_at,
        &[
            elfgen::Sec::new(".text", kind, elfgen::AX, code_at, code),
            elfgen::Sec::new(".debug_info", kind, 0, info_at, info),
            elfgen::Sec::new(".debug_abbrev", kind, 0, abbrev_at, abbrev),
            elfgen::Sec::new(".debug_str", kind, 0, strings_at, strings),
        ],
    )
}

/// Returns a Mach-O file of [`family_code`] whose symbol table names every
/// function.
///
/// # Arguments
///
/// * `n` - The functions.
pub(crate) fn macho_file(n: usize) -> Vec<u8> {
    /// The preferred load address.
    const BASE: u64 = 0x1_0000_0000;
    let code = family_code(n);
    let code_va = BASE + from_usize(FILE_CODE);
    let sections = vec![machogen::Sect {
        name: "__text",
        addr: code_va,
        size: from_usize(code.len()),
        flags: machogen::CODE,
    }];
    let mut text = vec![0u8; FILE_CODE];
    text.extend(code);
    text.resize(text.len().next_multiple_of(0x1000), 0);
    let link_at = text.len();
    let mut link = Vec::new();
    let mut strings = vec![0u8];
    for k in 0..n {
        link.extend(word(strings.len()).to_le_bytes());
        link.extend([0x0f, 1, 0, 0]);
        link.extend((code_va + from_usize(STRIDE * k)).to_le_bytes());
        strings.extend(format!("_{}\0", name(k)).bytes());
    }
    let strings_at = link_at + link.len();
    let command: Vec<u8> = [2, 24, link_at, n, strings_at, strings.len()]
        .into_iter()
        .flat_map(|v| word(v).to_le_bytes())
        .collect();
    link.extend(strings);
    let segment = |name, at: usize, bytes, prot, sections| machogen::Seg {
        name,
        vmaddr: BASE + from_usize(at),
        fileoff: from_usize(at),
        bytes,
        prot,
        sections,
    };
    machogen::build(
        machogen::X86_64,
        machogen::PIE,
        &[
            segment("__TEXT", 0, text, machogen::RX, sections),
            segment("__LINKEDIT", link_at, link, machogen::R, Vec::new()),
        ],
        &[machogen::main(from_usize(FILE_CODE)), command],
    )
}
