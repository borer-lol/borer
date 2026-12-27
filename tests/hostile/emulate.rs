//! The emulator reads a damaged image as the loader would map it, and
//! stops where the file no longer holds what its headers state.

use borer_engine::emulate::{Emulator, Stop};
use borer_engine::num::from_usize;

use super::{CODE, DATA, HEADERS, IMAGE_BASE, Sec, load, pe, put32, serial};

/// An emulated read of bytes a truncated file lost stops as a read of
/// missing memory, while memory the loader zero-fills reads zero.
///
/// `.data` states 0x400 file bytes and 0x800 in memory, and the file ends
/// 0x200 bytes into it: `0x3200..0x3400` is lost, the rest of its memory
/// and all of `.bss` is zero-filled.
///
/// # Panics
///
/// When a lost byte reads as a value, or a held or zero-filled one faults.
#[test]
fn an_emulated_read_of_bytes_the_file_lost_faults() {
    let _serial = serial();
    /// Bytes from one routine of `.text` to the next.
    const STRIDE: usize = 0x10;
    let cases = [
        (0x2010, Stop::Returned, 0),
        (0x31fc, Stop::Returned, 0x5a5a_5a5a),
        (0x31fe, Stop::Fault(IMAGE_BASE + 0x3200), 0),
        (0x33fc, Stop::Fault(IMAGE_BASE + 0x33fc), 0),
        (0x3400, Stop::Returned, 0),
        (0x37fc, Stop::Returned, 0),
    ];
    let mut code = vec![0xcc; 0x200];
    for (k, &(rva, ..)) in cases.iter().enumerate() {
        let at = k * STRIDE;
        // ASM: mov eax,[rip+disp32]; ret
        code[at..at + 7].copy_from_slice(&[0x8b, 0x05, 0, 0, 0, 0, 0xc3]);
        let next = 0x1000 + u32::try_from(at + 6).expect("fits");
        put32(&mut code, at + 2, rva - next);
    }
    let mut bss = Sec::sound(".bss", 0x2000, Vec::new(), DATA);
    bss.vsize = 0x100;
    let mut data = Sec::sound(".data", 0x3000, vec![0x5a; 0x400], DATA);
    data.vsize = 0x800;
    let mut bytes = pe(&[Sec::sound(".text", 0x1000, code, CODE), bss, data], &[]);
    bytes.truncate(HEADERS + 0x400);
    let p = load(bytes);
    for (k, (rva, stop, eax)) in cases.into_iter().enumerate() {
        let mut emu = Emulator::new(&p, 10).expect("an x64 image emulates");
        let run = emu.run(IMAGE_BASE + 0x1000 + from_usize(k * STRIDE));
        assert_eq!(run.stop, stop, "the read at {rva:#x}");
        assert_eq!(emu.register("eax"), Some(eax), "the read at {rva:#x}");
    }
}
