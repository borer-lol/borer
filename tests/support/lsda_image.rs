//! An x86-64 image whose one function throws, with the Itanium tables that
//! say where it lands.

use borer_engine::program::{Arch, Program, Section};

/// Where the fixture's one function lives.
pub(crate) const FUNC: u64 = 0x1000;
/// Where the `.eh_frame` section lives.
pub(crate) const EH: u64 = 0x2000;
/// Where the LSDA sits inside `.eh_frame`.
pub(crate) const LSDA: u64 = 0x2100;
/// The one landing pad both call sites name, inside the function.
pub(crate) const PAD: u64 = FUNC + 0x40;

/// Builds the image of [`throwing_to`] whose pad returns 1 and catches the
/// one type the table names, then cleans up.
///
/// # Arguments
///
/// * `eh_frame` - Whether the image carries the `.eh_frame` section at all.
///
/// # Panics
///
/// When the fixture layout arithmetic overflows a conversion.
pub(crate) fn throwing(eh_frame: bool) -> Program {
    let pad = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]; // ASM: mov eax,1; ret
    throwing_to(&pad, &[0x01, 0x01, 0x00, 0x00], eh_frame)
}

/// Builds a 64-bit image whose `.text` is one throwing function and whose
/// `.eh_frame` ties it to a two-call-site LSDA.
///
/// The CIE augments `zRL` with the FDE fields and the LSDA pointer both
/// `sdata4` absolute (R's encoding before L's in the data, the order of the
/// letters); the LSDA omits the landing-pad base, carries its type table as
/// `sdata4` absolute, and keeps the call-site table in `uleb`, the encoding
/// GCC and Clang ship most.
///
/// # Arguments
///
/// * `pad` - The code of the landing pad.
/// * `actions` - The action table, whose first record is the first site's.
/// * `eh_frame` - Whether the image carries the `.eh_frame` section at all.
///
/// # Panics
///
/// When the fixture layout arithmetic overflows a conversion.
#[expect(
    clippy::expect_used,
    reason = "a fixture that does not parse has no useful recovery"
)]
pub(crate) fn throwing_to(pad: &[u8], actions: &[u8], eh_frame: bool) -> Program {
    let mut text: Vec<u8> = vec![0xcc; 0x100];
    text[0..5].copy_from_slice(&[0xbf, 0x07, 0x00, 0x00, 0x00]); // ASM: mov edi,7
    text[5..10].copy_from_slice(&[0xe8, 0x20, 0x00, 0x00, 0x00]); // ASM: call +0x20
    text[10..16].copy_from_slice(&[0x31, 0xc0, 0xc3, 0x90, 0x90, 0x90]); // ASM: xor eax,eax; ret
    let pad_off = usize::try_from(PAD - FUNC).expect("fits");
    text[pad_off..pad_off + pad.len()].copy_from_slice(pad);

    let mut eh: Vec<u8> = Vec::new();
    let cie: Vec<u8> = vec![
        0x01, b'z', b'R', b'L', 0x00, 0x01, 0x78, 0x1b, 0x02, 0x0b, 0x0b, 0x00,
    ];
    eh.extend_from_slice(&u32::try_from(cie.len() + 4).expect("fits").to_le_bytes());
    eh.extend_from_slice(&0u32.to_le_bytes());
    eh.extend_from_slice(&cie);
    let fde_at = 4 + 4 + cie.len();
    let mut fde: Vec<u8> = Vec::new();
    let cie_ptr = u32::try_from(fde_at + 4).expect("fits");
    debug_assert_eq!(cie_ptr as usize, fde_at + 4);
    fde.extend_from_slice(&cie_ptr.to_le_bytes());
    fde.extend_from_slice(&i32::try_from(FUNC).expect("fits").to_le_bytes());
    fde.extend_from_slice(&16u32.to_le_bytes());
    fde.push(4);
    fde.extend_from_slice(&i32::try_from(LSDA).expect("fits").to_le_bytes());
    eh.extend_from_slice(&u32::try_from(fde.len()).expect("fits").to_le_bytes());
    eh.extend_from_slice(&fde);
    eh.resize(usize::try_from(LSDA - EH).expect("fits"), 0);
    let sites: [[u64; 4]; 2] = [[0, 0x10, 0x40, 1], [0x10, 0x10, 0x40, 0]];
    let mut table: Vec<u8> = Vec::new();
    for s in &sites {
        for v in s {
            table.push(u8::try_from(*v).expect("fits"));
        }
    }
    let lsda_len = 4 + 1 + table.len() + actions.len();
    let base = LSDA + u64::try_from(lsda_len + 4).expect("fits");
    let ttype_off = u8::try_from(base - (LSDA + 3)).expect("fits");
    eh.push(0xff);
    eh.push(0x0b);
    eh.push(ttype_off);
    eh.push(0x01);
    eh.push(u8::try_from(table.len()).expect("fits"));
    eh.extend_from_slice(&table);
    eh.extend_from_slice(actions);
    eh.extend_from_slice(&i32::try_from(base).expect("fits").to_le_bytes());
    eh.extend_from_slice(&EH.to_le_bytes());
    eh.extend_from_slice(&(base + 16).to_le_bytes());
    eh.extend_from_slice(b"N3foo3BarE\0");

    let text_sec = Section::mapped(".text", FUNC, 0, 0x100, false, true);
    let mut bytes = text.clone();
    bytes.extend_from_slice(&eh);
    let mut sections = vec![text_sec];
    if eh_frame {
        sections.push(Section::mapped(
            ".eh_frame",
            EH,
            u64::try_from(text.len()).expect("fits"),
            u64::try_from(eh.len()).expect("fits"),
            false,
            false,
        ));
    }
    Program::raw(bytes, Arch::X86_64, 0, Some(FUNC), sections)
}
