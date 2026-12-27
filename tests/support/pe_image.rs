//! PE images built from their sections, entered where a test says.

/// Where the headers end and the first section's bytes begin.
const HEADERS: usize = 0x400;
/// The file alignment every section's bytes keep.
const FILE_ALIGN: usize = 0x200;
/// The preferred load address.
pub(crate) const IMAGE_BASE: u64 = 0x1_4000_0000;
/// Where the PE signature sits.
pub(crate) const PE_AT: usize = 0x80;
/// Bytes of the PE32+ optional header.
const OPTIONAL: usize = 240;
/// Bytes of the PE32 optional header.
pub(crate) const OPTIONAL32: usize = 224;
/// The preferred load address of a PE32 image.
pub(crate) const IMAGE_BASE32: u64 = 0x40_0000;
/// `IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ`.
pub(crate) const CODE: u32 = 0x6000_0020;
/// `IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE`.
pub(crate) const DATA: u32 = 0xC000_0040;
/// Everything a packed stub wants: code that is also writable.
pub(crate) const WX: u32 = 0xE000_0040;

/// Where [`pe`] puts the exception directory's row: the
/// fourth data directory of the PE32+ optional header.
pub(crate) const EXCEPTION_DIR: usize = PE_AT + 24 + 112 + 3 * 8;

/// One section of a built image.
pub(crate) struct Sec {
    /// Its name, at most eight bytes.
    pub(crate) name: &'static str,
    /// Where it maps, relative to [`IMAGE_BASE`].
    pub(crate) rva: u32,
    /// Its bytes in the file.
    pub(crate) data: Vec<u8>,
    /// Its memory size as the table states it.
    pub(crate) vsize: u32,
    /// `IMAGE_SCN_*` flags.
    pub(crate) chars: u32,
}

/// A section whose table row tells the truth about its bytes, read-only code.
pub(crate) fn sec(name: &'static str, rva: u32, data: Vec<u8>) -> Sec {
    let vsize = u32::try_from(data.len()).expect("a test section fits a u32");
    Sec {
        name,
        rva,
        data,
        vsize,
        chars: CODE,
    }
}

/// A section of data, writable and not executable, whose table row tells
/// the truth about its bytes.
pub(crate) fn data(name: &'static str, rva: u32, data: Vec<u8>) -> Sec {
    Sec {
        chars: DATA,
        ..sec(name, rva, data)
    }
}

/// Writes a little-endian `u16`.
fn put16(b: &mut [u8], at: usize, v: u16) {
    b[at..at + 2].copy_from_slice(&v.to_le_bytes());
}

/// Writes a little-endian `u32`.
fn put32(b: &mut [u8], at: usize, v: u32) {
    b[at..at + 4].copy_from_slice(&v.to_le_bytes());
}

/// Writes a little-endian `u64`.
fn put64(b: &mut [u8], at: usize, v: u64) {
    b[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

/// Builds a PE32+ image: DOS stub, headers, the section table and the
/// sections' bytes at file-aligned offsets, entered at `entry_rva`.
///
/// # Arguments
///
/// * `secs` - The sections, in table order.
/// * `entry_rva` - The entry point, relative to [`IMAGE_BASE`].
pub(crate) fn pe(secs: &[Sec], entry_rva: u32) -> Vec<u8> {
    image(secs, entry_rva, true)
}

/// Builds an x86 PE32 image as [`pe`] builds a PE32+ one, loaded at
/// [`IMAGE_BASE32`].
///
/// # Arguments
///
/// * `secs` - The sections, in table order.
/// * `entry_rva` - The entry point, relative to [`IMAGE_BASE32`].
pub(crate) fn pe32(secs: &[Sec], entry_rva: u32) -> Vec<u8> {
    image(secs, entry_rva, false)
}

/// Builds a PE32+ x64 image when `wide`, else a PE32 x86 one.
///
/// # Arguments
///
/// * `secs` - The sections, in table order.
/// * `entry_rva` - The entry point, relative to the image base.
/// * `wide` - PE32+ for x64, else PE32 for x86.
fn image(secs: &[Sec], entry_rva: u32, wide: bool) -> Vec<u8> {
    let optional = if wide { OPTIONAL } else { OPTIONAL32 };
    let mut b = vec![0u8; HEADERS];
    b[..2].copy_from_slice(b"MZ");
    put32(&mut b, 0x3c, u32::try_from(PE_AT).expect("fits"));
    b[PE_AT..PE_AT + 4].copy_from_slice(b"PE\0\0");
    let coff = PE_AT + 4;
    put16(&mut b, coff, if wide { 0x8664 } else { 0x14c });
    put16(
        &mut b,
        coff + 2,
        u16::try_from(secs.len()).expect("few sections"),
    );
    put16(&mut b, coff + 16, u16::try_from(optional).expect("fits"));
    put16(&mut b, coff + 18, if wide { 0x0022 } else { 0x0102 });
    let opt = coff + 20;
    put16(&mut b, opt, if wide { 0x20b } else { 0x10b });
    put32(&mut b, opt + 16, entry_rva);
    if wide {
        put64(&mut b, opt + 24, IMAGE_BASE);
    } else {
        put32(&mut b, opt + 28, u32::try_from(IMAGE_BASE32).expect("fits"));
    }
    put32(&mut b, opt + 32, 0x1000);
    put32(&mut b, opt + 36, u32::try_from(FILE_ALIGN).expect("fits"));
    put16(&mut b, opt + 48, 6);
    let image_end = secs
        .iter()
        .map(|s| s.rva.saturating_add(s.vsize.max(1)))
        .max()
        .unwrap_or(0x1000);
    put32(&mut b, opt + 56, image_end.div_ceil(0x1000) * 0x1000);
    put32(&mut b, opt + 60, u32::try_from(HEADERS).expect("fits"));
    put16(&mut b, opt + 68, 3);
    if wide {
        put64(&mut b, opt + 72, 0x10_0000);
        put64(&mut b, opt + 80, 0x1000);
        put64(&mut b, opt + 88, 0x10_0000);
        put64(&mut b, opt + 96, 0x1000);
        put32(&mut b, opt + 108, 16);
    } else {
        put32(&mut b, opt + 72, 0x10_0000);
        put32(&mut b, opt + 76, 0x1000);
        put32(&mut b, opt + 80, 0x10_0000);
        put32(&mut b, opt + 84, 0x1000);
        put32(&mut b, opt + 92, 16);
    }
    let mut row = opt + optional;
    let mut at = HEADERS;
    for s in secs {
        let raw = u32::try_from(s.data.len().div_ceil(FILE_ALIGN) * FILE_ALIGN).expect("fits");
        let name = s.name.as_bytes();
        b[row..row + name.len()].copy_from_slice(name);
        put32(&mut b, row + 8, s.vsize);
        put32(&mut b, row + 12, s.rva);
        put32(&mut b, row + 16, raw);
        put32(&mut b, row + 20, u32::try_from(at).expect("fits"));
        put32(&mut b, row + 36, s.chars);
        row += 40;
        at += s.data.len().div_ceil(FILE_ALIGN) * FILE_ALIGN;
    }
    assert!(row <= HEADERS, "the section table runs into the sections");
    for s in secs {
        b.extend_from_slice(&s.data);
        b.resize(b.len().div_ceil(FILE_ALIGN) * FILE_ALIGN, 0);
    }
    b
}

/// Writes bytes at an offset.
pub(crate) fn put(b: &mut [u8], at: usize, bytes: &[u8]) {
    b[at..at + bytes.len()].copy_from_slice(bytes);
}

/// A PE32+ x86-64 console exe, 0x400 bytes: headers, then one `.text`
/// section of 0x200 file bytes at 0x200.
pub(crate) fn tiny_pe() -> Vec<u8> {
    /// The PE signature's offset.
    const SIG: usize = 0x80;
    /// The optional header's offset.
    const OPT: usize = SIG + 24;
    /// The section row's offset.
    const ROW: usize = OPT + 0xf0;
    let mut b = vec![0u8; 0x400];
    put(&mut b, 0, b"MZ");
    put(&mut b, 0x3c, &0x80u32.to_le_bytes());
    put(&mut b, SIG, b"PE\0\0");
    put(&mut b, SIG + 4, &0x8664u16.to_le_bytes());
    put(&mut b, SIG + 6, &1u16.to_le_bytes());
    put(&mut b, SIG + 20, &0xf0u16.to_le_bytes());
    put(&mut b, SIG + 22, &0x22u16.to_le_bytes());
    put(&mut b, OPT, &0x20bu16.to_le_bytes());
    put(&mut b, OPT + 16, &0x1000u32.to_le_bytes());
    put(&mut b, OPT + 24, &0x1_4000_0000u64.to_le_bytes());
    put(&mut b, OPT + 32, &0x1000u32.to_le_bytes());
    put(&mut b, OPT + 36, &0x200u32.to_le_bytes());
    put(&mut b, OPT + 48, &6u16.to_le_bytes());
    put(&mut b, OPT + 56, &0x2000u32.to_le_bytes());
    put(&mut b, OPT + 60, &0x200u32.to_le_bytes());
    put(&mut b, OPT + 68, &3u16.to_le_bytes());
    put(&mut b, OPT + 108, &16u32.to_le_bytes());
    put(&mut b, ROW, b".text");
    put(&mut b, ROW + 8, &0x200u32.to_le_bytes());
    put(&mut b, ROW + 12, &0x1000u32.to_le_bytes());
    put(&mut b, ROW + 16, &0x200u32.to_le_bytes());
    put(&mut b, ROW + 20, &0x200u32.to_le_bytes());
    put(&mut b, ROW + 36, &0x6000_0020u32.to_le_bytes());
    // ASM: mov eax, 7; ret
    put(&mut b, 0x200, &[0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]);
    b
}
