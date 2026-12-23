//! A minimal PE32+ writer for tests, and the parts of it a 32-bit image
//! shares: the headers, the section table and the sections' bytes.

/// Where the headers end and the first section's bytes begin.
pub(crate) const HEADERS: usize = 0x400;
/// The file alignment every section's bytes keep.
pub(crate) const FILE_ALIGN: usize = 0x200;
/// The preferred load address.
pub(crate) const IMAGE_BASE: u64 = 0x1_4000_0000;
/// Where the PE signature sits.
pub(crate) const PE_AT: usize = 0x80;
/// Bytes of the PE32+ optional header.
pub(crate) const OPTIONAL: usize = 240;
/// `IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ`.
pub(crate) const CODE: u32 = 0x6000_0020;
/// `IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ`.
pub(crate) const DATA: u32 = 0x4000_0040;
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
    /// Its raw size as the table states it; `None` for the bytes' own
    /// length rounded up to the file alignment.
    pub(crate) raw_size: Option<u32>,
    /// `IMAGE_SCN_*` flags.
    pub(crate) chars: u32,
}

impl Sec {
    /// A section whose table row tells the truth about its bytes.
    pub(crate) fn sound(name: &'static str, rva: u32, data: Vec<u8>, chars: u32) -> Sec {
        let vsize = u32::try_from(data.len()).expect("a test section fits a u32");
        Sec {
            name,
            rva,
            data,
            vsize,
            raw_size: None,
            chars,
        }
    }
}

/// Writes a little-endian `u16`.
pub(crate) fn put16(b: &mut [u8], at: usize, v: u16) {
    b[at..at + 2].copy_from_slice(&v.to_le_bytes());
}

/// Writes a little-endian `u32`.
pub(crate) fn put32(b: &mut [u8], at: usize, v: u32) {
    b[at..at + 4].copy_from_slice(&v.to_le_bytes());
}

/// Writes a little-endian `u64`.
pub(crate) fn put64(b: &mut [u8], at: usize, v: u64) {
    b[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

/// Writes the section table at `row` and appends each section's bytes.
///
/// `row` is the file offset of the first section header; the headers end
/// where `b` does. A section with no stated raw size uses its bytes
/// rounded up to the file alignment.
pub(crate) fn lay_sections(b: &mut Vec<u8>, mut row: usize, secs: &[Sec]) {
    let mut at = b.len();
    for s in secs {
        let raw = s.raw_size.unwrap_or_else(|| {
            u32::try_from(s.data.len().div_ceil(FILE_ALIGN) * FILE_ALIGN).expect("fits")
        });
        let name = s.name.as_bytes();
        b[row..row + name.len()].copy_from_slice(name);
        put32(b, row + 8, s.vsize);
        put32(b, row + 12, s.rva);
        put32(b, row + 16, raw);
        put32(b, row + 20, u32::try_from(at).expect("fits"));
        put32(b, row + 36, s.chars);
        row += 40;
        at += s.data.len().div_ceil(FILE_ALIGN) * FILE_ALIGN;
    }
    assert!(row <= b.len(), "the section table runs into the sections");
    for s in secs {
        b.extend_from_slice(&s.data);
        b.resize(b.len().div_ceil(FILE_ALIGN) * FILE_ALIGN, 0);
    }
}

/// Returns zeroed, file-aligned headers and their length.
///
/// They hold an optional header of `optional` bytes and `rows` section
/// rows, the DOS magic, the PE signature's offset and the signature.
pub(crate) fn signed_headers(optional: usize, rows: usize) -> (Vec<u8>, usize) {
    let table_end = PE_AT + 4 + 20 + optional + rows * 40;
    let headers = HEADERS.max(table_end.div_ceil(FILE_ALIGN) * FILE_ALIGN);
    let mut b = vec![0u8; headers];
    b[..2].copy_from_slice(b"MZ");
    put32(&mut b, 0x3c, u32::try_from(PE_AT).expect("fits"));
    b[PE_AT..PE_AT + 4].copy_from_slice(b"PE\0\0");
    (b, headers)
}

/// Builds a PE32+ image: DOS stub, headers, the section table and the
/// sections' bytes at file-aligned offsets, entered at the first byte of
/// the first section.
///
/// # Arguments
///
/// * `secs` - The sections, in table order.
/// * `dirs` - Data directory entries as `(slot, rva, size)`.
pub(crate) fn pe(secs: &[Sec], dirs: &[(usize, u32, u32)]) -> Vec<u8> {
    let (mut b, headers) = signed_headers(OPTIONAL, secs.len());
    let coff = PE_AT + 4;
    put16(&mut b, coff, 0x8664);
    put16(
        &mut b,
        coff + 2,
        u16::try_from(secs.len()).expect("few sections"),
    );
    put16(&mut b, coff + 16, u16::try_from(OPTIONAL).expect("fits"));
    put16(&mut b, coff + 18, 0x0022);
    let opt = coff + 20;
    put16(&mut b, opt, 0x20b);
    put32(&mut b, opt + 16, secs.first().map_or(0, |s| s.rva));
    put64(&mut b, opt + 24, IMAGE_BASE);
    put32(&mut b, opt + 32, 0x1000);
    put32(&mut b, opt + 36, u32::try_from(FILE_ALIGN).expect("fits"));
    put16(&mut b, opt + 48, 6);
    let image_end = secs
        .iter()
        .map(|s| s.rva.saturating_add(s.vsize.max(1)))
        .max()
        .unwrap_or(0x1000);
    put32(&mut b, opt + 56, image_end.div_ceil(0x1000) * 0x1000);
    put32(&mut b, opt + 60, u32::try_from(headers).expect("fits"));
    put16(&mut b, opt + 68, 3);
    put64(&mut b, opt + 72, 0x10_0000);
    put64(&mut b, opt + 80, 0x1000);
    put64(&mut b, opt + 88, 0x10_0000);
    put64(&mut b, opt + 96, 0x1000);
    put32(&mut b, opt + 108, 16);
    for &(slot, rva, size) in dirs {
        put32(&mut b, opt + 112 + slot * 8, rva);
        put32(&mut b, opt + 112 + slot * 8 + 4, size);
    }
    lay_sections(&mut b, opt + OPTIONAL, secs);
    b
}
