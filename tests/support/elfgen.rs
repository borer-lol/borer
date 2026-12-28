//! A minimal ELF writer for tests.
//!
//! Each section sits at the file offset equal to its address, one RWX
//! `PT_LOAD` maps the file from address 0, and a `PT_DYNAMIC` covers the
//! `.dynamic` section when there is one, so the loader reads the dynamic
//! table through the program headers as it does a linked image's. The
//! section header string table and the section headers follow the last
//! section.

#![expect(
    clippy::expect_used,
    reason = "a fixture whose fields do not fit has no useful recovery"
)]

/// `SHT_PROGBITS`.
pub(crate) const PROGBITS: u32 = 1;
/// `SHT_SYMTAB`.
pub(crate) const SYMTAB: u32 = 2;
/// `SHT_STRTAB`.
pub(crate) const STRTAB: u32 = 3;
/// `SHT_RELA`.
pub(crate) const RELA: u32 = 4;
/// `SHT_DYNAMIC`.
pub(crate) const DYNAMIC: u32 = 6;
/// `SHT_DYNSYM`.
pub(crate) const DYNSYM: u32 = 11;
/// `SHT_REL`.
pub(crate) const REL: u32 = 9;
/// `SHT_RELR`.
pub(crate) const RELR: u32 = 19;
/// `SHF_WRITE | SHF_ALLOC`.
pub(crate) const WA: u64 = 3;
/// `SHF_ALLOC`.
pub(crate) const A: u64 = 2;
/// `SHF_ALLOC | SHF_EXECINSTR`.
pub(crate) const AX: u64 = 6;
/// `ET_REL`.
pub(crate) const ET_REL: u16 = 1;
/// `ET_EXEC`.
pub(crate) const ET_EXEC: u16 = 2;
/// `ET_DYN`.
pub(crate) const ET_DYN: u16 = 3;
/// `EM_X86_64`.
pub(crate) const EM_X86_64: u16 = 62;

/// One section of a built image.
pub(crate) struct Sec {
    /// Its name.
    pub(crate) name: &'static str,
    /// `sh_type`.
    pub(crate) sh_type: u32,
    /// `sh_flags`.
    pub(crate) flags: u64,
    /// Its address, which is also its file offset; at least `0x1000`.
    pub(crate) addr: u64,
    /// Its bytes.
    pub(crate) data: Vec<u8>,
    /// `sh_link`: a section index, counting the null section as 0.
    pub(crate) link: u32,
    /// `sh_info`: the section a relocation section applies to, or one past
    /// a symbol table's last local symbol.
    pub(crate) info: u32,
    /// `sh_entsize`.
    pub(crate) entsize: u64,
}

impl Sec {
    /// A section with no link and no entry size.
    ///
    /// # Arguments
    ///
    /// * `name` - Its name.
    /// * `sh_type` - `sh_type`.
    /// * `flags` - `sh_flags`.
    /// * `addr` - Its address and file offset.
    /// * `data` - Its bytes.
    pub(crate) fn new(
        name: &'static str,
        sh_type: u32,
        flags: u64,
        addr: u64,
        data: Vec<u8>,
    ) -> Self {
        Sec {
            name,
            sh_type,
            flags,
            addr,
            data,
            link: 0,
            info: 0,
            entsize: 0,
        }
    }
}

/// Writes a little-endian value of `n` bytes at `off`, growing `out`.
///
/// # Arguments
///
/// * `out` - The image.
/// * `off` - The file offset.
/// * `v` - The value.
/// * `n` - Its width in bytes.
fn put(out: &mut Vec<u8>, off: usize, v: u64, n: usize) {
    if out.len() < off + n {
        out.resize(off + n, 0);
    }
    out[off..off + n].copy_from_slice(&v.to_le_bytes()[..n]);
}

/// An `Elf64_Rela` entry.
///
/// # Arguments
///
/// * `offset` - `r_offset`, the slot.
/// * `sym` - The dynamic symbol index.
/// * `ty` - The relocation type.
/// * `addend` - `r_addend`.
pub(crate) fn rela(offset: u64, sym: u32, ty: u32, addend: i64) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&offset.to_le_bytes());
    out.extend_from_slice(&((u64::from(sym) << 32) | u64::from(ty)).to_le_bytes());
    out.extend_from_slice(&addend.to_le_bytes());
    out
}

/// An `Elf64_Sym` entry.
///
/// # Arguments
///
/// * `name` - Offset of its name in the string table.
/// * `info` - `st_info`: binding and type.
/// * `shndx` - The section it is defined in, 0 for an import.
/// * `value` - Its address.
pub(crate) fn sym(name: u32, info: u8, shndx: u16, value: u64) -> Vec<u8> {
    sym_sized(name, info, shndx, value, 0)
}

/// An `Elf64_Sym` entry with a size.
///
/// # Arguments
///
/// * `name` - Offset of its name in the string table.
/// * `info` - `st_info`: binding and type.
/// * `shndx` - The section it is defined in, 0 for an import.
/// * `value` - Its address, or its offset in its section in an object.
/// * `size` - `st_size`, in bytes.
pub(crate) fn sym_sized(name: u32, info: u8, shndx: u16, value: u64, size: u64) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&name.to_le_bytes());
    out.push(info);
    out.push(0);
    out.extend_from_slice(&shndx.to_le_bytes());
    out.extend_from_slice(&value.to_le_bytes());
    out.extend_from_slice(&size.to_le_bytes());
    out
}

/// A dynamic table from `(tag, value)` pairs, ended by `DT_NULL`.
///
/// # Arguments
///
/// * `entries` - The entries.
pub(crate) fn dynamic(entries: &[(u64, u64)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (tag, value) in entries.iter().chain(&[(0, 0)]) {
        out.extend_from_slice(&tag.to_le_bytes());
        out.extend_from_slice(&value.to_le_bytes());
    }
    out
}

/// Builds an ELF64 little-endian image.
///
/// # Arguments
///
/// * `e_type` - `ET_EXEC` or `ET_DYN`.
/// * `machine` - `e_machine`.
/// * `entry` - The entry point.
/// * `secs` - The sections in table order, each at its address.
///
/// # Panics
///
/// When an address or a size does not fit the platform's `usize`.
pub(crate) fn build(e_type: u16, machine: u16, entry: u64, secs: &[Sec]) -> Vec<u8> {
    build_sized(8, e_type, machine, entry, secs)
}

/// Builds an ELF64 or an ELF32 little-endian image.
///
/// # Arguments
///
/// * `word` - Bytes of an address, 8 or 4, which chooses the class.
/// * `e_type` - `ET_EXEC`, `ET_DYN` or `ET_REL`.
/// * `machine` - `e_machine`.
/// * `entry` - The entry point.
/// * `secs` - The sections in table order, each at its address.
///
/// # Panics
///
/// When an address or a size does not fit the platform's `usize`.
pub(crate) fn build_sized(
    word: usize,
    e_type: u16,
    machine: u16,
    entry: u64,
    secs: &[Sec],
) -> Vec<u8> {
    let size = |n: usize| u64::try_from(n).expect("fits");
    let row = |out: &mut Vec<u8>, at: usize, fields: &[(u64, usize)]| {
        let mut off = at;
        for &(v, n) in fields {
            put(out, off, v, n);
            off += n;
        }
    };
    let wide = word == 8;
    let [header_size, segment_size, section_size] = if wide { [64, 56, 64] } else { [52, 32, 40] };
    let mut out = vec![0u8; 0x1000];
    for s in secs {
        let at = usize::try_from(s.addr).expect("fits");
        if out.len() < at + s.data.len() {
            out.resize(at + s.data.len(), 0);
        }
        out[at..at + s.data.len()].copy_from_slice(&s.data);
    }
    let loaded = size(out.len());
    let mut shstr = vec![0u8];
    let mut names = Vec::new();
    for name in secs.iter().map(|s| s.name).chain([".shstrtab"]) {
        names.push(size(shstr.len()));
        shstr.extend_from_slice(name.as_bytes());
        shstr.push(0);
    }
    let shstr_off = size(out.len());
    out.extend_from_slice(&shstr);
    let shoff = out.len().next_multiple_of(8);
    let count = secs.len() + 2;
    out.resize(shoff + count * section_size, 0);
    let strings = Sec::new(".shstrtab", STRTAB, 0, 0, shstr);
    for (i, s) in secs.iter().chain([&strings]).enumerate() {
        let last = i == secs.len();
        let fields = [
            (names[i], 4),
            (u64::from(s.sh_type), 4),
            (s.flags, word),
            (s.addr, word),
            (if last { shstr_off } else { s.addr }, word),
            (size(s.data.len()), word),
            (u64::from(s.link), 4),
            (u64::from(s.info), 4),
            (if last { 1 } else { 8 }, word),
            (s.entsize, word),
        ];
        row(&mut out, shoff + (i + 1) * section_size, &fields);
    }
    let dynamic = secs.iter().find(|s| s.sh_type == DYNAMIC);
    let class = if wide { 2 } else { 1 };
    out[..8].copy_from_slice(&[0x7f, b'E', b'L', b'F', class, 1, 1, 0]);
    let fields = [
        (u64::from(e_type), 2),
        (u64::from(machine), 2),
        (1, 4),
        (entry, word),
        (size(header_size), word),
        (size(shoff), word),
        (0, 4),
        (size(header_size), 2),
        (size(segment_size), 2),
        (if dynamic.is_some() { 2 } else { 1 }, 2),
        (size(section_size), 2),
        (size(count), 2),
        (size(count - 1), 2),
    ];
    row(&mut out, 0x10, &fields);
    let segment = |out: &mut Vec<u8>, i: usize, ty: u64, at: u64, size: u64| {
        let flags = (7, 4);
        let mut fields = vec![(ty, 4)];
        fields.extend(wide.then_some(flags));
        fields.extend([at, at, at, size, size].map(|v| (v, word)));
        fields.extend((!wide).then_some(flags));
        fields.push((0x1000, word));
        row(out, header_size + i * segment_size, &fields);
    };
    segment(&mut out, 0, 1, 0, loaded);
    if let Some(d) = dynamic {
        segment(&mut out, 1, 2, d.addr, size(d.data.len()));
    }
    out
}
