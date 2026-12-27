//! A hand-built dynamically linked x86-64 ELF executable.

use borer_engine::num::lo32;

/// Image base of the fixture.
pub(crate) const BASE: u64 = 0x40_0000;
/// File offset of the section header table.
pub(crate) const SHOFF: usize = 0x700;
/// Size of the fixture file.
pub(crate) const FILE_SIZE: usize = 0xb00;
/// PLT stub for `puts`: `jmp [rip+X]` through the GOT slot.
pub(crate) const PLT_PUTS: u64 = BASE + 0x160;
/// `main`: `lea rdi, [msg]; call puts@plt; xor eax, eax; ret`.
pub(crate) const MAIN: u64 = BASE + 0x180;
/// `helper`: `lea eax, [rdi+1]; ret`.
pub(crate) const HELPER: u64 = BASE + 0x190;
/// `wrapper`: `mov edi, 7; jmp helper`.
pub(crate) const WRAPPER: u64 = BASE + 0x1a0;
/// `frames`: the slot `.debug_info` names, written out at a join.
pub(crate) const FRAMES: u64 = BASE + 0x1b0;
/// GOT slot the PLT relocation for `puts` fills.
pub(crate) const GOT_PUTS: u64 = BASE + 0x218;

/// Appends little-endian integers to a byte vector at fixed offsets.
pub(crate) struct Image(pub(crate) Vec<u8>);

impl Image {
    /// Writes bytes at a file offset.
    pub(crate) fn put(&mut self, off: usize, bytes: &[u8]) {
        self.0[off..off + bytes.len()].copy_from_slice(bytes);
    }

    /// Writes a little-endian `u16`.
    pub(crate) fn u16(&mut self, off: usize, v: u16) {
        self.put(off, &v.to_le_bytes());
    }

    /// Writes a little-endian `u32`.
    pub(crate) fn u32(&mut self, off: usize, v: u32) {
        self.put(off, &v.to_le_bytes());
    }

    /// Writes a little-endian `u64`.
    pub(crate) fn u64(&mut self, off: usize, v: u64) {
        self.put(off, &v.to_le_bytes());
    }

    /// Writes an `Elf64_Phdr`.
    pub(crate) fn phdr(
        &mut self,
        off: usize,
        p_type: u32,
        flags: u32,
        offset: u64,
        vaddr: u64,
        size: u64,
    ) {
        self.u32(off, p_type);
        self.u32(off + 4, flags);
        self.u64(off + 8, offset);
        self.u64(off + 16, vaddr);
        self.u64(off + 24, vaddr);
        self.u64(off + 32, size);
        self.u64(off + 40, size);
        self.u64(off + 48, 0x1000);
    }

    /// Writes an `Elf64_Shdr`.
    #[expect(
        clippy::too_many_arguments,
        reason = "one call per header field, mirroring the on-disk layout"
    )]
    pub(crate) fn shdr(
        &mut self,
        index: usize,
        name: u32,
        sh_type: u32,
        flags: u64,
        addr: u64,
        offset: u64,
        size: u64,
        link: u32,
        info: u32,
        entsize: u64,
    ) {
        let off = SHOFF + index * 64;
        self.u32(off, name);
        self.u32(off + 4, sh_type);
        self.u64(off + 8, flags);
        self.u64(off + 16, addr);
        self.u64(off + 24, offset);
        self.u64(off + 32, size);
        self.u32(off + 40, link);
        self.u32(off + 44, info);
        self.u64(off + 48, 8);
        self.u64(off + 56, entsize);
    }

    /// Writes an `Elf64_Sym`.
    pub(crate) fn sym(
        &mut self,
        off: usize,
        name: u32,
        info: u8,
        shndx: u16,
        value: u64,
        size: u64,
    ) {
        self.u32(off, name);
        self.0[off + 4] = info;
        self.0[off + 5] = 0;
        self.u16(off + 6, shndx);
        self.u64(off + 8, value);
        self.u64(off + 16, size);
    }

    /// Writes an `Elf64_Dyn`.
    pub(crate) fn dynamic(&mut self, off: usize, tag: u64, val: u64) {
        self.u64(off, tag);
        self.u64(off + 8, val);
    }
}

/// Builds the fixture image's bytes.
///
/// # Arguments
///
/// * `stripped` - Whether to drop the symbol table.
#[expect(
    clippy::expect_used,
    reason = "a fixture whose fields do not fit has no useful recovery"
)]
pub(crate) fn elf_bytes(stripped: bool) -> Vec<u8> {
    let mut im = Image(vec![0u8; FILE_SIZE]);
    im.put(0, &[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    im.u16(0x10, 2);
    im.u16(0x12, 62);
    im.u32(0x14, 1);
    im.u64(0x18, MAIN);
    im.u64(0x20, 0x40);
    im.u64(0x28, SHOFF as u64);
    im.u16(0x34, 64);
    im.u16(0x36, 56);
    im.u16(0x38, 3);
    im.u16(0x3a, 64);
    im.u16(0x3c, 16);
    im.u16(0x3e, 13);

    im.phdr(0x40, 1, 7, 0, BASE, FILE_SIZE as u64);
    im.phdr(0x78, 2, 6, 0x240, BASE + 0x240, 176);
    im.phdr(0xb0, 0x6474_e551, 6, 0, 0, 0);

    im.sym(0x100 + 24, 1, 0x12, 0, 0, 0);
    im.put(0x130, b"\0puts\0libc.so.6\0");

    im.u64(0x140, GOT_PUTS);
    im.u64(0x148, (1 << 32) | 7);
    im.u64(0x150, 0);

    im.put(0x160, &[0xff, 0x25, 0xb2, 0x00, 0x00, 0x00]); // ASM: jmp qword [rip+0xb2] -> GOT slot
    im.put(0x166, &[0xcc; 10]);

    im.put(0x180, &[0x48, 0x8d, 0x3d, 0x49, 0x00, 0x00, 0x00]); // ASM: lea rdi,[rip+0x49] -> "hello, elf"
    im.put(0x187, &[0xe8, 0xd4, 0xff, 0xff, 0xff]); // ASM: call 0x400160 (puts@plt)
    im.put(0x18c, &[0x31, 0xc0, 0xc3]); // ASM: xor eax,eax; ret
    im.put(0x190, &[0x8d, 0x47, 0x01, 0xc3]); // ASM: lea eax,[rdi+1]; ret
    im.put(0x1a0, &[0xbf, 0x07, 0x00, 0x00, 0x00]); // ASM: mov edi,7
    im.put(0x1a5, &[0xeb, 0xe9]); // ASM: jmp 0x400190 (helper)
    im.put(0x1b0, &[0xc6, 0x44, 0x24, 0xf0, 0x09]); // ASM: mov byte [rsp-0x10],9
    im.put(0x1b5, &[0x4d, 0x85, 0xc0]); // ASM: test r8,r8
    im.put(0x1b8, &[0x74, 0x06]); // ASM: je 0x4001c0
    im.put(0x1ba, &[0x8a, 0x01]); // ASM: mov al,[rcx]
    im.put(0x1bc, &[0x88, 0x44, 0x24, 0xf0]); // ASM: mov [rsp-0x10],al
    im.put(0x1c0, &[0x0f, 0xb6, 0x44, 0x24, 0xf0]); // ASM: movzx eax,byte [rsp-0x10]
    im.put(0x1c5, &[0xc3]); // ASM: ret
    im.put(0x1d0, b"hello, elf\0");

    im.u64(0x200, BASE + 0x240);
    im.u64(0x218, PLT_PUTS + 6);

    let dyns: [(u64, u64); 11] = [
        (1, 6),
        (2, 24),
        (3, BASE + 0x200),
        (5, BASE + 0x130),
        (6, BASE + 0x100),
        (10, 16),
        (11, 24),
        (30, 8),
        (20, 7),
        (23, BASE + 0x140),
        (0, 0),
    ];
    for (i, (tag, val)) in dyns.iter().enumerate() {
        im.dynamic(0x240 + i * 16, *tag, *val);
    }

    im.sym(0x300 + 24, 6, 0x02, 5, HELPER, 4);
    im.sym(0x300 + 48, 1, 0x12, 5, MAIN, 15);
    im.sym(0x300 + 72, 13, 0x12, 5, WRAPPER, 7);
    im.sym(0x300 + 96, 21, 0x12, 5, FRAMES, 22);
    im.put(0x380, b"\0main\0helper\0wrapper\0frames\0");

    im.put(0x400, &[0x01, 0x1b, 0x03, 0x3b]);
    im.u32(0x404, 0x3c);
    im.u32(0x408, 4);
    for (i, (func, fde)) in [
        (MAIN, 0x54u32),
        (HELPER, 0x68),
        (WRAPPER, 0x7c),
        (FRAMES, 0x90),
    ]
    .iter()
    .enumerate()
    {
        let rel = lo32(func.wrapping_sub(BASE + 0x400));
        im.u32(0x40c + i * 8, rel);
        im.u32(0x410 + i * 8, *fde);
    }
    im.u32(0x440, 16);
    im.u32(0x444, 0);
    im.put(
        0x448,
        &[0x01, b'z', b'R', 0x00, 0x01, 0x78, 0x10, 0x01, 0x1b],
    );
    for (i, (func, size)) in [(MAIN, 15u32), (HELPER, 4), (WRAPPER, 7), (FRAMES, 22)]
        .iter()
        .enumerate()
    {
        let at = 0x454 + i * 20;
        im.u32(at, 16);
        im.u32(at + 4, u32::try_from(at + 4 - 0x440).expect("fits"));
        im.u32(at + 8, lo32(func.wrapping_sub(BASE + at as u64 + 8)));
        im.u32(at + 12, *size);
        im.0[at + 16] = 0;
    }
    im.u32(0x4a4, 0);

    let abbrev: &[u8] = &[
        0x01, 0x2e, 0x01, 0x03, 0x08, 0x11, 0x01, 0x40, 0x09, 0x00, 0x00, 0x02, 0x34, 0x00, 0x03,
        0x08, 0x02, 0x09, 0x00, 0x00, 0x03, 0x13, 0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x04,
        0x0d, 0x00, 0x03, 0x08, 0x38, 0x0b, 0x49, 0x13, 0x00, 0x00, 0x05, 0x24, 0x00, 0x03, 0x08,
        0x0b, 0x0b, 0x3e, 0x0b, 0x00, 0x00, 0x06, 0x0f, 0x00, 0x49, 0x13, 0x00, 0x00, 0x07, 0x04,
        0x01, 0x03, 0x08, 0x0b, 0x0b, 0x00, 0x00, 0x08, 0x28, 0x00, 0x03, 0x08, 0x1c, 0x0b, 0x00,
        0x00, 0x00,
    ];
    im.put(0x580, abbrev);
    let mut dies: Vec<u8> = vec![0x01];
    dies.extend_from_slice(b"frames\0");
    dies.extend_from_slice(&FRAMES.to_le_bytes());
    dies.extend_from_slice(&[0x01, 0x9c]);
    for (name, expr) in [
        ("count", [0x91u8, 0x68].as_slice()),
        ("limit", [0x91, 0x70].as_slice()),
        ("1bad", [0x91, 0x60].as_slice()),
        ("missing", [].as_slice()),
    ] {
        dies.push(0x02);
        dies.extend_from_slice(name.as_bytes());
        dies.push(0);
        dies.push(u8::try_from(expr.len()).expect("fits"));
        dies.extend_from_slice(expr);
    }
    dies.push(0x00);
    let die_at = |dies: &[u8]| u32::try_from(12 + dies.len()).expect("fits");
    let u32_at = die_at(&dies);
    dies.push(0x05);
    dies.extend_from_slice(b"unsigned int");
    dies.push(0);
    dies.push(4);
    dies.push(0x07);
    let char_at = die_at(&dies);
    dies.push(0x05);
    dies.extend_from_slice(b"char");
    dies.push(0);
    dies.push(1);
    dies.push(0x06);
    let ptr_at = die_at(&dies);
    dies.push(0x06);
    dies.extend_from_slice(&char_at.to_le_bytes());
    let mode_at = die_at(&dies);
    dies.push(0x07);
    dies.extend_from_slice(b"Mode");
    dies.push(0);
    dies.push(4);
    for (name, value) in [("Off", 0u8), ("On", 1u8)] {
        dies.push(0x08);
        dies.extend_from_slice(name.as_bytes());
        dies.push(0);
        dies.push(value);
    }
    dies.push(0x00);
    dies.push(0x03);
    dies.extend_from_slice(b"Point");
    dies.push(0);
    dies.push(16);
    for (name, off, ty) in [
        ("x", 0u8, u32_at),
        ("text", 8, ptr_at),
        ("mode", 12, mode_at),
    ] {
        dies.push(0x04);
        dies.extend_from_slice(name.as_bytes());
        dies.push(0);
        dies.push(off);
        dies.extend_from_slice(&ty.to_le_bytes());
    }
    dies.push(0x00);
    let mut body: Vec<u8> = Vec::new();
    body.extend_from_slice(&5u16.to_le_bytes());
    body.push(0x01);
    body.push(8);
    body.extend_from_slice(&0u32.to_le_bytes());
    body.extend_from_slice(&dies);
    let mut info = u32::try_from(body.len())
        .expect("fits")
        .to_le_bytes()
        .to_vec();
    info.extend_from_slice(&body);
    im.put(0x600, &info);

    let names = [
        ".dynsym",
        ".dynstr",
        ".rela.plt",
        ".plt",
        ".text",
        ".rodata",
        ".got.plt",
        ".dynamic",
        ".symtab",
        ".strtab",
        ".eh_frame_hdr",
        ".eh_frame",
        ".shstrtab",
        ".debug_info",
        ".debug_abbrev",
    ];
    let mut shstr: Vec<u8> = vec![0];
    let mut name_off: Vec<u32> = Vec::new();
    for n in names {
        name_off.push(u32::try_from(shstr.len()).expect("fits"));
        shstr.extend_from_slice(n.as_bytes());
        shstr.push(0);
    }
    im.put(0x4e0, &shstr);

    im.shdr(1, name_off[0], 11, 2, BASE + 0x100, 0x100, 48, 2, 1, 24);
    im.shdr(2, name_off[1], 3, 2, BASE + 0x130, 0x130, 16, 0, 0, 0);
    im.shdr(3, name_off[2], 4, 0x42, BASE + 0x140, 0x140, 24, 1, 7, 24);
    im.shdr(4, name_off[3], 1, 6, BASE + 0x160, 0x160, 16, 0, 0, 0);
    im.shdr(5, name_off[4], 1, 6, BASE + 0x180, 0x180, 0x50, 0, 0, 0);
    im.shdr(6, name_off[5], 1, 2, BASE + 0x1d0, 0x1d0, 11, 0, 0, 0);
    im.shdr(7, name_off[6], 1, 3, BASE + 0x200, 0x200, 32, 0, 0, 8);
    im.shdr(8, name_off[7], 6, 3, BASE + 0x240, 0x240, 176, 2, 0, 16);
    let (symtab_type, strtab_type) = if stripped { (0, 0) } else { (2, 3) };
    im.shdr(9, name_off[8], symtab_type, 0, 0, 0x300, 120, 10, 2, 24);
    im.shdr(10, name_off[9], strtab_type, 0, 0, 0x380, 28, 0, 0, 0);
    im.shdr(11, name_off[10], 1, 2, BASE + 0x400, 0x400, 0x2c, 0, 0, 0);
    im.shdr(12, name_off[11], 1, 2, BASE + 0x440, 0x440, 0x68, 0, 0, 0);
    im.shdr(
        13,
        name_off[12],
        3,
        0,
        0,
        0x4e0,
        shstr.len() as u64,
        0,
        0,
        0,
    );
    im.shdr(
        14,
        name_off[13],
        1,
        0,
        BASE + 0x600,
        0x600,
        info.len() as u64,
        0,
        0,
        0,
    );
    im.shdr(
        15,
        name_off[14],
        1,
        0,
        BASE + 0x580,
        0x580,
        abbrev.len() as u64,
        0,
        0,
        0,
    );

    im.0
}
