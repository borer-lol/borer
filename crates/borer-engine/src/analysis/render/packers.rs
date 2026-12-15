//! The marks named packers and protectors leave: section names, entry
//! stubs, header marks and UPX's layout.

use super::*;

/// Section names a packer or protector writes, and what it is called.
pub(super) const PACKER_SECTIONS: [(&str, &str); 40] = [
    ("UPX0", "UPX"),
    ("UPX1", "UPX"),
    ("UPX2", "UPX"),
    (".UPX0", "UPX"),
    (".UPX1", "UPX"),
    (".UPX2", "UPX"),
    (".aspack", "ASPack"),
    (".adata", "ASPack"),
    (".themida", "Themida/WinLicense"),
    (".winlice", "Themida/WinLicense"),
    (".vsec", "Themida/WinLicense"),
    (".vmp0", "VMProtect"),
    (".vmp1", "VMProtect"),
    (".vmp2", "VMProtect"),
    (".enigma1", "Enigma"),
    (".enigma2", "Enigma"),
    ("MPRESS1", "MPRESS"),
    ("MPRESS2", "MPRESS"),
    (".MPRESS1", "MPRESS"),
    (".MPRESS2", "MPRESS"),
    (".petite", "Petite"),
    ("PEC2", "PECompact"),
    ("pec1", "PECompact"),
    (".pec1", "PECompact"),
    (".pec2", "PECompact"),
    (".pec3", "PECompact"),
    (".nsp0", "NsPack"),
    (".nsp1", "NsPack"),
    (".nsp2", "NsPack"),
    ("FSG", "FSG"),
    (".fsg", "FSG"),
    (".MEW", "MEW"),
    ("MEW", "MEW"),
    (".packed", "unnamed packer"),
    (".boom", "The Boomerang"),
    (".taz", "PESpin"),
    (".sforce3", "StarForce"),
    (".boot", "Themida/WinLicense"),
    (".vm_sec", "a virtualizing protector"),
    (".vmp", "VMProtect"),
];

/// One packer's entry-stub signature.
#[derive(Debug)]
pub(super) struct EntrySig {
    /// The packer family a match names.
    pub(super) packer: &'static str,
    /// The stub's first bytes at the entry point, `??` where versions vary.
    pub(super) pattern: &'static str,
    /// The stub each entry documents itself with: what the bytes do, shown
    /// as the match's evidence.
    pub(super) stub: &'static str,
}

/// Entry stubs a packer writes, as `??`-wildcard patterns read at the entry
/// point. Each entry's [`EntrySig::stub`] line is its documentation.
pub(super) const PACKER_ENTRY_SIGS: [EntrySig; 15] = [
    EntrySig {
        packer: "SteamStub",
        pattern: "60 81 EC 00 10 00 00 BE ?? ?? ?? ?? B9 ?? ?? ?? ?? 8D BD ?? ?? ?? ?? F3 A5",
        stub: "pushad; sub esp, 0x1000; mov esi, imm32; mov ecx, imm32; lea \
               edi, [ebp+disp32]; rep movsd: an x86 SteamStub before 3.x",
    },
    EntrySig {
        packer: "SteamStub",
        pattern: "E8 00 00 00 00 50 53 51 52 56 57 55 41 50 41 51",
        stub: "call $+5; push rax..rbp; push r8; push r9: an x64 SteamStub 3.x",
    },
    EntrySig {
        packer: "UPX",
        pattern: "60 BE ?? ?? ?? ?? 8D BE ?? ?? ?? ?? 57 83 CD FF EB",
        stub: "pushad; mov esi, imm32; lea edi, [esi+disp32]; push edi; or \
               ebp, -1",
    },
    EntrySig {
        packer: "UPX",
        pattern: "60 BE ?? ?? ?? ?? 8D BE ?? ?? ?? ?? 57 EB",
        stub: "pushad; mov esi, imm32; lea edi, [esi+disp32]; push edi; jmp \
               short: UPX with ebx as the bit register",
    },
    EntrySig {
        packer: "UPX",
        pattern: "60 BE ?? ?? ?? ?? 8D BE ?? ?? ?? ?? C7 87 ?? ?? ?? ?? ?? ?? ?? ?? 57 83 CD FF EB",
        stub: "pushad; mov esi, imm32; lea edi, [esi+disp32]; mov [edi+disp32],                imm32; push edi; or ebp, -1: UPX 3.x putting back a dword of the                first section",
    },
    EntrySig {
        packer: "UPX",
        pattern: "BE ?? ?? ?? ?? 8D BE ?? ?? ?? ?? 57 83 CD FF EB",
        stub: "mov esi, imm32; lea edi, [esi+disp32]; push edi; or ebp, -1: UPX                with its pushad taken out",
    },
    EntrySig {
        packer: "UPX",
        pattern: "BE ?? ?? ?? ?? 8D BE ?? ?? ?? ?? C7 87 ?? ?? ?? ?? ?? ?? ?? ?? 57 83 CD FF EB",
        stub: "mov esi, imm32; lea edi, [esi+disp32]; mov [edi+disp32], imm32;                push edi; or ebp, -1: UPX 3.x with its pushad taken out",
    },
    EntrySig {
        packer: "UPX",
        pattern: "90 61 BE ?? ?? ?? ?? 8D BE ?? ?? ?? ?? 57 83 CD FF EB",
        stub: "nop; popad; mov esi, imm32; lea edi, [esi+disp32]; push edi; or                ebp, -1: UPX whose pushad a scrambler overwrote",
    },
    EntrySig {
        packer: "UPX",
        pattern: "90 61 BE ?? ?? ?? ?? 8D BE ?? ?? ?? ?? C7 87 ?? ?? ?? ?? ?? ?? ?? ?? 57 83 CD FF EB",
        stub: "nop; popad; mov esi, imm32; lea edi, [esi+disp32]; mov                [edi+disp32], imm32; push edi; or ebp, -1: UPX 3.x whose pushad a                scrambler overwrote",
    },
    EntrySig {
        packer: "FSG",
        pattern: "87 25 ?? ?? ?? ?? 61 94 F3 A5 5F C3",
        stub: "xchg esp, [imm32]; popad; xchg eax, ebp; rep movsd; pop edi; \
               ret",
    },
    EntrySig {
        packer: "FSG",
        pattern: "87 25 ?? ?? ?? ?? 61 94 55 A4 B6 80 FF 13 73 F9 33 C9 FF 13 73 16 33 C0",
        stub: "xchg esp, [imm32]; popad; xchg eax, esp; push ebp; movsb; mov \
               dh, 0x80; call [ebx]: FSG 2.0's aPLib loop, entered in the headers",
    },
    EntrySig {
        packer: "FSG",
        pattern: "BE ?? ?? ?? ?? AD 93 AD 97 AD 56 96 B2 80 A4 B6 80 FF 13 73 F9",
        stub: "mov esi, imm32; lodsd; xchg ebx, eax; lodsd; xchg edi, eax; \
               lodsd; push esi; xchg esi, eax; mov dl, 0x80; movsb: FSG 1.3x",
    },
    EntrySig {
        packer: "FSG",
        pattern: "BB D0 01 40 00 BF 00 10 40 00 BE ?? ?? ?? ??",
        stub: "mov ebx, 0x4001d0; mov edi, 0x401000; mov esi, imm32: FSG 1.x \
               reading its table from the headers into the first section",
    },
    EntrySig {
        packer: "MPRESS",
        pattern: "60 E8 00 00 00 00 58 05 ?? ?? ?? ?? 8B 30 03 F0 2B C0 8B FE 66 AD C1 E0 0C",
        stub: "pushad; call $+5; pop eax; add eax, imm32; mov esi, [eax]; add \
               esi, eax; sub eax, eax; mov edi, esi; lodsw; shl eax, 12: an x86 \
               MPRESS 2.x stub",
    },
    EntrySig {
        packer: "ASPack",
        pattern: "60 E8 03 00 00 00 E9 EB 04 5D 45 55 C3",
        stub: "pushad; call $+8; jmp; pop ebp; inc ebp; push ebp; ret",
    },
];

/// Bytes read at the entry point when matching [`PACKER_ENTRY_SIGS`], enough
/// for the longest stub and no more.
pub(super) const ENTRY_STUB_MAX: usize = 28;

/// Sections whose holding the entry point is itself a protector's mark, and
/// the family that places one there.
pub(super) const ENTRY_SECTION_MARKS: [(&str, &str); 3] = [
    (".boot", "Themida/WinLicense"),
    (".init", "Themida/WinLicense"),
    (".bind", "SteamStub"),
];

/// The signatures a `SteamStub` 3.x header decodes to, and the variant each
/// names.
const STEAMSTUB_SIGNATURES: [(u32, &str); 2] = [(0xc0de_c0de, "3.0"), (0xc0de_c0df, "3.1")];
/// The lengths a `SteamStub` 3.x header has, by variant and width; it ends
/// where the stub's entry point begins.
const STEAMSTUB_HEADERS: [usize; 3] = [0xf0, 0xd0, 0xb0];
/// The x64 `SteamStub` 3.1 header's length, the one layout whose fields are
/// read.
const STEAMSTUB_X64_31: usize = 0xf0;
/// The `SteamStub` flag that leaves the code section unencrypted.
const STEAMSTUB_NO_ENCRYPTION: u32 = 0x4;

/// The `SteamStub` 3.x header that ends at the entry point, decoded.
///
/// Each word decodes by XOR with the encoded word before it, the first being
/// the key. For the x64 3.1 layout the header also gives the Steam app id, the
/// original entry point and whether the code section is encrypted.
///
/// # Arguments
///
/// * `p` - The loaded image.
///
/// # Returns
///
/// What the header says, or `None` when no length before the entry point
/// decodes to a `SteamStub` signature.
pub(super) fn steamstub_header(p: &Program) -> Option<String> {
    let entry = p.entry?;
    STEAMSTUB_HEADERS.iter().find_map(|&len| {
        let start = entry.checked_sub(from_usize(len))?;
        let words: Vec<u32> = p
            .read_va(start, len)?
            .as_chunks::<4>()
            .0
            .iter()
            .filter_map(|w| crate::num::u32_le(w, 0))
            .collect();
        let mut key = *words.first()?;
        let decoded: Vec<u32> = words
            .iter()
            .skip(1)
            .map(|&w| {
                let d = w ^ key;
                key = w;
                d
            })
            .collect();
        let (_, variant) = STEAMSTUB_SIGNATURES
            .iter()
            .find(|s| decoded.first() == Some(&s.0))?;
        let field = |off: usize| decoded.get(off / 4 - 1).copied();
        let mut text = format!("SteamStub {variant} header at {start:#x}, decoded");
        if p.is_64
            && *variant == "3.1"
            && len == STEAMSTUB_X64_31
            && let (Some(oep), Some(app), Some(flags)) = (field(0x20), field(0x38), field(0x3c))
        {
            let _ = write!(
                text,
                ": Steam app id {app}, original entry point {:#x}, {}",
                p.image_base.saturating_add(u64::from(oep)),
                if flags & STEAMSTUB_NO_ENCRYPTION == 0 {
                    "the code section is encrypted"
                } else {
                    "the code section is not encrypted"
                }
            );
        }
        Some(text)
    })
}

/// ASCII markers a protector rebuilds into the DOS header, and their family.
pub(super) const HEADER_MARKS: [(&str, &str); 1] = [("tELock", "tELock")];

/// The entry stubs the image's entry point starts with.
///
/// A stub is written once by the packer, not by a compiler, so a match at the
/// entry point names the family whatever the sections are called; UPX keeps
/// its names, but a renamed or hand-built section table hides every other
/// packer's.
///
/// # Arguments
///
/// * `p` - The loaded image.
///
/// # Returns
///
/// Each signature whose pattern the first [`ENTRY_STUB_MAX`] entry bytes
/// match, with the entry point it matched at, in table order; empty when
/// there is no entry point or its bytes cannot be read.
pub(super) fn entry_stubs(p: &Program) -> Vec<(&'static EntrySig, u64)> {
    let Some(entry) = p.entry else {
        return Vec::new();
    };
    let Some(bytes) = p.read_va_upto(entry, ENTRY_STUB_MAX) else {
        return Vec::new();
    };
    PACKER_ENTRY_SIGS
        .iter()
        .filter(|sig| {
            crate::search::parse_pattern(sig.pattern).is_some_and(|pat| {
                pat.len() <= bytes.len()
                    && pat
                        .iter()
                        .zip(bytes)
                        .all(|(p, b)| p.is_none_or(|p| p == *b))
            })
        })
        .map(|sig| (sig, entry))
        .collect()
}

/// The `UPX!` mark UPX writes into the headers of what it packs, back to
/// front ([`crate::fileinfo::reversed`]) so borer's own binary does not
/// carry it.
const UPX_MARK: [u8; 4] = crate::fileinfo::reversed(b"UPX!");

/// Where UPX's `UPX!` mark sits in the PE headers and the UPX version
/// written just before it (`4.22`), when it is printable.
///
/// # Arguments
///
/// * `header` - The bytes before the first section.
pub(super) fn upx_header(header: &[u8]) -> Option<(usize, Option<String>)> {
    let at = crate::fileinfo::find(header, &crate::fileinfo::forward(&UPX_MARK))?;
    let before = header.get(at.saturating_sub(6)..at.saturating_sub(1))?;
    let digits = before
        .iter()
        .rev()
        .take_while(|b| b.is_ascii_digit() || **b == b'.')
        .count();
    let version = String::from_utf8_lossy(before.get(before.len() - digits..)?).into_owned();
    Some((at, version.contains('.').then_some(version)))
}

/// The packers and protectors the image names by a mark only they leave:
/// a section they write, their entry stub, where the entry point sits, or a
/// marker in the headers.
///
/// # Arguments
///
/// * `p` - The loaded image.
///
/// # Returns
///
/// Each family found with its marks, by family name.
pub fn packer_marks(p: &Program) -> BTreeMap<&'static str, Vec<String>> {
    let mut names: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for s in &p.sections {
        for (mark, name) in PACKER_SECTIONS {
            if s.name.eq_ignore_ascii_case(mark) {
                names
                    .entry(name)
                    .or_default()
                    .push(format!("{mark} section"));
            }
        }
    }
    for (sig, entry) in entry_stubs(p) {
        names
            .entry(sig.packer)
            .or_default()
            .push(format!("entry stub at {entry:#x} ({})", sig.stub));
    }
    if let Some(sec) = p.entry.and_then(|e| p.section_at(e)) {
        for (mark, family) in ENTRY_SECTION_MARKS {
            if sec.name.eq_ignore_ascii_case(mark) {
                names
                    .entry(family)
                    .or_default()
                    .push(format!("entry point in {}", sec.name));
            }
        }
    }
    if let Some(header) = steamstub_header(p) {
        names.entry("SteamStub").or_default().push(header);
    }
    if let Some(first) = p
        .sections
        .iter()
        .filter(|s| s.file_size > 0)
        .map(|s| s.file_off.0)
        .min()
    {
        let header_end = usize::try_from(first).unwrap_or(0).min(p.bytes.len());
        if let Some(header) = p.bytes.get(..header_end) {
            for (needle, family) in HEADER_MARKS {
                let bytes = needle.as_bytes();
                if header.windows(bytes.len()).any(|w| w == bytes) {
                    names
                        .entry(family)
                        .or_default()
                        .push(format!("{needle} marker in the DOS header"));
                }
            }
            if let Some((at, version)) = upx_header(header) {
                names.entry("UPX").or_default().push(format!(
                    "UPX! mark at {at:#x} in the headers{}",
                    version.map_or_else(String::new, |v| format!(", written by UPX {v}"))
                ));
            }
        }
    }
    let filled = match upx_entry(p) {
        UpxEntry::Packed => None,
        UpxEntry::Unpacked => Some(
            "UPX0 holds file bytes a packed file leaves it without, and its entry lies there under no known UPX stub",
        ),
        UpxEntry::MaybeUnpacked => Some(
            "UPX0 holds file bytes a packed file leaves it without, and no known UPX stub starts the entry",
        ),
    };
    if let (Some(mark), Some(marks)) = (filled, names.get_mut("UPX")) {
        marks.push(mark.to_owned());
    }
    names
}

/// What a UPX image's layout says about its entry ([`upx_entry`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UpxEntry {
    /// A known UPX stub starts the entry, or the layout cannot tell (UPX0
    /// empty, absent or not the first section): the file reads as packed.
    Packed,
    /// UPX0 holds file bytes a packed file leaves it without, no known UPX
    /// stub starts the entry, and the entry lies in UPX0: a dump or an
    /// image already unpacked.
    Unpacked,
    /// As [`UpxEntry::Unpacked`], but the entry lies outside UPX0, which
    /// UPX's in-place layout allows: the file may already be unpacked.
    MaybeUnpacked,
}

/// Reads what an image's UPX layout says about its entry.
///
/// A packed UPX image leaves its first section, UPX0, without file bytes
/// for its stub to unpack into, and enters the stub; a dump, or the image
/// `unpack` writes, fills UPX0 and enters the original code. The facts read
/// are a known stub at the entry ([`entry_stubs`]), UPX0 first and holding
/// file bytes, and the entry inside UPX0; where they do not settle it, the
/// image reads as packed.
///
/// # Arguments
///
/// * `p` - The loaded image.
pub(crate) fn upx_entry(p: &Program) -> UpxEntry {
    let Some(upx0) = p
        .sections
        .first()
        .filter(|s| s.name.eq_ignore_ascii_case("UPX0") && s.file_size > 0)
    else {
        return UpxEntry::Packed;
    };
    if entry_stubs(p).iter().any(|(sig, _)| sig.packer == "UPX") {
        return UpxEntry::Packed;
    }
    if p.entry.is_some_and(|e| upx0.holds(e)) {
        UpxEntry::Unpacked
    } else {
        UpxEntry::MaybeUnpacked
    }
}
