//! Cryptographic constants found in the bytes, and the functions named for
//! the ones they read.

use crate::raw::two_section_program;

/// The AES S-box prefix and the ChaCha constant are found at their addresses;
/// clean data yields no hits.
#[test]
fn crypto_constant_scan() {
    use borer_engine::crypto::{find_crypto_constants, render};
    let sbox: Vec<u8> = vec![
        0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab,
        0x76,
    ];
    let mut data = vec![0u8; 8];
    data.extend(&sbox);
    data.extend(b"expand 32-byte k");
    let p = two_section_program(vec![0x90; 16], data);
    let hits = find_crypto_constants(&p);
    let names: Vec<&str> = hits.iter().map(|h| h.name).collect();
    assert!(names.contains(&"AES forward S-box"), "{names:?}");
    assert!(
        names.iter().any(|n| n.starts_with("ChaCha20 / Salsa20")),
        "{names:?}"
    );
    assert_eq!(hits[0].va, Some(0x2008));
    assert!(render(&hits).starts_with("# 2 crypto/hash constant hits"));
    assert!(find_crypto_constants(&two_section_program(vec![0x90; 16], vec![0; 64])).is_empty());
}

/// Hash constants carried as immediates are found in code.
///
/// `h_crc32` carries the reflected CRC-32 polynomial and `h_fmix64` the two
/// `MurmurHash3` finalizer multipliers, whose signatures held bytes no
/// build contains.
#[test]
fn hash_constants_inside_instructions_are_found() {
    use borer_engine::crypto::find_crypto_constants;
    let code: Vec<u8> = [
        &[0x35, 0x20, 0x83, 0xb8, 0xed][..], // ASM: xor eax, 0xedb88320
        &[0x48, 0xb9, 0xcd, 0x8c, 0x55, 0xed, 0xd7, 0xaf, 0x51, 0xff], // ASM: mov rcx, 0xff51afd7ed558ccd
        &[0x48, 0xb9, 0x53, 0xec, 0x85, 0x1a, 0xfe, 0xb9, 0xce, 0xc4], // ASM: mov rcx, 0xc4ceb9fe1a85ec53
        &[0xc3],
    ]
    .concat();
    let p = two_section_program(code, vec![0; 16]);
    let names: Vec<&str> = find_crypto_constants(&p).iter().map(|h| h.name).collect();
    assert_eq!(
        names,
        [
            "CRC-32 polynomial (reflected, IEEE 802.3)",
            "MurmurHash3 x64 finalizer 1",
            "MurmurHash3 x64 finalizer 2"
        ]
    );
}

/// The same table stored the other way round, xored with a constant and
/// added one, is named with what was done to it; the plain form reports
/// once and no delta form doubles it.
#[test]
fn crypto_constant_storage_variants() {
    use borer_engine::crypto::{Storage, find_crypto_constants};
    let k: Vec<u8> = vec![
        0x98, 0x2f, 0x8a, 0x42, 0x91, 0x44, 0x37, 0x71, 0xcf, 0xfb, 0xc0, 0xb5, 0xa5, 0xdb, 0xb5,
        0xe9,
    ];
    let forms: [(Vec<u8>, Storage); 4] = [
        (k.clone(), Storage::Native),
        (
            k.chunks(4).flat_map(|c| c.iter().rev().copied()).collect(),
            Storage::Swapped,
        ),
        (k.iter().map(|b| b ^ 0x5a).collect(), Storage::Xored(0x5a)),
        (
            k.iter().map(|b| b.wrapping_add(0x11)).collect(),
            Storage::Added(0x11),
        ),
    ];
    for (stored, storage) in &forms {
        let mut data = vec![0u8; 8];
        data.extend(stored);
        let p = two_section_program(vec![0x90; 16], data);
        let hits = find_crypto_constants(&p);
        assert_eq!(hits.len(), 1, "{storage}: {hits:?}");
        assert_eq!(hits[0].name, "SHA-256 K constants", "{storage}: {hits:?}");
        assert_eq!(&hits[0].storage, storage, "{hits:?}");
    }
}

/// A constant in bytes no section maps is found by its file offset, as
/// `search` finds it: a table appended after the last section was missed.
#[test]
fn crypto_constants_past_the_sections_are_found() {
    use borer_engine::crypto::{UNMAPPED, find_crypto_constants, rows};
    let mut p = two_section_program(vec![0x90; 16], vec![0; 16]);
    p.bytes.extend_from_slice(b"\0\0\0\0expand 32-byte k");
    let hits = find_crypto_constants(&p);
    assert_eq!(hits.len(), 1, "{hits:?}");
    assert_eq!((hits[0].va, hits[0].file_off), (None, 0x24));
    assert_eq!(hits[0].section, UNMAPPED);
    assert!(rows(&hits).contains("off=0x24"), "{}", rows(&hits));
}

/// The per-site rows of the crypto table page, under a `showing N of M`
/// header, while the groups count every hit.
#[test]
fn the_crypto_table_pages_its_rows() {
    use borer_engine::analysis::{Analysis, Overlay, render::crypto_tsv};
    let data: Vec<u8> = b"expand 32-byte k".repeat(3);
    let p = two_section_program(vec![0x90; 16], data);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let first = crypto_tsv(&p, &a, &o, 0, 2);
    assert!(
        first.starts_with("# 3 crypto/hash constant hits"),
        "{first}"
    );
    assert!(first.contains("# showing 2 of 3 hits from 0\n"), "{first}");
    assert!(
        first.contains("# 1 more hits; offset=2 for the next page"),
        "{first}"
    );
    let last = crypto_tsv(&p, &a, &o, 2, 2);
    assert!(last.contains("# showing 1 of 3 hits from 2\n"), "{last}");
    assert!(last.contains("0x2020"), "{last}");
    assert!(!last.contains("more hits"), "{last}");
}

/// The first SHA-256 round constants, as the K table starts.
const SHA256_K_HEAD: [u32; 8] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
];
/// The first MD5 T constants.
const MD5_T_HEAD: [u32; 16] = [
    0xd76a_a478,
    0xe8c7_b756,
    0x2420_70db,
    0xc1bd_ceee,
    0xf57c_0faf,
    0x4787_c62a,
    0xa830_4613,
    0xfd46_9501,
    0x6980_98d8,
    0x8b44_f7af,
    0xffff_5bb1,
    0x895c_d7be,
    0x6b90_1122,
    0xfd98_7193,
    0xa679_438e,
    0x49b4_0821,
];

/// Code where `sub_1000` calls the function at 0x1010, which loads from
/// the table at 0x2000, then `tail`.
///
/// # Arguments
///
/// * `tail` - Instructions placed after the load, before the `ret`.
fn calls_a_table_reader(tail: &[u8]) -> Vec<u8> {
    let mut code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // ASM: call 0x1010
        0xc3, // ASM: ret
    ];
    code.resize(0x10, 0xcc);
    code.extend([0x48, 0x8d, 0x05, 0xe9, 0x0f, 0x00, 0x00]); // ASM: lea rax, [rip+0xfe9]
    code.extend([0x8b, 0x00]); // ASM: mov eax, [rax]
    code.extend(tail);
    code.push(0xc3); // ASM: ret
    code
}

/// A function reading the SHA-256 K table is named for the compression it
/// runs, says what it read in its summary and its decompile header, and
/// its caller's call site shows the name.
#[test]
fn a_function_reading_the_sha256_k_table_is_recognized() {
    use borer_engine::analysis::{
        Analysis, NameSource, Overlay, decompile::decompile, recognize::describe,
        render::function_summary,
    };
    let mut data: Vec<u8> = SHA256_K_HEAD.iter().flat_map(|k| k.to_le_bytes()).collect();
    data.resize(0x40, 0);
    let p = two_section_program(calls_a_table_reader(&[]), data);
    let a = Analysis::compute(&p);
    let o = Overlay::default();
    let f = a.function(0x1010).expect("the reader");
    assert_eq!(
        (f.name.as_deref(), f.name_source),
        (Some("sha256_block"), NameSource::Constants)
    );
    assert_eq!(
        describe(&a.recognized[&0x1010]),
        "SHA-256 (SHA-256 K constants at 0x2000)"
    );
    let own = decompile(&p, &a, &o, 0x1010).expect("decompiles");
    assert!(
        own.contains("// recognized: SHA-256 (SHA-256 K constants at 0x2000)\n"),
        "{own}"
    );
    let caller = decompile(&p, &a, &o, 0x1000).expect("decompiles");
    assert!(caller.contains("sha256_block("), "{caller}");
    let summary = function_summary(&p, &a, &o, 0x1010).expect("a summary");
    assert!(
        summary.contains("uses:     SHA-256 (SHA-256 K constants at 0x2000)\n"),
        "{summary}"
    );
}

/// A function reading the ChaCha constant names both ciphers that share
/// it, and its header line carries no quote of the constant's text.
#[test]
fn a_function_reading_the_chacha_constant_is_recognized_without_quotes() {
    use borer_engine::analysis::{Analysis, Overlay, decompile::decompile};
    let mut data = b"expand 32-byte k".to_vec();
    data.resize(0x40, 0);
    let p = two_section_program(calls_a_table_reader(&[]), data);
    let a = Analysis::compute(&p);
    assert_eq!(
        a.function(0x1010).expect("the reader").name.as_deref(),
        Some("chacha_or_salsa20_fn")
    );
    let own = decompile(&p, &a, &Overlay::default(), 0x1010).expect("decompiles");
    let line = own
        .lines()
        .find(|l| l.starts_with("// recognized: "))
        .expect("a recognized line");
    assert_eq!(
        line,
        "// recognized: ChaCha20 or Salsa20 (ChaCha20 / Salsa20 sigma (expand 32-byte k) at 0x2000)"
    );
}

/// One SHA-256 constant, read from data and carried as an immediate, is
/// not the algorithm: the function stays unnamed and unmarked.
#[test]
fn a_single_sha256_constant_is_not_recognized() {
    use borer_engine::analysis::Analysis;
    let mut data = SHA256_K_HEAD[0].to_le_bytes().to_vec();
    data.resize(0x40, 0);
    let p = two_section_program(
        calls_a_table_reader(&[0xb9, 0x98, 0x2f, 0x8a, 0x42]), // ASM: mov ecx, 0x428a2f98
        data,
    );
    let a = Analysis::compute(&p);
    assert_eq!(a.function(0x1010).expect("the reader").name, None);
    assert!(a.recognized.is_empty(), "{:?}", a.recognized);
}

/// Round constants carried as immediates name the function once a quarter
/// of the table is there and not before, and SHA-512's 64-bit constants,
/// whose high halves are SHA-256's, name SHA-512 alone.
#[test]
fn inline_round_constants_name_the_function() {
    use borer_engine::analysis::{Analysis, recognize::describe};
    let adds = |n: usize| -> Vec<u8> {
        let mut code: Vec<u8> = MD5_T_HEAD[..n]
            .iter()
            .flat_map(|t| {
                let mut i = vec![0x05]; // ASM: add eax, imm32
                i.extend(t.to_le_bytes());
                i
            })
            .collect();
        code.push(0xc3); // ASM: ret
        code
    };
    let a = Analysis::compute(&two_section_program(adds(16), vec![0; 16]));
    let f = a.function(0x1000).expect("the rounds");
    assert_eq!(f.name.as_deref(), Some("md5_block"));
    assert_eq!(
        describe(&a.recognized[&0x1000]),
        "MD5 (16 of 64 MD5 T constants inline)"
    );
    let a = Analysis::compute(&two_section_program(adds(15), vec![0; 16]));
    assert_eq!(a.function(0x1000).expect("the rounds").name, None);
    assert!(a.recognized.is_empty(), "{:?}", a.recognized);

    let k512: [u64; 16] = [
        0x428a_2f98_d728_ae22,
        0x7137_4491_23ef_65cd,
        0xb5c0_fbcf_ec4d_3b2f,
        0xe9b5_dba5_8189_dbbc,
        0x3956_c25b_f348_b538,
        0x59f1_11f1_b605_d019,
        0x923f_82a4_af19_4f9b,
        0xab1c_5ed5_da6d_8118,
        0xd807_aa98_a303_0242,
        0x1283_5b01_4570_6fbe,
        0x2431_85be_4ee4_b28c,
        0x550c_7dc3_d5ff_b4e2,
        0x72be_5d74_f27b_896f,
        0x80de_b1fe_3b16_96b1,
        0x9bdc_06a7_25c7_1235,
        0xc19b_f174_cf69_2694,
    ];
    let mut code: Vec<u8> = k512
        .iter()
        .flat_map(|k| {
            let mut i = vec![0x48, 0xb8]; // ASM: movabs rax, imm64
            i.extend(k.to_le_bytes());
            i
        })
        .collect();
    code.push(0xc3); // ASM: ret
    let a = Analysis::compute(&two_section_program(code, vec![0; 16]));
    assert_eq!(
        a.function(0x1000).expect("the rounds").name.as_deref(),
        Some("sha512_block")
    );
    assert_eq!(
        describe(&a.recognized[&0x1000]),
        "SHA-512 (16 of 80 SHA-512 K constants inline)"
    );
}

/// Initial values MD5 and MD4 share name both, until the function calls
/// one that runs MD5's rounds: then it is MD5, its role still unsaid.
#[test]
fn a_shared_initial_state_is_settled_by_the_rounds_it_calls() {
    use borer_engine::analysis::{Analysis, recognize::describe};
    let init: Vec<u8> = [0x6745_2301u32, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476]
        .iter()
        .flat_map(|h| {
            let mut i = vec![0xb8]; // ASM: mov eax, imm32
            i.extend(h.to_le_bytes());
            i
        })
        .collect();
    let mut alone = init.clone();
    alone.push(0xc3); // ASM: ret
    let a = Analysis::compute(&two_section_program(alone, vec![0; 16]));
    assert_eq!(
        a.function(0x1000).expect("the init").name.as_deref(),
        Some("md5_or_md4_fn")
    );
    let mut code = init;
    code.extend([0xe8, 0x27, 0x00, 0x00, 0x00]); // ASM: call 0x1040
    code.push(0xc3); // ASM: ret
    code.resize(0x40, 0xcc);
    for t in MD5_T_HEAD {
        code.push(0x05); // ASM: add eax, imm32
        code.extend(t.to_le_bytes());
    }
    code.push(0xc3); // ASM: ret
    let a = Analysis::compute(&two_section_program(code, vec![0; 16]));
    assert_eq!(
        a.function(0x1000).expect("the init").name.as_deref(),
        Some("md5_fn")
    );
    assert_eq!(
        describe(&a.recognized[&0x1000]),
        "MD5 (4 of 4 MD5 initial state words inline; calls 0x1040, which uses its round constants)"
    );
    assert_eq!(
        a.function(0x1040).expect("the rounds").name.as_deref(),
        Some("md5_block")
    );
}
