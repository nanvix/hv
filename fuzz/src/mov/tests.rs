// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::iter;
use std::path::Path;

use super::*;

#[test]
fn the_seed_corpus_is_up_to_date() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/mov-decoder");
    for (name, bytes) in seeds() {
        let file = fs::read(dir.join(name)).ok();
        assert_eq!(
            file,
            Some(bytes),
            "corpus/mov-decoder/{name} is stale: `cargo run --manifest-path fuzz/Cargo.toml \
             --no-default-features --example seeds` writes it"
        );
    }
}

/// hv takes each seed but the ones for the strict readings, which only iced-x86 takes, and the two
/// agree on each seed cut short.
#[test]
fn hv_refuses_only_the_strict_seeds() {
    for (name, bytes) in seeds() {
        for len in 0..=bytes.len() {
            run(&bytes[..len]);
        }
        let (bits, code) = (BITS[usize::from(bytes[0])], &bytes[1..]);
        assert!(theirs(bits, code).is_some(), "{name}");
        let refused = ours(bits, code).is_none();
        assert_eq!(refused, name.starts_with("strict"), "{name}");
    }
}

/// Bytes without a pattern (xorshift), for what follows an opcode.
struct Noise(u64);

impl Noise {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// Compares the decoders on `head`, with noise up to 15 bytes, and on the MOV that hv finds
    /// there without its last byte. Returns whether hv finds one.
    fn compare(&mut self, bits: u32, head: &[u8]) -> bool {
        let mut code = [0; MAX];
        code[..head.len()].copy_from_slice(head);
        for chunk in code[head.len()..].chunks_mut(8) {
            chunk.copy_from_slice(&self.next().to_le_bytes()[..chunk.len()]);
        }
        let found = compare(bits, &code);
        if let Some(found) = &found {
            compare(bits, &code[..usize::from(found.len) - 1]);
        }
        found.is_some()
    }
}

/// The decoders agree on the opcodes of the model's MOVs after every run of up to two prefixes, and
/// of three that a MOV takes, with every REX prefix: on every ModRM byte after at most one prefix,
/// and on every mod and r/m, with one reg field for each, after more. The longest MOV, of 15 bytes,
/// is among them.
#[test]
fn hv_and_iced_agree_on_movs_prefixes_and_operands() {
    let mut noise = Noise(0x2824);
    let mut taken = 0;
    let one = PREFIXES.iter().map(|&p| vec![p]);
    let two = PREFIXES
        .iter()
        .flat_map(|&p| PREFIXES.iter().map(move |&q| vec![p, q]));
    // One prefix from each group that a MOV takes, in every order.
    let orders = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let three = (PREFIXES[2..8].iter())
        .flat_map(|&seg| orders.map(|o| o.map(|i| [0x66, 0x67, seg][i]).to_vec()));
    for prefixes in iter::once(vec![]).chain(one).chain(two).chain(three) {
        for bits in BITS {
            // In 32-bit and 16-bit code, a REX prefix's byte is an opcode, which the next test has.
            let last = if bits == 64 { 0x4f } else { 0x3f };
            for rex in 0x3f..=last {
                let rex = (rex != 0x3f).then_some(rex);
                for op in (0x88..=0x8b).chain(0xc6..=0xc7).chain(0xa0..=0xa3) {
                    for modrm in 0..=255u8 {
                        let (md, reg, rm) = (modrm >> 6, (modrm >> 3) & 7, modrm & 7);
                        // C6h and C7h take only reg 0.
                        let one = if op < 0xc6 { md ^ rm } else { 0 };
                        if prefixes.len() >= 2 && reg != one {
                            continue;
                        }
                        let head: Vec<_> = (prefixes.iter().copied())
                            .chain(rex)
                            .chain([op, modrm])
                            .collect();
                        taken += u32::from(noise.compare(bits, &head));
                    }
                }
            }
        }
    }
    assert!(taken > 600_000, "hv took only {taken} MOVs");
}

/// They agree on every SIB byte, on every other opcode of the one-byte and 0Fh maps, on runs of
/// three prefixes, on a REX prefix that a legacy one follows, and on noise.
#[test]
fn hv_and_iced_agree_on_other_bytes() {
    let mut noise = Noise(0x1931);
    for bits in BITS {
        for (prefix, op) in [(0x67, 0x8b), (0x66, 0xc7), (0x41, 0x88), (0x4f, 0xc6)] {
            for modrm in [0x04, 0x44, 0x84] {
                for sib in 0..=255 {
                    noise.compare(bits, &[op, modrm, sib]);
                    noise.compare(bits, &[prefix, op, modrm, sib]);
                }
            }
        }
        for op in 0..=255 {
            for modrm in 0..=255 {
                noise.compare(bits, &[op, modrm]);
                noise.compare(bits, &[0x0f, op, modrm]);
            }
        }
        for _ in 0..100_000 {
            let pick = noise.next().to_le_bytes();
            let prefix = |i: usize| PREFIXES[usize::from(pick[i]) % PREFIXES.len()];
            let op = [0x88, 0x89, 0x8a, 0x8b, 0xc6, 0xc7, 0xa0, 0xa3][usize::from(pick[3] & 7)];
            noise.compare(bits, &[prefix(0), prefix(1), prefix(2), op]);
            noise.compare(bits, &[0x40 | (pick[4] & 0xf), prefix(0), op]);
            noise.compare(bits, &[]);
        }
    }
}
