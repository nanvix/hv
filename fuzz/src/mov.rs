// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `mov-decoder` target: hv's MOV decoder (`hv_guest::mov::decode`), which hv runs on the
//! instructions that access a stage B child's xAPIC page or, in the root, hv-ctl, against
//! iced-x86, a disassembler that shares nothing with it. The decoder is proven to find exactly the
//! MOVs of hv-hwspec's `insn::mov`, so a difference here means that this trusted model is wrong,
//! or iced-x86 is. The target checks that:
//! - a MOV that hv takes is the one that iced-x86 finds: its direction, its size, its register or
//!   its immediate, and its length;
//! - hv refuses a MOV of the model's forms that iced-x86 finds only for one of the model's strict
//!   readings (`strict`).
//!
//! An input is a byte that picks the code's mode (`BITS`), then the code, up to 15 bytes.

use hv_guest::mov::decode;
use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov};
use iced_x86::{Decoder, DecoderOptions, Mnemonic, OpKind, Register};

#[cfg(test)]
mod tests;

/// The bytes that hv fetches, the longest that an instruction gets.
const MAX: usize = 15;

/// The code's modes, as an input's first byte picks them: 64-bit code, and code whose default
/// operand size is 32 or 16 bits.
const BITS: [u32; 3] = [64, 32, 16];

/// The legacy prefixes (AMD64 APM Vol. 3, Table 1-1).
const PREFIXES: [u8; 11] = [
    0x66, 0x67, 0x2e, 0x36, 0x3e, 0x26, 0x64, 0x65, 0xf0, 0xf2, 0xf3,
];

/// A MOV between memory and a general-purpose register or an immediate.
#[derive(Debug, PartialEq)]
struct Found {
    operand: Operand,
    /// The bytes that it moves, and its own length.
    size: u8,
    len: u8,
}

/// What a MOV moves from or to memory. A register is its number, 0 to 15, and whether it's bits 15:8
/// of that register: AH, CH, DH, or BH.
#[derive(Debug, PartialEq)]
enum Operand {
    Load(u8, bool),
    Store(u8, bool),
    StoreImm(u64),
}

/// The MOV that hv finds in `code`.
fn ours(bits: u32, code: &[u8]) -> Option<Found> {
    let mode = match bits {
        64 => Mode::Long,
        _ => Mode::Legacy { d: bits == 32 },
    };
    let found = decode(&mode, code)?;
    let (operand, size) = match found.mov {
        Mov::Load {
            size,
            dst: Gpr { index, high },
        } => (Operand::Load(index, high), size),
        Mov::Store {
            size,
            src: Gpr { index, high },
        } => (Operand::Store(index, high), size),
        Mov::StoreImm { size, imm } => (Operand::StoreImm(imm), size),
    };
    let len = found.len;
    Some(Found { operand, size, len })
}

/// The MOV of the model's forms that iced-x86 finds in `code`.
fn theirs(bits: u32, code: &[u8]) -> Option<Found> {
    let found = Decoder::new(bits, code, DecoderOptions::NONE).decode();
    if found.mnemonic() != Mnemonic::Mov {
        return None;
    }
    let operand = match (found.op0_kind(), found.op1_kind()) {
        (OpKind::Register, OpKind::Memory) => {
            let (index, high) = gpr(found.op0_register())?;
            Operand::Load(index, high)
        }
        (OpKind::Memory, OpKind::Register) => {
            let (index, high) = gpr(found.op1_register())?;
            Operand::Store(index, high)
        }
        (OpKind::Memory, _) => Operand::StoreImm(found.immediate(1)),
        _ => return None,
    };
    let (size, len) = (found.memory_size().size() as u8, found.len() as u8);
    Some(Found { operand, size, len })
}

/// General-purpose register `r` as `Operand` names it, or `None` for a segment register, whose MOVs
/// the model leaves out.
fn gpr(r: Register) -> Option<(u8, bool)> {
    let high = matches!(r, Register::AH | Register::CH | Register::DH | Register::BH);
    r.is_gpr().then(|| (r.full_register().number() as u8, high))
}

/// Whether the model leaves `code` out by one of its strict readings (hv-hwspec's `insn::mov`), for
/// which a processor may run a MOV that hv refuses: a repeat prefix, two prefixes of one group, or,
/// in 64-bit code, a REX prefix that isn't right before the opcode. LOCK isn't one: a MOV with it
/// raises #UD.
fn strict(bits: u32, code: &[u8]) -> bool {
    let prefix = |i: usize| code.get(i).is_some_and(|b| PREFIXES.contains(b));
    let rex = |i: usize| bits == 64 && matches!(code.get(i), Some(0x40..=0x4f));
    let group = |b: u8| match b {
        0x66 => 0,
        0x67 => 1,
        0xf0 => 2,
        0xf2 | 0xf3 => 3,
        _ => 4,
    };
    let count = (0..).take_while(|&i| prefix(i)).count();
    let groups: Vec<_> = code[..count].iter().map(|&b| group(b)).collect();
    groups.contains(&group(0xf3))
        || (1..count).any(|i| groups[..i].contains(&groups[i]))
        || (rex(count) && (rex(count + 1) || prefix(count + 1)))
}

/// Checks the two decoders against each other on `code`, and returns the MOV that hv finds.
fn compare(bits: u32, code: &[u8]) -> Option<Found> {
    let (ours, theirs) = (ours(bits, code), theirs(bits, code));
    if ours.is_some() || !strict(bits, code) {
        assert_eq!(
            ours, theirs,
            "hv's decoder, then iced-x86's, on {bits}-bit code {code:02x?}"
        );
    }
    ours
}

/// Runs an input: its mode, and its code.
pub fn run(input: &[u8]) {
    if let Some((&mode, code)) = input.split_first() {
        let bits = BITS[usize::from(mode) % BITS.len()];
        compare(bits, &code[..code.len().min(MAX)]);
    }
}

/// The seed corpus, fuzz/corpus/mov-decoder/: a MOV of each form, and one that hv refuses for each
/// strict reading, by name (`cargo run --manifest-path fuzz/Cargo.toml --no-default-features
/// --example seeds` writes it).
pub fn seeds() -> Vec<(&'static str, Vec<u8>)> {
    let seeds: [(_, &[u8]); 14] = [
        ("load", &[0, 0x8b, 0x87, 0x30, 0x03, 0, 0]),
        ("load-ah", &[0, 0x8a, 0x27]),
        ("load-sib", &[0, 0x41, 0x8b, 0x44, 0x24, 0x08]),
        ("load-moffs64", &[0, 0xa1, 0x30, 0, 0xe0, 0xfe, 0, 0, 0, 0]),
        ("store-sil", &[0, 0x40, 0x88, 0x37]),
        ("store-moffs32", &[0, 0x67, 0xa3, 0x30, 0, 0xe0, 0xfe]),
        ("store-imm", &[0, 0xc7, 0x87, 0xb0, 0, 0, 0, 0, 0, 0, 0]),
        (
            "store-imm64",
            &[0, 0x48, 0xc7, 0x07, 0xff, 0xff, 0xff, 0xff],
        ),
        ("store-imm8", &[0, 0x66, 0xc6, 0x07, 0xff]),
        ("load-32", &[1, 0x8b, 0x43, 0x10]),
        ("load-16", &[2, 0x66, 0x8b, 0x06, 0, 0x03]),
        ("strict-repeat", &[0, 0xf3, 0x89, 0x07]),
        ("strict-group", &[0, 0x2e, 0x64, 0x89, 0x07]),
        ("strict-rex", &[0, 0x48, 0x66, 0x89, 0x07]),
    ];
    seeds
        .into_iter()
        .map(|(name, bytes)| (name, bytes.to_vec()))
        .collect()
}
