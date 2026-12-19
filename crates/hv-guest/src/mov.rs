// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The decoder of MOV between memory and a general-purpose register or an immediate, for the
//! accesses that hv completes itself where it keeps a page unmapped to emulate it, such as a stage
//! B child's xAPIC page (docs/architecture/vlapic.md, "The assists, in order"). From the bytes that
//! hv fetched at the guest's RIP (`fetch`), `decode` finds the MOV, a load or a store of 1, 2, 4,
//! or 8 bytes, and its length, exactly as hv-hwspec's `insn::mov::encodes` relates them, and
//! refuses only the bytes that encode none of the model's MOVs. The exit gives the access's
//! guest-physical address, which the decoder doesn't see.
//!
//! hv fetches the bytes after the exit, and the guest's other VPs may change them meanwhile: what
//! hv then completes is a MOV that the guest could have run itself, at the address of the access
//! that exited.

use vstd::prelude::*;

use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::{Gpr, Mov};
#[cfg(verus_only)]
use hv_hwspec::insn::mov::{encodes, imm_len, imm_value, le, mem_len, reg_operand};
#[cfg(verus_only)]
use hv_hwspec::insn::{prefix_group, prefix_len, prefixes_ok, rex_of};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use spec::{decoded, legacy};

verus! {

/// A MOV that `decode` found, and its length in bytes.
pub struct Decoded {
    pub mov: Mov,
    pub len: u8,
}

/// What an instruction's prefixes say (`prefixes`).
struct Prefixes {
    /// The number of prefix bytes: the legacy prefixes, and in 64-bit code a REX prefix after them
    /// (`insn::prefix_len`).
    len: usize,
    /// The legacy prefixes take at most one prefix from each group, and none of them is LOCK, F2h,
    /// or F3h, which the model's MOVs don't take.
    ok: bool,
    /// The operand-size override (66h) is among the legacy prefixes.
    o16: bool,
    /// The address-size override (67h) is among the legacy prefixes.
    a16: bool,
    /// The REX prefix, or 0 without one (`insn::rex_of`).
    rex: u8,
}

/// The group of byte `b` as a legacy prefix (`insn::prefix_group`), or 5 if it isn't one.
fn group(b: u8) -> (g: u8)
    ensures
        (g < 5) == (prefix_group(b) is Some),
        g < 5 ==> prefix_group(b) == Some(g),
{
    if b == 0x66 {
        0
    } else if b == 0x67 {
        1
    } else if b == 0x2e || b == 0x36 || b == 0x3e || b == 0x26 || b == 0x64 || b == 0x65 {
        2
    } else if b == 0xf0 {
        3
    } else if b == 0xf2 || b == 0xf3 {
        4
    } else {
        5
    }
}

/// The prefixes that `bytes` start with, in code `mode`.
fn prefixes(mode: &Mode, bytes: &[u8]) -> (p: Prefixes)
    requires
        bytes.len() <= 15,
    ensures
        p.len == prefix_len(*mode, bytes@),
        p.ok == (prefixes_ok(legacy(bytes@)) && !legacy(bytes@).contains(0xf0u8) && !legacy(
            bytes@,
        ).contains(0xf2u8) && !legacy(bytes@).contains(0xf3u8)),
        p.o16 == legacy(bytes@).contains(0x66u8),
        p.a16 == legacy(bytes@).contains(0x67u8),
        p.rex == rex_of(*mode, bytes@),
{
    let n = bytes.len();
    let mut i: usize = 0;
    let mut seen = [false;5];
    let (mut ok, mut o16, mut a16) = (true, false, false);
    let mut rep = false;
    while i < n && group(bytes[i]) < 5
        invariant
            i <= n == bytes.len() <= 15,
            forall|k: int| 0 <= k < i ==> prefix_group(#[trigger] bytes@[k]) is Some,
            forall|g: int|
                0 <= g < 5 ==> seen@[g] == exists|k: int|
                    0 <= k < i && #[trigger] prefix_group(bytes@[k]) == Some(g as u8),
            ok == prefixes_ok(bytes@.take(i as int)),
            rep == (bytes@.take(i as int).contains(0xf0u8) || bytes@.take(i as int).contains(0xf2u8)
                || bytes@.take(i as int).contains(0xf3u8)),
            o16 == bytes@.take(i as int).contains(0x66u8),
            a16 == bytes@.take(i as int).contains(0x67u8),
        decreases n - i,
    {
        let b = bytes[i];
        let g = group(b);
        proof {
            proofs::lemma_step(bytes@, i as int);
        }
        ok = ok && !seen[g as usize];
        seen[g as usize] = true;
        rep = rep || b == 0xf0 || b == 0xf2 || b == 0xf3;
        o16 = o16 || b == 0x66;
        a16 = a16 || b == 0x67;
        i += 1;
    }
    proof {
        proofs::lemma_count(bytes@, i as int);
    }
    let long = match mode {
        Mode::Long => true,
        Mode::Legacy { .. } => false,
    };
    let rex = if long && i < n && 0x40 <= bytes[i] && bytes[i] <= 0x4f {
        bytes[i]
    } else {
        0
    };
    let len = if rex != 0 {
        i + 1
    } else {
        i
    };
    Prefixes { len, ok: ok && !rep, o16, a16, rex }
}

/// The number of bytes of a memory operand at address size `asize`, in bits, from its ModRM byte
/// `m` and the byte after it, `sib` (`insn::mov::mem_len`).
fn operand_len(asize: usize, m: u8, sib: u8) -> (r: usize)
    ensures
        r == mem_len(asize as nat, m, sib),
        1 <= r <= 6,
{
    let md = m >> 6;
    let rm = m & 7;
    if asize == 16 {
        if md == 1 {
            2
        } else if md == 2 || rm == 6 {
            3
        } else {
            1
        }
    } else {
        let s = if rm == 4 {
            1
        } else {
            0
        };
        let disp = if md == 1 {
            1
        } else if md == 2 || rm == 5 || (rm == 4 && sib & 7 == 5) {
            4
        } else {
            0
        };
        1 + s + disp
    }
}

/// The register operand that ModRM byte `m` names for an operand of `size` bytes, with the REX
/// prefix `rex` (`insn::mov::reg_operand`).
fn register(m: u8, rex: u8, size: usize) -> (r: Gpr)
    ensures
        r == reg_operand(m, rex, size as nat),
{
    let r = (m >> 3) & 7;
    if size == 1 && rex == 0 && r >= 4 {
        Gpr { index: r - 4, high: true }
    } else {
        Gpr {
            index: r | if rex & 4 != 0 {
                8
            } else {
                0
            },
            high: false,
        }
    }
}

/// The value that a C6h or C7h store of `size` bytes writes, from the immediate at index `i` of
/// `bytes` (`insn::mov::imm_value`).
fn immediate(bytes: &[u8], i: usize, size: usize) -> (v: u64)
    requires
        size == 1 || size == 2 || size == 4 || size == 8,
        i + imm_len(size as nat) <= bytes.len(),
    ensures
        v == imm_value(bytes@, i as int, size as nat),
{
    let b0 = bytes[i] as u64;
    if size == 1 {
        proof {
            reveal_with_fuel(le, 2);
        }
        return b0;
    }
    let b1 = bytes[i + 1] as u64;
    if size == 2 {
        proof {
            reveal_with_fuel(le, 3);
        }
        return b0 + 256 * b1;
    }
    let b2 = bytes[i + 2] as u64;
    let b3 = bytes[i + 3] as u64;
    let v = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3;
    proof {
        reveal_with_fuel(le, 5);
    }
    if size == 8 && v >= 0x8000_0000 {
        v + 0xffff_ffff_0000_0000
    } else {
        v
    }
}

/// The MOV that the bytes of `bytes` after their prefixes `p` start with, in code `mode`, and the
/// number of those bytes that it takes (`spec::decoded`).
fn body(mode: &Mode, bytes: &[u8], p: &Prefixes) -> (r: Option<(Mov, usize)>)
    requires
        bytes.len() <= 15,
        p.len == prefix_len(*mode, bytes@),
        p.o16 == legacy(bytes@).contains(0x66u8),
        p.a16 == legacy(bytes@).contains(0x67u8),
        p.rex == rex_of(*mode, bytes@),
    ensures
        (r is None) == (decoded(*mode, bytes@) is None),
        r matches Some((mov, k)) ==> decoded(*mode, bytes@) == Some((mov, k as nat)),
{
    let n = bytes.len();
    let s = p.len;
    if s >= n {
        return None;
    }
    let (long, d) = match mode {
        Mode::Long => (true, false),
        Mode::Legacy { d } => (false, *d),
    };
    let osize: usize = if long {
        if p.rex & 8 != 0 {
            64
        } else if p.o16 {
            16
        } else {
            32
        }
    } else if d != p.o16 {
        32
    } else {
        16
    };
    let asize: usize = if long {
        if p.a16 {
            32
        } else {
            64
        }
    } else if d != p.a16 {
        32
    } else {
        16
    };
    let o = bytes[s];
    let m = if s + 1 < n {
        bytes[s + 1]
    } else {
        0
    };
    let sib = if s + 2 < n {
        bytes[s + 2]
    } else {
        0
    };
    let at = 1 + operand_len(asize, m, sib);
    let size: usize = if o == 0x88 || o == 0x8a || o == 0xc6 || o == 0xa0 || o == 0xa2 {
        1
    } else {
        osize / 8
    };
    let avail = n - s;
    proof {
        proofs::lemma_tail(*mode, bytes@, osize as nat, asize as nat);
    }
    if o == 0x88 || o == 0x89 || o == 0x8a || o == 0x8b {
        if avail >= at && m >> 6 != 3 {
            let r = register(m, p.rex, size);
            let mov = if o == 0x88 || o == 0x89 {
                Mov::Store { size: size as u8, src: r }
            } else {
                Mov::Load { size: size as u8, dst: r }
            };
            Some((mov, at))
        } else {
            None
        }
    } else if o == 0xc6 || o == 0xc7 {
        let ilen = if size == 8 {
            4
        } else {
            size
        };
        if avail >= at + ilen && m >> 6 != 3 && (m >> 3) & 7 == 0 {
            let imm = immediate(bytes, s + at, size);
            proof {
                proofs::lemma_imm_tail(bytes@, s as int, at as int, size as nat);
            }
            Some((Mov::StoreImm { size: size as u8, imm }, at + ilen))
        } else {
            None
        }
    } else if o == 0xa0 || o == 0xa1 || o == 0xa2 || o == 0xa3 {
        let total = 1 + asize / 8;
        if avail >= total {
            let rax = Gpr { index: 0, high: false };
            let mov = if o <= 0xa1 {
                Mov::Load { size: size as u8, dst: rax }
            } else {
                Mov::Store { size: size as u8, src: rax }
            };
            Some((mov, total))
        } else {
            None
        }
    } else {
        None
    }
}

/// The MOV that `bytes` start with in code `mode`, if they encode one of the model's
/// (`insn::mov::encodes`): `Some` only with the MOV and the length that they encode, and `None`
/// only if they encode none.
pub fn decode(mode: &Mode, bytes: &[u8]) -> (r: Option<Decoded>)
    requires
        bytes.len() <= 15,
    ensures
        r matches Some(d) ==> encodes(*mode, bytes@, d.mov, d.len as nat),
        r is None ==> forall|mov: Mov, len: nat| !#[trigger] encodes(*mode, bytes@, mov, len),
{
    let p = prefixes(mode, bytes);
    let found = if p.ok {
        body(mode, bytes, &p)
    } else {
        None
    };
    proof {
        if found is Some {
            let (mov, k) = found->Some_0;
            proofs::lemma_sound(*mode, bytes@, mov, k as nat);
        } else {
            assert forall|mov: Mov, len: nat| !#[trigger] encodes(*mode, bytes@, mov, len) by {
                if encodes(*mode, bytes@, mov, len) {
                    proofs::lemma_complete(*mode, bytes@, mov, len);
                }
            }
        }
    }
    let (mov, k) = found?;
    Some(Decoded { mov, len: (p.len + k) as u8 })
}

} // verus!
