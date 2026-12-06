// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The decoder of the instructions whose intercepts the backend completes, and of INT n, INT3, and
//! INTO, whose re-injection needs their lengths (docs/architecture/svm-events-and-paging.md,
//! "Instruction lengths and operands without next-RIP"). Without next-RIP and decode assists, the
//! backend fetches up to 15 bytes at the guest's RIP and decodes them itself:
//! - `decode` finds the instruction, its length, and whether it carries LOCK, exactly as
//!   hv-hwspec's `insn::encodes` relates them, and refuses only the bytes that encode none of the
//!   instructions;
//! - `prefixes` reads the prefixes alone, which the check of an IN's or OUT's prefixes needs;
//! - `lock_allowed` tells whether an instruction may carry LOCK, so that the backend can raise the
//!   #UD that SVM's intercepts come before;
//! - `operand_size` gives an instruction's operand size, which SMSW's result depends on.

use hv_hwspec::insn::{Insn, Mode};
#[cfg(verus_only)]
use hv_hwspec::insn::{encodes, prefix_group, prefix_len, prefixes_ok, rex_of};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod step;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use spec::{decoded, legacy};

verus! {

/// An instruction that `decode` found: which it is, its length in bytes, and whether a LOCK prefix
/// is among its prefixes.
pub struct Decoded {
    pub insn: Insn,
    pub len: u8,
    pub lock: bool,
}

/// The prefixes that an instruction's bytes start with (`prefixes`).
pub struct Prefixes {
    /// The number of prefix bytes: the legacy prefixes, and in 64-bit code a REX prefix after them
    /// (`insn::prefix_len`).
    pub len: u8,
    /// The legacy prefixes take at most one prefix from each group (`insn::prefixes_ok`).
    pub ok: bool,
    /// LOCK, F2h, and F3h are among the legacy prefixes.
    pub lock: bool,
    pub f2: bool,
    pub f3: bool,
    /// The operand-size override, 66h, is among the legacy prefixes.
    pub o16: bool,
    /// The REX prefix, or 0 without one (`insn::rex_of`).
    pub rex: u8,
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
pub fn prefixes(mode: &Mode, bytes: &[u8]) -> (p: Prefixes)
    requires
        bytes.len() <= 15,
    ensures
        p.len == prefix_len(*mode, bytes@),
        p.ok == prefixes_ok(legacy(bytes@)),
        p.lock == legacy(bytes@).contains(0xf0u8),
        p.f2 == legacy(bytes@).contains(0xf2u8),
        p.f3 == legacy(bytes@).contains(0xf3u8),
        p.o16 == legacy(bytes@).contains(0x66u8),
        p.rex == rex_of(*mode, bytes@),
{
    let n = bytes.len();
    let mut i: usize = 0;
    let mut seen = [false;5];
    let (mut ok, mut lock, mut f2, mut f3, mut o16) = (true, false, false, false, false);
    while i < n && group(bytes[i]) < 5
        invariant
            i <= n == bytes.len() <= 15,
            forall|k: int| 0 <= k < i ==> prefix_group(#[trigger] bytes@[k]) is Some,
            forall|g: int|
                0 <= g < 5 ==> seen@[g] == exists|k: int|
                    0 <= k < i && #[trigger] prefix_group(bytes@[k]) == Some(g as u8),
            ok == prefixes_ok(bytes@.take(i as int)),
            lock == bytes@.take(i as int).contains(0xf0u8),
            f2 == bytes@.take(i as int).contains(0xf2u8),
            f3 == bytes@.take(i as int).contains(0xf3u8),
            o16 == bytes@.take(i as int).contains(0x66u8),
        decreases n - i,
    {
        let b = bytes[i];
        let g = group(b);
        proof {
            proofs::lemma_step(bytes@, i as int);
        }
        ok = ok && !seen[g as usize];
        seen[g as usize] = true;
        lock = lock || b == 0xf0;
        f2 = f2 || b == 0xf2;
        f3 = f3 || b == 0xf3;
        o16 = o16 || b == 0x66;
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
    Prefixes { len: len as u8, ok, lock, f2, f3, o16, rex }
}

/// The control register that MOV CRn's ModRM byte `m` names (`insn::cr_of`).
fn cr_of(m: u8, rex: u8, lock: bool) -> (cr: u8)
    ensures
        cr == hv_hwspec::insn::cr_of(m, rex, lock),
{
    ((m >> 3u8) & 7) | (if rex & 4 != 0 || lock {
        8u8
    } else {
        0u8
    })
}

/// The general-purpose register that ModRM byte `m` names in its rm field (`insn::rm_of`).
fn rm_of(m: u8, rex: u8) -> (gpr: u8)
    ensures
        gpr == hv_hwspec::insn::rm_of(m, rex),
{
    (m & 7) | (if rex & 1 != 0 {
        8u8
    } else {
        0u8
    })
}

/// The instruction that the opcode bytes of `bytes` give after prefixes `p`, and the number of
/// those bytes (`spec::decoded`).
fn body(mode: &Mode, bytes: &[u8], p: &Prefixes) -> (found: Option<(Insn, u8)>)
    requires
        bytes.len() <= 15,
        p.len == prefix_len(*mode, bytes@),
        p.lock == legacy(bytes@).contains(0xf0u8),
        p.f2 == legacy(bytes@).contains(0xf2u8),
        p.f3 == legacy(bytes@).contains(0xf3u8),
        p.rex == rex_of(*mode, bytes@),
    ensures
        match found {
            Some((insn, k)) => decoded(*mode, bytes@) == Some((insn, k as nat)),
            None => decoded(*mode, bytes@) is None,
        },
        found matches Some((_, k)) ==> p.len + k <= bytes.len(),
{
    let (s, n) = (p.len as usize, bytes.len());
    if s >= n {
        return None;
    }
    let b0 = bytes[s];
    let b1 = if s + 1 < n {
        bytes[s + 1]
    } else {
        0
    };
    let b2 = if s + 2 < n {
        bytes[s + 2]
    } else {
        0
    };
    let legacy = match mode {
        Mode::Long => false,
        Mode::Legacy { .. } => true,
    };
    let (two, three) = (s + 2 <= n, s + 3 <= n);
    if b0 == 0xf4 {
        Some((Insn::Hlt, 1))
    } else if b0 == 0x90 && p.f3 && p.rex & 1 == 0 {
        Some((Insn::Pause, 1))
    } else if b0 == 0xf1 {
        Some((Insn::Icebp, 1))
    } else if b0 == 0xcc {
        Some((Insn::Int3, 1))
    } else if b0 == 0xce && legacy {
        Some((Insn::Into, 1))
    } else if b0 == 0xcd && two {
        Some((Insn::IntN(b1), 2))
    } else if b0 != 0x0f || !two {
        None
    } else if b1 == 0xa2 {
        Some((Insn::Cpuid, 2))
    } else if b1 == 0x32 {
        Some((Insn::Rdmsr, 2))
    } else if b1 == 0x30 {
        Some((Insn::Wrmsr, 2))
    } else if b1 == 0x33 {
        Some((Insn::Rdpmc, 2))
    } else if b1 == 0x08 {
        Some((Insn::Invd, 2))
    } else if b1 == 0x06 {
        Some((Insn::Clts, 2))
    } else if b1 == 0x09 && p.f3 {
        Some((Insn::Wbnoinvd, 2))
    } else if b1 == 0x09 && !p.f2 {
        Some((Insn::Wbinvd, 2))
    } else if !three {
        None
    } else if b1 == 0x20 {
        Some((Insn::MovFromCr { cr: cr_of(b2, p.rex, p.lock), gpr: rm_of(b2, p.rex) }, 3))
    } else if b1 == 0x22 {
        Some((Insn::MovToCr { cr: cr_of(b2, p.rex, p.lock), gpr: rm_of(b2, p.rex) }, 3))
    } else if b1 != 0x01 {
        None
    } else if b2 >> 3u8 == 0x1e {
        Some((Insn::Lmsw { gpr: rm_of(b2, p.rex) }, 3))
    } else if b2 >> 3u8 == 0x1c {
        Some((Insn::Smsw { gpr: rm_of(b2, p.rex) }, 3))
    } else if p.rex & 1 != 0 {
        None
    } else if b2 == 0xd9 {
        Some((Insn::Vmmcall, 3))
    } else if p.f2 || p.f3 {
        None
    } else if b2 == 0xd1 {
        Some((Insn::Xsetbv, 3))
    } else if b2 == 0xc8 {
        Some((Insn::Monitor, 3))
    } else if b2 == 0xc9 {
        Some((Insn::Mwait, 3))
    } else if b2 == 0xfa {
        Some((Insn::Monitorx, 3))
    } else if b2 == 0xfb {
        Some((Insn::Mwaitx, 3))
    } else {
        None
    }
}

/// The instruction that `bytes` start with in code `mode`, if they encode one that the model
/// covers (`insn::encodes`): `Some` only with the instruction, length, and LOCK that they encode,
/// and `None` only if they encode none.
pub fn decode(mode: &Mode, bytes: &[u8]) -> (r: Option<Decoded>)
    requires
        bytes.len() <= 15,
    ensures
        r matches Some(d) ==> encodes(*mode, bytes@, d.insn, d.len as nat, d.lock),
        r is None ==> forall|insn: Insn, len: nat, lock: bool|
            !#[trigger] encodes(*mode, bytes@, insn, len, lock),
{
    let p = prefixes(mode, bytes);
    let found = if p.ok {
        body(mode, bytes, &p)
    } else {
        None
    };
    proof {
        if found is Some {
            let (insn, k) = found->Some_0;
            proofs::lemma_sound(*mode, bytes@, insn, k as nat);
        } else {
            assert forall|insn: Insn, len: nat, lock: bool|
                !#[trigger] encodes(*mode, bytes@, insn, len, lock) by {
                if encodes(*mode, bytes@, insn, len, lock) {
                    proofs::lemma_complete(*mode, bytes@, insn, len, lock);
                }
            }
        }
    }
    let (insn, k) = found?;
    Some(Decoded { insn, len: p.len + k, lock: p.lock })
}

/// Instruction `insn` may carry a LOCK prefix (`insn::lock_allowed`): only MOV to or from CR8.
pub fn lock_allowed(insn: &Insn) -> (r: bool)
    ensures
        r == hv_hwspec::insn::lock_allowed(*insn),
{
    match insn {
        Insn::MovFromCr { cr, .. } | Insn::MovToCr { cr, .. } => *cr == 8,
        _ => false,
    }
}

/// The operand size, in bits, of the instruction that `bytes` start with in code `mode`, as the
/// default and the prefixes choose it (`insn::operand_size`): SMSW's, whose result depends on it.
pub fn operand_size(mode: &Mode, bytes: &[u8]) -> (s: u8)
    requires
        bytes.len() <= 15,
    ensures
        s as nat == hv_hwspec::insn::operand_size(*mode, bytes@),
{
    let p = prefixes(mode, bytes);
    match mode {
        Mode::Long => if p.rex & 8 != 0 {
            64
        } else if p.o16 {
            16
        } else {
            32
        },
        Mode::Legacy { d } => if *d != p.o16 {
            32
        } else {
            16
        },
    }
}

} // verus!
