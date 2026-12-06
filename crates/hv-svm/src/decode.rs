// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The decoder of the instructions whose intercepts the backend completes
//! (docs/architecture/svm-events-and-paging.md, "Instruction lengths and operands without
//! next-RIP"). Without next-RIP and decode assists, the backend fetches up to 15 bytes at the
//! guest's RIP and decodes them itself. `prefixes` reads an instruction's prefixes, as hv-hwspec's
//! `insn` model counts them, which both the decoder and the check of an IN's or OUT's prefixes
//! need.

use hv_hwspec::insn::Mode;
#[cfg(verus_only)]
use hv_hwspec::insn::{prefix_group, prefix_len, prefixes_ok, rex_of};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use spec::legacy;

verus! {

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
        p.rex == rex_of(*mode, bytes@),
{
    let n = bytes.len();
    let mut i: usize = 0;
    let mut seen = [false;5];
    let (mut ok, mut lock, mut f2, mut f3) = (true, false, false, false);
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
    Prefixes { len: len as u8, ok, lock, f2, f3, rex }
}

} // verus!
