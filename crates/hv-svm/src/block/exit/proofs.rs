// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each step of the exit pipeline (`Block::route`) does to the view is what a run of the guest
//! could (hv-virt's `ran`), so that the steps compose, and a view that a run could leave allows the
//! same exits.

use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use super::spec::left;
use crate::block::events::spec::rewound;
use crate::step::Armed;
use crate::step::spec::{finished, outcome};

verus! {

/// Runs compose: a run that could leave guest `b` from guest `a`, then guest `c` from `b`, could
/// leave `c` from `a`.
pub proof fn lemma_ran_trans(a: Guest, b: Guest, c: Guest)
    requires
        ran(a, b),
        ran(b, c),
    ensures
        ran(a, c),
{
}

/// What an exit leaves of guest `g`'s events (`Block::note_exit`), giving `n`: its blocking, no
/// injection, and RIP back where the entry advanced it from where `rewind`, at `rip`. A run could
/// leave that, and it holds what the exit left (`spec::left`).
pub proof fn lemma_noted(g: Guest, n: Guest, rewind: bool, rip: u64)
    requires
        n == (Guest {
            shadow: n.shadow,
            nmi_blocked: n.nmi_blocked,
            injection: None,
            ..rewound(g, rewind, rip)
        }),
    ensures
        ran(g, n),
        left(g, n),
{
    if rewind {
        assert(n.reg(Reg::Cr0) == g.reg(Reg::Cr0));
        assert(n.reg(Reg::Cr4) == g.reg(Reg::Cr4));
    }
}

/// The end of step `a`, where the exit with code `code` and EXITINFOs `info1` and `info2` isn't the
/// step's to catch (`step::spec::outcome`), leaves what the exit left of guest `g`: it takes back
/// only RFLAGS.TF and DR6.BS (`step::spec::finished`).
pub proof fn lemma_finished_left(g: Guest, a: Armed, code: u64, info1: u64, info2: u64)
    requires
        outcome(g, a, code, info1) is Exit,
    ensures
        left(g, finished(g, a, code, info1, info2)),
{
    let (r, d, s) = (g.reg(Reg::Rflags), g.reg(Reg::Dr6), a.dr6);
    assert((r | 0x100) & !0x100u64 == r & !0x100u64) by (bit_vector);
    assert((r & !0x100u64) & !0x100u64 == r & !0x100u64) by (bit_vector);
    assert(((d & !0x4000u64) | (s & 0x4000)) & !0x4000u64 == d & !0x4000u64) by (bit_vector);
}

/// What an exit left holds through steps that each hold it (`spec::left`).
pub proof fn lemma_left_trans(a: Guest, b: Guest, c: Guest)
    requires
        left(a, b),
        left(b, c),
    ensures
        left(a, c),
{
}

/// A guest `b` that a run could leave from guest `a` allows the exits that `a` allows: the
/// intercepts, the windows, the timer, the filter, and the ownership of CR0's and CR4's bits stay.
pub proof fn lemma_ran_allows(a: Guest, b: Guest)
    requires
        ran(a, b),
    ensures
        forall|e: Exit| #[trigger] b.allows_exit(e) == a.allows_exit(e),
{
}

} // verus!
