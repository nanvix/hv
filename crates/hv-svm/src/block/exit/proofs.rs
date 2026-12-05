// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What each step of the exit pipeline (`Block::route`) does to the view is what a run of the guest
//! could (hv-virt's `ran`), so that the steps compose, and a view that a run could leave allows the
//! same exits.

use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use crate::block::events::spec::rewound;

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
/// leave that.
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
{
    if rewind {
        assert(n.reg(Reg::Cr0) == g.reg(Reg::Cr0));
        assert(n.reg(Reg::Cr4) == g.reg(Reg::Cr4));
    }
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
