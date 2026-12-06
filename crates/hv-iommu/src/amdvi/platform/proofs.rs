// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What AMD-Vi's hides, reveals, and drains keep of the IOMMUs (`like_units`) and of AMD-Vi
//! (`kept_by`, reflexive and transitive), and that a drained IOMMU is still up.

use vstd::prelude::*;

use super::{AmdVi, drained, like_units, up};
use crate::amdvi::mmio::Bus;
use crate::amdvi::queue::spec::kept;
use crate::amdvi::start::Unit;
use crate::amdvi::unit::Hw;
use hv_paging::mem::{FrameAlloc, TableMem};

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// This AMD-Vi keeps itself (`kept_by`).
    pub proof fn lemma_kept_by_refl(&self)
        requires
            self.wf(),
        ensures
            self.kept_by(self),
    {
        self.domain.lemma_kept_self();
        lemma_like_refl(self.units@);
    }

    /// What `new` keeps of `mid`, which keeps this AMD-Vi, it keeps of this AMD-Vi.
    pub proof fn lemma_kept_by_trans(&self, mid: &Self, new: &Self)
        requires
            self.kept_by(mid),
            mid.kept_by(new),
        ensures
            self.kept_by(new),
    {
        self.domain.lemma_kept_trans(&mid.domain, &new.domain);
        lemma_like_trans(self.units@, mid.units@, new.units@);
    }
}

/// An IOMMU's state keeps itself.
pub proof fn lemma_kept_refl(hw: Hw)
    ensures
        kept(hw, hw),
{
    assert(hw.submitted.take(hw.submitted.len() as int) =~= hw.submitted);
}

/// What `c` keeps of `b`, which keeps IOMMU state `a`, it keeps of `a`.
pub proof fn lemma_kept_trans(a: Hw, b: Hw, c: Hw)
    requires
        kept(a, b),
        kept(b, c),
    ensures
        kept(a, c),
{
    let n = a.submitted.len() as int;
    assert(c.submitted.take(n) =~= c.submitted.take(b.submitted.len() as int).take(n));
}

/// IOMMUs keep themselves.
pub proof fn lemma_like_refl<B: Bus, M: TableMem>(units: Seq<Unit<B, M>>)
    ensures
        like_units(units, units),
{
    assert forall|i: int| 0 <= i < units.len() implies kept(
        #[trigger] units[i].regs.hw(),
        units[i].regs.hw(),
    ) by {
        lemma_kept_refl(units[i].regs.hw());
    }
}

/// What IOMMUs `c` keep of `b`, which keep what `a` were, they keep of `a`.
pub proof fn lemma_like_trans<B: Bus, M: TableMem>(
    a: Seq<Unit<B, M>>,
    b: Seq<Unit<B, M>>,
    c: Seq<Unit<B, M>>,
)
    requires
        like_units(a, b),
        like_units(b, c),
    ensures
        like_units(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies kept(
        #[trigger] a[i].regs.hw(),
        c[i].regs.hw(),
    ) by {
        lemma_kept_trans(a[i].regs.hw(), b[i].regs.hw(), c[i].regs.hw());
    }
}

/// IOMMUs whose first `i` are drained ones of `old`, and whose others are `old`'s, keep what
/// `old`'s were.
pub proof fn lemma_like_drained<B: Bus, M: TableMem>(
    old: Seq<Unit<B, M>>,
    cur: Seq<Unit<B, M>>,
    i: int,
)
    requires
        cur.len() == old.len(),
        0 <= i <= cur.len(),
        forall|j: int| 0 <= j < i ==> drained(old[j], #[trigger] cur[j]),
        forall|j: int| i <= j < cur.len() ==> #[trigger] cur[j] == old[j],
    ensures
        like_units(old, cur),
{
    assert forall|j: int| 0 <= j < old.len() implies kept(
        #[trigger] old[j].regs.hw(),
        cur[j].regs.hw(),
    ) by {
        if j < i {
            assert(drained(old[j], cur[j]));
        } else {
            assert(cur[j] == old[j]);
            lemma_kept_refl(old[j].regs.hw());
        }
    }
}

/// IOMMUs that keep what `old`'s were, with IOMMU `i`, still `old`'s, replaced by `unit`, which
/// keeps what it was, keep what `old`'s were.
pub proof fn lemma_like_update<B: Bus, M: TableMem>(
    old: Seq<Unit<B, M>>,
    cur: Seq<Unit<B, M>>,
    i: int,
    unit: Unit<B, M>,
)
    requires
        like_units(old, cur),
        0 <= i < cur.len(),
        cur[i] == old[i],
        kept(cur[i].regs.hw(), unit.regs.hw()),
    ensures
        like_units(old, cur.update(i, unit)),
{
    assert forall|j: int| 0 <= j < old.len() implies kept(
        #[trigger] old[j].regs.hw(),
        cur.update(i, unit)[j].regs.hw(),
    ) by {
        if j != i {
            assert(cur.update(i, unit)[j] == cur[j]);
        }
    }
}

/// A drained IOMMU that was up through the device table at `dev_tab` still is: a drain adds
/// commands, and finishes them, but changes nothing else of it.
pub proof fn lemma_drained_up<B: Bus, M: TableMem>(pre: Unit<B, M>, post: Unit<B, M>, dev_tab: u64)
    requires
        up(pre, dev_tab),
        drained(pre, post),
    ensures
        up(post, dev_tab),
{
    let (a, b) = (pre.regs.hw(), post.regs.hw());
    let n = a.submitted.len() as int;
    assert(b.submitted.take(n)[0] == b.submitted[0]);
    assert(b.submitted.take(n)[1] == b.submitted[1]);
    assert(a.finished.contains(1));
}

} // verus!
