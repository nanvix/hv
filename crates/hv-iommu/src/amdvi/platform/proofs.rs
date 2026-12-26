// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What AMD-Vi's hides, reveals, and drains keep of the IOMMUs (`like_units`) and of AMD-Vi
//! (`kept_by`, reflexive and transitive), and that an IOMMU handed more commands is still up. What
//! an IOMMU that is up reads through hv's device table and domain: the registers that hv-hwspec's
//! `amdvi` reads (`lemma_regs`), which AMD-Vi's ghost registers are (`lemma_programmed`,
//! `AmdVi::lemma_hw`), the entry of every DeviceID, what each request does with nothing cached
//! (`AmdVi::lemma_outcome`), tables like hv's (`AmdVi::lemma_memory`), and what DMA reaches through
//! caches that hold only what hv allows (`AmdVi::lemma_dma_reach`). Hides and reveals keep those
//! caches so, write by write (`kept`); what hv-partition's `Iommu` port reads of AMD-Vi, the
//! tables' frames and what keeps those caches so (`port`); and what DMA may reach partway through a
//! hide or a reveal (`within`).

use vstd::prelude::*;

use super::spec::{programmed, regs_of};
use super::{AmdVi, like_units, requeued, up};
use crate::amdvi::cache::proofs::lemma_access;
use crate::amdvi::cache::{confined, tables_ok};
use crate::amdvi::dte::proofs::lemma_entry;
use crate::amdvi::dte::{self, DOMAIN};
use crate::amdvi::mmio::Bus;
use crate::amdvi::port::AmdViModel;
use crate::amdvi::queue::spec::kept;
use crate::amdvi::regs;
use crate::amdvi::start::Unit;
use crate::amdvi::unit::Hw;
use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_hwspec::amdvi::cache::proofs::{
    amdvi_domains_consistent, domain_modeled, domain_tables_ok, nonpresent_inert,
    tables_well_formed,
};
use hv_hwspec::amdvi::cache::{AmdViCache, dma_may_access, may_access_frame, walks};
use hv_hwspec::amdvi::proofs::lemma_pasid_blocked;
use hv_hwspec::amdvi::{
    AmdDmaOutcome, AmdDmaRequest, AmdViRegs, dte, dte_domain, dte_unmodeled, dte_v, msi_interrupt,
    outcome,
};
use hv_hwspec::bits::bit;
use hv_hwspec::iommu::IommuModel;
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::proofs::lemma_agrees_submap;
use hv_paging::table::spec::agrees;

mod kept;
mod port;
mod within;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// This AMD-Vi keeps itself (`kept_by`), and its tables came from themselves with no write
    /// (`written`).
    pub proof fn lemma_kept_by_refl(&self)
        requires
            self.wf(),
        ensures
            self.kept_by(self),
            self.written(self),
    {
        self.domain.lemma_kept_self();
        lemma_like_refl(self.units@);
        assert(self.history().subrange(0, self.history().len() as int) =~= self.history());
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

    /// IOMMU `i`'s registers in `hw` are what hv-hwspec's `amdvi` reads of it (`regs_of`), so the
    /// lemmas that take its registers hold at them.
    pub proof fn lemma_hw(&self, i: int)
        requires
            self.wf(),
            0 <= i < self.units().len(),
        ensures
            self.hw().len() == self.units().len(),
            regs_of(self.units()[i], self.hw()[i]),
    {
    }

    /// Physical memory `pm` that holds `memory()` holds the device table and the domain's tables:
    /// the domain's allocator handed the device table's frames out for something other than the
    /// domain's tables (`wf`).
    proof fn lemma_agrees(&self, pm: PhysMem)
        requires
            self.wf(),
            agrees(pm, self.memory()),
        ensures
            agrees(pm, self.dev_tab.contents()),
            agrees(pm, self.domain.contents()),
    {
        let base = self.dev_tab.spec_base();
        self.dev_tab.lemma_frames(self.domain.spec_root(), self.sysmgt@);
        assert forall|t: u64| #[trigger] self.dev_tab.contents().contains_key(t) implies {
            &&& self.memory().contains_key(t)
            &&& self.memory()[t] == self.dev_tab.contents()[t]
        } by {
            let k = choose|k: int|
                0 <= k < dte::FRAMES as int && t == #[trigger] dte::spec::frame(base, k);
            assert(self.domain.others().contains(dte::spec::frame(base, k)));
        }
        assert forall|t: u64| #[trigger] self.domain.contents().contains_key(t) implies {
            &&& self.memory().contains_key(t)
            &&& self.memory()[t] == self.domain.contents()[t]
        } by {}
        lemma_agrees_submap(pm, self.memory(), self.dev_tab.contents());
        lemma_agrees_submap(pm, self.memory(), self.domain.contents());
    }

    /// IOMMU `i`, with registers `regs`, reading physical memory `pm`, which holds `memory()`,
    /// finds for every DeviceID the entry that sends it to the domain, with the DeviceID's SysMgt
    /// value, from the domain's root, aligned below 2^52; and `regs` are as `lemma_regs` says.
    proof fn lemma_dtes(&self, pm: PhysMem, i: int, regs: AmdViRegs)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
        ensures
            forall|d: u16| #[trigger]
                dte(pm, regs, d) == Some(
                    dte::spec::entry(self.domain.spec_root(), self.sysmgt@[d as int] as u64),
                ),
            agrees(pm, self.domain.contents()),
            self.domain.spec_root() & 0xfff == 0,
            self.domain.spec_root() < 0x10_0000_0000_0000,
            !bit(regs.excl_base, 0),
            regs.hats_levels >= 4,
            !regs.gt_en,
    {
        let root = self.domain.spec_root();
        assert(up(self.units@[i], self.dev_tab.spec_base()));
        lemma_regs(self.units@[i], self.dev_tab.spec_base(), regs);
        self.lemma_agrees(pm);
        self.dev_tab.lemma_dte(pm, regs, root, self.sysmgt@);
        self.domain.lemma_root();
        assert(root & 0xfff == 0) by (bit_vector)
            requires
                root % 0x1000 == 0,
        ;
    }

    /// What IOMMU `i`, with registers `regs`, does with request `req`, reading physical memory
    /// `pm`, which holds `memory()`, with nothing cached: it blocks the request, takes it as a
    /// message, or lets it access its own address, in a frame that the domain maps and outside the
    /// MSI window where the IOMMU takes that as interrupts, as VT-d's `dma::lemma_outcome` has it.
    /// No outcome is left open, and a request with a PASID TLP prefix is blocked, since hv keeps
    /// guest translation off (hwspec's `lemma_pasid_blocked`).
    pub proof fn lemma_outcome(&self, pm: PhysMem, i: int, regs: AmdViRegs, req: AmdDmaRequest)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
        ensures
            outcome(pm, regs, req) is Some,
            req.pasid ==> outcome(pm, regs, req) == Some(AmdDmaOutcome::Blocked),
            outcome(pm, regs, req) matches Some(AmdDmaOutcome::Access(a)) ==> {
                &&& a == req.addr
                &&& self.mapped().contains(a as nat / 0x1000)
                &&& !msi_interrupt(regs, a)
            },
    {
        let root = self.domain.spec_root();
        let s = self.sysmgt@[req.device_id as int] as u64;
        let d = dte::spec::entry(root, s);
        self.lemma_dtes(pm, i, regs);
        assert(dte(pm, regs, req.device_id) == Some(d));
        lemma_entry(root, s);
        if req.pasid {
            lemma_pasid_blocked(pm, regs, req);
        } else {
            self.domain.lemma_hardware(pm, regs, d, req.addr);
        }
    }

    /// The device table entries that IOMMU `i`, with registers `regs`, finds in physical memory
    /// `pm`, which holds `memory()`, are hv's (`cache::tables_ok`'s first four conditions): each
    /// has DomainID `DOMAIN`, sets no bit outside the model, and walks the domain's tables, which
    /// are well formed, with inert entries that aren't present; and they translate alike, since
    /// they differ only in SysMgt.
    proof fn lemma_entries(&self, pm: PhysMem, i: int, regs: AmdViRegs)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
        ensures
            forall|d: u16|
                #![trigger dte(pm, regs, d)]
                dte(pm, regs, d) is Some && dte_v(dte(pm, regs, d)->0) ==> dte_domain(
                    dte(pm, regs, d)->0,
                ) == DOMAIN as u64,
            amdvi_domains_consistent(pm, regs),
            domain_modeled(pm, regs, DOMAIN as u64),
            domain_tables_ok(pm, regs, DOMAIN as u64),
    {
        let root = self.domain.spec_root();
        self.lemma_dtes(pm, i, regs);
        assert forall|d: u16| #![trigger dte(pm, regs, d)] dte(pm, regs, d) is Some implies {
            let e = dte(pm, regs, d)->0;
            &&& dte_v(e) && dte_domain(e) == DOMAIN as u64 && !dte_unmodeled(e)
            &&& walks(regs, e) && tables_well_formed(pm, regs, e) && nonpresent_inert(pm, regs, e)
            &&& e.lo == dte::spec::lo(root)
        } by {
            let s = self.sysmgt@[d as int] as u64;
            lemma_entry(root, s);
            self.domain.lemma_tables_ok(pm, regs, dte::spec::entry(root, s));
        }
    }

    /// Through IOMMU `i`, with registers `regs`, which reads physical memory `pm`, holding
    /// `memory()`, and caches nothing, DMA reaches only frames that the domain maps: frames in
    /// `allowed`, if they include those (`cache::confined`).
    proof fn lemma_confined(&self, pm: PhysMem, i: int, regs: AmdViRegs, allowed: Set<nat>)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            self.mapped() <= allowed,
        ensures
            confined(pm, regs, allowed),
    {
        assert forall|req: AmdDmaRequest, pa: PhysAddr| #[trigger]
            may_access_frame(outcome(pm, regs, req), pa) implies allowed.contains(
            frame_number(pa) as nat,
        ) by {
            self.lemma_outcome(pm, i, regs, req);
            let a = req.addr;
            assert(a >> 12u64 == a / 0x1000) by (bit_vector);
        }
    }

    /// When physical memory `pm` holds the tables that the IOMMUs walk (`memory()`), it holds
    /// tables like hv's for IOMMU `i`, with registers `regs` (`cache::tables_ok`), through which
    /// DMA reaches only frames in `allowed`, if they include the mapped ones.
    pub proof fn lemma_memory(&self, pm: PhysMem, i: int, regs: AmdViRegs, allowed: Set<nat>)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            self.mapped() <= allowed,
        ensures
            tables_ok(pm, regs, allowed),
    {
        self.lemma_entries(pm, i, regs);
        self.lemma_confined(pm, i, regs, allowed);
    }

    /// DMA that IOMMU `i`, with registers `regs`, admits through caches `cache` that hold only what
    /// hv allows (`dma_ok`) reaches only the frames that the domain maps, each at itself, and those
    /// hidden since the last drain, when physical memory `pm` holds the tables that the IOMMUs
    /// walk: for every request and DomainID (`AmdViModel::dma_reaches`), whatever HtAtsResv and
    /// `msi_as_memory` are, and with a PASID TLP prefix or without.
    pub proof fn lemma_dma_reach(
        &self,
        pm: PhysMem,
        i: int,
        regs: AmdViRegs,
        cache: AmdViCache,
        pa: PhysAddr,
    )
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            self.dma_ok(pm, regs, cache),
            AmdViModel::dma_reaches(pm, regs, cache, pa),
        ensures
            self.mapped().contains(frame_number(pa) as nat) || self.stale().contains(
                frame_number(pa) as nat,
            ),
    {
        let allowed = self.mapped() + self.stale();
        let (req, domain) = choose|req: AmdDmaRequest, domain: u64|
            dma_may_access(pm, regs, cache, req, domain, pa);
        self.lemma_memory(pm, i, regs, allowed);
        lemma_access(pm, regs, cache, allowed, req, domain, pa);
    }
}

/// What hv-hwspec's `amdvi` reads of IOMMU `u`, which is up through the device table at `base`
/// (`regs_of`), is what hv's isolation needs: the device table base register describes that table,
/// with all 64K entries; the exclusion range is off (ExEn and Allow clear); the IOMMU walks the
/// domain's 4 levels (HATS); and guest translation is off (GTEn clear), since `up` keeps the
/// control register's `CONTROL_OFF` bits clear, bit 16 among them.
pub proof fn lemma_regs<B: Bus, M: TableMem>(u: Unit<B, M>, base: u64, regs: AmdViRegs)
    requires
        up(u, base),
        regs_of(u, regs),
    ensures
        regs.dev_tab == regs::spec::dev_tab(base),
        !bit(regs.excl_base, 0) && !bit(regs.excl_base, 1),
        regs.hats_levels >= 4,
        !regs.gt_en,
{
    let control = u.regs.hw().control;
    assert(0u64 & (1u64 << 0u64) == 0 && 0u64 & (1u64 << 1u64) == 0) by (bit_vector);
    assert(control & 0xe3be_e59f_fe03_e018u64 == 0 ==> control & (1u64 << 16u64) == 0)
        by (bit_vector);
}

/// An IOMMU's state keeps itself.
pub proof fn lemma_kept_refl(hw: Hw)
    ensures
        kept(hw, hw),
{
    assert(hw.submitted.take(hw.submitted.len() as int) =~= hw.submitted);
}

/// What hv programmed in IOMMU `u`, which is up through the device table at `base`, is what
/// `programmed` gives it, whatever HtAtsResv and the MSI window's reading are (`regs_of`).
pub proof fn lemma_programmed<B: Bus, M: TableMem>(u: Unit<B, M>, base: u64, free: AmdViRegs)
    requires
        up(u, base),
    ensures
        regs_of(u, programmed(u, free)),
{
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

/// IOMMUs whose first `i` are `old`'s with more commands handed to them (`requeued`), drained ones
/// among them, and whose others are `old`'s, keep what `old`'s were.
pub proof fn lemma_like_requeued<B: Bus, M: TableMem>(
    old: Seq<Unit<B, M>>,
    cur: Seq<Unit<B, M>>,
    i: int,
)
    requires
        cur.len() == old.len(),
        0 <= i <= cur.len(),
        forall|j: int| 0 <= j < i ==> requeued(old[j], #[trigger] cur[j]),
        forall|j: int| i <= j < cur.len() ==> #[trigger] cur[j] == old[j],
    ensures
        like_units(old, cur),
{
    assert forall|j: int| 0 <= j < old.len() implies kept(
        #[trigger] old[j].regs.hw(),
        cur[j].regs.hw(),
    ) by {
        if j < i {
            assert(requeued(old[j], cur[j]));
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

/// An IOMMU that was up through the device table at `dev_tab` still is once hv has handed it more
/// commands (`requeued`), as a drain does: they add to its commands, and finish some, but change
/// nothing else of it.
pub proof fn lemma_requeued_up<B: Bus, M: TableMem>(pre: Unit<B, M>, post: Unit<B, M>, dev_tab: u64)
    requires
        up(pre, dev_tab),
        requeued(pre, post),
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
