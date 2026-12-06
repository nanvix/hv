// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bringing AMD-Vi up on the whole platform at boot (docs/architecture/boot.md, "AMD-Vi first").
//! hv checks every IOMMU before it writes any register, builds the identity domain over every
//! frame below a bound except those that it keeps (`identity::keep`), then the device table that
//! the IOMMUs share, which sends every DeviceID there, and then brings every IOMMU up with them.

use crate::amdvi::dte::{self, DevTab};
use crate::amdvi::identity;
use crate::amdvi::io_table::AmdIo;
use crate::amdvi::mmio::Bus;
use crate::amdvi::start::{self, Refusal, Resources, Unit};
use crate::boot::{self, Frames, map_identity};
use crate::domain::Domain;
use alloc::vec::Vec;
use hv_paging::mem::{FrameAlloc, TableMem};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::amdvi::command::spec::{Cmd, decode};
#[cfg(verus_only)]
use crate::amdvi::regs;
#[cfg(verus_only)]
use crate::amdvi::regs::spec::page_base;
#[cfg(verus_only)]
use crate::amdvi::unit::spec::holds_queue;
#[cfg(verus_only)]
use crate::boot::kept;
#[cfg(verus_only)]
use hv_hwspec::amdvi::cache::AmdViInvalidation;

#[cfg(test)]
mod tests;

verus! {

/// Why hv couldn't bring AMD-Vi up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// There is no IOMMU.
    NoIommu,
    /// hv refused the IOMMU at this index of `iommus`, or couldn't bring it up.
    Iommu(usize, Refusal),
    /// The device table's frames, or an IOMMU's command buffer, event log, or completion store,
    /// aren't aligned below 2^52, or a SysMgt value isn't 0 to 3.
    Resources,
    /// hv's runs aren't nonempty, sorted, disjoint ranges below the bound, the page of all ones or
    /// FD_0000_0000h to FF_FFFF_FFFFh overlaps one, or the bound lies beyond what the domain maps.
    Ranges,
    /// The domain's allocator ran out of frames for tables.
    OutOfMemory,
}

/// Whether IOMMU `u` is up, translating through the device table at `dev_tab` (`start::unit`):
/// its command buffer runs, it walks the identity domain's 4 levels with HTRangeIgnore clear, its
/// exclusion range is off, the control register's features that hv doesn't use are off, and the
/// first commands that hv handed it, INVALIDATE_IOMMU_ALL and a COMPLETION_WAIT, have finished.
pub open spec fn up<B: Bus, M: TableMem>(u: Unit<B, M>, dev_tab: u64) -> bool {
    &&& u.queue.wf(u.regs.hw())
    &&& (u.regs.hw().features.hats_levels matches Some(levels) && levels >= start::LEVELS)
    &&& u.regs.hw().features.ia_sup
    &&& !u.regs.hw().features.ht_range_ignore
    &&& u.regs.hw().excl_clear
    &&& u.regs.hw().control & regs::CONTROL_ON == regs::CONTROL_ON
    &&& u.regs.hw().control & regs::CONTROL_OFF == 0
    &&& u.regs.hw().dev_tab == Some(regs::spec::dev_tab(dev_tab))
    &&& u.regs.hw().submitted.len() >= 2
    &&& decode(u.regs.hw().submitted[0]) == Some(Cmd::Inv(AmdViInvalidation::All))
    &&& decode(u.regs.hw().submitted[1]) matches Some(Cmd::Wait { .. })
    &&& u.regs.hw().finished.contains(1)
}

/// Whether `res` is what `start::unit` takes: hv hasn't handed the IOMMU a command, its memory
/// holds its command buffer's frame, and that frame, its event log's, and its completion store
/// are aligned below 2^52.
pub open spec fn takes<B: Bus, M: TableMem>(res: Resources<B, M>) -> bool {
    &&& res.regs.hw().submitted.len() == 0
    &&& holds_queue(&res.mem, res.frame)
    &&& page_base(res.frame)
    &&& page_base(res.evt_log)
    &&& res.store.spec_addr() & 7 == 0
    &&& res.store.spec_addr() < 0x10_0000_0000_0000
}

/// hv's AMD-Vi: every IOMMU, each translating through the device table that they share, which
/// sends every DeviceID to the root identity domain, with its SysMgt value.
pub struct AmdVi<B: Bus, M: TableMem, A: FrameAlloc> {
    // Nothing reads the domain and the device table yet: AmdVi holds them, so that nothing else
    // writes their memory while the IOMMUs read it.
    #[allow(dead_code)]
    domain: Domain<AmdIo, M, A>,
    #[allow(dead_code)]
    dev_tab: DevTab<M>,
    units: Vec<Unit<B, M>>,
    // Only ghost code reads it, and plain builds erase it.
    #[allow(dead_code)]
    sysmgt: Ghost<Seq<u8>>,
}

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// The domain is well formed. The device table sends every DeviceID to it, with a SysMgt value
    /// of 0 to 3, from frames that the domain's allocator handed out for something other than its
    /// tables, so that the domain never takes them. Every IOMMU is up, translating through it.
    pub closed spec fn wf(&self) -> bool {
        &&& self.domain.wf()
        &&& self.sysmgt@.len() == dte::ENTRIES
        &&& forall|d: int| 0 <= d < dte::ENTRIES ==> #[trigger] self.sysmgt@[d] <= 3
        &&& self.dev_tab.holds(self.domain.spec_root(), self.sysmgt@)
        &&& forall|k: int|
            0 <= k < dte::FRAMES ==> #[trigger] self.domain.others().contains(
                dte::spec::frame(self.dev_tab.spec_base(), k),
            )
        &&& forall|i: int|
            0 <= i < self.units@.len() ==> #[trigger] up(self.units@[i], self.dev_tab.spec_base())
    }

    /// The frames that the root's devices may reach, each at itself.
    pub closed spec fn mapped(&self) -> Set<nat> {
        self.domain.mapped()
    }

    /// The frames that deposits hid from the domain.
    pub closed spec fn hidden(&self) -> Set<nat> {
        self.domain.hidden()
    }

    /// The IOMMUs, in the order of `start`'s `iommus`.
    pub closed spec fn units(&self) -> Seq<Unit<B, M>> {
        self.units@
    }

    /// The base of the device table.
    pub closed spec fn dev_tab_base(&self) -> u64 {
        self.dev_tab.spec_base()
    }

    /// How many IOMMUs there are.
    pub fn count(&self) -> (n: usize)
        ensures
            n == self.units().len(),
    {
        self.units.len()
    }
}

/// Brings AMD-Vi up on the IOMMUs that `iommus` give. It checks every IOMMU first, as
/// `start::check` does, and its resources, so that it brings none up if it refuses one. Then it
/// maps, in the empty `domain`, every frame below `bound` but those that `identity::keep` keeps,
/// each to itself: hv's runs `hv`, the page of all ones `ones`, if any, and FD_0000_0000h to
/// FF_FFFF_FFFFh. It writes the device table in the `dte::FRAMES` frames from `dev_base` on,
/// which `dev_mem` adopts, with SysMgt `sysmgt[d]` for each DeviceID `d`, and brings every IOMMU
/// up through it, in order (`start::unit`).
///
/// `hv` must hold every frame of hv's below `bound`, as the frame table's `Hv` runs do: hv's
/// memory, and the MMIO that hv keeps from the root, each IOMMU's register window and each hidden
/// function's ECAM page among it. A device's DMA into an IOMMU's registers would undo the
/// isolation, so the domain mustn't map them, as VT-d's unit registers are hv's frames too.
///
/// # Safety
///
/// As `start::unit`'s for each IOMMU, with the device table at `dev_base`. Each IOMMU's command
/// buffer, event log, and completion store are its own, in hv's frames outside the domain's tables
/// and the device table, so that neither hv's writes to them nor the IOMMUs' reach the tables that
/// the IOMMUs read. Those tables keep their frames for as long as an IOMMU may read them, even if
/// AMD-Vi doesn't come up or the `AmdVi` is dropped: the domain's allocator doesn't hand such a
/// frame out again.
#[allow(
    clippy::too_many_arguments,
    reason = "the IOMMUs, the domain, the device table's memory, base, and SysMgt values, and what \
              the domain leaves out"
)]
pub unsafe fn start<B: Bus, M: TableMem, A: FrameAlloc>(
    iommus: Vec<Resources<B, M>>,
    domain: Domain<AmdIo, M, A>,
    dev_mem: M,
    dev_base: u64,
    sysmgt: &[u8],
    hv: &[Frames],
    ones: Option<u64>,
    bound: u64,
) -> (r: Result<AmdVi<B, M, A>, Error>)
    requires
        domain.wf(),
        domain.mapped() == Set::<nat>::empty(),
        domain.hidden() == Set::<nat>::empty(),
        forall|k: int|
            0 <= k < dte::FRAMES ==> #[trigger] domain.others().contains(
                dte::spec::frame(dev_base, k),
            ),
        dev_mem.inv(),
        dev_mem.contents().dom() == Set::<u64>::empty(),
        forall|i: int|
            #![trigger iommus@[i]]
            0 <= i < iommus@.len() ==> {
                &&& iommus@[i].regs.hw().submitted.len() == 0
                &&& holds_queue(&iommus@[i].mem, iommus@[i].frame)
            },
    ensures
        r matches Ok(amdvi) ==> {
            &&& amdvi.wf()
            &&& amdvi.units().len() == iommus@.len()
            &&& amdvi.hidden() == Set::<nat>::empty()
            &&& amdvi.dev_tab_base() == dev_base
            &&& forall|f: nat| #[trigger]
                amdvi.mapped().contains(f) <==> {
                    &&& f < bound
                    &&& !kept(hv@, f)
                    &&& !identity::spec::ht(f)
                    &&& !identity::spec::is_ones(ones, f)
                }
        },
{
    let n = iommus.len();
    if n == 0 {
        return Err(Error::NoIommu);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == iommus.len(),
            i <= n,
            forall|j: int|
                #![trigger iommus@[j]]
                0 <= j < n ==> {
                    &&& iommus@[j].regs.hw().submitted.len() == 0
                    &&& holds_queue(&iommus@[j].mem, iommus@[j].frame)
                },
            forall|j: int| 0 <= j < i ==> #[trigger] takes(iommus@[j]),
        decreases n - i,
    {
        let res = &iommus[i];
        match start::check(&res.regs, res.window, res.hat_dis) {
            Ok(()) => {},
            Err(refusal) => return Err(Error::Iommu(i, refusal)),
        }
        if !page(res.frame) || !page(res.evt_log) || res.store.addr() & 7 != 0 || res.store.addr()
            >= 0x10_0000_0000_0000 {
            return Err(Error::Resources);
        }
        i += 1;
    }
    if !page(dev_base) || dev_base > 0x10_0000_0000_0000 - dte::FRAMES * 0x1000 || sysmgt.len()
        != dte::ENTRIES as usize {
        return Err(Error::Resources);
    }
    let mut d: usize = 0;
    while d < sysmgt.len()
        invariant
            d <= sysmgt.len(),
            forall|e: int| 0 <= e < d ==> #[trigger] sysmgt[e] <= 3,
        decreases sysmgt.len() - d,
    {
        if sysmgt[d] > 3 {
            return Err(Error::Resources);
        }
        d += 1;
    }
    let keep = match identity::keep(hv, ones, bound) {
        Some(keep) => keep,
        None => return Err(Error::Ranges),
    };
    let mut domain = domain;
    match map_identity(&mut domain, keep.as_slice(), bound) {
        Ok(()) => {},
        Err(boot::Error::OutOfMemory) => return Err(Error::OutOfMemory),
        Err(_) => return Err(Error::Ranges),
    }
    let root = domain.root();
    proof {
        domain.lemma_root();
    }
    let dev_tab = dte::build(dev_mem, dev_base, root, sysmgt);
    let mut amdvi = AmdVi { domain, dev_tab, units: Vec::new(), sysmgt: Ghost(sysmgt@) };
    proof {
        assert forall|f: nat| #[trigger]
            amdvi.domain.mapped().contains(f) <==> {
                &&& f < bound
                &&& !kept(hv@, f)
                &&& !identity::spec::ht(f)
                &&& !identity::spec::is_ones(ones, f)
            } by {
            assert(amdvi.domain.mapped().contains(f) <==> f < bound && !kept(keep@, f));
        }
    }
    let mut iommus = iommus;
    let ghost all = iommus@;
    let mut i: usize = 0;
    while i < n
        invariant
            amdvi.wf(),
            amdvi.units@.len() == i,
            amdvi.domain.hidden() == Set::<nat>::empty(),
            amdvi.dev_tab.spec_base() == dev_base,
            forall|f: nat| #[trigger]
                amdvi.domain.mapped().contains(f) <==> {
                    &&& f < bound
                    &&& !kept(hv@, f)
                    &&& !identity::spec::ht(f)
                    &&& !identity::spec::is_ones(ones, f)
                },
            page_base(dev_base),
            n == all.len(),
            i <= n,
            iommus@ == all.subrange(i as int, n as int),
            forall|j: int| 0 <= j < n ==> #[trigger] takes(all[j]),
        decreases n - i,
    {
        let res = iommus.remove(0);
        proof {
            assert(res == all[i as int]);
            assert(takes(all[i as int]));
            assert(iommus@ =~= all.subrange(i + 1, n as int));
        }
        // SAFETY: the caller vouches for each IOMMU's resources and for the device table, as
        // `start::unit` asks.
        let u = match unsafe { start::unit(res, dev_base) } {
            Ok(u) => u,
            Err(refusal) => return Err(Error::Iommu(i, refusal)),
        };
        let ghost before = amdvi.units@;
        amdvi.units.push(u);
        proof {
            assert forall|j: int| 0 <= j < amdvi.units@.len() implies #[trigger] up(
                amdvi.units@[j],
                amdvi.dev_tab.spec_base(),
            ) by {
                if j < i {
                    assert(amdvi.units@[j] == before[j]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(amdvi.mapped() == amdvi.domain.mapped());
    }
    Ok(amdvi)
}

/// Whether `base` is aligned below 2^52.
fn page(base: u64) -> (ok: bool)
    ensures
        ok == page_base(base),
{
    base & 0xfff == 0 && base < 0x10_0000_0000_0000
}

} // verus!
