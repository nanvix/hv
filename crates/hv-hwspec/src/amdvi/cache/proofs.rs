// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the caches of an AMD IOMMU: with nothing cached, a request accesses what the tables
//! in memory give it; and a walk resumed below a page directory entry that the walk of the same
//! address reaches gives what that walk gives.

use vstd::prelude::*;

use super::*;
use crate::addr::*;
use crate::amdvi::*;
use crate::bits::*;
use crate::table::*;

verus! {

/// Caches that hold nothing.
pub open spec fn no_cache() -> AmdViCache {
    AmdViCache { dtes: Set::empty(), pdes: Set::empty(), translations: Set::empty() }
}

/// With nothing cached, a request may access the frame that contains `pa`, under DomainID
/// `domain`, exactly when its device has an entry in the device table, with that DomainID, and
/// `outcome` may access the frame.
pub proof fn lemma_no_cache_access(
    mem: PhysMem,
    regs: AmdViRegs,
    req: AmdDmaRequest,
    domain: u64,
    pa: PhysAddr,
)
    ensures
        dma_may_access(mem, regs, no_cache(), req, domain, pa) == (dte(
            mem,
            regs,
            req.device_id,
        ) matches Some(d) && domain == dte_domain(d) && may_access_frame(
            outcome(mem, regs, req),
            pa,
        )),
{
    let cache = no_cache();
    if dma_may_access(mem, regs, cache, req, domain, pa) {
        let (d, w) = choose|d: Dte, w: IoWalk| #[trigger]
            dte_may_use(mem, regs, cache, req.device_id, d) && #[trigger] may_walk(
                mem,
                regs,
                cache,
                d,
                req.addr,
                w,
            ) && domain == dte_domain(d) && may_access_frame(outcome_with(regs, d, req, w), pa);
        assert(!cache.dtes.contains(DteCached { device_id: req.device_id, dte: d }));
        assert(w == io_walk(mem, regs, d, req.addr));
    }
    if let Some(d) = dte(mem, regs, req.device_id) {
        let w = io_walk(mem, regs, d, req.addr);
        assert(dte_may_use(mem, regs, cache, req.device_id, d));
        assert(may_walk(mem, regs, cache, d, req.addr, w));
    }
}

/// A walk resumed below page directory entry `c`, which the walk of `addr` from the table at
/// `table`, at `level`, with permissions `perms`, reaches, gives what that walk gives.
pub proof fn lemma_resume_matches_walk(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
)
    requires
        walk_reaches(mem, regs, addr, level, table, perms, c),
    ensures
        io_walk_from(mem, regs, addr, level, table, perms) == pde_resume(
            mem,
            regs,
            addr,
            c,
            Perms::all(),
        ),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let p = perms.and(io_entry_perms(entry));
    if level == c.level {
        assert(c.perms.and(Perms::all()) == c.perms);
    } else {
        lemma_resume_matches_walk(mem, regs, addr, next, entry & mask(51, 12), p, c);
    }
}

} // verus!
