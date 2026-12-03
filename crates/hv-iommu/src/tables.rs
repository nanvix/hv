// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's root and context tables (§9.1, §9.3): the 256 root entries all reference one context
//! table, whose 256 entries all send their requesters to the root's identity domain. Every unit
//! may use the same tables.

use crate::context::{self, Entry128, ROOT_DID};
use hv_paging::mem::{FrameAlloc, TableMem};
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::context::spec::*;
#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
#[cfg(verus_only)]
use hv_hwspec::bits::bit;
#[cfg(verus_only)]
use hv_hwspec::vtd::{self, VtdCaps};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The allocator had no frame for a table below the limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfMemory;

/// hv's root table, at `root`, and its one context table, at `context`, in `mem`, for the
/// second-stage tables at `slptp`.
pub struct Tables<M: TableMem> {
    // The tables own their memory; plain builds read only `root`, and the specs the rest.
    #[allow(dead_code)]
    mem: M,
    root: u64,
    #[allow(dead_code)]
    context: u64,
    #[allow(dead_code)]
    slptp: u64,
}

impl<M: TableMem> Tables<M> {
    /// `mem` holds just the two tables, below `limit`, with hv's entries.
    pub closed spec fn wf(&self, limit: u64) -> bool {
        &&& self.mem.inv()
        &&& self.mem.contents().dom() == set![self.root, self.context]
        &&& self.root != self.context
        &&& self.root & 0xfff == 0 && self.root < limit
        &&& self.context & 0xfff == 0 && self.context < limit
        &&& spec::holds(self.mem.contents()[self.root], spec_root_entry(self.context))
        &&& spec::holds(self.mem.contents()[self.context], spec_context_entry(self.slptp, ROOT_DID))
    }

    pub closed spec fn spec_root(&self) -> u64 {
        self.root
    }

    pub closed spec fn spec_slptp(&self) -> u64 {
        self.slptp
    }

    /// The frames of the two tables.
    pub closed spec fn frames(&self) -> Set<u64> {
        set![self.root, self.context]
    }

    /// The tables' memory.
    pub closed spec fn contents(&self) -> Map<u64, Seq<u64>> {
        self.mem.contents()
    }

    /// Builds the tables in `mem`, which holds no frame yet, with frames below `limit` from
    /// `alloc`, for the second-stage tables at `slptp`.
    pub fn new<A: FrameAlloc>(mem: M, alloc: &mut A, slptp: u64, limit: u64) -> (r: Result<
        Self,
        OutOfMemory,
    >)
        requires
            mem.inv(),
            mem.contents().dom() == Set::<u64>::empty(),
            old(alloc).inv(),
            slptp & 0xfff == 0,
        ensures
            final(alloc).inv(),
            r matches Ok(t) ==> {
                &&& t.wf(limit)
                &&& t.spec_slptp() == slptp
                &&& old(alloc).used().disjoint(t.frames())
                &&& final(alloc).used() == old(alloc).used() + t.frames()
            },
            r is Err ==> final(alloc).used() == old(alloc).used(),
    {
        let mut mem = mem;
        let context = match take(&mut mem, alloc, limit) {
            Some(f) => f,
            None => return Err(OutOfMemory),
        };
        let ghost one = mem.contents();
        proof {
            assert(one.dom() <= alloc.used());
        }
        let root = match take(&mut mem, alloc, limit) {
            Some(f) => f,
            None => {
                mem.forget(context);
                alloc.release(context);
                proof {
                    assert(alloc.used() =~= old(alloc).used());
                }
                return Err(OutOfMemory);
            },
        };
        let ghost two = mem.contents();
        proof {
            assert(one.contains_key(context));
        }
        fill(&mut mem, context, context::context_entry(slptp, ROOT_DID));
        let ghost three = mem.contents();
        proof {
            assert(two.contains_key(root));
        }
        fill(&mut mem, root, context::root_entry(context));
        let tables = Tables { mem, root, context, slptp };
        proof {
            assert(three.contains_key(context));
            assert(tables.mem.contents().dom() =~= set![root, context]);
            assert(alloc.used() =~= old(alloc).used() + tables.frames());
            assert(old(alloc).used().disjoint(tables.frames()));
        }
        Ok(tables)
    }

    /// The root table's address, for RTADDR_REG.
    pub fn root(&self) -> (root: u64)
        ensures
            root == self.spec_root(),
    {
        self.root
    }

    /// The root table is a 4-KByte-aligned frame below `limit`.
    pub proof fn lemma_root(&self, limit: u64)
        requires
            self.wf(limit),
        ensures
            self.spec_root() & 0xfff == 0,
            self.spec_root() < limit,
    {
    }

    /// The memory holds just the two tables' frames, which are 4-KByte aligned, below `limit`.
    pub proof fn lemma_frames(&self, limit: u64)
        requires
            self.wf(limit),
        ensures
            self.contents().dom() == self.frames(),
            forall|t: u64| #[trigger] self.frames().contains(t) ==> t % 0x1000 == 0 && t < limit,
    {
        proofs::lemma_multiple(self.root);
        proofs::lemma_multiple(self.context);
    }

    /// When physical memory `pm` holds the tables, a unit with capabilities `caps` that
    /// translates with them sends requester `source_id` to hv's context entry.
    pub proof fn lemma_requesters(&self, pm: PhysMem, caps: VtdCaps, limit: u64, source_id: u16)
        requires
            self.wf(limit),
            spec::agrees(pm, self.contents()),
            1 <= caps.haw <= 52,
            limit <= 1u64 << caps.haw,
            self.spec_slptp() & 0xfff == 0,
            self.spec_slptp() < limit,
            bit(caps.sagaw, crate::caps::AW_4_LEVEL),
        ensures
            vtd::context_entry(pm, caps, self.spec_root(), source_id) == Some(
                as_context(spec_context_entry(self.spec_slptp(), ROOT_DID)),
            ),
    {
        proofs::lemma_copies(pm, self.contents(), self.root, spec_root_entry(self.context));
        proofs::lemma_copies(
            pm,
            self.contents(),
            self.context,
            spec_context_entry(self.slptp, ROOT_DID),
        );
        proofs::lemma_below(self.root, limit, caps.haw);
        proofs::lemma_below(self.context, limit, caps.haw);
        proofs::lemma_below(self.slptp, limit, caps.haw);
        crate::context::proofs::lemma_every_requester(
            pm,
            caps,
            self.root,
            self.context,
            self.slptp,
            ROOT_DID,
            source_id,
        );
    }
}

/// A fresh frame from `alloc` below `limit`, adopted into `mem`; or `None`, with `alloc`
/// unchanged.
fn take<M: TableMem, A: FrameAlloc>(mem: &mut M, alloc: &mut A, limit: u64) -> (f: Option<u64>)
    requires
        old(mem).inv(),
        old(alloc).inv(),
        old(mem).contents().dom() <= old(alloc).used(),
    ensures
        final(mem).inv(),
        final(alloc).inv(),
        match f {
            Some(f) => {
                &&& f & 0xfff == 0 && f < limit
                &&& !old(alloc).used().contains(f)
                &&& final(alloc).used() == old(alloc).used().insert(f)
                &&& final(mem).contents().dom() == old(mem).contents().dom().insert(f)
                &&& final(mem).contents()[f].len() == 512
                &&& spec::kept(old(mem).contents(), final(mem).contents(), f)
            },
            None => {
                &&& final(alloc).used() == old(alloc).used()
                &&& final(mem).contents() == old(mem).contents()
            },
        },
{
    match alloc.alloc() {
        None => None,
        Some(f) => {
            if f >= limit {
                alloc.release(f);
                proof {
                    assert(alloc.used() =~= old(alloc).used());
                }
                None
            } else {
                proof {
                    proofs::lemma_aligned(f);
                }
                mem.adopt(f);
                Some(f)
            }
        },
    }
}

/// Writes `e` to all 256 entries of the table at `frame`.
fn fill<M: TableMem>(mem: &mut M, frame: u64, e: Entry128)
    requires
        old(mem).inv(),
        old(mem).contents().contains_key(frame),
        old(mem).contents()[frame].len() == 512,
    ensures
        final(mem).inv(),
        final(mem).contents().dom() == old(mem).contents().dom(),
        spec::holds(final(mem).contents()[frame], e),
        spec::kept(old(mem).contents(), final(mem).contents(), frame),
{
    let ghost before = mem.contents();
    let mut i: u64 = 0;
    while i < 256
        invariant
            mem.inv(),
            i <= 256,
            mem.contents().dom() == before.dom(),
            before.contains_key(frame),
            mem.contents()[frame].len() == 512,
            forall|j: int|
                0 <= j < i ==> #[trigger] mem.contents()[frame][2 * j] == e.lo
                    && mem.contents()[frame][2 * j + 1] == e.hi,
            spec::kept(before, mem.contents(), frame),
        decreases 256 - i,
    {
        let ghost prev = mem.contents()[frame];
        proof {
            assert forall|j: int| 0 <= j < i implies #[trigger] prev[2 * j] == e.lo && prev[2 * j
                + 1] == e.hi by {
                assert(mem.contents()[frame][2 * j] == e.lo);
            }
        }
        mem.write(frame, 2 * i, e.lo);
        let ghost mid = mem.contents()[frame];
        proof {
            assert(mid == prev.update(2 * i as int, e.lo));
        }
        mem.write(frame, 2 * i + 1, e.hi);
        proof {
            let now = mem.contents()[frame];
            assert(now == mid.update(2 * i as int + 1, e.hi));
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] now[2 * j] == e.lo && now[2 * j
                + 1] == e.hi by {
                if j < i {
                    assert(prev[2 * j] == e.lo && prev[2 * j + 1] == e.hi);
                }
            }
        }
        i += 1;
    }
}

} // verus!
