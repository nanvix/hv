// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! GetVpState (§4.4): a VP's XSAVE state, in the compacted format, into the root's pages that
//! the call lists, from the start of the first. v0 has the XSAVE state only, which fits a page.
//! The call holds a finalized child's VP while it reads the state, and checks the pages' size
//! then, so a call on a VP that runs fails as its validity says.

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;

use super::*;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{xsave_ids, xsave_size};
#[cfg(verus_only)]
use hv_spec::abi::encode::xsave_state;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::idle_child_vp;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// What GetVpState returns: its result, the state's size, the lock holder's view after it, the
/// state that it ran in, its output, and the bytes that it wrote.
pub type StateRead = (
    Result<(), Error>,
    u64,
    Ghost<State>,
    Ghost<State>,
    Ghost<Regs>,
    Ghost<Seq<u8>>,
);

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Whether root frame `frame` is the root's RAM in `pre`, which the table refines, shared with
    /// a child or not: a page that a state call lists must be.
    pub fn root_page(&self, frame: u64, _pre: Ghost<State>) -> (r: bool)
        requires
            self.refines(_pre@),
        ensures
            r == root_ram(_pre@, frame as nat),
    {
        let table = self.frames.table();
        if frame >= table.frames() {
            return false;
        }
        matches!(table.owner(frame), Owner::Root | Owner::Shared { .. })
    }

    /// GetVpState: the XSAVE state of VP `index` of child `p`, as its register page shows it (the
    /// XMM registers that the VMM changed there, which the call reads from its copy of the page,
    /// `page`, replace the VP's own), into the root's `count` pages, the first of which is root
    /// frame `first`. It returns the state's size, `r.1`, which the call reports, its output,
    /// `r.4`, and the bytes that it wrote, `r.5`. A page that sets a reserved dirty bit fails the
    /// call, and so do pages that can't hold the state, once the call holds the VP. The call holds
    /// a finalized child's VP while it works; it takes effect where the VP is as the hold found
    /// it, `r.3`, which is also the view after, `r.2`. If a dispatch runs the VP, on a CPU other
    /// than `me`, the caller's, the call fails in a state `r.3` where the VP runs, and the view
    /// stays `pre`.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, its CPU, and its ghost state")]
    pub fn get_vp_state(
        &mut self,
        p: u64,
        index: u32,
        count: u32,
        first: u64,
        page: &mut Page,
        me: u32,
        pre: Ghost<State>,
    ) -> (r: StateRead)
        requires
            old(self).refines(pre@),
            inv(pre@),
            count > 0 ==> root_ram(pre@, first as nat),
        ensures
            final(self).refines(r.2@),
            runs_settle(pre@, r.3@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin) = (r.2@, r.3@);
                let vp = lin.vp(v);
                let call = Call::GetVpState {
                    vp: v,
                    ids: xsave_ids(vp),
                    dirty: dirty(final(page)@),
                };
                match r.0 {
                    Ok(()) => {
                        &&& lin == post
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& valid(lin, call)
                        &&& output(lin, call, Output::State { regs: r.4@ })
                        &&& r.1 as nat == xsave_size(vp)
                        &&& count * PAGE_SIZE >= r.1
                        &&& r.5@ == xsave_state(vp, r.4@)
                    },
                    Err(Error::Invalid(Reason::Buffer)) => {
                        &&& lin == post
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& r.1 as nat == xsave_size(vp)
                        &&& count * PAGE_SIZE < r.1
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& lin == post
                        &&& !dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE >= xsave_size(vp)
                    },
                    Err(e) => {
                        &&& post == pre@
                        &&& final(page)@ == old(page)@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => lin == pre@ && !pre@.is_child(
                                p as nat,
                            ),
                            Error::Invalid(Reason::VpIndex) => lin == pre@ && pre@.is_child(
                                p as nat,
                            ) && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => hold_failed(pre@, lin, v, me as nat),
                            _ => false,
                        }
                    },
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
        }
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (
                Err(Error::Invalid(Reason::Partition)),
                0,
                pre,
                pre,
                Ghost(Map::empty()),
                Ghost(Seq::empty()),
            ),
        };
        let slot = i as u16;
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.vps.exists(slot, index) {
            return (
                Err(Error::Invalid(Reason::VpIndex)),
                0,
                pre,
                pre,
                Ghost(Map::empty()),
                Ghost(Seq::empty()),
            );
        }
        let ghost before = *self;
        let held = match self.child_at(i).phase {
            Phase::Setup => false,
            Phase::Finalized => {
                if let Err(Running { cpu: _cpu }) = self.vps.hold(slot, index, me) {
                    proof {
                        assert forall|q: nat| #[trigger] self.vps.vps(q) == before.vps.vps(q) by {
                            if q != p {
                            }
                        }
                        super::proofs::lemma_kept(before, *self, pre@);
                        super::proofs::lemma_hold_failed(before, pre@, v, _cpu as nat, me as nat);
                    }
                    let ghost lin = model::dispatch(pre@, _cpu as nat, v, 0);
                    return (
                        Err(Error::Invalid(Reason::VpState)),
                        0,
                        pre,
                        Ghost(lin),
                        Ghost(Map::empty()),
                        Ghost(Seq::empty()),
                    );
                }
                true
            },
        };
        let ghost mid = *self;
        let ghost vp = self.vps.vps(p as nat)[index as nat];
        let ghost lin = pre@.with_vp(v, vp);
        proof {
            if held {
                super::proofs::lemma_held(before, mid, pre@, v);
            } else {
                super::proofs::lemma_unrefreshed(pre@, v);
                assert(vp == pre@.vp(v));
            }
            super::proofs::lemma_settles(pre@, lin, v, me as nat);
            assert(lin.vp(v) == vp);
            assert(before.vps.vps(p as nat).contains_key(index as nat));
            assert(idle_child_vp(lin, v));
            proofs::lemma_state_size(vp);
        }
        let size = self.vps.state_size(slot, index);
        // A literal page size keeps the product linear for the overflow check.
        if (count as u64) * 4096 < size {
            if held {
                self.vps.release();
                proof {
                    super::proofs::lemma_refreshed(before, *self, pre@, v);
                }
            }
            return (
                Err(Error::Invalid(Reason::Buffer)),
                size,
                Ghost(lin),
                Ghost(lin),
                Ghost(Map::empty()),
                Ghost(Seq::empty()),
            );
        }
        self.vps.copy_registers(slot, index, page);
        let mut fields = [(0u32, 0u128);DIRTY_MAX];
        let n = match dirty_fields(page, &mut fields) {
            Some(n) => n,
            None => {
                if held {
                    self.vps.release();
                    proof {
                        super::proofs::lemma_refreshed(before, *self, pre@, v);
                    }
                }
                return (
                    Err(Error::Invalid(Reason::Parameter)),
                    size,
                    Ghost(lin),
                    Ghost(lin),
                    Ghost(Map::empty()),
                    Ghost(Seq::empty()),
                );
            },
        };
        let all: &[(u32, u128)] = &fields;
        let changed = &all[..n];
        proof {
            assert(changed@ == all@.take(n as int));
        }
        let bytes = self.vps.write_state(&self.frames, slot, index, changed, first);
        if held {
            self.vps.release();
        }
        let ghost d = regs_of(changed@);
        let ghost out = vp.regs.union_prefer_right(d).restrict(xsave_ids(vp));
        proof {
            if held {
                super::proofs::lemma_refreshed(before, *self, pre@, v);
            }
            assert(lin.partitions[p as nat] == self.child_view(p as nat));
            proofs::lemma_state_out(vp, d);
        }
        (Ok(()), size, Ghost(lin), Ghost(lin), Ghost(out), bytes)
    }
}

} // verus!
