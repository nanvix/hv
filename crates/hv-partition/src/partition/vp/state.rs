// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! GetVpState and SetVpState (§4.4): a VP's XSAVE state, in the compacted format, in the root's
//! pages that the call lists, from the start of the first. v0 has the XSAVE state only, which
//! fits a page. The call holds a finalized child's VP while it reads or writes the state, and
//! checks the pages' size then, so a call on a VP that runs fails as its validity says. The state
//! names no register that a stage B VP's APIC side holds or derives, so the calls take it alike in
//! either stage.

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::read_u64;

use super::page::read_u128;
#[cfg(verus_only)]
use super::spec::{only_vps, still, taken};
use super::*;
#[cfg(verus_only)]
use hv_spec::abi::apic::folded_name;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{known_register, xmm, xsave_ids, xsave_regs, xsave_size};
#[cfg(verus_only)]
use hv_spec::abi::decode::{le_u64, le_u128};
#[cfg(verus_only)]
use hv_spec::abi::encode::xsave_state;
#[cfg(verus_only)]
use hv_spec::abi::{held, reg, xsave};
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{idle_child_vp, page_registers};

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

/// The XMM registers of XSAVE state `state`, by name and value, in order (hv-spec's
/// `xsave::xmms`): their bytes in the legacy area if XSTATE_BV's SSE bit is set, and zeros, SSE's
/// initial configuration, otherwise.
fn xmm_pairs(state: &Page) -> (r: [(u32, u128); 16])
    ensures
        regs_of(r@) == xsave::xmms(state@),
        forall|k: int| 0 <= k < 16 ==> #[trigger] r@[k].0 as nat == xmm(k as nat),
{
    let sse = read_u64(state, 512) & 2 != 0;
    let mut r = [(0u32, 0u128);16];
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16,
            r@.len() == 16,
            sse == (le_u64(state@, 512) & 2 != 0),
            forall|j: int| 0 <= j < k ==> #[trigger] r@[j].0 as nat == xmm(j as nat),
            regs_of(r@.take(k as int)) == xsave::xmms(state@).restrict(
                Set::<nat>::range(xmm(0), xmm(k as nat)),
            ),
        decreases 16 - k,
    {
        let value = if sse {
            read_u128(state, 160 + 16 * k)
        } else {
            0
        };
        let ghost before = r@;
        r[k] = (name::XMM0.0 + k as u32, value);
        proof {
            assert(r@.take(k as int) == before.take(k as int));
            super::proofs::lemma_regs_of_take(r@, k as int);
            proofs::lemma_xmms_step(state@, k as nat, regs_of(r@.take(k as int)), value);
        }
        k += 1;
    }
    proof {
        assert(r@.take(16) == r@);
        proofs::lemma_xmms_all(state@);
    }
    r
}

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
    #[verifier::spinoff_prover]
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
            crate::partition::o1::call::kept(*final(self), *old(self)),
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

    /// SetVpState: the XSAVE state of VP `index` of child `p`, from the root's `count` pages, the
    /// first of which is root frame `first`, which the call copies into `state`, over what it
    /// takes from the VP's register page, as SetVpRegisters does, which it copies into `page`.
    /// The state must be an area that the VP can take, and the VP must be able to hold each
    /// register that the call writes. When it succeeds, the call rewrites the VP's register page
    /// from the VP's state, with no field dirty. The call holds a finalized child's VP while it
    /// works. It takes effect where the VP is as the hold found it, `r.2`. If a dispatch runs the
    /// VP, on a CPU other than `me`, the caller's, the call fails in a state `r.2` where the VP
    /// runs, and the view stays `pre`.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, its CPU, and its ghost state")]
    #[verifier::spinoff_prover]
    pub fn set_vp_state(
        &mut self,
        p: u64,
        index: u32,
        count: u32,
        first: u64,
        page: &mut Page,
        state: &mut Page,
        me: u32,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            count > 0 ==> root_ram(pre@, first as nat),
            tsc_register() == TSC as nat,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin) = (r.1@, r.2@);
                let vp = lin.vp(v);
                let regs = taken::<V>(dirty(final(page)@), vp).union_prefer_right(
                    xsave_regs(vp, final(state)@)->Some_0,
                );
                let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
                match r.0 {
                    Ok(()) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& count * PAGE_SIZE >= xsave_size(vp)
                        &&& xsave_regs(vp, final(state)@) is Some
                        &&& valid_all::<V>(vp.cpuid, taken::<V>(dirty(final(page)@), vp))
                        &&& valid(lin, call)
                        &&& output(lin, call, Output::None)
                        &&& post == model::set_state(lin, v, regs, vp.activity, 0)
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& count * PAGE_SIZE >= xsave_size(vp)
                        &&& xsave_regs(vp, final(state)@) is Some
                        &&& idle_child_vp(lin, v)
                        &&& !(valid_all::<V>(vp.cpuid, taken::<V>(dirty(final(page)@), vp))
                            && values_valid(vp, regs))
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE >= xsave_size(vp)
                        &&& !dirty_wf(final(page)@) || xsave_regs(vp, final(state)@) is None
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Buffer)) => {
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE < xsave_size(vp)
                        &&& post == lin
                    },
                    Err(e) => {
                        &&& post == pre@
                        &&& final(page)@ == old(page)@
                        &&& final(state)@ == old(state)@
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
        let (i, held, _, before, lin) = match self.set_hold(p, index, &[], me, pre) {
            Ok(found) => found,
            Err((e, at)) => return (Err(e), pre, at),
        };
        let (result, post) = self.set_held_state(
            Ghost(p),
            index,
            i,
            count,
            first,
            page,
            state,
            held,
            pre,
            before,
            lin,
        );
        (result, post, lin)
    }

    /// The rest of `set_vp_state`, which `held_at` hands over: it writes the VP's state
    /// (`write_xsave`), lets the VP go, and returns the state after the call, which takes effect
    /// in `lin`.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, what the hold found, and its ghost state")]
    #[verifier::spinoff_prover]
    fn set_held_state(
        &mut self,
        Ghost(p): Ghost<u64>,
        index: u32,
        i: usize,
        count: u32,
        first: u64,
        page: &mut Page,
        state: &mut Page,
        held: bool,
        Ghost(pre): Ghost<State>,
        Ghost(before): Ghost<Self>,
        Ghost(lin): Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>))
        requires
            before.held_at(*old(self), pre, lin, p as nat, index as nat, held),
            i == p,
            count > 0 ==> root_ram(pre, first as nat),
            tsc_register() == TSC as nat,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), before),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let post = r.1@;
                let vp = lin.vp(v);
                let regs = taken::<V>(dirty(final(page)@), vp).union_prefer_right(
                    xsave_regs(vp, final(state)@)->Some_0,
                );
                let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
                match r.0 {
                    Ok(()) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre, lin, v)
                        &&& inv(lin)
                        &&& count * PAGE_SIZE >= xsave_size(vp)
                        &&& xsave_regs(vp, final(state)@) is Some
                        &&& valid_all::<V>(vp.cpuid, taken::<V>(dirty(final(page)@), vp))
                        &&& valid(lin, call)
                        &&& output(lin, call, Output::None)
                        &&& post == model::set_state(lin, v, regs, vp.activity, 0)
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre, lin, v)
                        &&& inv(lin)
                        &&& count * PAGE_SIZE >= xsave_size(vp)
                        &&& xsave_regs(vp, final(state)@) is Some
                        &&& idle_child_vp(lin, v)
                        &&& !(valid_all::<V>(vp.cpuid, taken::<V>(dirty(final(page)@), vp))
                            && values_valid(vp, regs))
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& refreshed(pre, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE >= xsave_size(vp)
                        &&& !dirty_wf(final(page)@) || xsave_regs(vp, final(state)@) is None
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Buffer)) => {
                        &&& refreshed(pre, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE < xsave_size(vp)
                        &&& post == lin
                    },
                    Err(_) => false,
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let slot = i as u16;
        let ghost vp = self.vps.vps(p as nat)[index as nat];
        proof {
            super::proofs::lemma_register_slot(before, pre, v);
            assert(lin.vp(v) == vp);
            assert(idle_child_vp(lin, v));
        }
        let result = self.write_xsave(slot, index, count, first, page, state);
        if held {
            self.vps.release();
        }
        let ghost regs = taken::<V>(dirty(page@), vp).union_prefer_right(
            xsave_regs(vp, state@)->Some_0,
        );
        let ghost post = if result is Ok {
            model::set_state(lin, v, regs, vp.activity, 0)
        } else {
            lin
        };
        proof {
            if result is Ok {
                let after = Vp { regs: vp.regs.union_prefer_right(regs), ..vp };
                assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                    index as nat,
                    after,
                ));
                super::proofs::lemma_unmarked(vp, regs);
                super::proofs::lemma_vp_changed(before, *self, pre, v, after);
                proofs::lemma_set_state(pre, v, vp, regs);
                proofs::lemma_set_xsave_call(lin, v, regs, vp.activity);
            } else if held {
                super::proofs::lemma_refreshed(before, *self, pre, v);
            } else {
                crate::partition::o1::call::lemma_kept_refl(before);
            }
        }
        (result, Ghost(post))
    }

    /// Apply SetVpState to a still VP. Check both page copies before writing any register; leave
    /// releasing the hold and publishing the resulting partition state to the caller.
    #[verifier::spinoff_prover]
    fn write_xsave(
        &mut self,
        slot: u16,
        index: u32,
        count: u32,
        first: u64,
        page: &mut Page,
        state: &mut Page,
    ) -> (r: Result<(), Error>)
        requires
            old(self).vps.wf(),
            old(self).vps.vps(slot as nat).contains_key(index as nat),
            still(old(self).vps, slot as nat, index as nat),
            count > 0 ==> crate::ports::spec::root_page(old(self).frames@, first as nat),
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
        ensures
            *final(self) == (Partitions { vps: final(self).vps, ..*old(self) }),
            r is Err ==> *final(self) == *old(self),
            ({
                let vp = old(self).vps.vps(slot as nat)[index as nat];
                let t = taken::<V>(dirty(final(page)@), vp);
                let xs = xsave_regs(vp, final(state)@);
                let regs = t.union_prefer_right(xs->Some_0);
                let enough = count * PAGE_SIZE >= xsave_size(vp);
                let decodes = dirty_wf(final(page)@) && xs is Some;
                let values_ok = valid_all::<V>(vp.cpuid, t) && valid_all::<V>(vp.cpuid, regs);
                match r {
                    Ok(()) => {
                        &&& enough && decodes && values_ok
                        &&& !regs.contains_key(TSC as nat)
                        &&& regs.dom().disjoint(page_registers())
                        &&& !regs.contains_key(reg(name::APIC_BASE))
                        &&& !regs.contains_key(reg(name::INITIAL_APIC_ID))
                        &&& forall|n: RegId| #[trigger]
                            regs.contains_key(n) ==> !folded_name(n) && !held::names().contains(n)
                        &&& only_vps(old(self).vps, final(self).vps, slot as nat)
                        &&& final(self).vps.vps(slot as nat) == old(self).vps.vps(
                            slot as nat,
                        ).insert(index as nat, Vp { regs: vp.regs.union_prefer_right(regs), ..vp })
                    },
                    Err(Error::Invalid(Reason::Buffer)) => !enough,
                    Err(Error::Invalid(Reason::Parameter)) => enough && !decodes,
                    Err(Error::Invalid(Reason::RegisterValue)) => enough && decodes && !values_ok,
                    Err(_) => false,
                }
            }),
    {
        let ghost vp = self.vps.vps(slot as nat)[index as nat];
        proof {
            proofs::lemma_state_size(vp);
        }
        let size = self.vps.state_size(slot, index);
        // A literal page size keeps the product linear for the overflow check.
        if (count as u64) * 4096 < size {
            return Err(Error::Invalid(Reason::Buffer));
        }
        self.vps.copy_registers(slot, index, page);
        let mut fields: [(u32, u128); DIRTY_MAX] = blank();
        let n = match page_fields(page, &mut fields) {
            Some(n) => n,
            None => return Err(Error::Invalid(Reason::Parameter)),
        };
        self.vps.read_root(&self.frames, first, state);
        if !self.vps.takes_state(slot, index, state) {
            return Err(Error::Invalid(Reason::Parameter));
        }
        let changed = fields_prefix(&fields, n, Ghost(page@));
        let xmms = xmm_pairs(state);
        let pairs: &[(u32, u128)] = &xmms;
        let ghost (d, pr) = (regs_of(changed@), regs_of(pairs@));
        let ghost xregs = xsave_regs(vp, state@)->Some_0;
        proof {
            assert(pairs@ == xmms@);
            proofs::lemma_xsave_lists::<V>(pairs@, changed@);
            proofs::lemma_xsave_regs(vp, state@);
        }
        let shadow = rip_shadow(&self.vps, slot, index, changed);
        let ghost regs = taken::<V>(d, vp).union_prefer_right(xregs);
        proof {
            super::proofs::lemma_taken_written::<V>(vp, d, shadow, pr);
            proofs::lemma_taken_names::<V>(changed@, vp);
            proofs::lemma_valid_union::<V>(vp.cpuid, taken::<V>(d, vp), pr, xregs);
            proofs::lemma_state_written(vp.regs, taken::<V>(d, vp), pr, xregs);
        }
        let ok = regs::taken_ok(&self.vps, slot, index, changed, shadow) && regs::values_ok(
            &self.vps,
            slot,
            index,
            pairs,
            changed,
            shadow,
        );
        if !ok || !self.vps.state_valid(slot, index, state) {
            return Err(Error::Invalid(Reason::RegisterValue));
        }
        regs::write(&mut self.vps, slot, index, pairs, changed, shadow);
        proof {
            proofs::lemma_xsave_regs_cpuid(vp, self.vps.vps(slot as nat)[index as nat], state@);
        }
        self.vps.set_state(slot, index, state);
        self.vps.rewrite_page(slot, index);
        proof {
            let after = Vp { regs: vp.regs.union_prefer_right(regs), ..vp };
            assert(self.vps.vps(slot as nat) =~= old(self).vps.vps(slot as nat).insert(
                index as nat,
                after,
            ));
        }
        Ok(())
    }
}

} // verus!
