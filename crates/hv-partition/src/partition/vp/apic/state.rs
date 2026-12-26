// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! GetVpState and SetVpState of a stage B VP's `APIC` state (docs/abi.md, "The `APIC` state
//! type"): TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords, little-endian, in the root's pages
//! that the call lists, from the start of the first. The VP's APIC side holds the state, which the
//! calls reach through the VP port. In setup both calls use the side in the claimed record.
//! After finalization both calls hold the VP and access its side in one hold of the slot's lock.

use super::super::state::StateRead;
use super::*;
use crate::ports::vps::APIC_STATE_DWORDS;
#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_hypercall::page::read_u32;
#[cfg(verus_only)]
use hv_spec::abi::apic::state::{state_ids, state_of, state_regs, state_valid};
#[cfg(verus_only)]
use hv_spec::abi::decode::le_u32;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{apic_state_size, apic_words, known_register};
#[cfg(verus_only)]
use hv_spec::abi::encode::dwords;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::idle_child_vp;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// The bytes of the `APIC` state, which fit a page.
const STATE_BYTES: usize = 4 * APIC_STATE_DWORDS;

/// The bytes of `APIC` state `words`, each dword little-endian, in order (hv-spec's
/// `abi::encode::dwords`): what GetVpState writes at the start of the first page.
fn state_bytes(words: &[u32; APIC_STATE_DWORDS]) -> (r: [u8; STATE_BYTES])
    ensures
        r@ == dwords(words@),
{
    let mut r = [0u8;STATE_BYTES];
    let mut k: usize = 0;
    while k < APIC_STATE_DWORDS
        invariant
            k <= APIC_STATE_DWORDS,
            r@.len() == STATE_BYTES,
            r@.take(4 * k as int) == dwords(words@.take(k as int)),
        decreases APIC_STATE_DWORDS - k,
    {
        let w = words[k];
        let ghost before = r@;
        r[4 * k] = w as u8;
        r[4 * k + 1] = (w >> 8u32) as u8;
        r[4 * k + 2] = (w >> 16u32) as u8;
        r[4 * k + 3] = (w >> 24u32) as u8;
        proof {
            proofs::lemma_dwords_step(words@, k as int, before, r@);
        }
        k += 1;
    }
    proof {
        assert(r@.take(STATE_BYTES as int) =~= r@);
        assert(words@.take(APIC_STATE_DWORDS as int) =~= words@);
    }
    r
}

/// The `APIC` state in root page copy `state`: its 44 dwords, little-endian, from the start
/// (hv-spec's `decode::vp::apic_words`).
fn state_words(state: &Page) -> (r: [u32; APIC_STATE_DWORDS])
    ensures
        r@ == apic_words(state@),
{
    let mut r = [0u32;APIC_STATE_DWORDS];
    let mut k: usize = 0;
    while k < APIC_STATE_DWORDS
        invariant
            k <= APIC_STATE_DWORDS,
            r@.len() == APIC_STATE_DWORDS,
            forall|j: int| 0 <= j < k ==> #[trigger] r@[j] == le_u32(state@, 4 * j),
        decreases APIC_STATE_DWORDS - k,
    {
        r[k] = read_u32(state, 4 * k);
        k += 1;
    }
    proof {
        assert(r@ =~= apic_words(state@));
    }
    r
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// GetVpState of the `APIC` state of VP `index` of stage B child `p` (hv-spec's
    /// `abi::apic::state::state_of`, at the value of the host's TSC that the VP port reads) into
    /// the root's `count` pages, the first of which is root frame `first`: what `get_vp_state`
    /// returns of the XSAVE state, with the `APIC` state's size, 176 bytes. In setup the VP port
    /// reads the claimed record's side and the view stays `pre`. For a finalized child the call
    /// holds the VP and refreshes the view from its APIC side: the call takes effect where that
    /// read found the VP, `r.3`, also the view after, `r.2`, or, if a check fails before it, where
    /// the hold found it. If a dispatch runs the VP on another CPU, the call fails in a state `r.3`
    /// where the VP runs, and the view stays `pre`.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, its CPU, and its ghost state")]
    #[verifier::spinoff_prover]
    pub fn get_vp_apic_state(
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
            pre@.is_child(p as nat),
            pre@.partitions[p as nat].apic,
            count > 0 ==> root_ram(pre@, first as nat),
        ensures
            final(self).refines(r.2@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.3@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin) = (r.2@, r.3@);
                let call = Call::GetVpState { vp: v, ids: state_ids(), dirty: dirty(final(page)@) };
                match r.0 {
                    Ok(()) => {
                        &&& lin == post
                        &&& pre@.partitions[p as nat].phase is Setup ==> lin == pre@
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& valid(lin, call)
                        &&& output(lin, call, Output::State { regs: r.4@ })
                        &&& r.1 as nat == apic_state_size()
                        &&& count * PAGE_SIZE >= r.1
                        &&& exists|tsc: u64| r.5@ == dwords(#[trigger] state_of(lin.vp(v), tsc))
                    },
                    Err(Error::Invalid(Reason::Buffer)) => {
                        &&& lin == post
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& r.1 as nat == apic_state_size()
                        &&& count * PAGE_SIZE < r.1
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& lin == post
                        &&& !dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE >= apic_state_size()
                    },
                    Err(e) => {
                        &&& post == pre@
                        &&& final(page)@ == old(page)@
                        &&& match e {
                            Error::Invalid(Reason::VpIndex) => lin == pre@ && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => hold_failed(pre@, lin, v, me as nat),
                            _ => false,
                        }
                    },
                }
            }),
    {
        // The proof only hands the state's words on, whatever they are.
        hide(state_of);
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let (i, held, _, Ghost(before), Ghost(lin)) = match self.set_hold(p, index, &[], me, pre) {
            Ok(found) => found,
            Err((e, at)) => return (Err(e), 0, pre, at, Ghost(Map::empty()), Ghost(Seq::empty())),
        };
        let slot = i as u16;
        proof {
            super::super::proofs::lemma_held_at(
                before,
                *self,
                pre@,
                lin,
                p as nat,
                index as nat,
                held,
            );
            super::super::proofs::lemma_register_slot(before, pre@, v);
        }
        let ghost mid = self.vps.vps(p as nat)[index as nat];
        // The state fits a page.
        if count == 0 {
            self.release_held(Ghost(p), Ghost(index), held, pre, Ghost(before), Ghost(lin));
            return (
                Err(Error::Invalid(Reason::Buffer)),
                STATE_BYTES as u64,
                Ghost(lin),
                Ghost(lin),
                Ghost(Map::empty()),
                Ghost(Seq::empty()),
            );
        }
        self.vps.copy_registers(slot, index, page);
        let mut fields: [(u32, u128); DIRTY_MAX] = blank();
        if dirty_fields(page, &mut fields).is_none() {
            self.release_held(Ghost(p), Ghost(index), held, pre, Ghost(before), Ghost(lin));
            return (
                Err(Error::Invalid(Reason::Parameter)),
                STATE_BYTES as u64,
                Ghost(lin),
                Ghost(lin),
                Ghost(Map::empty()),
                Ghost(Seq::empty()),
            );
        }
        let words = self.vps.get_apic_state(slot, index);
        let ghost found = self.vps.vps(p as nat)[index as nat];
        let bytes = state_bytes(&words);
        let all: &[u8] = &bytes;
        let written = self.vps.write_root(&self.frames, first, all);
        if held {
            self.vps.release();
        }
        let ghost lin = pre@.with_vp(v, found);
        proof {
            if !held {
                super::super::proofs::lemma_unrefreshed(pre@, v);
            }
            assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(index as nat, found));
            super::super::proofs::lemma_shut_read(pre@.vp(v), mid, found, v.partition);
            super::super::proofs::lemma_refreshed(before, *self, pre@, v);
            super::super::proofs::lemma_settles(pre@, lin, v, me as nat);
            proofs::lemma_state_out(lin, v, dirty(page@));
            assert(lin.vp(v) == found);
            let tsc = choose|tsc: u64| words@ == #[trigger] state_of(found, tsc);
            assert(written@ == dwords(state_of(lin.vp(v), tsc)));
        }
        let ghost out = read_regs(lin, v, state_ids(), dirty(page@));
        (Ok(()), STATE_BYTES as u64, Ghost(lin), Ghost(lin), Ghost(out), written)
    }

    /// SetVpState of the `APIC` state of VP `index` of stage B child `p` from the root's `count`
    /// pages, the first of which is root frame `first`, which the call copies into `state`, over
    /// what it takes from the VP's register page, as SetVpRegisters does, which it copies into
    /// `page`. The VP's APIC must be able to hold the state in its mode (hv-spec's
    /// `abi::apic::state::state_valid`), and the VP each register that the call takes from the
    /// page. When it succeeds, the call rewrites the VP's register page from the VP's state, with
    /// no field dirty. In setup the call takes effect at `pre`, on the claimed side. For a
    /// finalized child it holds the VP and checks and writes through `Vps::set_apic_state` in one
    /// hold of the side's lock: it takes effect where that hold found the VP, `r.2`, or, if a
    /// check fails before it, where the call's hold found it. If another CPU runs the VP, the
    /// call fails in a state `r.2` where the VP runs, and the view stays `pre`. `r.3` is the value
    /// of the host's TSC that the VP port read for the state, by which the timer's count goes on.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, its CPU, and its ghost state")]
    #[verifier::spinoff_prover]
    pub fn set_vp_apic_state(
        &mut self,
        p: u64,
        index: u32,
        count: u32,
        first: u64,
        page: &mut Page,
        state: &mut Page,
        me: u32,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>, Ghost<u64>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            pre@.is_child(p as nat),
            pre@.partitions[p as nat].apic,
            count > 0 ==> root_ram(pre@, first as nat),
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            pre@.partitions[p as nat].phase is Setup ==> r.2@ == pre@,
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin) = (r.1@, r.2@);
                let vp = lin.vp(v);
                let words = apic_words(final(state)@);
                let t = taken::<V>(dirty(final(page)@), vp);
                let regs = t.union_prefer_right(state_regs(vp, words, r.3@));
                let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
                match r.0 {
                    Ok(()) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& count * PAGE_SIZE >= apic_state_size()
                        &&& state_valid(vp, words, r.3@)
                        &&& valid_all::<V>(vp.cpuid, t)
                        &&& valid(lin, call)
                        &&& output(lin, call, Output::None)
                        &&& post == model::set_state(lin, v, regs, vp.activity, 0)
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE >= apic_state_size()
                        &&& state_valid(vp, words, r.3@)
                        &&& !valid_all::<V>(vp.cpuid, t)
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE >= apic_state_size()
                        &&& !dirty_wf(final(page)@) || !state_valid(vp, words, r.3@)
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Buffer)) => {
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE < apic_state_size()
                        &&& post == lin
                    },
                    Err(e) => {
                        &&& post == pre@
                        &&& final(page)@ == old(page)@
                        &&& final(state)@ == old(state)@
                        &&& match e {
                            Error::Invalid(Reason::VpIndex) => lin == pre@ && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => hold_failed(pre@, lin, v, me as nat),
                            _ => false,
                        }
                    },
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let (i, held, _, Ghost(before), Ghost(lin)) = match self.set_hold(p, index, &[], me, pre) {
            Ok(found) => found,
            Err((e, at)) => return (Err(e), pre, at, Ghost(0)),
        };
        let slot = i as u16;
        proof {
            super::super::proofs::lemma_held_at(
                before,
                *self,
                pre@,
                lin,
                p as nat,
                index as nat,
                held,
            );
            super::super::proofs::lemma_register_slot(before, pre@, v);
        }
        let ghost mid = self.vps.vps(p as nat)[index as nat];
        // The state fits a page.
        if count == 0 {
            self.release_held(Ghost(p), Ghost(index), held, pre, Ghost(before), Ghost(lin));
            return (Err(Error::Invalid(Reason::Buffer)), Ghost(lin), Ghost(lin), Ghost(0));
        }
        self.vps.copy_registers(slot, index, page);
        let mut fields: [(u32, u128); DIRTY_MAX] = blank();
        let n = match page_fields(page, &mut fields) {
            Some(n) => n,
            None => {
                self.release_held(Ghost(p), Ghost(index), held, pre, Ghost(before), Ghost(lin));
                return (Err(Error::Invalid(Reason::Parameter)), Ghost(lin), Ghost(lin), Ghost(0));
            },
        };
        let changed = fields_prefix(&fields, n, Ghost(page@));
        let (result, Ghost(found), tsc) = self.write_apic_state(
            slot,
            index,
            first,
            changed,
            state,
            Ghost(page@),
        );
        let ghost lin = pre@.with_vp(v, found);
        proof {
            if !held {
                super::super::proofs::lemma_unrefreshed(pre@, v);
            }
            super::proofs::lemma_found(pre@, v, mid, found);
            super::super::proofs::lemma_shut_read(pre@.vp(v), mid, found, v.partition);
            super::super::proofs::lemma_settles(pre@, lin, v, me as nat);
        }
        if let Err(e) = result {
            if held {
                self.vps.release();
            }
            proof {
                assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                    index as nat,
                    found,
                ));
                super::super::proofs::lemma_refreshed(before, *self, pre@, v);
            }
            return (Err(e), Ghost(lin), Ghost(lin), tsc);
        }
        if held {
            self.vps.release();
        }
        let ghost t = taken::<V>(dirty(page@), found);
        let ghost regs = t.union_prefer_right(state_regs(found, apic_words(state@), tsc@));
        proof {
            proofs::lemma_state_set(lin, v, apic_words(state@), tsc@, t);
            assert(self.children@ =~= before.children@.update(p as int, self.children@[p as int]));
            assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                index as nat,
                self.vps.vps(p as nat)[index as nat],
            ));
            super::proofs::lemma_apic_written(
                before,
                *self,
                pre@,
                v,
                found,
                regs,
                found.activity,
                None,
                0,
            );
        }
        (Ok(()), Ghost(model::set_state(lin, v, regs, found.activity, 0)), Ghost(lin), tsc)
    }

    /// The checks and writes of `set_vp_apic_state` for still stage B VP `index` of child `slot`,
    /// done as `write_xsave` does them for the XSAVE state, once the VP's register page copy
    /// `page` has decoded to its dirty fields `changed`. It copies the `APIC` state from root page
    /// `first` into `state` and checks it through the VP's APIC side (`Vps::set_apic_state`),
    /// which writes it only if the registers that the call takes from the page passed their checks
    /// too, and then writes those into the VP's record and rewrites the VP's register page. The
    /// side's hold finds the VP as `r.1`, where the call takes effect, at host TSC `r.2`, which the
    /// port read. The caller releases the VP and proves the refinement. Taking them out of
    /// `set_vp_apic_state` gives the VP directory's checks and writes a query of their own, without
    /// hv-spec's state (#2367).
    #[verifier::spinoff_prover]
    fn write_apic_state(
        &mut self,
        slot: u16,
        index: u32,
        first: u64,
        changed: &[(u32, u128)],
        state: &mut Page,
        Ghost(page): Ghost<Seq<u8>>,
    ) -> (r: (Result<(), Error>, Ghost<hv_spec::state::Vp>, Ghost<u64>))
        requires
            old(self).vps.wf(),
            old(self).vps.vps(slot as nat).contains_key(index as nat),
            super::super::spec::still(old(self).vps, slot as nat, index as nat),
            stage_b(old(self).vps.vps(slot as nat)[index as nat]),
            crate::ports::spec::root_page(old(self).frames@, first as nat),
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            regs_of(changed@) == dirty(page),
            dirty_list(changed@),
        ensures
            *final(self) == (Partitions { vps: final(self).vps, ..*old(self) }),
            final(self).vps.wf(),
            final(self).vps.cpus() == old(self).vps.cpus(),
            final(self).vps.enterable() == old(self).vps.enterable(),
            final(self).vps.held() == old(self).vps.held(),
            forall|q: nat| #[trigger] final(self).vps.phase(q) == old(self).vps.phase(q),
            forall|q: nat| q != slot ==> #[trigger] final(self).vps.vps(q) == old(self).vps.vps(q),
            forall|q: nat| #[trigger] final(self).vps.metadata(q) == old(self).vps.metadata(q),
            forall|q: nat| #[trigger] final(self).vps.tsc_offset(q) == old(self).vps.tsc_offset(q),
            forall|q: nat| #[trigger] final(self).vps.msrs(q) == old(self).vps.msrs(q),
            forall|q: nat| #[trigger]
                final(self).vps.hypercall_page(q) == old(self).vps.hypercall_page(q),
            ({
                let (vp, found) = (old(self).vps.vps(slot as nat)[index as nat], r.1@);
                let words = apic_words(final(state)@);
                let t = taken::<V>(dirty(page), found);
                let regs = t.union_prefer_right(state_regs(found, words, r.2@));
                &&& found == (Vp {
                    regs: found.regs,
                    activity: found.activity,
                    events: found.events,
                    ..vp
                })
                &&& stage_b(found)
                &&& (found.activity is Shutdown) == (vp.activity is Shutdown)
                &&& vp.activity is Shutdown ==> found.regs.remove_keys(
                    hv_spec::abi::apic::vlapic_names(),
                ) == vp.regs.remove_keys(hv_spec::abi::apic::vlapic_names())
                &&& vp.activity is Shutdown ==> forall|e: Event| #[trigger]
                    vp.events.contains(e) && !hv_spec::exit::is_sipi(e) ==> found.events.contains(e)
                &&& forall|e: Event| #[trigger]
                    found.events.contains(e) ==> from_child(e, slot as nat)
                &&& old(self).vps.phase(slot as nat) == Some(hv_spec::state::Phase::Setup) ==> found
                    == vp
                &&& page_taken(t)
                &&& match r.0 {
                    Ok(()) => {
                        &&& state_valid(found, words, r.2@)
                        &&& valid_all::<V>(found.cpuid, t)
                        &&& final(self).vps.vps(slot as nat) == old(self).vps.vps(
                            slot as nat,
                        ).insert(
                            index as nat,
                            Vp {
                                regs: found.regs.union_prefer_right(
                                    hv_spec::hypercall::vp::own_regs(
                                        hv_spec::abi::apic::kept(regs),
                                    ).remove(tsc_register()),
                                ),
                                activity: found.activity,
                                events: hv_spec::abi::apic::set_irr(
                                    hv_spec::abi::latched::write(found.events, regs),
                                    regs,
                                ),
                                ..found
                            },
                        )
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& state_valid(found, words, r.2@)
                        &&& !valid_all::<V>(found.cpuid, t)
                        &&& final(self).vps.vps(slot as nat) == old(self).vps.vps(
                            slot as nat,
                        ).insert(index as nat, found)
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& !state_valid(found, words, r.2@)
                        &&& final(self).vps.vps(slot as nat) == old(self).vps.vps(
                            slot as nat,
                        ).insert(index as nat, found)
                    },
                    Err(_) => false,
                }
            }),
    {
        let ghost vps = self.vps.vps(slot as nat);
        self.vps.read_root(&self.frames, first, state);
        let words = state_words(state);
        proof {
            proofs::lemma_state_lists::<V>(changed@);
        }
        let shadow = taken_state(&self.vps, slot, index, changed, Ghost(slot as nat));
        let values_ok = regs::taken_ok(&self.vps, slot, index, changed, shadow);
        // The port writes the state only if the page's registers passed their checks too.
        let (ok, Ghost(found), tsc) = self.vps.set_apic_state(slot, index, &words, values_ok);
        let ghost t = written(regs_of(changed@), shadow, Map::empty());
        proof {
            super::super::proofs::lemma_taken_written::<V>(
                found,
                regs_of(changed@),
                shadow,
                Map::empty(),
            );
        }
        if !ok || !values_ok {
            let reason = if !ok {
                Reason::Parameter
            } else {
                Reason::RegisterValue
            };
            return (Err(Error::Invalid(reason)), Ghost(found), tsc);
        }
        let none: &[(u32, u128)] = &[];
        proof {
            assert(none@ =~= Seq::empty());
        }
        regs::write(&mut self.vps, slot, index, none, changed, shadow);
        self.vps.rewrite_page(slot, index);
        proof {
            proofs::lemma_state_written(found, words@, tsc@, t);
            assert(self.vps.vps(slot as nat) =~= vps.insert(
                index as nat,
                self.vps.vps(slot as nat)[index as nat],
            ));
        }
        (Ok(()), Ghost(found), tsc)
    }
}

} // verus!
