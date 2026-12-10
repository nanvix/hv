// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! GetVpState and SetVpState of a stage B VP's `APIC` state (docs/abi.md, "The `APIC` state
//! type"): TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords, little-endian, in the root's pages
//! that the call lists, from the start of the first. The VP's APIC side holds the state, which the
//! calls reach through the VP port, each in one hold of the side's lock. They hold a finalized
//! child's VP while they work: a VP of a child in setup has no such call until S14 (#2049).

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
    /// `abi::apic::state::state_of`) into the root's `count` pages, the first of which is root
    /// frame `first`: what `get_vp_state` returns of the XSAVE state, with the `APIC` state's size,
    /// 176 bytes. The call holds the VP, a finalized child's, while it reads the state through the
    /// VP port (`Vps::get_apic_state`), which refreshes the view of the VP's APIC registers, its
    /// activity, and its pending events from its APIC side: the call takes effect where that read
    /// found the VP, `r.3`, which is also the view after, `r.2`, or, if a check fails before it,
    /// where the hold found it. If a dispatch runs the VP, on a CPU other than `me`, the caller's,
    /// the call fails in a state `r.3` where the VP runs, and the view stays `pre`. A VP of a child
    /// in setup has no such call until S14 (#2049): the call refuses it (`Reason::State`) and
    /// changes nothing.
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
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& valid(lin, call)
                        &&& output(lin, call, Output::State { regs: r.4@ })
                        &&& r.1 as nat == apic_state_size()
                        &&& count * PAGE_SIZE >= r.1
                        &&& r.5@ == dwords(state_of(lin.vp(v)))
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
                            Error::Invalid(Reason::State) => lin == pre@
                                && pre@.partitions[p as nat].phase is Setup,
                            _ => false,
                        }
                    },
                }
            }),
    {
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
        if !held {
            proof {
                crate::partition::o1::call::lemma_kept_refl(before);
            }
            return (
                Err(Error::Invalid(Reason::State)),
                0,
                pre,
                pre,
                Ghost(Map::empty()),
                Ghost(Seq::empty()),
            );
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
        self.vps.release();
        let ghost lin = pre@.with_vp(v, found);
        proof {
            assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(index as nat, found));
            super::super::proofs::lemma_shut_read(pre@.vp(v), mid, found);
            super::super::proofs::lemma_refreshed(before, *self, pre@, v);
            super::super::proofs::lemma_settles(pre@, lin, v, me as nat);
            proofs::lemma_state_out(lin, v, dirty(page@));
            assert(lin.vp(v) == found);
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
    /// no field dirty. The call holds the VP, a finalized child's, while it works. It checks the
    /// state, and writes it once the page's registers passed their checks too, through the VP port
    /// (`Vps::set_apic_state`), in one hold of the side's lock: it takes effect where that hold
    /// found the VP, `r.2`, or, if a check fails before it, where the call's hold found it. If a
    /// dispatch runs the VP, on a CPU other than `me`, the caller's, the call fails in a state `r.2`
    /// where the VP runs, and the view stays `pre`. A VP of a child in setup has no such call
    /// until S14 (#2049): the call refuses it (`Reason::State`) and changes nothing.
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
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>))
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
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin) = (r.1@, r.2@);
                let vp = lin.vp(v);
                let words = apic_words(final(state)@);
                let t = taken::<V>(dirty(final(page)@), vp);
                let regs = t.union_prefer_right(state_regs(vp, words));
                let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
                match r.0 {
                    Ok(()) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& count * PAGE_SIZE >= apic_state_size()
                        &&& state_valid(vp, words)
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
                        &&& state_valid(vp, words)
                        &&& !valid_all::<V>(vp.cpuid, t)
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& idle_child_vp(lin, v)
                        &&& count * PAGE_SIZE >= apic_state_size()
                        &&& !dirty_wf(final(page)@) || !state_valid(vp, words)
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
                            Error::Invalid(Reason::State) => lin == pre@
                                && pre@.partitions[p as nat].phase is Setup,
                            _ => false,
                        }
                    },
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let (i, held, _, Ghost(before), Ghost(lin)) = match self.set_hold(p, index, &[], me, pre) {
            Ok(found) => found,
            Err((e, at)) => return (Err(e), pre, at),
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
        if !held {
            proof {
                crate::partition::o1::call::lemma_kept_refl(before);
            }
            return (Err(Error::Invalid(Reason::State)), pre, pre);
        }
        let ghost mid = self.vps.vps(p as nat)[index as nat];
        // The state fits a page.
        if count == 0 {
            self.release_held(Ghost(p), Ghost(index), held, pre, Ghost(before), Ghost(lin));
            return (Err(Error::Invalid(Reason::Buffer)), Ghost(lin), Ghost(lin));
        }
        self.vps.copy_registers(slot, index, page);
        let mut fields: [(u32, u128); DIRTY_MAX] = blank();
        let n = match apic_fields(page, &mut fields) {
            Some(n) => n,
            None => {
                self.release_held(Ghost(p), Ghost(index), held, pre, Ghost(before), Ghost(lin));
                return (Err(Error::Invalid(Reason::Parameter)), Ghost(lin), Ghost(lin));
            },
        };
        let changed = fields_prefix(&fields, n, Ghost(page@));
        self.vps.read_root(&self.frames, first, state);
        let words = state_words(state);
        proof {
            proofs::lemma_state_lists::<V>(changed@);
        }
        let shadow = taken_state(&self.vps, slot, index, changed, Ghost(p as nat));
        let values_ok = regs::taken_ok(&self.vps, slot, index, changed, shadow);
        // The port writes the state only if the page's registers passed their checks too.
        let (ok, Ghost(found)) = self.vps.set_apic_state(slot, index, &words, values_ok);
        let ghost lin = pre@.with_vp(v, found);
        let ghost t = written(regs_of(changed@), shadow, Map::empty());
        proof {
            super::proofs::lemma_found(pre@, v, mid, found);
            super::super::proofs::lemma_shut_read(pre@.vp(v), mid, found);
            super::super::proofs::lemma_settles(pre@, lin, v, me as nat);
            super::super::proofs::lemma_taken_written::<V>(
                found,
                regs_of(changed@),
                shadow,
                Map::empty(),
            );
        }
        if !ok || !values_ok {
            self.vps.release();
            proof {
                assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                    index as nat,
                    found,
                ));
                super::super::proofs::lemma_refreshed(before, *self, pre@, v);
            }
            let reason = if !ok {
                Reason::Parameter
            } else {
                Reason::RegisterValue
            };
            return (Err(Error::Invalid(reason)), Ghost(lin), Ghost(lin));
        }
        let none: &[(u32, u128)] = &[];
        proof {
            assert(none@ =~= Seq::empty());
        }
        regs::write(&mut self.vps, slot, index, none, changed, shadow);
        self.vps.rewrite_page(slot, index);
        self.vps.release();
        let ghost regs = t.union_prefer_right(state_regs(found, words@));
        proof {
            proofs::lemma_state_set(lin, v, words@, t);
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
        (Ok(()), Ghost(model::set_state(lin, v, regs, found.activity, 0)), Ghost(lin))
    }
}

} // verus!
