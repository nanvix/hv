// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP calls (§4.4, §4.8), which run under the lock that serializes the partition, memory, and
//! VP calls. Each VP's record holds its state in pool frames, and the VP directory, which
//! DispatchVp reads without the lock, holds the VP's run-owner word.

use hv_mm::table::Owner;

#[cfg(verus_only)]
use super::spec::abi_properties;
use super::*;
#[cfg(verus_only)]
use crate::guest::read_through;
use crate::ports::CurrentRoot;
#[cfg(verus_only)]
use crate::ports::spec::{apic_held, apic_read, stage_b};
#[cfg(verus_only)]
use crate::ports::vps::from_child;
use crate::ports::vps::{
    ApicRegs, GUEST_OS_ID, HELD_EVENTS0, HELD_EVENTS1, HYPERCALL, INTERNAL_ACTIVITY_STATE,
    INTERRUPT_STATE, MAX_VPS, REFERENCE_TSC, RIP, Running, TSC,
};
#[cfg(verus_only)]
use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::Page;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{dirty, dirty_wf};
#[cfg(verus_only)]
use hv_spec::abi::held;
#[cfg(verus_only)]
use hv_spec::env::proofs::lemma_runs_settle_refl;
#[cfg(verus_only)]
use hv_spec::exit::keeps_page;
#[cfg(verus_only)]
use hv_spec::exit::time::{keeps_tsc_page, rate as spec_rate};
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::tsc_offset_property;
#[cfg(verus_only)]
use hv_spec::hypercall::translate;
#[cfg(verus_only)]
use hv_spec::hypercall::vp as model;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{max_vps, page_regs_valid, read_regs, tsc_register, values_valid};
use hv_spec::prim::Regs;
#[cfg(verus_only)]
use hv_spec::prim::{RegId, VpRef};
#[cfg(verus_only)]
use hv_spec::state::{Event, Vp};
#[cfg(verus_only)]
use hv_spec::system::lock::runs_settle;
#[cfg(verus_only)]
use page::dirty_name;
use page::{DIRTY_MAX, dirty_fields};
#[cfg(verus_only)]
use spec::{
    dirty_list, hold_failed, in_use, named, names_of, pairs_valid, recorded, refreshed, reg_value,
    regs_of, set_registers, settable, state_out, taken, targets_found, targets_mapped,
    targets_rooted, tsc_target_of, valid_all, written,
};

mod apic;
pub mod cpuid;
pub mod interrupt;
pub mod page;
#[cfg(verus_keep_ghost)]
mod proofs;
pub mod regs;
#[cfg(verus_keep_ghost)]
pub mod spec;
mod state;
#[cfg(test)]
mod tests;

verus! {

/// A translation's result, as hv-abi's `TranslateResult`, and the guest-physical page if it
/// succeeded.
pub type Translation = (u32, u64);

/// What TranslateGva returns: its translation or why it failed, the view after it, the state that
/// it took effect in, and the child's memory as the walk read it.
pub type TranslateRan = (
    Result<Translation, Error>,
    Ghost<State>,
    Ghost<State>,
    Ghost<Map<nat, nat>>,
);

/// The rate of a clock of `frequency` Hz that follows a TSC of `hz` Hz, as hv-spec has it
/// (`exit::time::rate`): a 64.64 fixed-point number.
fn rate(frequency: u64, hz: u64) -> (r: u64)
    ensures
        r as nat == spec_rate(frequency as nat, hz as nat),
{
    if hz == 0 {
        return 0;
    }
    const TWO_64: u128 = 0x1_0000_0000_0000_0000;
    (frequency as u128 * TWO_64 / hz as u128 % TWO_64) as u64
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// CreateVp: VP `index` of child `p`, which is in setup and has no such VP, with the run page
    /// of root frames `run_page`, which are the root's RAM, not shared, and no VP's run page. The
    /// VP's records come from the pool, so the call may fail with InsufficientMemory, and the
    /// root then deposits more and calls again. The VP keeps the root of `p`'s nested tables, which
    /// the table reads here, under the lock, for the VP's dispatches, which don't take it. hv-abi
    /// fixes the most VPs a child can have, which hv-spec's ABI module relates to `MAX_VPS`, and the
    /// decoding refuses a run page whose two frames are one. The new VP's register page shows its
    /// reset state, with no field dirty: the page is valid from CreateVp on. A stage B child's VP
    /// starts with its APIC in its power-up state, with the base and ID that hv-spec's CreateVp
    /// gives it, and with a timer that counts at the child's frequency for it.
    pub fn create_vp(&mut self, p: u64, index: u32, run_page: [u64; 2], pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
            max_vps() == MAX_VPS as nat,
            abi_properties(),
            run_page[0] != run_page[1],
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let pages = set![run_page[0] as nat, run_page[1] as nat];
                let call = Call::CreateVp { vp: v, run_page: pages };
                match r.0 {
                    Ok(()) => {
                        &&& valid(pre@, call)
                        &&& pool_moves(model::create(pre@, v, pages), r.1@)
                    },
                    Err(Error::InsufficientMemory) => valid(pre@, call) && r.1@ == pre@,
                    Err(Error::Invalid(reason)) => {
                        &&& !valid(pre@, call)
                        &&& r.1@ == pre@
                        &&& match reason {
                            Reason::Partition => !pre@.is_child(p as nat),
                            Reason::State => pre@.is_child(p as nat)
                                && pre@.partitions[p as nat].phase is Finalized,
                            Reason::VpIndex => index >= MAX_VPS,
                            Reason::InUse => (pre@.is_child(p as nat) && pre@.has_vp(v)) || exists|
                                f: Frame,
                            | #[trigger]
                                pages.contains(f) && in_use(pre@, f),
                            Reason::Access => exists|f: Frame| #[trigger]
                                pages.contains(f) && !root_ram(pre@, f),
                            _ => false,
                        }
                        &&& reason == spec::create_vp_reason(
                            pre@.is_child(p as nat),
                            pre@.partitions[p as nat].phase is Setup,
                            pre@.has_vp(v),
                            index as nat,
                            pre@.frames,
                            |f: Frame| pre@.in_run_page(f),
                            run_page[0] as nat,
                            run_page[1] as nat,
                        )
                    },
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost pages = set![run_page[0] as nat, run_page[1] as nat];
        let i = match self.slot(p) {
            Some(i) => i,
            None => return (Err(Error::Invalid(Reason::Partition)), pre),
        };
        match self.child_at(i).phase {
            Phase::Setup => {},
            Phase::Finalized => return (Err(Error::Invalid(Reason::State)), pre),
        }
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if index >= MAX_VPS {
            return (Err(Error::Invalid(Reason::VpIndex)), pre);
        }
        if self.vps.exists(i as u16, index) {
            return (Err(Error::Invalid(Reason::InUse)), pre);
        }
        proof {
            super::proofs::lemma_run_pages(*self, pre@);
        }
        if let Err(reason) = self.run_page_frame(run_page[0]) {
            proof {
                assert(pages.contains(run_page[0] as nat));
            }
            return (Err(Error::Invalid(reason)), pre);
        }
        if let Err(reason) = self.run_page_frame(run_page[1]) {
            proof {
                assert(pages.contains(run_page[1] as nat));
            }
            return (Err(Error::Invalid(reason)), pre);
        }
        proof {
            assert(model::run_page_valid(pre@, pages));
        }
        proof {
            self.lemma_root_frame(i as nat);
        }
        // The child's field alone, not `child_at`, since the token borrows it until the VP has it.
        let space = &self.children[i].as_ref().unwrap().space;
        let nested_root = CurrentRoot::of(space, &self.frames, i as u16, index);
        proof {
            // The root table lies below its space's bound, which every child's space shares, and
            // which the VP directory's nested roots may reach (the table's `wf`).
            self.child(i as nat).space.lemma_bound();
            let table = self.child(i as nat).space.root_table();
            assert((table * 4096) % 4096 == 0) by (nonlinear_arith);
        }
        let ghost before = *self;
        let apic = if self.child_at(i).apic {
            Some(rate(self.child_at(i).apic_frequency, self.tsc_hz))
        } else {
            None
        };
        match self.vps.create(&mut self.frames, i as u16, index, nested_root, run_page, apic) {
            Ok(()) => {
                self.vps.rewrite_page(i as u16, index);
                proof {
                    proofs::lemma_created(before, *self, pre@, v, pages);
                }
                (Ok(()), Ghost(State { frames: self.frames@, ..model::create(pre@, v, pages) }))
            },
            Err(_) => {
                proof {
                    proofs::lemma_kept(before, *self, pre@);
                }
                (Err(Error::InsufficientMemory), pre)
            },
        }
    }

    /// DeleteVp: VP `index` of child `p`, which is idle, goes away, and its records return to the
    /// pool; its run page is the root's alone again. The index is a fast call's 64 bits: no VP's is
    /// `MAX_VPS` or more. A VP that a dispatch runs can't be deleted: the call from CPU `me` then
    /// fails, and the lock holder's view, where every VP is idle, stays as it was, `r.1`, while
    /// the state in which the call takes effect, `r.2`, has the VP running on another CPU.
    pub fn delete_vp(&mut self, p: u64, index: u64, me: u32, pre: Ghost<State>) -> (r: (
        Result<(), Error>,
        Ghost<State>,
        Ghost<State>,
    ))
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let call = Call::DeleteVp { vp: v };
                match r.0 {
                    Ok(()) => {
                        &&& r.2@ == pre@
                        &&& valid(pre@, call)
                        &&& pool_moves(model::delete(pre@, v), r.1@)
                    },
                    Err(e) => {
                        &&& r.1@ == pre@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => r.2@ == pre@ && !pre@.is_child(
                                p as nat,
                            ),
                            Error::Invalid(Reason::VpIndex) => r.2@ == pre@ && pre@.is_child(
                                p as nat,
                            ) && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => hold_failed(
                                pre@,
                                r.2@,
                                v,
                                me as nat,
                            ),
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
            None => return (Err(Error::Invalid(Reason::Partition)), pre, pre),
        };
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if index >= MAX_VPS as u64 {
            proof {
                assert(!self.vps.vps(p as nat).contains_key(index as nat));
            }
            return (Err(Error::Invalid(Reason::VpIndex)), pre, pre);
        }
        let index = index as u32;
        if !self.vps.exists(i as u16, index) {
            return (Err(Error::Invalid(Reason::VpIndex)), pre, pre);
        }
        let ghost before = *self;
        match self.vps.delete(&mut self.frames, i as u16, index, me) {
            // The VP's token of the child's root ends here, and so do its entries.
            Ok(_) => {
                proof {
                    proofs::lemma_deleted(before, *self, pre@, v);
                }
                (Ok(()), Ghost(State { frames: self.frames@, ..model::delete(pre@, v) }), pre)
            },
            Err(Running { cpu: _cpu }) => {
                proof {
                    proofs::lemma_kept(before, *self, pre@);
                    proofs::lemma_hold_failed(before, pre@, v, _cpu as nat, me as nat);
                }
                (
                    Err(Error::Invalid(Reason::VpState)),
                    pre,
                    Ghost(model::dispatch(pre@, _cpu as nat, v, 0)),
                )
            },
        }
    }

    /// Whether hv keeps the pages of partition `p` in `pre`, which the table refines: the hypercall
    /// page, for a child whose MSR policy holds the page's MSRs (hv-spec's `exit::keeps_page`),
    /// and the reference TSC page, for one whose policy holds reference time's
    /// (`exit::time::keeps_tsc_page`). Neither for any other partition.
    pub fn page_kept(&self, p: u64, _pre: Ghost<State>) -> (r: (bool, bool))
        requires
            self.refines(_pre@),
        ensures
            r == (
                _pre@.is_child(p as nat) && keeps_page(_pre@.partitions[p as nat]),
                _pre@.is_child(p as nat) && keeps_tsc_page(_pre@.partitions[p as nat]),
            ),
    {
        match self.slot(p) {
            Some(i) => {
                proof {
                    assert(_pre@.partitions[p as nat] == self.child_view(p as nat));
                }
                (self.vps.keeps_page(i as u16), self.vps.keeps_tsc_page(i as u16))
            },
            None => (false, false),
        }
    }

    /// Whether partition `p` in `pre`, which the table refines, is a stage B child, whose VPs'
    /// APICs hv keeps (hv-spec's `decode::vp::apic_partition`). False for any other partition.
    pub fn apic_partition(&self, p: u64, _pre: Ghost<State>) -> (r: bool)
        requires
            self.refines(_pre@),
        ensures
            r == (_pre@.is_child(p as nat) && _pre@.partitions[p as nat].apic),
    {
        match self.slot(p) {
            Some(i) => {
                proof {
                    assert(_pre@.partitions[p as nat] == self.child_view(p as nat));
                }
                self.child_at(i).apic
            },
            None => false,
        }
    }

    /// GetVpRegisters: the values of registers `names` of VP `index` of child `p`, each v0's, for a
    /// stage B child IA32_APIC_BASE, `InitialApicId`, the PIC origin, or the latched INIT and SIPI,
    /// or, while hv keeps the child's hypercall page, one of the page's (`spec::named`), into
    /// `values`, in order, as the VP's register page shows them: the fields that the VMM changed
    /// there, which the call reads from its copy of the page, `page`, replace the VP's own. A page
    /// that sets a reserved dirty bit fails the call. A register that the VP's state doesn't hold
    /// reads as its reset value, the TSC as the host's plus the child's TSC offset, and the
    /// hypercall page's registers as the child's page. A stage B VP's APIC side holds
    /// IA32_APIC_BASE, `InitialApicId`, IA32_TSC_DEADLINE, CR8, the latched INIT and SIPI, and the
    /// internal activity state, which read as hv-spec derives them (`ports::spec::apic_read`); its
    /// PIC origin reads as its view holds it. The call holds a
    /// finalized child's VP while it reads; the reads take effect where the VP is as the hold and
    /// the read of its APIC side found it, `r.2`, which is also the view after, `r.1`, with output
    /// `r.3`. If a dispatch runs the VP, on a CPU other than `me`, the caller's, the call fails in a
    /// state `r.2` where the VP runs, and the view stays `pre`.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, its output, its CPU, and its ghost state")]
    pub fn get_vp_registers(
        &mut self,
        p: u64,
        index: u32,
        names: &[u32],
        page: &mut Page,
        values: &mut [u128],
        me: u32,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>, Ghost<Regs>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            tsc_register() == TSC as nat,
            names@.len() <= old(values)@.len(),
            forall|k: int|
                0 <= k < names@.len() ==> named::<V>(pre@, p as nat, #[trigger] names@[k] as nat),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            final(values)@.len() == old(values)@.len(),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let ids = names_of(names@);
                let call = Call::GetVpState { vp: v, ids, dirty: dirty(final(page)@) };
                match r.0 {
                    Ok(()) => {
                        &&& r.2@ == r.1@
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, r.1@, v)
                        &&& inv(r.1@)
                        &&& valid(r.1@, call)
                        &&& output(r.1@, call, Output::State { regs: r.3@ })
                        &&& forall|k: int|
                            #![trigger final(values)@[k]]
                            0 <= k < names@.len() ==> final(values)@[k] as int == reg_value::<V>(
                                r.3@,
                                names@[k] as nat,
                            )
                        &&& forall|k: int|
                            #![trigger final(values)@[k]]
                            0 <= k < names@.len() && names@[k] == TSC ==> final(values)@[k]
                                < 0x1_0000_0000_0000_0000
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& r.2@ == r.1@
                        &&& !dirty_wf(final(page)@)
                        &&& refreshed(pre@, r.1@, v)
                        &&& r.1@.is_child(p as nat)
                        &&& inv(r.1@)
                    },
                    Err(e) => {
                        &&& r.1@ == pre@
                        &&& final(page)@ == old(page)@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => r.2@ == pre@ && !pre@.is_child(
                                p as nat,
                            ),
                            Error::Invalid(Reason::VpIndex) => r.2@ == pre@ && pre@.is_child(
                                p as nat,
                            ) && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => hold_failed(
                                pre@,
                                r.2@,
                                v,
                                me as nat,
                            ),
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
            None => return (Err(Error::Invalid(Reason::Partition)), pre, pre, Ghost(Map::empty())),
        };
        let slot = i as u16;
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.vps.exists(slot, index) {
            return (Err(Error::Invalid(Reason::VpIndex)), pre, pre, Ghost(Map::empty()));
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
                        proofs::lemma_kept(before, *self, pre@);
                        proofs::lemma_hold_failed(before, pre@, v, _cpu as nat, me as nat);
                    }
                    let ghost lin = model::dispatch(pre@, _cpu as nat, v, 0);
                    return (
                        Err(Error::Invalid(Reason::VpState)),
                        pre,
                        Ghost(lin),
                        Ghost(Map::empty()),
                    );
                }
                true
            },
        };
        self.vps.copy_registers(slot, index, page);
        let mut fields = [(0u32, 0u128);DIRTY_MAX];
        let n = match dirty_fields(page, &mut fields) {
            Some(n) => n,
            None => {
                if held {
                    self.vps.release();
                }
                let ghost lin = pre@.with_vp(v, self.vps.vps(p as nat)[index as nat]);
                proof {
                    if held {
                        proofs::lemma_refreshed(before, *self, pre@, v);
                    } else {
                        proofs::lemma_unrefreshed(pre@, v);
                    }
                    proofs::lemma_settles(pre@, lin, v, me as nat);
                    assert(lin.partitions[p as nat] == self.child_view(p as nat));
                }
                return (
                    Err(Error::Invalid(Reason::Parameter)),
                    Ghost(lin),
                    Ghost(lin),
                    Ghost(Map::empty()),
                );
            },
        };
        let all: &[(u32, u128)] = &fields;
        let changed = &all[..n];
        let offset = self.child_at(i).tsc_offset.unwrap_or(0);
        let tsc = self.vps.tsc().wrapping_add(offset);
        let ghost found = self.vps.vps(p as nat)[index as nat];
        proof {
            assert(stage_b(before.vps.vps(p as nat)[index as nat]) == before.child(p as nat).apic);
        }
        // A stage B VP's APIC side holds the registers that it reads (`ApicRegs::holds`).
        let apic = if self.child_at(i).apic {
            Some(self.vps.get_apic(slot, index))
        } else {
            None
        };
        // A stage A VP's slot holds its pending events, which it reads as two registers.
        let events = if self.child_at(i).apic {
            None
        } else {
            Some(self.vps.held_events(slot, index))
        };
        let ghost mid = *self;
        let ghost vp = self.vps.vps(p as nat)[index as nat];
        let ghost d = regs_of(changed@);
        let page = self.vps.page_msrs(slot);
        let reference_tsc = self.vps.tsc_page_msr(slot);
        proof {
            assert(changed@ == all@.take(n as int));
        }
        let mut k: usize = 0;
        while k < names.len()
            invariant
                *self == mid,
                v == (VpRef { partition: p as nat, index: index as nat }),
                d == regs_of(changed@),
                k <= names@.len() <= values@.len(),
                values@.len() == old(values)@.len(),
                slot as nat == p as nat,
                self.vps.wf(),
                self.vps.vps(p as nat).contains_key(index as nat),
                self.vps.vps(p as nat)[index as nat] == vp,
                self.vps.phase(p as nat) == Some(hv_spec::state::Phase::Setup) || self.vps.held()
                    == Some(v),
                pre@.is_child(p as nat),
                apic is Some == pre@.partitions[p as nat].apic,
                apic is Some ==> stage_b(vp),
                apic matches Some(a) ==> forall|m: nat| #[trigger]
                    apic_held(m) ==> a.value(m) == apic_read(vp, m),
                apic is None ==> events is Some,
                events matches Some(e) ==> e.0 as int == held::registers(
                    vp.events,
                )[HELD_EVENTS0 as nat] && e.1 as int == held::registers(
                    vp.events,
                )[HELD_EVENTS1 as nat],
                forall|j: int|
                    0 <= j < names@.len() ==> named::<V>(
                        pre@,
                        p as nat,
                        #[trigger] names@[j] as nat,
                    ),
                forall|j: int|
                    #![trigger values@[j]]
                    0 <= j < k ==> values@[j] as int == if names@[j] == TSC {
                        tsc as int
                    } else if names@[j] == HYPERCALL {
                        page.1 as int
                    } else if names@[j] == GUEST_OS_ID {
                        page.0 as int
                    } else if names@[j] == REFERENCE_TSC {
                        reference_tsc as int
                    } else if names@[j] == HELD_EVENTS0 || names@[j] == HELD_EVENTS1 {
                        held::registers(vp.events)[names@[j] as nat]
                    } else if apic is Some && apic_held(names@[j] as nat) {
                        apic_read(vp, names@[j] as nat)
                    } else {
                        reg_value::<V>(vp.regs.union_prefer_right(d), names@[j] as nat)
                    },
            decreases names@.len() - k,
        {
            let name = names[k];
            let value = if name == TSC {
                tsc as u128
            } else if name == HYPERCALL {
                page.1 as u128
            } else if name == GUEST_OS_ID {
                page.0 as u128
            } else if name == REFERENCE_TSC {
                reference_tsc as u128
            } else if name == HELD_EVENTS0 || name == HELD_EVENTS1 {
                proof {
                    proofs::lemma_held_named::<V>(pre@, p as nat, name as nat);
                }
                let (low, high) = events.unwrap();
                if name == HELD_EVENTS0 {
                    low
                } else {
                    high
                }
            } else {
                match apic {
                    Some(a) if ApicRegs::holds(name) => a.get(name) as u128,
                    _ => match lookup(changed, name) {
                        Some(value) => value,
                        None => self.vps.get(slot, index, name),
                    },
                }
            };
            values[k] = value;
            k += 1;
        }
        if held {
            self.vps.release();
        }
        let ghost lin = pre@.with_vp(v, vp);
        let ghost ids = names_of(names@);
        let ghost out = state_out(lin, v, ids, d, tsc as int);
        proof {
            if apic is Some {
                assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                    index as nat,
                    vp,
                ));
                if held {
                    proofs::lemma_shut_read(pre@.vp(v), found, vp, v.partition);
                }
            }
            if held || apic is Some {
                proofs::lemma_refreshed(before, *self, pre@, v);
            } else {
                proofs::lemma_unrefreshed(pre@, v);
            }
            proofs::lemma_settles(pre@, lin, v, me as nat);
            assert(lin.vp(v) == vp);
            assert(lin.partitions[p as nat] == self.child_view(p as nat));
            assert(out.remove(tsc_register()) =~= read_regs(lin, v, ids, d).remove(tsc_register()));
            proofs::lemma_dirty_unmarked(all@, n as int);
            assert forall|k: int|
                #![trigger values@[k]]
                0 <= k < names@.len() implies values@[k] as int == reg_value::<V>(
                out,
                names@[k] as nat,
            ) by {
                proofs::lemma_names_of(names@, k);
                proofs::lemma_name_read::<V>(lin, v, ids, d, tsc as int, names@[k] as nat);
            }
        }
        (Ok(()), Ghost(lin), Ghost(lin), Ghost(out))
    }

    /// SetVpRegisters: registers of VP `index` of child `p`, a stage A one, all or none. The call
    /// sets the input's `pairs`, by name and value, where a later pair for a name replaces an
    /// earlier one, over what it takes from the VP's register page: the fields that the VMM changed
    /// there, `dirty`, and with a dirty RIP the interrupt state without its shadow, since the VMM
    /// completed the instruction that exited. Each register must be able to hold its value, and so
    /// must every pair's register, even when a later pair replaces it, and every field that the
    /// call takes from the register page, even one that a pair sets. Writing the TSC sets the
    /// child's TSC offset, which all its VPs share, so that the VP's TSC reads as the value now;
    /// writing the internal activity state makes the VP active. When it succeeds, the call
    /// rewrites the VP's register page from the VP's state, with no field dirty. The call holds a
    /// finalized child's VP while it works. It takes effect in `lin`, `r.2`, where the VP is as the
    /// hold found it, with output `r.3`: the TSC offset, if it sets one. If a dispatch runs the VP,
    /// on a CPU other than `me`, the caller's, the call fails in a state `r.2` where the VP runs,
    /// and the view stays `pre`. The caller sees that the child is a stage A one: a stage B
    /// child's VPs take `set_apic_registers`.
    pub fn set_vp_registers(
        &mut self,
        p: u64,
        index: u32,
        pairs: &[(u32, u128)],
        page: &mut Page,
        me: u32,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>, Ghost<Output>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            pre@.is_child(p as nat) ==> !pre@.partitions[p as nat].apic,
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
            settable::<V>(pairs@, Seq::empty()),
            forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin, out) = (r.1@, r.2@, r.3@);
                let call = set_registers::<V>(lin, v, regs_of(pairs@), dirty(final(page)@));
                match r.0 {
                    Ok(()) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& pairs_valid::<V>(lin.vp(v).cpuid, pairs@)
                        &&& valid_all::<V>(
                            lin.vp(v).cpuid,
                            taken::<V>(dirty(final(page)@), lin.vp(v)),
                        )
                        &&& valid(lin, call)
                        &&& output(lin, call, out)
                        &&& post == model::set_state(lin, v, call->regs, call->activity, out->value)
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& !(pairs_valid::<V>(lin.vp(v).cpuid, pairs@) && valid_all::<V>(
                            lin.vp(v).cpuid,
                            taken::<V>(dirty(final(page)@), lin.vp(v)),
                        ) && values_valid(lin.vp(v), call->regs) && page_regs_valid(
                            lin.partitions[p as nat],
                            call->regs,
                        ))
                        &&& lin.is_child(p as nat)
                        &&& lin.vp(v).run is Idle
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& !dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& lin.is_child(p as nat)
                        &&& inv(lin)
                        &&& post == lin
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
        match self.set_hold(p, index, pairs, me, pre) {
            Ok((i, held, (target, tsc_target), before, lin)) => {
                proof {
                    assert(pre@.partitions[p as nat] == before@.child_view(p as nat));
                    reveal(targets_found);
                }
                self.set_held_registers(
                    Ghost(p),
                    index,
                    i,
                    pairs,
                    page,
                    held,
                    target,
                    tsc_target,
                    Ghost(pre@),
                    before,
                    lin,
                )
            },
            Err((e, lin)) => (Err(e), pre, lin, Ghost(Output::None)),
        }
    }

    /// Find the VP for either write and hold it if its child is finalized, returning the call's
    /// linearization point (`held_at`). SetVpRegisters' pairs may move the hypercall page or the
    /// reference TSC page, whose targets are the frames that the child maps with write access at
    /// the guest pages that the pairs name (`spec::targets_found`); SetVpState passes no pairs.
    /// Both calls refuse a non-child, a missing VP, or a running VP.
    #[allow(clippy::type_complexity, reason = "what the hold found, or the failure, with ghost state")]
    fn set_hold(
        &mut self,
        p: u64,
        index: u32,
        pairs: &[(u32, u128)],
        me: u32,
        pre: Ghost<State>,
    ) -> (r: Result<
        (
            usize,
            bool,
            (Result<Option<u64>, ()>, Result<Option<u64>, ()>),
            Ghost<Self>,
            Ghost<State>,
        ),
        (Error, Ghost<State>),
    >)
        requires
            old(self).refines(pre@),
            inv(pre@),
        ensures
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                match r {
                    Ok((i, held, (target, tsc_target), before, lin)) => {
                        &&& before@ == *old(self)
                        &&& i == p
                        &&& before@.held_at(*final(self), pre@, lin@, p as nat, index as nat, held)
                        &&& runs_settle(pre@, lin@, me as nat)
                        &&& targets_found(
                            before@.frames@,
                            pre@.partitions[p as nat],
                            regs_of(pairs@),
                            target,
                            tsc_target,
                        )
                    },
                    Err((e, lin)) => {
                        &&& final(self).refines(pre@)
                        &&& crate::partition::o1::call::kept(*final(self), *old(self))
                        &&& runs_settle(pre@, lin@, me as nat)
                        &&& match e {
                            Error::Invalid(Reason::Partition) => lin@ == pre@ && !pre@.is_child(
                                p as nat,
                            ),
                            Error::Invalid(Reason::VpIndex) => lin@ == pre@ && pre@.is_child(
                                p as nat,
                            ) && !pre@.has_vp(v),
                            Error::Invalid(
                                Reason::VpState,
                            ) => pre@.partitions[p as nat].phase is Finalized && hold_failed(
                                pre@,
                                lin@,
                                v,
                                me as nat,
                            ),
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
            None => return Err((Error::Invalid(Reason::Partition), pre)),
        };
        let slot = i as u16;
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.vps.exists(slot, index) {
            return Err((Error::Invalid(Reason::VpIndex), pre));
        }
        // Where a hypercall MSR or a reference TSC MSR that the pairs set puts its page, which the
        // child's VPs share: the call writes the page there once every check passes. Only calls
        // that hold the lock that this one holds write the synthetic MSRs (`set_page_msrs`), a
        // guest's WRMSR of them included, so they stay as `page_msrs` and `tsc_page_msr` read them
        // here until then.

        let hypercall = lookup(pairs, HYPERCALL);
        let target = match hypercall {
            Some(value) if value <= u64::MAX as u128 => {
                let current = self.vps.page_msrs(slot);
                self.page_target(p, current.1, value as u64, pre)
            },
            _ => Ok(None),
        };
        let tsc_target = match lookup(pairs, REFERENCE_TSC) {
            Some(value) if value <= u64::MAX as u128 => {
                let current = self.vps.tsc_page_msr(slot);
                self.tsc_target(p, current, value as u64, pre)
            },
            _ => Ok(None),
        };
        let ghost before = *self;
        proof {
            assert(targets_mapped(pre@.partitions[p as nat], regs_of(pairs@), target, tsc_target))
                by {
                reveal(targets_mapped);
            }
            assert(targets_found(
                before.frames@,
                pre@.partitions[p as nat],
                regs_of(pairs@),
                target,
                tsc_target,
            )) by {
                reveal(targets_found);
            }
        }
        let held = match self.child_at(i).phase {
            Phase::Setup => false,
            Phase::Finalized => {
                if let Err(Running { cpu: _cpu }) = self.vps.hold(slot, index, me) {
                    proof {
                        assert forall|q: nat| #[trigger] self.vps.vps(q) == before.vps.vps(q) by {
                            if q != p {
                            }
                        }
                        proofs::lemma_kept(before, *self, pre@);
                        proofs::lemma_hold_failed(before, pre@, v, _cpu as nat, me as nat);
                    }
                    let ghost lin = model::dispatch(pre@, _cpu as nat, v, 0);
                    return Err((Error::Invalid(Reason::VpState), Ghost(lin)));
                }
                true
            },
        };
        let ghost mid = *self;
        let ghost vp = self.vps.vps(p as nat)[index as nat];
        let ghost lin = pre@.with_vp(v, vp);
        proof {
            if held {
                proofs::lemma_held(before, mid, pre@, v);
            } else {
                proofs::lemma_unrefreshed(pre@, v);
                assert(vp == pre@.vp(v));
            }
            proofs::lemma_settles(pre@, lin, v, me as nat);
        }
        Ok((i, held, (target, tsc_target), Ghost(before), Ghost(lin)))
    }

    /// What `set_vp_registers` found once it holds VP `index` of child `p`, from table `self`, now
    /// `mid`, which refines `pre`: the VP is held, with its view refreshed, if its child is
    /// finalized (`held`), as `Vps::hold` ensures, and the table is as it was otherwise; and the
    /// call takes effect in `lin`, `pre` with the VP as the table now holds it.
    spec fn held_at(
        self,
        mid: Self,
        pre: State,
        lin: State,
        p: nat,
        index: nat,
        held: bool,
    ) -> bool {
        let v = VpRef { partition: p, index };
        let (b, a) = (self.vps.vps(p), mid.vps.vps(p));
        let vp = a[index];
        &&& self.refines(pre)
        &&& inv(pre)
        &&& self.live(p)
        &&& b.contains_key(index)
        &&& self.vps.held() is None
        &&& mid == (Partitions { vps: mid.vps, ..self })
        &&& lin == pre.with_vp(v, vp)
        &&& refreshed(pre, lin, v)
        &&& inv(lin)
        &&& if held {
            &&& self.child(p).phase is Finalized
            &&& self.vps.phase(p) == Some(hv_spec::state::Phase::Finalized)
            &&& mid.vps.cpus() == self.vps.cpus()
            &&& mid.vps.enterable() == self.vps.enterable()
            &&& mid.vps.wf()
            &&& forall|q: nat| #[trigger] mid.vps.phase(q) == self.vps.phase(q)
            &&& forall|q: nat| q != p ==> #[trigger] mid.vps.vps(q) == self.vps.vps(q)
            &&& forall|q: nat| #[trigger] mid.vps.metadata(q) == self.vps.metadata(q)
            &&& forall|q: nat| #[trigger] mid.vps.tsc_offset(q) == self.vps.tsc_offset(q)
            &&& forall|q: nat| #[trigger] mid.vps.hypercall_page(q) == self.vps.hypercall_page(q)
            &&& forall|q: nat| #[trigger] mid.vps.msrs(q) == self.vps.msrs(q)
            &&& forall|q: nat, j: nat|
                (q != p || j != index) ==> #[trigger] mid.vps.parked_shut(q, j)
                    == self.vps.parked_shut(q, j)
            &&& mid.vps.held() == Some(v)
            &&& a == b.insert(index, vp)
            &&& vp == (Vp { regs: vp.regs, activity: vp.activity, events: vp.events, ..b[index] })
            &&& stage_b(vp) == stage_b(b[index])
            &&& forall|e: Event| #[trigger] vp.events.contains(e) ==> from_child(e, p)
            &&& b[index].activity is Shutdown ==> {
                &&& vp == (Vp { events: vp.events, ..b[index] })
                &&& b[index].events.subset_of(vp.events)
            }
        } else {
            &&& self.child(p).phase is Setup
            &&& self.vps.phase(p) == Some(hv_spec::state::Phase::Setup)
            &&& mid == self
            &&& lin == pre
        }
    }

    /// Lets VP `index` of child `p` go if the write holds it (`held`), once `held_at` handed it
    /// over and the write changed nothing: the table refines `lin`, where the write took effect.
    fn release_held(
        &mut self,
        Ghost(p): Ghost<u64>,
        Ghost(index): Ghost<u32>,
        held: bool,
        Ghost(pre): Ghost<State>,
        Ghost(before): Ghost<Self>,
        Ghost(lin): Ghost<State>,
    )
        requires
            before.held_at(*old(self), pre, lin, p as nat, index as nat, held),
        ensures
            final(self).refines(lin),
            crate::partition::o1::call::kept(*final(self), before),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        proof {
            proofs::lemma_register_slot(before, pre, v);
        }
        if held {
            self.vps.release();
            proof {
                proofs::lemma_refreshed(before, *self, pre, v);
            }
        } else {
            proof {
                crate::partition::o1::call::lemma_kept_refl(before);
            }
        }
    }

    /// The rest of `set_vp_registers`, which `held_at` hands over: it decodes the register page's
    /// copy, checks the registers, and writes them (`write_held_registers`), with the hypercall page
    /// at `target` and the reference TSC page at `tsc_target` if the pairs move them.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, what the hold found, and its ghost state")]
    #[verifier::spinoff_prover]
    fn set_held_registers(
        &mut self,
        Ghost(p): Ghost<u64>,
        index: u32,
        i: usize,
        pairs: &[(u32, u128)],
        page: &mut Page,
        held: bool,
        target: Result<Option<u64>, ()>,
        tsc_target: Result<Option<u64>, ()>,
        Ghost(pre): Ghost<State>,
        Ghost(before): Ghost<Self>,
        Ghost(lin): Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>, Ghost<Output>))
        requires
            before.held_at(*old(self), pre, lin, p as nat, index as nat, held),
            !before.child(p as nat).apic,
            i == p,
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
            settable::<V>(pairs@, Seq::empty()),
            forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n),
            ({
                let pr = regs_of(pairs@);
                if pr.contains_key(HYPERCALL as nat) && pr[HYPERCALL as nat] <= u64::MAX as int {
                    target is Ok == hv_spec::exit::page_mapped(
                        pre.partitions[p as nat],
                        pr[HYPERCALL as nat] as nat,
                    )
                } else {
                    target matches Ok(None)
                }
            }),
            target matches Ok(Some(f)) ==> crate::ports::spec::root_page(before.frames@, f as nat),
            tsc_target_of(pre.partitions[p as nat], regs_of(pairs@), tsc_target),
            tsc_target matches Ok(Some(f)) ==> crate::ports::spec::root_page(
                before.frames@,
                f as nat,
            ),
            targets_mapped(pre.partitions[p as nat], regs_of(pairs@), target, tsc_target),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), before),
            r.2@ == lin,
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, out) = (r.1@, r.3@);
                let call = set_registers::<V>(lin, v, regs_of(pairs@), dirty(final(page)@));
                match r.0 {
                    Ok(()) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre, lin, v)
                        &&& inv(lin)
                        &&& pairs_valid::<V>(lin.vp(v).cpuid, pairs@)
                        &&& valid_all::<V>(
                            lin.vp(v).cpuid,
                            taken::<V>(dirty(final(page)@), lin.vp(v)),
                        )
                        &&& valid(lin, call)
                        &&& output(lin, call, out)
                        &&& post == model::set_state(lin, v, call->regs, call->activity, out->value)
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre, lin, v)
                        &&& inv(lin)
                        &&& !(pairs_valid::<V>(lin.vp(v).cpuid, pairs@) && valid_all::<V>(
                            lin.vp(v).cpuid,
                            taken::<V>(dirty(final(page)@), lin.vp(v)),
                        ) && values_valid(lin.vp(v), call->regs) && page_regs_valid(
                            lin.partitions[p as nat],
                            call->regs,
                        ))
                        &&& lin.is_child(p as nat)
                        &&& lin.vp(v).run is Idle
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& !dirty_wf(final(page)@)
                        &&& refreshed(pre, lin, v)
                        &&& lin.is_child(p as nat)
                        &&& inv(lin)
                        &&& post == lin
                    },
                    Err(_) => false,
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost vp = self.vps.vps(p as nat)[index as nat];
        let slot = i as u16;
        proof {
            proofs::lemma_held_at(before, *self, pre, lin, p as nat, index as nat, held);
        }
        self.vps.copy_registers(slot, index, page);
        let mut fields: [(u32, u128); DIRTY_MAX] = blank();
        let n = match page_fields(page, &mut fields) {
            Some(n) => n,
            None => {
                self.release_held(
                    Ghost(p),
                    Ghost(index),
                    held,
                    Ghost(pre),
                    Ghost(before),
                    Ghost(lin),
                );
                return (
                    Err(Error::Invalid(Reason::Parameter)),
                    Ghost(lin),
                    Ghost(lin),
                    Ghost(Output::None),
                );
            },
        };
        let changed = fields_prefix(&fields, n, Ghost(page@));
        proof {
            proofs::lemma_dirty_lists::<V>(pairs@, changed@);
        }
        let state = rip_shadow(&self.vps, slot, index, changed);
        let ghost (d, pr) = (regs_of(changed@), regs_of(pairs@));
        let ghost call = set_registers::<V>(lin, v, pr, d);
        proof {
            assert(lin.vp(v) == vp);
            proofs::lemma_taken_written::<V>(vp, d, state, pr);
            proofs::lemma_partition_registers_written::<V>(pairs@, changed@, state);
            proofs::lemma_page_regs_valid(pre, v, vp, call->regs);
        }
        if !regs::pairs_ok(&self.vps, slot, index, pairs) || !regs::taken_ok(
            &self.vps,
            slot,
            index,
            changed,
            state,
        ) || !regs::values_ok(&self.vps, slot, index, pairs, changed, state) || target.is_err()
            || tsc_target.is_err() {
            self.release_held(Ghost(p), Ghost(index), held, Ghost(pre), Ghost(before), Ghost(lin));
            return (
                Err(Error::Invalid(Reason::RegisterValue)),
                Ghost(lin),
                Ghost(lin),
                Ghost(Output::None),
            );
        }
        proof {
            proofs::lemma_page_values(vp, call->regs);
            assert(page_regs_valid(lin.partitions[p as nat], call->regs));
        }
        let out = self.write_held_registers(
            Ghost(p),
            index,
            i,
            pairs,
            changed,
            state,
            held,
            target,
            tsc_target,
            Ghost(pre),
            Ghost(before),
            Ghost(lin),
            Ghost(call),
        );
        proof {
            proofs::lemma_set_call(lin, v, call->regs, call->activity, out@);
        }
        (
            Ok(()),
            Ghost(model::set_state(lin, v, call->regs, call->activity, out@->value)),
            Ghost(lin),
            out,
        )
    }

    /// The writes of `set_held_registers`, once its checks passed: `call`'s registers, which the
    /// input's `pairs` set over the register page's dirty fields `changed` and the interrupt state
    /// `state` that a dirty RIP takes, into VP `index` of child `p`, which `held_at` handed over,
    /// with the hypercall page at `target` and the reference TSC page at `tsc_target` if the pairs
    /// move them. It lets the VP go, and returns the call's output: the TSC offset, if it sets one.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, what the hold found, and its ghost state")]
    #[verifier::spinoff_prover]
    fn write_held_registers(
        &mut self,
        Ghost(p): Ghost<u64>,
        index: u32,
        i: usize,
        pairs: &[(u32, u128)],
        changed: &[(u32, u128)],
        state: Option<u128>,
        held: bool,
        target: Result<Option<u64>, ()>,
        tsc_target: Result<Option<u64>, ()>,
        Ghost(pre): Ghost<State>,
        Ghost(before): Ghost<Self>,
        Ghost(lin): Ghost<State>,
        Ghost(call): Ghost<hv_spec::hypercall::Call>,
    ) -> (out: Ghost<Output>)
        requires
            before.held_at(*old(self), pre, lin, p as nat, index as nat, held),
            !before.child(p as nat).apic,
            i == p,
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            settable::<V>(pairs@, changed@),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                &&& call == set_registers::<V>(lin, v, regs_of(pairs@), regs_of(changed@))
                &&& call->regs == written(regs_of(changed@), state, regs_of(pairs@))
                &&& valid_all::<V>(lin.vp(v).cpuid, call->regs)
                &&& call->regs.contains_key(HYPERCALL as nat) ==> call->regs[HYPERCALL as nat]
                    <= u64::MAX as int
                &&& call->regs.contains_key(GUEST_OS_ID as nat) ==> call->regs[GUEST_OS_ID as nat]
                    <= u64::MAX as int
                &&& call->regs.contains_key(REFERENCE_TSC as nat)
                    ==> call->regs[REFERENCE_TSC as nat] <= u64::MAX as int
            }),
            target matches Ok(Some(f)) ==> crate::ports::spec::root_page(before.frames@, f as nat),
            tsc_target matches Ok(Some(f)) ==> crate::ports::spec::root_page(
                before.frames@,
                f as nat,
            ),
            targets_mapped(pre.partitions[p as nat], regs_of(pairs@), target, tsc_target),
        ensures
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                final(self).refines(
                    model::set_state(lin, v, call->regs, call->activity, out@->value),
                )
            }),
            crate::partition::o1::call::kept(*final(self), before),
            if call->regs.contains_key(tsc_register()) {
                out@ is Value
            } else {
                out@ is None
            },
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost vp = self.vps.vps(p as nat)[index as nat];
        let slot = i as u16;
        proof {
            proofs::lemma_register_slot(before, pre, v);
            proofs::lemma_partition_registers_written::<V>(pairs@, changed@, state);
            proofs::lemma_written_unmarked::<V>(lin, v, pairs@, changed@);
            assert(!stage_b(before.vps.vps(p as nat)[index as nat]));
        }
        regs::write(&mut self.vps, slot, index, pairs, changed, state);
        proof {
            proofs::lemma_held_written::<V>(pairs@, changed@, state);
            proofs::lemma_held_values::<V>(vp, call->regs);
            proofs::lemma_unmarked(vp, recorded(call->regs));
        }
        regs::write_held(&mut self.vps, slot, index, pairs, Ghost(call->regs));
        if lookup(pairs, INTERNAL_ACTIVITY_STATE).is_some() {
            self.vps.activate(slot, index);
        }
        let ghost mut out: (Option<u64>, Output) = (None, Output::None);
        let mut offset = None;
        if let Some(value) = lookup(pairs, TSC) {
            let o = (value as u64).wrapping_sub(self.vps.tsc());
            let child = self.children[i].take().unwrap();
            self.children[i] = Some(Child { tsc_offset: Some(o), ..child });
            offset = Some(o);
            proof {
                out = (Some(o), Output::Value { value: o as int });
            }
        }
        proof {
            assert(targets_rooted(self.frames@, target, tsc_target)) by {
                reveal(targets_rooted);
            }
            proofs::lemma_targets_written::<V>(
                pre.partitions[p as nat],
                pairs@,
                changed@,
                state,
                target,
                tsc_target,
            );
        }
        let set = (
            lookup(pairs, HYPERCALL),
            lookup(pairs, GUEST_OS_ID),
            lookup(pairs, REFERENCE_TSC),
        );
        regs::write_page_regs(
            &mut self.vps,
            &self.frames,
            slot,
            set,
            target,
            tsc_target,
            offset,
            self.tsc_hz,
            Ghost(call->regs),
            Ghost(pre.partitions[p as nat]),
        );
        self.vps.rewrite_page(slot, index);
        if held {
            self.vps.release();
        }
        proof {
            assert(self.children@ =~= before.children@.update(i as int, self.children@[i as int]));
            assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                index as nat,
                self.vps.vps(p as nat)[index as nat],
            ));
            proofs::lemma_written(
                before,
                *self,
                pre,
                v,
                vp,
                call->regs,
                call->activity,
                out.0,
                out.1->value,
            );
        }
        Ghost(out.1)
    }

    /// AssertInterrupt from the VMM to VP `index` of child `p`. Stage A uses the slot's event
    /// words. In stage B setup the claimed APIC side pends an NMI (vector 2) or receives a legal
    /// fixed vector, edge-triggered. After finalization the slot's single APIC hold supplies both
    /// the receiver in `r.2` and its receipt. A fixed receipt is model output, not bytes for the VMM.
    pub fn assert_interrupt(
        &mut self,
        p: u64,
        index: u32,
        vector: u32,
        me: u32,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>, Ghost<Output>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            vector == 2 || 16 <= vector <= 255,
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let call = Call::AssertInterrupt { vp: v, vector: vector as nat, level: false };
                match r.0 {
                    Ok(()) => {
                        &&& spec::addressed_at(pre@, r.2@, v)
                        &&& valid(r.2@, call)
                        &&& output(r.2@, call, r.3@)
                        &&& r.1@ == model::assert_interrupt(r.2@, v, vector as nat, r.3@)
                    },
                    Err(e) => {
                        &&& !valid(pre@, call)
                        &&& r.1@ == pre@ && r.2@ == pre@
                        &&& r.3@ is None
                        &&& match e {
                            Error::Invalid(Reason::Partition) => !pre@.is_child(p as nat),
                            Error::Invalid(Reason::VpIndex) => pre@.is_child(p as nat)
                                && !pre@.has_vp(v),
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
            None => return (Err(Error::Invalid(Reason::Partition)), pre, pre, Ghost(Output::None)),
        };
        let slot = i as u16;
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.vps.exists(slot, index) {
            return (Err(Error::Invalid(Reason::VpIndex)), pre, pre, Ghost(Output::None));
        }
        let ghost before = *self;
        proof {
            assert(pre@.vp(v) == before.vps.vps(p as nat)[index as nat]);
            assert(stage_b(self.vps.vps(p as nat)[index as nat]) == self.child(p as nat).apic);
        }
        let Ghost(hit) = self.vps.assert(slot, index, vector, me);
        let ghost lin = pre@.with_vp(v, hit.0);
        proof {
            if hit.0 == pre@.vp(v) {
                proofs::lemma_unrefreshed(pre@, v);
            } else {
                proofs::lemma_addressed_settles(pre@, v, hit.0, me as nat);
            }
        }
        let ghost out = if pre@.partitions[p as nat].apic && vector != 2 {
            Output::Interrupt { receipt: hit.1 }
        } else {
            Output::None
        };
        let ghost post = model::assert_interrupt(lin, v, vector as nat, out);
        proof {
            let vp = self.vps.vps(p as nat)[index as nat];
            proofs::lemma_vp_changed(before, *self, pre@, v, vp);
            let direct = pre@.with_vp(v, vp);
            assert(post.partitions[v.partition].vps =~= direct.partitions[v.partition].vps);
            assert(post.partitions =~= direct.partitions);
        }
        (Ok(()), Ghost(post), Ghost(lin), Ghost(out))
    }

    /// `c` is what a dispatch kept of VP `i` of child `p`, which a triple fault shut down, in its
    /// run or before it (`Vps::Shut`).
    pub closed spec fn shut_claim(&self, p: nat, i: nat, c: V::Shut) -> bool {
        self.vps.shut_claim(p, i, c)
    }

    /// Parks VP `index` of child `p`, which a triple fault shut down, in a dispatch's run or before
    /// it (a dispatch that finds the VP shut down returns it without entering it), with what the
    /// dispatch kept of it, `c`: no dispatch takes the VP until a call revives it under the lock.
    /// hv's DispatchVp glue calls it under the lock after such a dispatch, on the dispatching CPU.
    /// Parking changes nothing in the table's view: the model's DispatchVp already took effect, so
    /// the table still refines `_pre`.
    pub fn park_shut(&mut self, p: u64, index: u32, c: V::Shut, _pre: Ghost<State>)
        requires
            old(self).refines(_pre@),
            _pre@.is_child(p as nat),
            _pre@.partitions[p as nat].phase is Finalized,
            _pre@.has_vp(VpRef { partition: p as nat, index: index as nat }),
            old(self).shut_claim(p as nat, index as nat, c),
        ensures
            final(self).refines(_pre@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
    {
        let i = match self.slot(p) {
            Some(i) => i,
            None => return,
        };
        proof {
            assert(_pre@.partitions[p as nat] == self.child_view(p as nat));
            assert(self.vps.phase(p as nat) == self.phase(p as nat));
        }
        let ghost before = *self;
        self.vps.park_shut(i as u16, index, c);
        proof {
            proofs::lemma_kept(before, *self, _pre@);
        }
    }

    /// TranslateGva: translates guest-virtual page `gva_page` as an access with the checks `flags`
    /// by VP `index` of child `p` would in the VP's state, as the VP's register page shows it: the
    /// fields that the VMM changed there, which the call reads from its copy of the page, `page`,
    /// replace the VP's own. A page that sets a reserved dirty bit fails the call. The result is
    /// the walk's, hv-abi's `TranslateResult`, and the guest-physical page if it succeeds, through
    /// the child's memory as the walk read it, `r.3`: each of its words a value that a load gave at
    /// the host address that the child's address space maps it to (`read_through`), and among them
    /// each word that the walk needed and the child can read (`translate::vp_read_all`). The walk
    /// reads the VP's guest page tables and changes nothing, so a failed walk is still a successful
    /// call. The call holds a finalized child's VP while it walks; it takes effect in `r.2`, where
    /// the VP is as the hold found it, which is also the view after, `r.1`. If a dispatch runs the
    /// VP, on a CPU other than `me`, the caller's, the call fails in a state `r.2` where the VP
    /// runs, and the view stays `pre`.
    /// The decoding refuses the reserved flags, the accessed and dirty update's among them (an
    /// owner decision).
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, its page, its CPU, and its ghost state")]
    #[verifier::spinoff_prover]
    pub fn translate_gva(
        &mut self,
        p: u64,
        index: u32,
        gva_page: u64,
        flags: u64,
        page: &mut Page,
        me: u32,
        pre: Ghost<State>,
    ) -> (r: TranslateRan)
        requires
            old(self).refines(pre@),
            inv(pre@),
            flags < 16,
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let call = Call::TranslateGva {
                    vp: v,
                    gva: gva_page as nat,
                    flags: flags as nat,
                    dirty: dirty(final(page)@),
                    memory: r.3@,
                };
                match r.0 {
                    Ok(t) => {
                        &&& r.2@ == r.1@
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, r.1@, v)
                        &&& inv(r.1@)
                        &&& valid(r.1@, call)
                        &&& output(
                            r.1@,
                            call,
                            Output::Translation { result: t.0 as nat, page: t.1 as nat },
                        )
                        &&& read_through(
                            r.1@.partitions[p as nat].aspace,
                            r.3@,
                            |a: u64, w: u64| V::gave(a, w),
                        )
                        &&& translate::vp_read_all(
                            r.1@.partitions[p as nat].aspace,
                            r.1@.vp(v),
                            gva_page as nat,
                            dirty(final(page)@),
                            r.3@,
                        )
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& r.2@ == r.1@
                        &&& !dirty_wf(final(page)@)
                        &&& refreshed(pre@, r.1@, v)
                        &&& r.1@.is_child(p as nat)
                        &&& inv(r.1@)
                    },
                    Err(e) => {
                        &&& r.1@ == pre@
                        &&& final(page)@ == old(page)@
                        &&& match e {
                            Error::Invalid(Reason::Partition) => r.2@ == pre@ && !pre@.is_child(
                                p as nat,
                            ),
                            Error::Invalid(Reason::VpIndex) => r.2@ == pre@ && pre@.is_child(
                                p as nat,
                            ) && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => hold_failed(
                                pre@,
                                r.2@,
                                v,
                                me as nat,
                            ),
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
            None => return (Err(Error::Invalid(Reason::Partition)), pre, pre, Ghost(Map::empty())),
        };
        let slot = i as u16;
        proof {
            assert(pre@.partitions[p as nat] == self.child_view(p as nat));
        }
        if !self.vps.exists(slot, index) {
            return (Err(Error::Invalid(Reason::VpIndex)), pre, pre, Ghost(Map::empty()));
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
                        proofs::lemma_kept(before, *self, pre@);
                        proofs::lemma_hold_failed(before, pre@, v, _cpu as nat, me as nat);
                    }
                    let ghost lin = model::dispatch(pre@, _cpu as nat, v, 0);
                    return (
                        Err(Error::Invalid(Reason::VpState)),
                        pre,
                        Ghost(lin),
                        Ghost(Map::empty()),
                    );
                }
                true
            },
        };
        self.vps.copy_registers(slot, index, page);
        let mut fields = [(0u32, 0u128);DIRTY_MAX];
        let n = match dirty_fields(page, &mut fields) {
            Some(n) => n,
            None => {
                if held {
                    self.vps.release();
                }
                let ghost lin = pre@.with_vp(v, self.vps.vps(p as nat)[index as nat]);
                proof {
                    if held {
                        proofs::lemma_refreshed(before, *self, pre@, v);
                    } else {
                        proofs::lemma_unrefreshed(pre@, v);
                    }
                    proofs::lemma_settles(pre@, lin, v, me as nat);
                    assert(lin.partitions[p as nat] == self.child_view(p as nat));
                }
                return (
                    Err(Error::Invalid(Reason::Parameter)),
                    Ghost(lin),
                    Ghost(lin),
                    Ghost(Map::empty()),
                );
            },
        };
        let all: &[(u32, u128)] = &fields;
        let changed = &all[..n];
        let ghost vp = self.vps.vps(p as nat)[index as nat];
        let ghost aspace = self.child(p as nat).space.view();
        proof {
            assert(slot as nat == p as nat);
        }
        let result = self.vps.translate(
            &self.child_at(i).space,
            slot,
            index,
            changed,
            gva_page,
            flags,
        );
        let ghost memory = choose|m: Map<nat, nat>| #[trigger]
            translate::vp_gva(aspace, vp, gva_page as nat, flags as nat, regs_of(changed@), m) == (
                result.0 as nat,
                result.1 as nat,
            ) && read_through(aspace, m, |a: u64, w: u64| V::gave(a, w)) && translate::vp_read_all(
                aspace,
                vp,
                gva_page as nat,
                regs_of(changed@),
                m,
            );
        if held {
            self.vps.release();
        }
        let ghost lin = pre@.with_vp(v, vp);
        proof {
            if held {
                proofs::lemma_refreshed(before, *self, pre@, v);
            } else {
                proofs::lemma_unrefreshed(pre@, v);
                assert(vp == pre@.vp(v));
            }
            assert(lin.partitions[p as nat] == self.child_view(p as nat));
            proofs::lemma_settles(pre@, lin, v, me as nat);
            assert(changed@ == all@.take(n as int));
            assert(lin.vp(v) == vp);
        }
        (Ok(result), Ghost(lin), Ghost(lin), Ghost(memory))
    }

    /// Whether root frame `frame` can be in a new VP's run page: the root's RAM, not shared, and no
    /// VP's run page.
    fn run_page_frame(&self, frame: u64) -> (r: Result<(), Reason>)
        requires
            self.wf(),
        ensures
            ({
                let f = frame as nat;
                let frames = self.frames@;
                let run_page = exists|p: nat, i: nat|
                    #![trigger self.vps.vps(p)[i].run_page.contains(f)]
                    self.vps.vps(p).contains_key(i) && self.vps.vps(p)[i].run_page.contains(f);
                match r {
                    Ok(()) => frames.contains_key(f) && frames[f] is Root && !run_page,
                    Err(Reason::InUse) => frames.contains_key(f) && (frames[f] is Shared || (
                    frames[f] is Root && run_page)),
                    Err(Reason::Access) => !(frames.contains_key(f) && (frames[f] is Root
                        || frames[f] is Shared)),
                    Err(_) => false,
                }
            }),
    {
        let table = self.frames.table();
        if frame >= table.frames() {
            return Err(Reason::Access);
        }
        match table.owner(frame) {
            Owner::Root => {},
            Owner::Shared { .. } => return Err(Reason::InUse),
            _ => return Err(Reason::Access),
        }
        if self.vps.in_run_page(frame) {
            return Err(Reason::InUse);
        }
        Ok(())
    }
}

/// The value of register `name` in `pairs`, by name and value, if a pair names it: the last such
/// pair's.
fn lookup(pairs: &[(u32, u128)], name: u32) -> (r: Option<u128>)
    ensures
        match r {
            Some(value) => regs_of(pairs@).contains_key(name as nat) && regs_of(pairs@)[name as nat]
                == value as int,
            None => !regs_of(pairs@).contains_key(name as nat),
        },
{
    let mut k = pairs.len();
    while k > 0
        invariant
            k <= pairs@.len(),
            forall|j: int| #![trigger pairs@[j]] k <= j < pairs@.len() ==> pairs@[j].0 != name,
        decreases k,
    {
        k -= 1;
        if pairs[k].0 == name {
            proof {
                proofs::lemma_regs_of_last(pairs@, k as int, name as nat);
            }
            return Some(pairs[k].1);
        }
    }
    proof {
        proofs::lemma_regs_of_absent(pairs@, name as nat);
    }
    None
}

/// The interrupt state that a dirty RIP among the register page's fields `changed` takes for VP
/// `i` of child `p`, which is still: the VP's, with its STI/MOV SS shadow clear, as
/// `spec::written` writes it; `None` if RIP isn't dirty. Its own query keeps what `lookup` and
/// `Vps::get` state out of the calls' queries.
fn rip_shadow<V: Vps>(vps: &V, p: u16, i: u32, changed: &[(u32, u128)]) -> (r: Option<u128>)
    requires
        vps.wf(),
        vps.vps(p as nat).contains_key(i as nat),
        spec::still(*vps, p as nat, i as nat),
        V::known(INTERRUPT_STATE as nat),
    ensures
        r is Some == regs_of(changed@).contains_key(RIP as nat),
        r matches Some(value) ==> value as int == spec::without_shadow(
            reg_value::<V>(vps.vps(p as nat)[i as nat].regs, INTERRUPT_STATE as nat),
        ),
{
    match lookup(changed, RIP) {
        Some(_) => {
            let value = vps.get(p, i, INTERRUPT_STATE);
            Some(value - value % 2)
        },
        None => None,
    }
}

/// What `page_fields` wrote into `fields` of register page `page`, its first `n`: the page's dirty
/// fields, which name distinct registers. The VP calls state what the array holds through its
/// value, as `page_fields` gives it, rather than through the view of a slice of it, which a call's
/// own query would have to relate to the array after `dirty_fields` wrote it, at much cost. The
/// fact stays opaque in the calls, whose queries would otherwise unfold the prefix of the array.
#[verifier::opaque]
spec fn fields_out(fields: [(u32, u128); DIRTY_MAX], n: int, page: Seq<u8>) -> bool {
    &&& 0 <= n <= DIRTY_MAX
    &&& regs_of(fields@.take(n)) == dirty(page)
    &&& forall|k: int| 0 <= k < n ==> dirty_name(#[trigger] fields@[k].0 as nat)
    &&& forall|a: int, b: int|
        #![trigger fields@[a], fields@[b]]
        0 <= a < b < n ==> fields@[a].0 != fields@[b].0
}

/// `page::dirty_fields`, with what it wrote as one fact (`fields_out`).
fn page_fields(page: &Page, fields: &mut [(u32, u128); DIRTY_MAX]) -> (r: Option<usize>)
    ensures
        r is Some == dirty_wf(page@),
        r matches Some(n) ==> fields_out(*final(fields), n as int, page@),
{
    let r = dirty_fields(page, fields);
    proof {
        reveal(fields_out);
    }
    r
}

/// The register page's dirty fields that `page_fields` wrote into `fields`, its first `n`.
fn fields_prefix(fields: &[(u32, u128); DIRTY_MAX], n: usize, Ghost(page): Ghost<Seq<u8>>) -> (r:
    &[(u32, u128)])
    requires
        fields_out(*fields, n as int, page),
    ensures
        regs_of(r@) == dirty(page),
        dirty_list(r@),
{
    proof {
        reveal(fields_out);
    }
    let all: &[(u32, u128)] = fields;
    vstd::slice::slice_subrange(all, 0, n)
}

/// An array of `N` pairs, by name and value, for a call to fill before it reads them. A call's own
/// query then carries nothing of the array's first contents.
fn blank<const N: usize>() -> [(u32, u128); N] {
    [(0u32, 0u128);N]
}

} // verus!
