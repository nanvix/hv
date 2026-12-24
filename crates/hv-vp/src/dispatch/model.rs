// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's DispatchVp is the call that `super::dispatch` makes (T7): the dispatch runs a VP
//! exactly where hv-spec's `valid` allows the call, and the record with the VP's latches applied,
//! from which the run starts once it takes the VP's pending event (`spec::started`), has the VP
//! that hv-spec's DispatchVp enters, once it took the VMM's inputs (`hypercall::vp::take_inputs`)
//! and applied the VP's latches (`apply_latches`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::decode::vp::{page_regs, taken, xmm};
use hv_spec::abi::xsave::area_size;
use hv_spec::abi::{reg, reg_value};
use hv_spec::hypercall::vp::{apply_latches, latched_valid, sleeps, take_inputs};
use hv_spec::hypercall::{Call, valid};
use hv_spec::prim::{RegId, Regs, VpRef};
use hv_spec::state::{State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::processor::Processor;

use super::Seen;
use super::spec::{made, read_as, reads, refusal, spares_deliveries};
use crate::child::both_pending;
use crate::exits::MsrRules;
use crate::inputs::lemma_taken_regs;
use crate::record::proofs::{lemma_child_guest, lemma_deliverable, lemma_refused};
use crate::record::spec::{checkable, deliverable, enterable};
use crate::switch::alike::redo_wf;
use crate::switch::halt::lemma_pending_type;
use crate::vps::regs::spec::{area, interruption};

verus! {

/// A VP has a delivery to redo exactly where its pending interruption is valid (bit 0).
proof fn lemma_redo_some(redo: Option<Injection>)
    ensures
        (redo is Some) == (interruption(redo) & 1 == 1),
{
    match redo {
        None => assert(0u64 & 1 == 0) by (bit_vector),
        Some(Injection::Interrupt { vector }) => lemma_pending_type(0, vector, None, 0),
        Some(Injection::Nmi) => lemma_pending_type(2, 2, None, 0),
        Some(Injection::Exception { vector, error_code }) => lemma_pending_type(
            3,
            vector,
            error_code,
            0,
        ),
        Some(Injection::Software { vector, insn_len, exception }) => {
            let kind: u64 = if !exception {
                4
            } else if vector == 1 {
                5
            } else {
                6
            };
            lemma_pending_type(kind, vector, None, insn_len);
        },
    }
}

/// Registers `first` to `first + n - 1` are the ones that `page_regs` gives.
proof fn lemma_page_regs_names(p: Seq<u8>, first: RegId, n: nat, off: int, width: int)
    ensures
        forall|k: RegId| #[trigger]
            page_regs(p, first, n, off, width).contains_key(k) ==> first <= k < first + n,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_page_regs_names(p, first, m, off, width);
        assert(page_regs(p, first, n, off, width).dom() =~= page_regs(
            p,
            first,
            m,
            off,
            width,
        ).dom().insert(first + m));
    }
}

/// The registers that hv-spec's decode of DispatchVp takes from run page `p` for VP `vp`
/// (`abi::decode::vp::taken`), its general-purpose registers, RIP, RFLAGS, XMM registers, and
/// segments, and the interrupt state that a dirty RIP takes, are none that DispatchVp's check of
/// the deliveries reads (`spares_deliveries`).
pub proof fn lemma_page_spares(p: Seq<u8>, vp: Vp)
    ensures
        spares_deliveries(taken(p, vp)),
{
    lemma_page_regs_names(p, reg(name::RAX), 16, 8, 8);
    lemma_page_regs_names(p, reg(name::RIP), 1, 136, 8);
    lemma_page_regs_names(p, reg(name::RFLAGS), 1, 144, 8);
    lemma_page_regs_names(p, xmm(0), 6, 160, 16);
    lemma_page_regs_names(p, reg(name::ES), 6, 256, 16);
}

/// hv-spec's DispatchVp of stage A VP `v` of state `s` is the call that a dispatch on `cpu`, with
/// MSR rules `rules`, makes of the VP that it saw as `seen` (T7): it runs the VP exactly where
/// hv-spec's `valid` allows the call, and the record with the VP's latches applied, from which its
/// run starts once it takes the VP's pending event (`super::spec::started`), has the model of the
/// VP that hv-spec's DispatchVp enters, once it took the VMM's inputs (`take_inputs`), with the
/// interrupt window that they ask for: a stage A VP latches nothing, and never sleeps (`sleeps`).
///
/// It takes what the dispatch says of the record that it made (`super::spec::made`); that the
/// record that it found is checkable, with an XSAVE area that holds its components; that the
/// record with the inputs taken has a delivery to redo that reads back from its pending
/// interruption (`switch::alike::redo_wf`); that the model has the found record's VP, which is
/// idle, of a finalized child that isn't in stage B, and the platform's enterable set for the CPU
/// and the rules (`record::spec::enterable`); that the glue read the inputs as hv-spec's decode
/// does where the dispatch reads them (`super::spec::reads`, `super::spec::read_as`), the call's
/// `dirty`, `event`, `window`, and `inputs_wf`; and that `dirty` holds none of the registers that
/// the check of the deliveries reads, as hv-spec's decode's never does
/// (`super::spec::spares_deliveries`, `lemma_page_spares`). The checks of the partition, the VP,
/// and the CPU that come before the dispatch, the slot's for an idle VP, and the statuses of the
/// refusals are the glue's.
pub proof fn lemma_dispatch_a<P: Processor>(
    cpu: &P,
    rules: MsrRules,
    seen: Seen<P::Block>,
    s: State,
    v: VpRef,
    dirty: Regs,
    event: Option<nat>,
    window: bool,
    inputs_wf: bool,
)
    requires
        made(seen),
        checkable(seen.found, cpu.caps()),
        area_size(seen.found.limits.features) <= area(seen.found).len(),
        redo_wf(seen.taken.redo),
        !seen.found.apic,
        s.is_child(v.partition),
        s.has_vp(v),
        s.partitions[v.partition].phase is Finalized,
        !s.partitions[v.partition].apic,
        s.vp(v) == (Vp { window: s.vp(v).window, ..seen.found.view(s.vp(v).events) }),
        s.platform.enterable == enterable::<P>(cpu.entry_caps(), rules),
        reads(seen) ==> read_as(seen.inputs, s.vp(v), dirty, event, inputs_wf),
        spares_deliveries(dirty),
    ensures
        (refusal(cpu, seen, rules) is None) == valid(
            s,
            Call::DispatchVp { vp: v, dirty, event, window, inputs_wf },
        ),
        refusal(cpu, seen, rules) is None ==> {
            let t = apply_latches(take_inputs(s, v, dirty, event, window), v);
            &&& !sleeps(t.partitions[v.partition], t.vp(v))
            &&& t.vp(v) == (Vp { window, ..seen.latched.view(t.vp(v).events) })
        },
{
    reveal(latched_valid);
    let (found, taken) = (seen.found, seen.taken);
    let call = Call::DispatchVp { vp: v, dirty, event, window, inputs_wf };
    let events = s.vp(v).events;
    lemma_redo_some(found.redo);
    lemma_redo_some(taken.redo);
    if let Some(i) = seen.inputs {
        if super::spec::inputs_ok(seen.inputs) {
            crate::inputs::lemma_kept_idle(found, taken, cpu.caps());
            lemma_taken_regs(found, taken, i, events);
            lemma_refused(cpu, taken, events, rules);
            assert(both_pending(found) == both_pending(taken));
            let t = take_inputs(s, v, dirty, event, window);
            assert(t.vp(v).regs == taken.view(t.vp(v).events).regs);
            assert(t.vp(v) == (Vp { window, ..taken.view(t.vp(v).events) }));
        }
    }
    if !reads(seen) && !(found.block.guest().activity is Shutdown) {
        // The dispatch refused the VP for both events, before it read the inputs, and the call's
        // registers keep the VP's deliveries, which hv-spec's checks refuse too.
        lemma_child_guest(found, cpu.caps());
        lemma_deliverable(found, events);
        let r = s.vp(v).regs;
        let u = r.union_prefer_right(dirty);
        assert(reg_value(u, name::PENDING_INTERRUPTION.0 as nat) == reg_value(
            r,
            name::PENDING_INTERRUPTION.0 as nat,
        ));
        assert(reg_value(u, name::PENDING_EVENT0.0 as nat) == reg_value(
            r,
            name::PENDING_EVENT0.0 as nat,
        ));
        assert(reg_value(u, name::CR0.0 as nat) == reg_value(r, name::CR0.0 as nat));
        assert(!deliverable(u));
    }
    assert((refusal(cpu, seen, rules) is None) == valid(s, call));
}

} // verus!
