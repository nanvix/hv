// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's HLT, which hv completes and then decides on as for a halted VP
//! (`child::halt_exit`), is hv-spec's `Exit::StageBHlt` (T7). Before it completes the HLT, hv
//! keeps the delivery that the exit cut short, or else the held one, as its delivery to redo
//! (`child::keep`), and hv-spec saves the cut-short one as the VP's pending interruption
//! (`exit::saved`), so the VP may run to the exit with the registers that this record holds
//! (`switch::exited::lemma_held_saved`). hv's completion is then `exit::saved`'s too
//! (`hlt::lemma_hlt_saved`), so the record that hv decides from holds the model's halted VP
//! (`exit::hlt_vp`), and hv's decision is the model's (`hlt::lemma_hlt_decision`). The model's
//! step then leaves the VP as that record's model: active on its CPU if it wakes, and otherwise
//! idle, with no window request, as the run returns it (`lemma_halted_b`). The decision's hold
//! may first expire the VP's timer, hv-spec's step of its own (`expire`), which leaves the APIC
//! side that the decision reads.

use vstd::prelude::*;

use hv_hwspec::lapic::mode::apic_wf;
use hv_spec::exit::{self as model, Halt};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{Activity, RunState, State, Vp};
use hv_virt::block::ControlBlock;

use crate::apic::halt::spec::decision;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::child::{Halting, Handled, concluded};
use crate::record::Record;
use crate::record::spec::child_guest;
use crate::switch::exited::{lemma_held_saved, reports};
use crate::switch::halt::{model_halt, waiting};
use crate::switch::stage_b::side::models;

use super::hlt::{lemma_hlt_decision, lemma_hlt_saved};

verus! {

/// A stage B VP's HLT, which hv completed as `halting` says (`child::Halting::ok`), from a state `s`
/// whose VP on CPU `cpu` the model holds as the record that hv completed the HLT from, with APIC
/// side `apic` and the PIC's vector `pic` in its run page (`side::models`), whatever its run state
/// and window request, from a record with the guest that hv keeps a ready block's, whose
/// IA32_DEBUGCTL is 0 (`record::spec::child_guest`), as the run states (`child::halting`), is
/// hv-spec's `Exit::StageBHlt` for hv's decision `d`, where the backend reports the exit as
/// `halting.report()`: the decision is the model's for the VP that the HLT halts (`exit::hlt_vp`),
/// which is the completed record's model, halted, and the step leaves the VP as that model, active
/// on its CPU if it wakes, and otherwise idle, with no window request.
pub proof fn lemma_halted_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    halting: Halting<B>,
    apic: LocalView,
    pic: Option<u8>,
    d: Halt,
)
    requires
        halting.ok(),
        reports(halting.info, halting.report()),
        child_guest(halting.ran),
        s.running(cpu).partition != ROOT,
        models(s.vp(s.running(cpu)), halting.kept(), apic, pic),
        tied_view(apic),
        apic_wf(apic.apic),
        pic matches Some(v) ==> 16 <= v,
        d == model_halt(
            decision(
                Activity::Halted,
                apic,
                waiting(halting.rec, s.vp(s.running(cpu)).window),
                pic,
            ),
        ),
    ensures
        ({
            let vp = s.vp(s.running(cpu));
            model::hlt_vp(s, cpu, halting.report()) == Vp {
                activity: Activity::Halted,
                run: vp.run,
                window: vp.window,
                ..halting.rec.view_b(apic, pic)
            }
        }),
        d == model::halt_decision(model::hlt_vp(s, cpu, halting.report())),
        ({
            let v = s.running(cpu);
            let (vp, h) = (s.vp(v), halting.rec.view_b(apic, pic));
            model::after_halt(s, cpu, d, halting.report()).vp(v) == if d is Wake {
                Vp { activity: Activity::Active, run: vp.run, window: vp.window, ..h }
            } else {
                Vp { activity: Activity::Halted, run: RunState::Idle, window: false, ..h }
            }
        }),
{
    let (kept, len, m) = (halting.kept(), halting.info.insn_len, halting.report());
    lemma_held_saved(kept, halting.info, halting.held, m);
    lemma_hlt_saved(kept, halting.rec, len, apic, pic, m);
    lemma_hlt_decision(s, cpu, kept, halting.rec, len, apic, pic, m);
}

/// The end of a stage B VP's HLT, which hv completed and decided on as `lemma_halted_b` has it, leaves the
/// VP with record `rec` (`child::steps::finished`), which holds it as hv-spec's `Exit::StageBHlt` leaves it,
/// too: it's the completed one but for the PIC's mark. So `lemma_halted_b` holds with `rec`, from a state
/// whose VP ran to the exit with that mark as its PIC origin. hv-spec's `Run` lets a VP's registers be any,
/// and the lemmas on forwarded exits take the mark so, too (`switch::exited::lemma_exited_b`).
pub proof fn lemma_finished_hlt_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    halting: Halting<B>,
    rec: Record<B>,
    apic: LocalView,
    pic: Option<u8>,
    d: Halt,
)
    requires
        halting.ok(),
        concluded(
            halting.rec,
            Record { redo_pic: halting.rec.redo_pic, ..rec },
            halting.info,
            halting.held,
            Handled::Done,
        ),
        reports(halting.info, halting.report()),
        child_guest(halting.ran),
        s.running(cpu).partition != ROOT,
        models(
            s.vp(s.running(cpu)),
            Record { redo_pic: rec.redo_pic, ..halting.kept() },
            apic,
            pic,
        ),
        tied_view(apic),
        apic_wf(apic.apic),
        pic matches Some(v) ==> 16 <= v,
        d == model_halt(
            decision(
                Activity::Halted,
                apic,
                waiting(halting.rec, s.vp(s.running(cpu)).window),
                pic,
            ),
        ),
    ensures
        d == model::halt_decision(model::hlt_vp(s, cpu, halting.report())),
        ({
            let v = s.running(cpu);
            let (vp, h) = (s.vp(v), rec.view_b(apic, pic));
            model::after_halt(s, cpu, d, halting.report()).vp(v) == if d is Wake {
                Vp { activity: Activity::Active, run: vp.run, window: vp.window, ..h }
            } else {
                Vp { activity: Activity::Halted, run: RunState::Idle, window: false, ..h }
            }
        }),
{
    reveal(concluded);
    let ran = Record { redo_pic: rec.redo_pic, ..halting.ran };
    let marked = Halting { ran, rec, ..halting };
    assert(marked.kept() == Record { redo_pic: rec.redo_pic, ..halting.kept() });
    assert(rec == Record { block: rec.block, ..marked.kept() });
    lemma_halted_b(s, cpu, marked, apic, pic, d);
}

} // verus!
