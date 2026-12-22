// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that returns the CPU to the root before it planned an entry (`child::unplanned`) is
//! hv-spec's `exit::to_root` for `Exit::Yield`, hv's own return, which keeps the VP's registers
//! (T7). The run returns so for a partition that's closing (`Host::refresh`), a VP that the CPU
//! can't enter, or a stage B VP whose plan finds no APIC side, a VP that isn't active, or a latched
//! INIT or SIPI (`child::plan_b`). It then leaves the record and the run page's PIC vector as its
//! iteration found them: as the run's start, or the last exit's handling, left them. So the record
//! holds the VP as the yield leaves it: its view in stage A (`lemma_unplanned_a`), and in stage B
//! its model with that APIC side and vector (`lemma_unplanned_b`), its PIC mark included.

use vstd::prelude::*;

use hv_spec::exit::{Exit, ExitInfo as Report, exit, to_root};
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::{RunState, State, Vp};
use hv_virt::block::ControlBlock;

use crate::apic::history::LocalView;
use crate::record::Record;
use crate::switch::stage_b::side::models;

verus! {

/// A stage A VP's run that returns the CPU to the root before it planned an entry, with record
/// `rec` as its iteration found it (`child::unplanned`), from a state `s` whose VP on CPU `cpu` the
/// model holds as the record's view, whatever its run state and window request, is hv-spec's
/// `Exit::Yield`, with any report `m`: it leaves the VP as the record's view.
pub proof fn lemma_unplanned_a<B: ControlBlock>(s: State, cpu: CpuId, rec: Record<B>, m: Report)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, ..rec.view(vp.events) }
        }),
    ensures
        ({
            let v = s.running(cpu);
            &&& exit(s, to_root(s, cpu, Exit::Yield, m), cpu, Exit::Yield, m)
            &&& to_root(s, cpu, Exit::Yield, m).vp(v) == rec.view(s.vp(v).events)
        }),
{
    let v = s.running(cpu);
    let u = to_root(s, cpu, Exit::Yield, m);
    assert(u.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

/// A stage B VP's run that returns the CPU to the root before it planned an entry, with record
/// `rec` and the run page's PIC vector `pic` as its iteration found them (`child::unplanned`), from
/// a state `s` whose VP on CPU `cpu` the model holds with APIC side `l` and that vector
/// (`stage_b::side::models`), is hv-spec's `Exit::Yield`, with any report `m`: it leaves the VP as
/// the record's model with that side and vector (`Record::view_b`), whose PIC origin is the
/// record's PIC mark.
pub proof fn lemma_unplanned_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
    m: Report,
)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        models(s.vp(s.running(cpu)), rec, l, pic),
    ensures
        ({
            let v = s.running(cpu);
            &&& exit(s, to_root(s, cpu, Exit::Yield, m), cpu, Exit::Yield, m)
            &&& to_root(s, cpu, Exit::Yield, m).vp(v) == rec.view_b(l, pic)
        }),
{
    let v = s.running(cpu);
    let u = to_root(s, cpu, Exit::Yield, m);
    assert(u.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

} // verus!
