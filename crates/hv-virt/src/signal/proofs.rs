// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::State;

use super::spec::*;
use super::*;

verus! {

/// hv's INIT and SIPI are hv-spec's: delivering `sig` to the root VP that `cpu` runs is the exit
/// step that `model_signal` names, into the activity that `ApSignal::next` gives, and a lost SIPI
/// changes nothing. INIT is a step only at a root VP other than root VP 0: at root VP 0, which
/// runs on the bootstrap processor, it resets the platform instead. The step doesn't depend on
/// `info`, since hv's ICR emulation, not a hardware exit, raises it.
pub proof fn lemma_signal(s: State, cpu: CpuId, sig: ApSignal, a: Activity, info: model::ExitInfo)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition == ROOT,
        sig is Init ==> s.running(cpu).index != 0,
        s.vp(s.running(cpu)).activity == a@,
    ensures
        match model_signal(sig, a) {
            Some(x) => {
                &&& model::exit(s, signalled(s, cpu, x), cpu, x, info)
                &&& signalled(s, cpu, x).vp(s.running(cpu)).activity == sig.next(a)@
            },
            None => sig.next(a) == a,
        },
{
}

} // verus!
