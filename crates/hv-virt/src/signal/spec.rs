// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::prim::CpuId;
use hv_spec::state::{Activity as ModelActivity, State, Vp};

use super::*;

verus! {

/// The hv-spec exit that delivering `sig` to a root VP in activity `a` is: INIT, or a SIPI to a VP
/// that waits for one. A lost SIPI is no step.
pub open spec fn model_signal(sig: ApSignal, a: Activity) -> Option<model::Exit> {
    match sig {
        ApSignal::Init => Some(model::Exit::Init),
        ApSignal::Sipi { vector } => if a is WaitForSipi {
            Some(model::Exit::Sipi { vector: vector as nat })
        } else {
            None
        },
    }
}

/// The state after the root VP that `cpu` runs takes INIT or SIPI exit `x`, as hv-spec's
/// `exit::exit` has it.
pub open spec fn signalled(s: State, cpu: CpuId, x: model::Exit) -> State {
    let v = s.running(cpu);
    match x {
        model::Exit::Init => s.with_vp(
            v,
            Vp {
                regs: model::init_state(
                    s.vp(v).regs,
                    model::root_cpuid(cpu, 1, 0).0,
                    model::root_code_attributes(s.platform.backend),
                ),
                activity: ModelActivity::WaitForSipi,
                ..s.vp(v)
            },
        ),
        model::Exit::Sipi { vector } => s.with_vp(
            v,
            Vp {
                regs: model::sipi_state(
                    s.vp(v).regs,
                    vector,
                    model::root_code_attributes(s.platform.backend),
                ),
                activity: ModelActivity::Active,
                ..s.vp(v)
            },
        ),
        _ => s,
    }
}

} // verus!
