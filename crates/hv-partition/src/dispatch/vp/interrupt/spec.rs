// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! AssertVirtualInterrupt (0303h) as the table runs it, in hv-hypercall's terms
//! (`Partitions::virtual_interrupt_call`).

use hv_abi_verus::hypercall::status;
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
use hv_hypercall::handler::spec::model;
use hv_hypercall::handler::{Hold, Holds, VpCallResult};
use hv_hypercall::vmcall::spec::{scan_ran, simple_outcome};
use hv_spec::abi::decode::Inputs;
use hv_spec::abi::decode::event::virtual_interrupt;
use hv_spec::hypercall::Hypercall;
use hv_spec::prim::VpIndex;
use hv_spec::system::lock::runs_lag;
use vstd::prelude::*;

use crate::ports::interrupt::finalized;

verus! {

/// The hypercall that AssertVirtualInterrupt (0303h) with input page `page` makes: the call that
/// the page decodes to (`abi::decode::event::virtual_interrupt`), or, if it doesn't decode, an
/// invalid parameter, which a simple call reports at rep 0.
pub open spec fn asserted(page: Seq<u8>) -> Hypercall {
    match virtual_interrupt(page) {
        Some((p, q)) => Hypercall::Simple { call: q.call(p) },
        None => Hypercall::Malformed { start: 0, code: status::INVALID_PARAMETER.0 as nat },
    }
}

/// AssertVirtualInterrupt (0303h) from CPU `cpu`, with hv's copy of its input page `input`, which
/// returned `r` (as `VpCalls::vp_call` returns it) and left `output` in hv's output buffer, ran as
/// a VP call does (`hv_hypercall::handler::spec::vp_single` and `vp_scanned`), with the call that
/// `asserted` gives: in one hypercall step, with no holds, or as hv-spec's execution of the
/// finalized call, with the holds that it returned (`hv_hypercall::vmcall::spec::scan_ran`).
/// `output` starts with the call's output as hv-spec encodes it, whatever the VMCALL's other
/// inputs. It's opaque, as `vp_single` and `vp_scanned` are.
#[verifier::opaque]
pub open spec fn asserted_ran(cpu: nat, input: Seq<u8>, output: Seq<u8>, r: VpCallResult) -> bool {
    let hc = asserted(input);
    &&& {
        ||| {
            &&& r.6@.dom().is_empty()
            &&& r.5@ == r.2@ || runs_lag(r.2@, r.5@, cpu)
            &&& simple_ran(r.4@, r.5@, hc, r.0, r.3@)
        }
        ||| scan_ran(r.4@, r.5@, r.2@, cpu, hc, simple_outcome(r.0, r.3@), model(r.6@))
    }
    &&& forall|i: Inputs| #[trigger] simple_wrote(r.4@, i, hc, r.0, r.3@, output, r.1 as nat)
}

/// The VP port's holds `holds` (`ports::interrupt::finalized::Hold`), as hv-hypercall's.
pub open spec fn call_holds(holds: Map<VpIndex, finalized::Hold>) -> Holds {
    Map::new(
        holds.dom(),
        |i: VpIndex| Hold { at: holds[i].at, before: holds[i].before, after: holds[i].after },
    )
}

} // verus!
