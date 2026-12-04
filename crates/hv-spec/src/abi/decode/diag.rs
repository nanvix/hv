// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The diagnostics calls' inputs (class 5).
use vstd::prelude::*;

use hv_abi_verus::diag::call_code::*;
use hv_abi_verus::diag::stats_scope;

use super::*;
use crate::hypercall::StatsScope;

verus! {

/// The form of diagnostics call `code`, or `None` if no diagnostics call has that code.
pub open spec fn form(code: nat) -> Option<Form> {
    if code == value(LOG_READ) || code == value(STATS) {
        Some(Form::Simple { output: true })
    } else {
        None
    }
}

/// The diagnostics call that the well-formed VMCALL with inputs `i` makes. A `STATS` scope takes
/// the partition and the VP that it names, and zero for the others.
pub open spec fn decode(i: Inputs) -> Hypercall {
    let p = i.page;
    let partition = le_u64(p, 0) as nat;
    let index = le_u32(p, 8) as nat;
    let scope = le_u32(p, 12);
    if code(i.rcx) == value(LOG_READ) {
        simple(Call::LogRead { position: le_u64(p, 0) as nat })
    } else if scope == stats_scope::HV.0 && partition == 0 && index == 0 {
        simple(Call::Stats { scope: StatsScope::Hv })
    } else if scope == stats_scope::PARTITION.0 && index == 0 {
        simple(Call::Stats { scope: StatsScope::Partition { partition } })
    } else if scope == stats_scope::VP.0 {
        simple(Call::Stats { scope: StatsScope::Vp { vp: VpRef { partition, index } } })
    } else if scope == stats_scope::EXITS.0 && partition == 0 && index == 0 {
        simple(Call::Stats { scope: StatsScope::Exits })
    } else if scope == stats_scope::FRAMES.0 && partition == 0 && index == 0 {
        simple(Call::Stats { scope: StatsScope::Frames })
    } else {
        invalid(i)
    }
}

} // verus!

const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::diag::{LogReadInput, StatsInput};

    assert!(size_of::<LogReadInput>() == 8);
    assert!(offset_of!(StatsInput, vp) == 8 && offset_of!(StatsInput, scope) == 12);
};
