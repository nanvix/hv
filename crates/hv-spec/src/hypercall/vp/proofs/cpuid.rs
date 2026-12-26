// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SetVpCpuid's per-entry check by the partition's stage (`cpuid_allowed_in`), apart from the VP
//! lemmas, so that only this module reveals it.
use vstd::prelude::*;

use crate::abi::has_apic_features;
use crate::hypercall::vp::{cpuid_allowed, cpuid_allowed_in};
use crate::state::CpuidKey;

verus! {

/// hv accepts `result` for `key` in a VP's table in a stage B partition, if `apic`, or a stage A
/// one, exactly when the VP port does (`cpuid_allowed`) and, in stage A, the result sets no
/// feature of hv's own local APIC.
pub proof fn lemma_cpuid_allowed_in(apic: bool, key: CpuidKey, result: (nat, nat, nat, nat))
    ensures
        cpuid_allowed_in(apic, key, result) == (cpuid_allowed(key, result) && (apic
            || !has_apic_features(key, result))),
{
    reveal(cpuid_allowed_in);
}

} // verus!
