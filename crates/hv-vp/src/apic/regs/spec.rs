// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers that a stage B VP's APIC side holds, in hv-spec's terms: what GetVpRegisters
//! reads of them, as hv-spec's `hypercall::vp::read_regs` reads them of the VP's model
//! (`proofs::lemma_read`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::cr8_from_tpr;
use hv_hwspec::lapic::timer::timer_mode;
use hv_spec::state::Activity;

use super::Values;
use crate::apic::history::LocalView;

verus! {

/// Register `n` is one that a stage B VP's APIC side holds: IA32_APIC_BASE, `InitialApicId`,
/// IA32_TSC_DEADLINE, CR8, or the internal activity state.
pub open spec fn held(n: nat) -> bool {
    ||| n == name::APIC_BASE.0
    ||| n == name::INITIAL_APIC_ID.0
    ||| n == name::TSC_DEADLINE.0
    ||| n == name::CR8.0
    ||| n == name::INTERNAL_ACTIVITY_STATE.0
}

/// The internal activity state of a VP whose activity is `a` (hv-spec's `abi::apic::derived`):
/// bit 0 (startup suspend) while it waits for a SIPI, bit 1 (halt suspend) while it's halted, and
/// 0 otherwise.
pub open spec fn activity_state(a: Activity) -> int {
    match a {
        Activity::WaitForSipi => 1,
        Activity::Halted => 2,
        _ => 0,
    }
}

/// Register `n` of APIC side `l`, one that the side holds, as GetVpRegisters reads it:
/// IA32_APIC_BASE; the x2APIC ID as `InitialApicId`; the deadline as IA32_TSC_DEADLINE in
/// TSC-deadline mode, and 0 in the other modes; the TPR's class as CR8; and the internal activity
/// state (`activity_state`).
pub open spec fn read(l: LocalView, n: nat) -> int {
    if n == name::APIC_BASE.0 {
        l.base as int
    } else if n == name::INITIAL_APIC_ID.0 {
        l.apic.x2apic_id as int
    } else if n == name::TSC_DEADLINE.0 {
        if timer_mode(l.apic) == 2 {
            l.deadline as int
        } else {
            0
        }
    } else if n == name::CR8.0 {
        cr8_from_tpr(l.apic.ints.tpr) as int
    } else {
        activity_state(l.activity)
    }
}

impl Values {
    /// Register `n`'s value, for one that the APIC side holds.
    pub open spec fn value(&self, n: nat) -> int {
        if n == name::APIC_BASE.0 {
            self.apic_base as int
        } else if n == name::INITIAL_APIC_ID.0 {
            self.initial_apic_id as int
        } else if n == name::TSC_DEADLINE.0 {
            self.tsc_deadline as int
        } else if n == name::CR8.0 {
            self.cr8 as int
        } else {
            self.activity as int
        }
    }
}

} // verus!
