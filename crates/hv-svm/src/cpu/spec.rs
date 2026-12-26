// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The trampoline's switch for a run on a processor, from the processor's mitigations, and that hv
//! wrote its own IA32_SPEC_CTRL and IA32_DEBUGCTL there first; a VMRUN's permit, as far as the
//! processor's steps before the VMRUN have filled it in; and what the VMRUN then gives back.

use hv_hwspec::bits::bit;
use hv_hwspec::regs::IA32_DEBUGCTL;
use hv_hwspec::svm::caps::SvmCaps;
use hv_intrinsics::msr::Written;
use hv_intrinsics::svm::Switch;
use hv_virt::block::spec::IA32_SPEC_CTRL;
use hv_virt::flush::Refreshed;
use hv_virt::guest::spec::Guest;
use hv_virt::held::Held;
use vstd::prelude::*;

use super::{Mitigations, Permit, State, Vmrun};
use crate::asid::Assigned;

verus! {

/// Record `w` is of a write of `value` to IA32_SPEC_CTRL, if there's a value: hv's own, which the
/// processor's mitigations have (`Cpu::set_mitigations`). The trampoline counts on that write: its
/// entry leaves the MSR alone where the switch has hv's value as the guest's, since the processor
/// then holds it already, from this write or, after a run, from the exit's (docs/TRUSTED.md). It's
/// no second account of a run. What hv prepared for a run has its switch, which names the same
/// value as hv's (`Cpu::switch`, `run::Prepared::of`). That the processor still held that value as
/// the run started is the trampoline's part.
pub open spec fn wrote(w: Option<Written>, value: Option<u64>) -> bool {
    value matches Some(v) ==> (w matches Some(w) && w.msr() == IA32_SPEC_CTRL && w.value() == v)
}

/// Record `w` is of a write of 0 to IA32_DEBUGCTL, hv's own value (`enable`). A run whose switch
/// doesn't take the MSR has the guest run with it, a step's among them (`run_msrs`). That the
/// processor still holds it as the run starts is the trampoline's part, which puts it back after a
/// run that had the guest's (docs/TRUSTED.md).
pub open spec fn cleared(w: Written) -> bool {
    w.msr() == IA32_DEBUGCTL && w.value() == 0
}

impl<'a> Permit<'a> {
    /// The check that came first.
    pub open(super) spec fn check(self) -> Refreshed<'a> {
        self.check
    }

    /// The processor whose steps fill the permit in, by its index.
    pub open(super) spec fn cpu(self) -> u32 {
        self.cpu
    }

    /// The processor has taken its flush request for the VMRUN, and its pool has given it nothing
    /// since.
    pub open(super) spec fn taken(self) -> bool {
        self.taken
    }

    /// What the processor's pool gave for the VMRUN, after a take of its own.
    pub open(super) spec fn given(self) -> Option<Assigned> {
        self.given
    }

    /// The processor caches nothing under the ASID that its pool gave for the VMRUN, as that enters
    /// the guest (`asid::Pool::fresh`).
    pub open(super) spec fn fresh(self) -> bool {
        self.fresh
    }
}

impl Vmrun {
    /// The processor that made the VMRUN, by its index.
    pub open(super) spec fn cpu(self) -> u32 {
        self.cpu
    }

    /// The ASID and TLB_CONTROL that the VMRUN ran with, and the generation that they're from.
    pub open(super) spec fn with(self) -> Assigned {
        self.with
    }

    /// The code with which the VMRUN exited (EXITCODE).
    pub open(super) spec fn code(self) -> u64 {
        self.code
    }

    /// EXITINFO2 of its exit, which has the address of a page fault (§15.12.15).
    pub open(super) spec fn info2(self) -> u64 {
        self.info2
    }

    /// hv-virt's view of the block that hv composed the VMRUN from (`block::run::Prepared::taken`).
    pub open(super) spec fn guest(self) -> Guest {
        self.guest
    }

    /// What the guest found in the processor's registers as it entered, before any event that the
    /// VMRUN injects, if the VMRUN passed its checks, so that the guest ran.
    pub open(super) spec fn found(self) -> State {
        self.found
    }

    /// What the guest left in them as it exited, if the exit defines that (hv-hwspec's
    /// `svm::exit::save_defined`).
    pub open(super) spec fn left(self) -> State {
        self.left
    }

    /// What hv handed over for the VMRUN: the guest's VMCB, the general registers for the
    /// trampoline to load, and DR0 to DR3 in the processor.
    pub open(super) spec fn given(self) -> State {
        self.given
    }

    /// What hv got back after it, in the same places.
    pub open(super) spec fn taken(self) -> State {
        self.taken
    }

    /// What the processor held as the guest entered, if it ran, in the registers that hv switches
    /// itself and hv-svm leaves alone (`block::run::regs::spared`). Of the others, it tells nothing.
    pub open(super) spec fn had(self) -> Held {
        self.had
    }

    /// What the processor held in the same registers as the guest exited, if it ran.
    pub open(super) spec fn has(self) -> Held {
        self.has
    }
}

/// The processor moves a guest's IA32_SPEC_CTRL itself at VMRUN and #VMEXIT, between the CPU and
/// the VMCB's save area (2E0h), and its writes outside a guest reach only hv's copy: GuestSpecCtrl,
/// CPUID Fn8000_000A_EDX[20], which has no enable bit.
pub open spec fn moves_spec_ctrl(svm: SvmCaps) -> bool {
    bit(svm.features as u64, 20)
}

/// What the trampoline does around a run of a guest, a child's if `child`, whose IA32_SPEC_CTRL is
/// `spec_ctrl`, on a processor with mitigations `m` that moves that value itself if `moved`
/// (`Cpu::switch`): hv's IA32_SPEC_CTRL, if `m` has one, switched with the guest's for every guest,
/// or, where the processor moves the guest's, written after every exit; the other mitigations for
/// children only; and IA32_DEBUGCTL unswitched, for the guest's block to fill in.
pub open spec fn switch(m: Mitigations, moved: bool, child: bool, spec_ctrl: u64) -> Switch {
    let host = match m.spec_ctrl {
        Some(value) => value,
        None => 0,
    };
    Switch {
        guest_spec_ctrl: if moved {
            host
        } else {
            spec_ctrl
        },
        host_spec_ctrl: host,
        guest_debugctl: 0,
        verw_selector: m.verw_selector,
        spec_ctrl: m.spec_ctrl is Some,
        debugctl: false,
        clear_divider: child && m.clear_divider,
        verw: child && m.verw,
        fill_rsb: child && m.fill_rsb,
        ibpb: child && m.ibpb,
    }
}

} // verus!
