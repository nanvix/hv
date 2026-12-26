// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The register state that hv-vp switches in software at every world switch, beside what the
//! backend switches (docs/architecture/partitions-and-world-switch.md, "State-switch
//! obligations"; T6).
//!
//! A child reaches some registers without an exit (`spec::reachable`). Most of them are the
//! backend's to switch at every entry and exit (hv-virt's `ControlBlock::switches`): the ones that
//! the processor's transitions move, with the controls that hv enters with, and the ones that the
//! backend's own code moves around them: the general registers, CR2, the debug registers, and
//! IA32_DEBUGCTL, where the transitions leave them alone, and IA32_SPEC_CTRL, wherever the CPUs
//! have it. Where they don't, the child's accesses to it exit.
//!
//! hv-vp switches the rest (`spec::software_switched`): it loads a child's before the child's first
//! run of a dispatch, and saves them after the last. They are XCR0, the XSAVE components that a
//! child may use, and the MSRs below, which the child's MSR filter lets it access natively, or which
//! its instructions use, but not the SYSCALL MSRs and IA32_KERNEL_GS_BASE where the backend switches
//! those, as SVM's does.
//!
//! The child's other registers stay out of its reach: accesses to CR8 and to the MSRs that its
//! filter covers exit, the local APIC's among them (`proofs::lemma_apic_msrs_exit`), hv owns CR0.CD
//! and CR0.NW, so the child reads them from its shadow, and CET, PT, LBR, the PMU, PKS, and user
//! waits (WAITPKG, whose IA32_UMWAIT_CONTROL hv doesn't switch) stay hidden.
//!
//! `spec::switched` states the obligation, and `proofs::lemma_switched` proves, for either backend,
//! that every register that a child reaches is the backend's or hv-vp's to switch. Whether each of
//! them does so is a matter of its own contracts, and `held` has the words for hv-vp's.
//! `view::lemma_loaded` proves that hv's record of the VP holds, for each such register, the value
//! that hv-spec's model of the VP gives it. And `finds::run` puts these together: a child runs on
//! the registers of hv-spec's VP (T6).

#[cfg(verus_keep_ghost)]
pub mod alike;
#[cfg(verus_keep_ghost)]
pub mod answered;
#[cfg(verus_keep_ghost)]
pub mod cpuid;
#[cfg(verus_keep_ghost)]
pub mod cr_exit;
#[cfg(verus_keep_ghost)]
pub mod effected;
#[cfg(verus_keep_ghost)]
pub mod exited;
#[cfg(verus_keep_ghost)]
pub mod fast;
#[cfg(verus_keep_ghost)]
pub mod finds;
#[cfg(verus_keep_ghost)]
pub mod flushed;
#[cfg(verus_keep_ghost)]
pub mod follows;
#[cfg(verus_keep_ghost)]
pub mod forwarded;
#[cfg(verus_keep_ghost)]
pub mod halt;
#[cfg(verus_keep_ghost)]
pub mod handled;
pub mod held;
#[cfg(verus_keep_ghost)]
pub mod inject;
#[cfg(verus_keep_ghost)]
pub mod latch;
#[cfg(verus_keep_ghost)]
pub mod msr_exit;
pub mod msrs;
#[cfg(verus_keep_ghost)]
pub mod own;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod reflect_exit;
#[cfg(verus_keep_ghost)]
pub mod reflected;
#[cfg(verus_keep_ghost)]
pub mod refused;
#[cfg(verus_keep_ghost)]
pub mod returned;
#[cfg(verus_keep_ghost)]
pub mod served;
#[cfg(verus_keep_ghost)]
pub mod serving;
#[cfg(verus_keep_ghost)]
pub mod shut;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(verus_keep_ghost)]
pub mod stage_b;
#[cfg(verus_keep_ghost)]
pub mod synthetic;
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
pub mod unplanned;
#[cfg(verus_keep_ghost)]
pub mod view;
#[cfg(verus_keep_ghost)]
pub mod xsave_exit;

use vstd::prelude::*;

use hv_hypercall::page::{read_u32, read_u64};
use hv_virt::filter::FilterPolicy;
#[cfg(verus_only)]
use hv_virt::filter::spec::Filter;

use crate::record::XsaveArea;

verus! {

/// IA32_STAR: SYSCALL's segment selectors.
pub const IA32_STAR: u32 = 0xc000_0081;

/// IA32_LSTAR: SYSCALL's 64-bit entry point.
pub const IA32_LSTAR: u32 = 0xc000_0082;

/// IA32_CSTAR: SYSCALL's compatibility-mode entry point.
pub const IA32_CSTAR: u32 = 0xc000_0083;

/// IA32_FMASK: the RFLAGS bits that SYSCALL clears.
pub const IA32_FMASK: u32 = 0xc000_0084;

/// IA32_KERNEL_GS_BASE: the GS base that SWAPGS swaps in.
pub const IA32_KERNEL_GS_BASE: u32 = 0xc000_0102;

/// IA32_TSC_AUX: what RDTSCP and RDPID return.
pub const IA32_TSC_AUX: u32 = 0xc000_0103;

/// IA32_SPEC_CTRL: the speculation controls (IBRS, STIBP, SSBD, BHI_DIS_S, and the like). Where hv
/// switches it, wherever the CPUs have it (`ChildFilter::spec_ctrl`), a child writes it natively,
/// and the backend switches it at every entry and exit, for every block, so hv always runs with its
/// own value (hv-vmx: in its entry and exit stub). Elsewhere, a child's accesses to it exit, and
/// raise #GP, as on a CPU without it, where the partition's MSR policy holds it (`child::run`).
pub const IA32_SPEC_CTRL: u32 = 0x48;

/// IA32_XSS: the supervisor XSAVE components that XSAVES and XRSTORS manage. A child's accesses
/// to it exit, but its XSAVES and XRSTORS use the CPU's.
pub const IA32_XSS: u32 = 0xda0;

/// The MSRs whose values a child's instructions use without an exit, which hv switches: VMX's
/// transitions switch none of them, so hv switches them all with WRMSR, while SVM's VMLOAD and
/// VMSAVE move the first five, the SYSCALL MSRs and KernelGsBase, between the CPU and the VP's
/// VMCB, so hv copies the record's values of those through the VMCB (hv's DispatchVp glue) and
/// switches the last two with WRMSR.
pub const SWITCHED_MSRS: [u32; 7] = [
    IA32_STAR,
    IA32_LSTAR,
    IA32_CSTAR,
    IA32_FMASK,
    IA32_KERNEL_GS_BASE,
    IA32_TSC_AUX,
    IA32_XSS,
];

/// The XSAVE components that a child may enable, by bit: x87, SSE, AVX, the AVX-512 opmask,
/// ZMM_Hi256 and Hi16_ZMM, and PKRU. Its CPUID hides the others (MPX, PT, CET, AMX, and so on),
/// and hv switches these with XSAVE and XRSTOR, intersected with what the CPU supports.
pub const CHILD_XSTATE: u64 = 0x2e7;

/// Whether XSAVE area `area`, of components `e`, has a header and MXCSR that XRSTORS takes
/// (`spec::header_ok`). hv checks a VP's area after each run: the area that the run's XSAVEC wrote
/// is the one that the VP's next run loads.
pub fn area_header_ok(area: &XsaveArea, e: u64) -> (ok: bool)
    ensures
        ok == spec::header_ok(e, area@),
{
    let mut k: usize = 528;
    while k < 576
        invariant
            528 <= k <= 576,
            area@.len() == 4096,
            forall|j: int| 528 <= j < k ==> area@[j] == 0,
        decreases 576 - k,
    {
        if area[k] != 0 {
            return false;
        }
        k += 1;
    }
    read_u64(area, 520) == (e | 0x8000_0000_0000_0000) && read_u64(area, 512) & !e == 0 && read_u32(
        area,
        24,
    ) & 0xffff_0000 == 0
}

/// The children's intercept filter, which every child's control block shares: a child reads and
/// writes natively only the MSRs that VM transitions, the backend, or hv's software switch save
/// and load (`spec::reachable_msr`), other than IA32_XSS, and reads IA32_DEBUGCTL natively. Every
/// other MSR access exits, and so does every port access (`proofs::lemma_ports_exit`).
#[derive(Clone, Copy)]
pub struct ChildFilter {
    /// Whether hv switches IA32_SPEC_CTRL at every entry and exit, which it does wherever the CPUs
    /// have it (`mitigation::SpecCtrl::msr`): a child reaches it natively only then. Elsewhere,
    /// as on a nested host that lets the register work though CPUID doesn't list it, the child's
    /// accesses exit, so that no child's value stays in it for the next partition, and hv raises
    /// #GP for them where the partition's MSR policy holds the register.
    pub spec_ctrl: bool,
}

impl ChildFilter {
    /// A child accesses MSR `msr`, a write if `write`, without an exit.
    pub open spec fn native(self, msr: u32, write: bool) -> bool {
        ||| hv_hwspec::regs::always_loaded_msr(msr)
        ||| msr == hv_hwspec::regs::IA32_PAT || msr == hv_hwspec::regs::IA32_EFER
        ||| msr == IA32_SPEC_CTRL && self.spec_ctrl
        ||| spec::software_msr(msr) && msr != IA32_XSS
        ||| msr == hv_hwspec::regs::IA32_DEBUGCTL && !write
    }

    /// Some access of a child's to MSR `msr` exits, so that the partition's MSR policy decides
    /// whether hv handles it or the VMM (hv-virt's `route`): of the MSRs that a policy can hold,
    /// IA32_XSS, IA32_PRED_CMD, IA32_DEBUGCTL, for its writes, IA32_SPEC_CTRL where hv doesn't
    /// switch it, the fast paths' synthetic MSRs, and fast path 5's (`proofs::lemma_policy_exits`).
    pub open spec fn exits(self, msr: u32) -> bool {
        !self.native(msr, false) || !self.native(msr, true)
    }

    /// Whether some access of a child's to MSR `msr` exits (`exits`), which the glue's
    /// `child::Host::covered` asks of the filter that the children's bitmaps hold.
    pub fn any_exits(&self, msr: u32) -> (r: bool)
        ensures
            r == self.exits(msr),
    {
        self.msr_exits(msr, false) || self.msr_exits(msr, true)
    }
}

impl FilterPolicy for ChildFilter {
    open spec fn view(&self) -> Filter {
        let f = *self;
        Filter { msr: |msr: u32, write: bool| !f.native(msr, write), port: |port: u16| true }
    }

    fn msr_exits(&self, msr: u32, write: bool) -> (r: bool) {
        let transitions = msr == 0x174 || msr == 0x175 || msr == 0x176 || msr == 0xc000_0100 || msr
            == 0xc000_0101 || msr == 0x277 || msr == 0xc000_0080;
        let switched = msr == IA32_STAR || msr == IA32_LSTAR || msr == IA32_CSTAR || msr
            == IA32_FMASK || msr == IA32_KERNEL_GS_BASE || msr == IA32_TSC_AUX;
        !(transitions || switched || (msr == IA32_SPEC_CTRL && self.spec_ctrl) || (msr == 0x1d9
            && !write))
    }

    fn port_exits(&self, _port: u16) -> (r: bool) {
        true
    }
}

/// `f` is the children's filter (`ChildFilter`), whether hv switches IA32_SPEC_CTRL or not, as
/// the glue builds every child's block with it (`vps::blocks::Blocks::fresh`). A backend expresses
/// each MSR that the filter lets a child reach natively (`ControlBlock::msr_covered`), so its
/// filter is the policy's. Opaque, so that a record's invariant (`record::spec::child_exits`) only
/// carries it.
#[verifier::opaque]
pub open spec fn children_filter(f: Filter) -> bool {
    f == (ChildFilter { spec_ctrl: true }).view() || f == (ChildFilter { spec_ctrl: false }).view()
}

} // verus!
