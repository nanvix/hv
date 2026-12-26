// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The features with which an Intel processor writes memory by itself, where a register of its own
//! says, and what turns them on: hv's hardware model of them (docs/TRUSTED.md, "Hardware models").
//! EPT doesn't confine these writes: they go to physical addresses, or, with PEBS, go on after a VM
//! exit, where no EPT applies. No guest of hv's can turn a feature on, but firmware may have left
//! one on, and an INIT leaves the registers as they are (SDM Vol. 3A §12.1). Then the processor
//! would go on writing where firmware told it to, in memory that's hv's, the root's, or a child's
//! by then. Only PEBS stops at an INIT (Vol. 3B §20.4.9), which the bootstrap processor doesn't get.
//!
//! The debug store's other user, BTS, needs no row: hv clears IA32_DEBUGCTL, which turns it on, on
//! each CPU as it finds out the CPU's VMX capabilities. Architectural PEBS needs none yet (SDM
//! Vol. 3B §22.10): each counter's own MSR turns it on, such as IA32_PMC_GP0_CFG_C, and
//! IA32_PEBS_ENABLE doesn't show it, but no processor of the lines that hv knows
//! ([`table`](super::table)) has it.

use vstd::prelude::*;

verus! {

/// A feature with which a processor writes memory by itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feature {
    /// Intel Processor Trace, which writes its packets at the physical addresses that
    /// IA32_RTIT_OUTPUT_BASE gives (SDM Vol. 3C §36.2).
    ProcessorTrace,
    /// The hardware feedback interface, whose table the package's processors keep at the physical
    /// address in IA32_HW_FEEDBACK_PTR (SDM Vol. 3B §17.6).
    HardwareFeedback,
    /// Processor event-based sampling, which writes its records in the debug store area, at the
    /// linear address in IA32_DS_AREA (SDM Vol. 3B §20.4.9), and which a VM exit doesn't stop.
    Pebs,
    /// Remote Action Requests, by which a processor does what another one asks, such as a flush of
    /// its TLB, and writes its answer at the physical address in MSR_RAR_ACTION_VECTOR_BASE (Intel's
    /// white paper 341431, §5.2 and §7.2).
    RemoteActionRequests,
}

/// How to tell that a processor doesn't have a feature, and what turns it on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Writer {
    pub feature: Feature,
    /// The CPUID leaf, at subleaf 0, with a bit that every processor with the feature has set. One
    /// may have the bit set and still not the feature: then it doesn't have the MSR, or reads it as
    /// 0.
    pub leaf: u32,
    /// That bit, in the leaf's EAX, EBX, ECX, or EDX.
    pub needs: [u32; 4],
    /// The MSR that turns the feature on, by any of the bits `on`.
    pub msr: u32,
    pub on: u64,
}

/// The features that firmware must have left off: Processor Trace by TraceEn, the feedback
/// interface by its enable bit, without which Intel Thread Director's bit does nothing (SDM
/// Vol. 3B §17.6.5), PEBS, which needs the debug store, by the bits of its counters, and Remote
/// Action Requests by their enable bit (SDM Vol. 4, Table 2-52, and the white paper's Table 4-1).
///
/// A processor announces the last in IA32_CORE_CAPABILITIES, which leaf 07H lists. hv doesn't look
/// at the bit there, since Intel's sources disagree on it: by the white paper (§2.1), bit 1 is set,
/// and by the SDM's table, it reads as 0 on the very processors that have the feature's MSRs.
pub const WRITERS: [Writer; 4] = [
    Writer {
        feature: Feature::ProcessorTrace,
        leaf: 7,
        needs: [0, 1 << 25, 0, 0],
        msr: 0x570,
        on: 1,
    },
    Writer {
        feature: Feature::HardwareFeedback,
        leaf: 6,
        needs: [1 << 19, 0, 0, 0],
        msr: 0x17d1,
        on: 1,
    },
    Writer { feature: Feature::Pebs, leaf: 1, needs: [0, 0, 0, 1 << 21], msr: 0x3f1, on: u64::MAX },
    Writer {
        feature: Feature::RemoteActionRequests,
        leaf: 7,
        needs: [0, 0, 0, 1 << 30],
        msr: 0xed,
        on: 1 << 31,
    },
];

} // verus!
