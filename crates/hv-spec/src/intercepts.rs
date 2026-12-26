// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's intercepts (§4.3, docs/architecture/root-partition.md#intercepts), and what T3
//! needs of them.
//!
//! The root runs natively wherever hv doesn't intercept it. T3's first two parts confine what it
//! reaches through its address space and its devices' domains; its intercepts keep it from
//! reaching past them through the processor and the platform. Natively, the root could move its
//! APIC's registers, change memory types, use the VMX, SMX, or SVM state that hv owns, point the
//! processor at memory that its address space doesn't confine, change how memory decodes, load
//! microcode under hv, start a processor that hv keeps with an INIT or a SIPI, discard hv's dirty
//! cache lines, reprogram an IOMMU that is a PCI function through its configuration space, or put
//! the platform to sleep, from which it would resume without hv. `confines` says that hv
//! intercepts each of these, and that its answer keeps the root inside, for the virtualization
//! extension that hv's backend drives (`state::Backend`). hv sets the intercepts at boot, and no
//! step changes them (`Platform::root_intercepts`).
//!
//! PCONFIG stays outside the intercepts: it raises #UD, since hv's backend never enables it. ENCLS
//! stays outside them too where the processor doesn't let hv intercept it: it runs natively there,
//! as in v0 (an owner decision; the root's CPUID hides SGX). Where the processor allows "enable
//! ENCLS exiting", hv's VMCSs for the root set it with an all-ones ENCLS-exiting bitmap, so every
//! leaf exits, and hv raises #UD, as it does for the VMX instructions (`RootIntercepts::vmx`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod spec;

#[cfg(verus_keep_ghost)]
pub use spec::*;

verus! {

/// What hv does with one kind of the root's MSR accesses: its reads, or its writes.
pub enum MsrHandling {
    /// The access runs natively: it doesn't exit.
    Native,
    /// hv completes the access without writing the MSR: it raises #GP, returns a value that it
    /// computes, or drops the write, or accepts one that changes nothing.
    Contained,
    /// hv writes the root's value, to the MSR or to the copy of it that VM entry loads, if the
    /// value sets none of the bits in `forbidden`, and raises #GP otherwise.
    Checked { forbidden: u64 },
    /// hv writes the root's value to the MSR if it keeps the bits in `mask` as they are, and
    /// raises #GP otherwise.
    Pinned { mask: u64 },
    /// The MTRRs: the root's shadow MTRRs answer, and a write changes the memory types of the
    /// root's address space, never the MTRRs.
    Shadowed,
    /// The x2APIC ICR: hv emulates the root's writes, and the IPIs that it sends for them meet
    /// `ipi_confined`.
    Ipi,
}

/// What hv does with one of the root's instructions that always exit.
pub enum Answer {
    /// The instruction raises #UD, as on a processor without the feature.
    Ud,
    /// hv executes WBINVD in its place, which writes dirty cache lines back before it invalidates
    /// them.
    Wbinvd,
}

/// A PM1 control register in I/O space (ACPI 6.5 §4.8.3.2.1): its first port and its length, and
/// the sleep type (SLP_TYP) of S5, soft-off, the only sleep state that hv lets the root enter
/// through it, or `None` if the DSDT gives none.
pub struct Pm1 {
    pub port: nat,
    pub len: nat,
    pub s5: Option<nat>,
}

/// An SMI command port, and the value whose write to it asks the firmware to enter S4
/// (S4BIOS_REQ, ACPI 6.5 §5.2.9).
pub struct Smi {
    pub port: nat,
    pub s4bios: nat,
}

/// The root's intercepts, and the platform's sleep controls that they police.
pub struct RootIntercepts {
    /// MSR ranges `first..=last`, each with what hv does with the reads and the writes of its
    /// MSRs. The first range that holds an MSR decides (`RootIntercepts::msr`).
    pub msrs: Seq<(nat, nat, MsrHandling, MsrHandling)>,
    /// What hv does with both kinds of access to an MSR outside every range.
    pub msr_default: MsrHandling,
    /// The CR4 bits that the root can't set: a write that sets one exits, and hv raises #GP.
    pub cr4_owned: u64,
    /// The CR0 bits that the processor's CR0 never has while the root runs: a MOV to CR0 that
    /// changes one exits, and the read shadow keeps the root's own values.
    pub cr0_clear: u64,
    /// The EFER bits that the root can't change on the processor: the root reads and writes its
    /// own copy of them, and the processor's EFER keeps hv's.
    pub efer_owned: u64,
    /// What hv does with the VMX instructions other than VMCALL, the hypercall, and with ENCLS
    /// where hv's VMCSs for the root intercept it.
    pub vmx: Answer,
    pub getsec: Answer,
    /// What hv does with the SVM instructions other than VMMCALL, the hypercall on SVM: VMRUN,
    /// VMLOAD, VMSAVE, STGI, CLGI, SKINIT, and INVLPGA, and with INVLPGB, which every VMCB
    /// intercepts on a processor that has it, since only some processors let a VMCB disable it.
    pub svm: Answer,
    pub invd: Answer,
    /// The PM1 control registers, whose ports exit (`policed`): hv drops the writes that request
    /// a sleep state other than S5 (`refused`).
    pub pm1: Seq<Pm1>,
    /// The PM1 control registers are the platform's only sleep registers, which hv assumes. Of those
    /// that the FADT names, it refuses to start on a PM1 control register outside I/O space, on a
    /// hardware-reduced platform's sleep control register, and on any other one, unless it's the
    /// first or second byte of PM1a's control register, whose sleep type for S5 is also its own, so
    /// that `sleeps` covers it.
    pub pm1_only: bool,
    /// The FADT's SMI command port, or 0 if it has none, and its S4BIOS_REQ.
    pub smi_cmd: nat,
    pub s4bios_req: nat,
    /// The SMI command port that hv polices, if any: its accesses exit (`policed`), and hv drops
    /// a write of the S4BIOS request to it (`refused`).
    pub smi: Option<Smi>,
    /// The platform's IOMMUs that are PCI functions, AMD-Vi's, by DeviceID (bus, device, and
    /// function) on PCI segment 0, as the IVRS lists them: their configuration spaces hold the
    /// IOMMUs' controls. Intel's VT-d units aren't PCI functions, so there are none there.
    pub iommus: Seq<nat>,
    /// The PCI functions, by DeviceID on segment 0, whose configuration spaces the port policy
    /// hides from the root: while there are any, the configuration ports exit (`policed`), and a
    /// CONFIG_DATA access whose CONFIG_ADDRESS names one reads all ones and drops its writes
    /// (`config_hidden`).
    pub hidden: Seq<nat>,
}

} // verus!
