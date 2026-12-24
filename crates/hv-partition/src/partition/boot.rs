// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What boot found and set up, as one of hv-spec's initial states (`system::init`).
//!
//! hv-spec's end-to-end obligation (`theorems::refines`) starts from a state that abstracts to an
//! initial state. [`Boot`] records what that state is made of in hv: the frame table, the CPUs
//! that hv runs on and which of them run guests, and the platform's facts that boot's checks
//! establish. `spec::Boot::state` is the initial state that the record describes, and
//! `proofs::lemma_state` proves that it is one (`init`) where the checks passed
//! (`spec::Boot::checked`) and the CPUs' x2APIC IDs number their cores as the SDM says
//! (`spec::Boot::topology`), with the parameters that `Partitions::new`'s refinement and
//! `o1`'s `lemma_system_base` take.

use hv_spec::intercepts::Pm1;
use hv_spec::prim::{CpuId, DeviceId, Frame, Regs};
use hv_spec::state::{Activity, FrameState};
use vstd::prelude::*;

use crate::root::{io, msr};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// What boot found and set up, by where it comes from.
pub struct Boot {
    /// hv-mm's frame table, as `FrameTable::from_platform` built it.
    pub frames: Map<Frame, FrameState>,
    /// The x2APIC IDs of the CPUs that hv runs on, by CPU index, as hv-smp's `topology::list`
    /// listed them: hv-spec's CPU `c` is the CPU whose x2APIC ID is `ids[c]`.
    pub ids: Seq<u32>,
    /// The bootstrap processor's x2APIC ID.
    pub bsp: u32,
    /// The low x2APIC ID bits that number a core's threads, if CPUID gives them.
    pub thread_bits: Option<u32>,
    /// Whether SMT is on (hv-spec's `Platform::smt`), which takes an explicit opt-in: then every
    /// CPU that hv lists has the root role, siblings included (hv-smp's
    /// `topology::spec::runs_root_smt`). It's `hv.toml`'s `smt`, which BootInfo's settings carry
    /// to hv's CPU roles, where CPUID gives `thread_bits`, and off without them (hv-smp's
    /// `topology::smt_on`).
    pub smt: bool,
    /// The physical core of each CPU (hv-spec's `Platform::cores`).
    pub cores: Map<CpuId, nat>,
    /// The CPUs that run guests, hv's `sipi::root_cpus` (hv-spec's `Platform::guest_cpus`).
    pub guest_cpus: Set<CpuId>,
    /// The CPUs whose CPUID reports what hv and its children rely on as the boot CPU's does:
    /// those of them that run guests run children (hv-spec's `Platform::child_cpus`). They're the
    /// CPUs on which the checks that hv's glue makes before every DispatchVp pass (hv-vp's
    /// `dispatch::cpus::Enumerations::runs_children`).
    pub runs_children: Set<CpuId>,
    /// Whether hv's lock check passed, which the development-only override waives.
    pub locked: bool,
    /// The TSC's frequency, in Hz, as boot calibrated it.
    pub tsc_hz: u64,
    /// Whether the platform runs stage B partitions (hv-spec's `Platform::apic`), which
    /// `Partitions::new` takes and discovery's features leaf reports. hv's boot leaves it off.
    pub apic: bool,
    /// hv's partition cap.
    pub cap: nat,
    /// The VP states that the CPUs can enter, as the VP port defines them (`Vps::enterable`).
    pub enterable: ISet<(Regs, Activity)>,
    /// The root's port policy, as `root::io_policy` built it from the FADT.
    pub io: io::Config,
    /// The PM1 control registers that hv-acpi's `sleep::controls::find` takes from the FADT, each
    /// with the sleep type that the DSDT gives S5 there: all that the FADT names, but for those that
    /// ACPI has OSPM ignore (#3046).
    pub pm1s: Seq<Pm1>,
    /// The FADT's SMI command port and S4BIOS request.
    pub smi_cmd: nat,
    pub s4bios_req: nat,
    /// The IOMMUs that are PCI functions, by DeviceID.
    pub iommus: Seq<nat>,
    /// The root's MSR policy's configuration.
    pub msrs: msr::Config,
    /// The frame of all ones, and the ECAM frame for segment 0.
    pub ones: Option<u64>,
    pub ecam: Option<u64>,
    /// The PCI devices, which all use the root's identity domain.
    pub devices: Set<DeviceId>,
    /// The shootdown port's last generation and the root's generation.
    pub last: nat,
    pub root_gen: nat,
    /// The registers and activity of each root vCPU that boot initialized, when its CPU first
    /// enters the root's loop, by CPU index: hv's `root::run` applies an INIT to it
    /// (`signal::apply`), which leaves it waiting for a SIPI with INIT's registers; on the
    /// bootstrap processor, `start` then sets the root's entry registers and makes it active
    /// (hv-spec's `Vp::regs` and `Vp::activity`). Its CPUs are exactly those whose loop applies
    /// the INIT: a CPU that runs guests but stops before it, as one that can't take hv's
    /// speculation controls does, has none.
    pub root_vps: Map<CpuId, (Regs, Activity)>,
}

} // verus!
