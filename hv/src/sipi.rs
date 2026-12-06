// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT and SIPI at the root's vCPUs (docs/architecture/boot.md, "AP start"), around hv-vp's
//! verified INIT/SIPI state machine and ICR emulation. Each CPU has a latch of the signals for
//! its root vCPU. The ICR emulation latches INIT and SIPI for their targets, recalls their root
//! vCPUs (`root::recall`), and kicks every other CPU among them with `ROOT_SIGNAL`, which its
//! mailbox only acks. A target applies its latch before it enters its root vCPU again, or in its
//! parked loop, where it spins until the latch holds signals (`root::run`).

use core::sync::atomic::{AtomicBool, Ordering};

use hv_intrinsics::cpu;
use hv_partition::root::cpus::RootCpus;
use hv_smp::x2apic;
use hv_virt::signal::ApSignal;
use hv_vp::icr::{self, Sink};
use hv_vp::signal::latch::{Latch, Wait};

use crate::backend::RootBackend;
use crate::log::warning;
use crate::percpu::{self, MAX_CPUS, PerCpu, Role};
use crate::{apic, root, smp};

/// Each CPU's latch of the INIT and SIPI signals for its root vCPU, by CPU index.
static LATCHES: [Latch; MAX_CPUS] = [const { Latch::new() }; MAX_CPUS];

/// Whether every root CPU's LDR reads the logical ID that its x2APIC ID gives (`check_ldr`), so
/// that the ICR emulation decodes the root's logical destinations as its CPUs would.
static LOGICAL: AtomicBool = AtomicBool::new(true);

/// The latch of `cpu`'s root vCPU.
pub fn latch(cpu: &PerCpu) -> &'static Latch {
    &LATCHES[cpu.index as usize]
}

/// The x2APIC IDs of the root's vCPUs by CPU index, written to `ids`: `None` for the SMT siblings,
/// which run none, and for a root CPU that doesn't run guests under backend `K`
/// (`RootBackend::runs_guests`), which runs none either: one that didn't come online, or whose
/// setup of the backend failed or whose capabilities aren't the bootstrap processor's. INIT and
/// SIPI to such a CPU's ID start nothing, as for a sibling, and the root gives up on it as on a CPU
/// that fails to start; hv never kicks a CPU that can't ack. hv calls this once the bootstrap
/// processor has published the CPUs that run guests, which never change after that, so every vCPU's
/// table is the same: an AP that comes online only later, after `ap::start` gave up on it, stays
/// out of it. `RootCpus` checks what the ICR emulation needs of the IDs, distinct IDs and no
/// broadcast one, which hv's CPU list guarantees.
pub fn root_cpus<K: RootBackend>(ids: &mut [Option<u32>; MAX_CPUS]) -> RootCpus<'_> {
    let cpus = percpu::cpus();
    for cpu in cpus {
        let runs = cpu.role == Role::Root && K::runs_guests(cpu.index);
        ids[cpu.index as usize] = runs.then_some(cpu.apic_id);
    }
    RootCpus::new(&ids[..cpus.len()]).expect("the root's vCPUs have distinct x2APIC IDs")
}

/// Checks, on root CPU `cpu` once its local APIC is in x2APIC mode and before it runs the root,
/// that its LDR reads the logical x2APIC ID that its x2APIC ID gives (SDM Vol. 3A §13.12.10.2, APM
/// Vol. 2 §16.14), by which the ICR emulation decodes the root's logical destinations
/// (`icr::ldr_of`). An emulated APIC may derive it otherwise (QEMU's, for x2APIC IDs of 16 and up),
/// so hv reads each LDR rather than assume it. Where one differs, or its read faults, hv refuses
/// the root's logical-mode IPIs from then on (`refuses`). The SMT siblings run no root vCPU, so
/// their LDRs don't matter.
pub fn check_ldr(cpu: &PerCpu) {
    if cpu.role != Role::Root {
        return;
    }
    let derived = icr::ldr_of(cpu.apic_id);
    let ldr = apic::ldr();
    if ldr != Some(derived) {
        LOGICAL.store(false, Ordering::Release);
        warning!(
            "CPU {}'s LDR is {ldr:#x?}, not {derived:#x}, the logical ID that its x2APIC ID {:#x} \
             gives: the root's logical-mode IPIs get #GP",
            cpu.index,
            cpu.apic_id
        );
    }
}

/// Whether hv refuses the root's ICR write of `value`, with #GP: a logical-mode IPI whose
/// destination names logical IDs (`icr::logical_ids`), where a root CPU's LDR isn't the logical ID
/// that the emulation would decode for it (`check_ldr`). The root uses physical destination mode,
/// so it sends none.
pub fn refuses(value: u64) -> bool {
    icr::logical_ids(value) && !LOGICAL.load(Ordering::Acquire)
}

/// The sink of hv's emulation of an ICR write by the root vCPU of CPU `sender`.
pub struct Icr {
    pub sender: usize,
}

impl Sink for Icr {
    fn send(&mut self, icr: u64) {
        apic::send(x2apic::Icr(icr));
    }

    fn init(&mut self, cpu: usize) {
        self.signal(cpu, ApSignal::Init);
    }

    fn sipi(&mut self, cpu: usize, vector: u8) {
        self.signal(cpu, ApSignal::Sipi { vector });
    }
}

impl Icr {
    /// Latches `signal` for the root vCPU of CPU `cpu`, recalls that vCPU, and kicks its CPU,
    /// unless it's the sender's, which applies its latch before it enters its root vCPU again. The
    /// latch comes first, so the target finds the signal once the recall or the kick's request
    /// reaches it.
    fn signal(&self, cpu: usize, signal: ApSignal) {
        let target = &percpu::cpus()[cpu];
        latch(target).signal(signal);
        root::recall(target);
        if cpu != self.sender {
            smp::send(target, smp::kind::ROOT_SIGNAL);
        }
    }
}

/// How a parked CPU waits for signals: it spins until its latch holds some, and serves its
/// mailbox from the NMIs that kick it. A halt would miss a kick that lands between the check and
/// the HLT, after which the sender, acked, doesn't kick again.
pub struct Spin;

impl Wait for Spin {
    fn wait(&self, latch: &Latch) {
        while latch.is_empty() {
            cpu::pause();
        }
    }
}
