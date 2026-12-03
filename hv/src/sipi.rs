// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT and SIPI at the root's vCPUs (docs/architecture/boot.md, "AP start"), around hv-vp's
//! verified INIT/SIPI state machine and ICR emulation. Each CPU has a latch of the signals for
//! its root vCPU. The ICR emulation latches INIT and SIPI for their targets, recalls their root
//! vCPUs (`root::recall`), and kicks every other CPU among them with `ROOT_SIGNAL`, which its
//! mailbox only acks. A target applies its latch before it enters its root vCPU again, or in its
//! parked loop, where it spins until the latch holds signals (`root::run`).
//!
//! Under another hypervisor, the ICR emulation also kicks the CPU of each fixed IPI that it
//! forwards, other than the sender's. Nested VMX may hold an interrupt for a vCPU that runs the
//! root until that vCPU next exits to hv, since the root runs without external-interrupt exiting
//! (docs/nested-probe.md), and the kick's NMI exit is that exit.

use core::sync::atomic::Ordering;

use hv_intrinsics::cpu;
use hv_partition::root::cpus::RootCpus;
use hv_smp::x2apic;
use hv_virt::signal::ApSignal;
use hv_vp::icr::Sink;
use hv_vp::signal::latch::{Latch, Wait};

use crate::percpu::{self, MAX_CPUS, PerCpu, Role};
use crate::{apic, root, smp};

/// Each CPU's latch of the INIT and SIPI signals for its root vCPU, by CPU index.
static LATCHES: [Latch; MAX_CPUS] = [const { Latch::new() }; MAX_CPUS];

/// The latch of `cpu`'s root vCPU.
pub fn latch(cpu: &PerCpu) -> &'static Latch {
    &LATCHES[cpu.index as usize]
}

/// The x2APIC IDs of the root's vCPUs by CPU index, written to `ids`: `None` for the SMT
/// siblings, which run none, and for a root CPU that didn't come online, which runs none either.
/// INIT and SIPI to such a CPU's ID start nothing, as for a sibling, and the root gives up on it as
/// on a CPU that fails to start; hv never kicks a CPU that can't ack. hv calls this after it
/// started the APs, so the online flags are final. `RootCpus` checks what the ICR emulation needs
/// of the IDs, distinct IDs and no broadcast one, which hv's CPU list guarantees.
pub fn root_cpus(ids: &mut [Option<u32>; MAX_CPUS]) -> RootCpus<'_> {
    let cpus = percpu::cpus();
    for cpu in cpus {
        let runs = cpu.role == Role::Root && cpu.online.load(Ordering::Acquire);
        ids[cpu.index as usize] = runs.then_some(cpu.apic_id);
    }
    RootCpus::new(&ids[..cpus.len()]).expect("the root's vCPUs have distinct x2APIC IDs")
}

/// The sink of hv's emulation of an ICR write by the root vCPU of CPU `sender`. With `kick`, which
/// hv sets under another hypervisor, it kicks the CPU of each fixed IPI that it sends, after the
/// IPI, unless that CPU is the sender.
pub struct Icr {
    pub sender: usize,
    pub kick: bool,
}

/// The fixed delivery mode, in bits 10:8 of the ICR.
const FIXED: u64 = 0;

impl Sink for Icr {
    fn send(&mut self, icr: u64) {
        apic::send(x2apic::Icr(icr));
        // The emulation sends one physical-mode IPI per destination, with its x2APIC ID in bits
        // 63:32. The IPI is pending in the target's local APIC before the kick's NMI arrives.
        if self.kick && (icr >> 8) & 7 == FIXED {
            let id = (icr >> 32) as u32;
            let target = percpu::cpus().iter().find(|cpu| {
                cpu.apic_id == id && cpu.role == Role::Root && cpu.online.load(Ordering::Acquire)
            });
            if let Some(target) = target.filter(|cpu| cpu.index as usize != self.sender) {
                smp::kick(target);
            }
        }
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
