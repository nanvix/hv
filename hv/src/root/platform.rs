// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPU's own operations on the root's behalf (`hv_vp::root::Platform`), which the root's
//! exits need: CPUID with the root's XCR0 and IA32_XSS in place, the reads and writes of the MSRs
//! that the root's MSR policy passes on, XSETBV, WBINVD, and the port I/O that its port policy
//! forwards. hv says on its console when a forwarded write powers the platform off, and when the
//! port policy drops a sleep request (`Native::log_dropped_sleep`). Where the port policy hides PCI
//! functions, the IOMMUs' on AMD platforms, hv also holds the root's CONFIG_ADDRESS and completes
//! its accesses to the configuration ports (`Native::config_access`).

use core::sync::atomic::{AtomicU8, Ordering};

use hv_intrinsics::{cpu, msr, port};
use hv_partition::root::cpuid::Regs;
use hv_partition::root::io::{self, PciOutcome, Pm1};
use hv_smp::lock::{TicketLock, Unconstrained};
use hv_vp::root::{Platform, SmiRegs};

use crate::log::info;
use crate::smi;

/// The root's CONFIG_ADDRESS (port 0CF8h), which hv holds itself where the port policy hides PCI
/// functions: one value for every root vCPU. Its lock also orders hv's writes of it to the port and
/// the CONFIG_DATA access that follows, so that no other CPU's access comes between them. hv's own
/// configuration accesses come before the root runs; one made after it starts must take this lock
/// too.
static ROOT_CONFIG_ADDRESS: TicketLock<u32, Unconstrained> = TicketLock::new(0);

/// The kinds of sleep request that hv has logged as dropped, a bit each
/// (`Native::log_dropped_sleep`).
static LOGGED: AtomicU8 = AtomicU8::new(0);

/// The CPU that runs the root vCPU, with the root's port policy (`io`), whose sleep controls it
/// watches.
pub struct Native {
    pub io: io::Config,
}

impl Native {
    /// Completes the root's access of `size` bytes at `port`, an IN if `write` is `None` and an OUT
    /// of `write` otherwise, that the port policy answered with `io::Outcome::Config`, as
    /// hv-partition's verified `io::config` decides with the root's CONFIG_ADDRESS. `size` is 1, 2,
    /// or 4, as `io::config` requires: its only caller, `Platform::config_port`, requires the same
    /// of hv-vp's dispatcher. Returns the IN's value, and 0 for an OUT. A byte or word at 0CF8h
    /// isn't CONFIG_ADDRESS, which takes only dwords: it's forwarded as plain I/O, and the root's
    /// CONFIG_ADDRESS stays as it is.
    pub fn config_access(&mut self, port: u16, size: u32, write: Option<u32>) -> u32 {
        let mut address = ROOT_CONFIG_ADDRESS.lock();
        let value = match io::config(*address.get(), port, size, write, self.io.hidden) {
            PciOutcome::Latch(value) => {
                *address.get_mut() = value;
                0
            }
            PciOutcome::Value(value) => value,
            PciOutcome::Dropped => 0,
            PciOutcome::Forward => {
                // SAFETY: CONFIG_ADDRESS takes the root's own value. Every root access to
                // CONFIG_DATA comes here, and `io::config` forwards one only where that value names
                // no function that hv hides. The lock keeps every other root CPU's configuration
                // access from coming between this write and the access.
                unsafe { port::write_u32(io::CONFIG_ADDRESS, *address.get()) };
                match write {
                    Some(value) => {
                        self.output(port, size, value);
                        0
                    }
                    None => input(port, size),
                }
            }
        };
        address.unlock();
        value
    }

    /// OUT of `size` bytes (1, 2, or 4) of `value` to `port`, an access that the root's port policy
    /// or `io::config` forwards.
    fn output(&self, port: u16, size: u32, value: u32) {
        // The port policy forwards a write that sets SLP_EN only with S5's sleep type, and the
        // platform turns off as the write lands, so hv says so first: its console polls, so the
        // line is out before the write.
        if [self.io.pm1a, self.io.pm1b]
            .into_iter()
            .any(|pm1| asked(pm1, port, size, value) != [None; 2])
        {
            info!("the root powers the platform off (S5)");
        }
        // SAFETY: as for `input`.
        unsafe {
            match size {
                1 => port::write_u8(port, value as u8),
                2 => port::write_u16(port, value as u16),
                _ => port::write_u32(port, value),
            }
        }
    }

    /// Logs the root's OUT of `value`, `size` bytes (1, 2, or 4) at `port`, if the port policy
    /// drops it because it asks for a sleep state. Nothing else would say why the machine doesn't
    /// sleep, or doesn't turn off. hv logs each kind once per boot: a sleep type other than S5's in
    /// the first or the second byte of PM1a's or PM1b's control register, and S4BIOS.
    pub fn log_dropped_sleep(&self, port: u16, size: u32, value: u32) {
        if io::handle(port, size, Some(value), false, &self.io) != io::Outcome::Dropped {
            return;
        }
        let first = |kind: usize| LOGGED.fetch_or(1 << kind, Ordering::Relaxed) & (1 << kind) == 0;
        let registers = [
            ("PM1a", self.io.pm1a, self.io.s5.map(|s5| s5.0)),
            ("PM1b", self.io.pm1b, self.io.s5.map(|s5| s5.1)),
        ];
        for (index, (name, pm1, s5)) in registers.into_iter().enumerate() {
            for (byte, asked) in asked(pm1, port, size, value).into_iter().enumerate() {
                let Some(asked) = asked.filter(|asked| Some(*asked) != s5) else {
                    continue;
                };
                if !first(2 * index + byte) {
                    continue;
                }
                match s5 {
                    Some(s5) => info!(
                        "dropped the root's request for sleep type {asked} (byte {byte} of \
                         {name}'s control register): only S5's type, {s5}, passes"
                    ),
                    None => info!(
                        "dropped the root's request for sleep type {asked} (byte {byte} of \
                         {name}'s control register): the firmware gives no type for S5"
                    ),
                }
            }
        }
        if let Some(smi) = self.io.smi
            && byte_at(smi.port.into(), port, size, value) == Some(smi.s4bios.into())
            && first(4)
        {
            info!(
                "dropped the root's request for S4BIOS (port {:#x})",
                smi.port
            );
        }
    }
}

/// IN of `size` bytes (1, 2, or 4) from `port`, an access that the root's port policy or
/// `io::config` forwards.
fn input(port: u16, size: u32) -> u32 {
    // SAFETY: the root's port policy forwards only the ports that hv neither owns nor polices,
    // and `config_access` only the configuration accesses that `io::config` forwards, which
    // reach no function that hv hides. A device that a port access starts can't reach hv's
    // memory by DMA, which the root's DMA domain leaves out.
    unsafe {
        match size {
            1 => u32::from(port::read_u8(port)),
            2 => u32::from(port::read_u16(port)),
            _ => port::read_u32(port),
        }
    }
}

/// hv's own read of the doubleword that CONFIG_ADDRESS `address` selects, for root-smoke's check
/// that hv drops the root's writes to a hidden function. It takes the root's CONFIG_ADDRESS lock,
/// so that no root access to the configuration ports comes between hv's write of CONFIG_ADDRESS
/// and its read of CONFIG_DATA, and the root's next forwarded access writes its own value back
/// first (`Native::config_access`).
#[cfg(feature = "test-root")]
pub(super) fn read_config(address: u32) -> u32 {
    let lock = ROOT_CONFIG_ADDRESS.lock();
    // SAFETY: hv reads a register of a function that the root's port policy hides, which the read
    // doesn't change, and the lock orders the access against the root's.
    let value = unsafe {
        port::write_u32(io::CONFIG_ADDRESS, address);
        port::read_u32(io::CONFIG_DATA)
    };
    lock.unlock();
    value
}

impl Platform for Native {
    fn cpuid(&mut self, leaf: u32, subleaf: u32) -> Regs {
        let r = cpu::cpuid(leaf, subleaf);
        Regs {
            eax: r.eax,
            ebx: r.ebx,
            ecx: r.ecx,
            edx: r.edx,
        }
    }

    fn write_msr(&mut self, msr: u32, value: u64) -> bool {
        // SAFETY: the root's MSR policy passes on writes to IA32_MISC_ENABLE, with the bits that
        // hv relies on kept, to IA32_XSS, whose states hv doesn't use, and, on AMD, to the MSRs of
        // its table's forwarded writes, none of which hv owns (`lemma_amd_owned`), with an event
        // select's HostOnly clear: under another hypervisor but KVM, the x2APIC's TPR among them,
        // which is the root's. So a write that the CPU takes changes nothing that hv relies on. hv
        // runs on its IDT, whose #GP handler resumes after a write that the CPU refuses.
        unsafe { msr::try_write(msr, value) }
    }

    fn read_msr(&mut self, msr: u32) -> Option<u64> {
        // SAFETY: the root's MSR policy passes on reads only on AMD, of the MSRs of its table's
        // forwarded reads, which change nothing. hv runs on its IDT, whose #GP handler resumes
        // after a read that the CPU refuses.
        unsafe { msr::try_read(msr) }
    }

    fn xsetbv(&mut self, value: u64) {
        // SAFETY: hv_vp::root passes only values that the CPU supports and takes, and hv uses no
        // XSAVE state of its own.
        unsafe { cpu::xsetbv(value) }
    }

    fn wbinvd(&mut self) {
        cpu::wbinvd();
    }

    fn port_in(&mut self, port: u16, size: u32) -> u32 {
        input(port, size)
    }

    fn port_out(&mut self, port: u16, size: u32, value: u32) {
        self.output(port, size, value);
    }

    fn config_port(&mut self, port: u16, size: u32, write: Option<u32>) -> u32 {
        self.config_access(port, size, write)
    }

    fn smi(&mut self, port: u16, size: u32, write: bool, regs: SmiRegs) -> SmiRegs {
        smi::access(port, size, write, regs)
    }
}

/// The sleep types that the root's OUT of `value`, `size` bytes at `port`, asks for in the first and
/// in the second byte of PM1 control register `pm1`, each if the byte sets SLP_EN, as the port
/// policy reads them (`hv_partition::root::io`).
fn asked(pm1: Option<Pm1>, port: u16, size: u32, value: u32) -> [Option<u8>; 2] {
    let Some(pm1) = pm1.filter(|pm1| pm1.len >= 2) else {
        return [None; 2];
    };
    [0, 1].map(|byte| {
        let byte = byte_at(u32::from(pm1.port) + byte, port, size, value)?;
        (byte & io::SLP_EN != 0).then_some((byte >> io::SLP_TYP_SHIFT) as u8 & 7)
    })
}

/// The byte that an OUT of `value`, `size` bytes at `port`, writes to port `at`, if it does.
fn byte_at(at: u32, port: u16, size: u32, value: u32) -> Option<u32> {
    let offset = at
        .checked_sub(port.into())
        .filter(|offset| *offset < size)?;
    Some((value >> (offset * 8)) & 0xff)
}
