// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPU's own operations on the root's behalf (`hv_vp::root::Platform`), which the root's
//! exits need: CPUID with the root's XCR0 and IA32_XSS in place, the reads and writes of the MSRs
//! that the root's MSR policy passes on, XSETBV, WBINVD, and the port I/O that its port policy
//! forwards. hv says on its console when a forwarded write powers the platform off.

use hv_intrinsics::{cpu, msr, port};
use hv_partition::root::cpuid::Regs;
use hv_partition::root::io::{self, Pm1};
use hv_vp::root::Platform;

use crate::log::info;

/// The CPU that runs the root vCPU, with the root's port policy (`io`), whose sleep controls it
/// watches.
pub struct Native {
    pub io: io::Config,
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
        // select's HostOnly clear. So a write that the CPU takes changes nothing that hv relies
        // on. hv runs on its IDT, whose #GP handler resumes after a write that the CPU refuses.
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
        // SAFETY: the root's port policy forwards only the ports that hv neither owns nor polices.
        // A device that a port access starts can't reach hv's memory by DMA, which the root's
        // VT-d domain leaves out.
        unsafe {
            match size {
                1 => u32::from(port::read_u8(port)),
                2 => u32::from(port::read_u16(port)),
                _ => port::read_u32(port),
            }
        }
    }

    fn port_out(&mut self, port: u16, size: u32, value: u32) {
        // The port policy forwards a write that sets SLP_EN only with S5's sleep type, and the
        // platform turns off as the write lands, so hv says so first: its console polls, so the
        // line is out before the write.
        if [self.io.pm1a, self.io.pm1b]
            .into_iter()
            .any(|pm1| sleeps(pm1, port, size, value))
        {
            info!("the root powers the platform off (S5)");
        }
        // SAFETY: as for `port_in`.
        unsafe {
            match size {
                1 => port::write_u8(port, value as u8),
                2 => port::write_u16(port, value as u16),
                _ => port::write_u32(port, value),
            }
        }
    }
}

/// Whether the root's write of `value`, `size` bytes at `port`, sets SLP_EN in PM1 control register
/// `pm1`, in its second byte, as the port policy reads it (`hv_partition::root::io`).
fn sleeps(pm1: Option<Pm1>, port: u16, size: u32, value: u32) -> bool {
    let Some(pm1) = pm1 else {
        return false;
    };
    let control = u32::from(pm1.port) + 1;
    let port = u32::from(port);
    pm1.len >= 2
        && port <= control
        && control - port < size
        && (value >> ((control - port) * 8)) & io::SLP_EN != 0
}
