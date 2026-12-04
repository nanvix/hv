// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPU's own operations on the root's behalf (`hv_vp::root::Platform`), which the root's
//! exits need: CPUID with the root's XCR0 and IA32_XSS in place, the writes of the MSRs that the
//! root's MSR policy passes on, XSETBV, WBINVD, and the port I/O that its port policy forwards.

use hv_intrinsics::{cpu, msr, port};
use hv_partition::root::cpuid::Regs;
use hv_vp::root::Platform;

/// The CPU that runs the root vCPU.
pub struct Native;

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
        // hv relies on kept, and to IA32_XSS, whose states hv doesn't use, so a write that the CPU
        // takes changes nothing that hv relies on. hv runs on its IDT, whose #GP handler resumes
        // after a write that the CPU refuses.
        unsafe { msr::try_write(msr, value) }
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
