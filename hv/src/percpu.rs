// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Per-CPU data. Each CPU's GS base holds the address of its [`PerCpu`], which stays in place for
//! good. VM exits load the GS base from the VMCS's host-state area, so hv's VMCSs must hold the
//! same address there.

use core::cell::UnsafeCell;

use hv_intrinsics::{cpu, msr};
use hv_smp::mailbox::Mailbox;

use crate::gdt::{self, CpuTables};

/// IA32_GS_BASE (SDM Vol. 4 Table 2-2).
const GS_BASE_MSR: u32 = 0xc000_0101;

/// The data of one CPU.
#[repr(C)]
pub struct PerCpu {
    /// The CPU's index: 0 for the bootstrap processor.
    pub index: u32,
    /// The CPU's x2APIC ID.
    pub apic_id: u32,
    /// The mailbox that other CPUs post their requests to.
    pub mailbox: Mailbox,
    /// The CPU's descriptor tables and IST stacks, which only the CPU itself touches.
    tables: UnsafeCell<CpuTables>,
}

impl PerCpu {
    /// Data that [`install`] fills in. It's all zeros, so a static of it lives in `.bss`.
    pub const fn new() -> Self {
        Self {
            index: 0,
            apic_id: 0,
            mailbox: Mailbox::new(),
            tables: UnsafeCell::new(CpuTables::new()),
        }
    }
}

/// Makes `cpu` the data of the CPU that runs this code, whose index is `index`: records its index
/// and x2APIC ID, loads its descriptor tables, and points the GS base at it.
///
/// # Safety
///
/// `cpu` stays in place for good, and no other CPU uses it.
pub unsafe fn install(cpu: *mut PerCpu, index: u32) {
    // SAFETY: the caller guarantees that nothing else references `cpu` yet.
    let data = unsafe { &mut *cpu };
    data.index = index;
    data.apic_id = apic_id();
    // SAFETY: the caller guarantees that the tables stay in place and that only this CPU uses
    // them.
    unsafe { gdt::load(data.tables.get()) };
    // SAFETY: IA32_GS_BASE exists on every x86-64 processor, and loading the segments, which may
    // have cleared it, came first.
    unsafe { msr::write(GS_BASE_MSR, cpu as u64) };
}

/// The data of the CPU that runs this code.
pub fn current() -> &'static PerCpu {
    // SAFETY: reading IA32_GS_BASE has no side effect.
    let base = unsafe { msr::read(GS_BASE_MSR) };
    // SAFETY: `install` pointed the GS base at this CPU's data, which stays in place for good. The
    // CPU writes its descriptor tables while references to its data are live, so the tables sit
    // in an `UnsafeCell`, which these references don't cover.
    unsafe { &*(base as *const PerCpu) }
}

/// The x2APIC ID of the processor that runs this code: CPUID leaf 0x0B's EDX, or leaf 1's 8-bit
/// initial APIC ID where leaf 0x0B doesn't exist (SDM Vol. 2A, CPUID).
fn apic_id() -> u32 {
    if cpu::cpuid(0, 0).eax >= 0xb && cpu::cpuid(0xb, 0).ebx & 0xffff != 0 {
        cpu::cpuid(0xb, 0).edx
    } else {
        cpu::cpuid(1, 0).ebx >> 24
    }
}
