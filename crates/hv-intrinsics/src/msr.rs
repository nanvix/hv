// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Model-specific registers: `rdmsr` and `wrmsr` (SDM Vol. 4).
//!
//! [`read`]'s `rdmsr` is `nomem`: it touches no memory, so the compiler may move memory accesses
//! across a read, and a read's callers mustn't rely on its order relative to them. `wrmsr` isn't
//! `nomem`, so the compiler doesn't move memory accesses across it: a write can change how memory
//! behaves (PAT, the MTRRs, the FS and GS bases) or reach a device, such as an IPI that the
//! x2APIC's ICR sends to a CPU that reads memory that hv wrote before the write. [`try_read`]'s
//! `rdmsr` and [`try_write`]'s `wrmsr` are neither `nomem` nor `nostack`: the #GP that they may
//! raise pushes a frame onto the stack, and hv's handler reads the fixup table.
//!
//! The wrappers of `rdmsr` and `wrmsr` are in [`crate::hardware`], with the model of what each one
//! does, as `read_msr`, `write_msr`, `try_read_msr`, and `try_write_msr`, and `write_hsave_pa`,
//! which only the machine calls, for VM_HSAVE_PA.

use core::arch::asm;
use vstd::prelude::*;

pub use crate::hardware::{
    read_msr as read, try_read_msr as try_read, try_write_msr as try_write, write_msr as write,
};

verus! {

/// A record of one WRMSR that hv executed, which verified code gets only from the write itself
/// (`write`): the MSR, and the value that it wrote there. It doesn't say on which processor that
/// was, or what the MSR holds later, since another write may have changed that, hv's own or a
/// guest's.
pub tracked struct Written {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost msr: u32,
    #[allow(dead_code)]
    ghost value: u64,
}

impl Written {
    /// The MSR.
    pub closed spec fn msr(self) -> u32 {
        self.msr
    }

    /// The value.
    pub closed spec fn value(self) -> u64 {
        self.value
    }
}

/// MSR `msr` is one that hv switches itself around a child's runs: the SYSCALL MSRs (IA32_STAR,
/// IA32_LSTAR, IA32_CSTAR, and IA32_FMASK, C0000081H to C0000084H), IA32_KERNEL_GS_BASE (C0000102H),
/// IA32_TSC_AUX (C0000103H), and IA32_XSS (DA0H). hv's proofs take what a processor holds there from a
/// token (hv-virt's `Held`), which only the calls that take it along may change (T6). Those are hv's
/// glue's, which isn't verified, so verified code can't write one (`write`, `try_write`).
pub open spec fn switched(msr: u32) -> bool {
    0xc000_0081 <= msr <= 0xc000_0084 || msr == 0xc000_0102 || msr == 0xc000_0103 || msr == 0xda0
}

/// MSR `msr` is one that verified code may write (`write`, `try_write`): IA32_FEATURE_CONTROL
/// (3AH), IA32_SPEC_CTRL (48H), IA32_DEBUGCTL (1D9H), IA32_EFER (C0000080H), and VM_CR (C0010114H),
/// those that it writes. hv's model of the hardware takes in what a write to each one does
/// (`State::write_msr`): it tracks IA32_EFER, and a write to one of the others changes nothing
/// that it tracks, with the values that `write` and `try_write` allow IA32_DEBUGCTL, which leave
/// its branch trace store off. A write to another MSR may do what the model doesn't take in: make
/// the processor write memory, as those of Processor Trace, PEBS, and the debug store do, or change
/// how it accesses memory, as IA32_PAT, the MTRRs, and IA32_APIC_BASE do. So an MSR joins the list
/// only once its writes have been checked against the model. VM_HSAVE_PA (C0010117H), where VMRUN
/// stores hv's state, isn't on it: only the machine writes that MSR, with the base of a host save
/// area that the hardware owns (`hardware::machine::Core::set_host_save`).
pub open spec fn writable(msr: u32) -> bool {
    msr == 0x3a || msr == 0x48 || msr == 0x1d9 || msr == 0xc000_0080 || msr == 0xc001_0114
}

/// Makes every earlier store globally visible before a later `wrmsr` runs. A `wrmsr` to an x2APIC
/// register isn't serializing, so without this an IPI may reach its target before the stores that
/// it announces do (SDM Vol. 3A §13.12.3: `mfence`, then `lfence`). hv's `frames::ones` and its log
/// rely on the `mfence` too, on each side of `clflush`, which AMD's processors order with less than
/// Intel's do (APM Vol. 3, CLFLUSH).
#[verifier::external_body]
pub fn fence()
    opens_invariants none
    no_unwind
{
    // SAFETY: `mfence` and `lfence` only order the processor's memory accesses and instructions.
    unsafe { asm!("mfence", "lfence", options(nostack, preserves_flags)) };
}

} // verus!
