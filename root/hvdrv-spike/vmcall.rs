// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's discovery, and a VMCALL stub with hv-abi's calling convention (docs/abi.md).

use core::arch::{asm, x86_64::__cpuid_count};

use kernel::{prelude::*, uaccess::UserSliceWriter};

use crate::{
    hv_abi::{
        discovery,
        hypercall::{CallCode, CallResult, Control},
    },
    shim, uapi,
};

/// Hyper-V's vendor signature. Hyper-V has the same calling convention, so without hv, as in QEMU
/// on WHPX, the stub calls Hyper-V instead.
const HYPER_V: [u32; 3] = words(b"Microsoft Hv");
/// The CPU vendors whose hypercall instruction is VMMCALL: VMCALL raises #UD there.
const SVM_VENDORS: [[u32; 3]; 2] = [words(b"AuthenticAMD"), words(b"HygonGenuine")];

/// Reports the hypervisor's signature and, under hv or Hyper-V, the result of a fast call with
/// call code 0: invalid in hv's ABI and in the TLFS alike, so the call changes nothing.
pub(crate) fn probe(mut writer: UserSliceWriter) -> Result<isize> {
    let vendor = __cpuid_count(discovery::LEAF_VENDOR, 0);
    let mut out = uapi::Vmcall {
        signature: [vendor.ebx, vendor.ecx, vendor.edx],
        ..Default::default()
    };
    if out.signature == discovery::SIGNATURE || out.signature == HYPER_V {
        out.called = 1;
        out.result = call(Control::fast(CallCode(0)), 0, 0).0;
    }
    writer.write(&out)?;
    Ok(0)
}

/// Makes a hypercall with preemption and interrupts disabled, as hvdrv's run loop will dispatch a
/// VP (docs/PLAN.md §4.4): with VMCALL, or with VMMCALL on AMD's CPUs, as Hyper-V and hv's SVM
/// backend (M8) take it. The caller checks that a hypervisor with the TLFS calling convention runs
/// the kernel.
fn call(control: Control, input: u64, output: u64) -> CallResult {
    let cpu = __cpuid_count(0, 0);
    let vmmcall = SVM_VENDORS.contains(&[cpu.ebx, cpu.edx, cpu.ecx]);
    let result: u64;
    // SAFETY: The shim's helpers have no preconditions; `irq_restore` gets `irq_save`'s flags.
    let flags = unsafe {
        shim::hv_spike_preempt_disable();
        shim::hv_spike_irq_save()
    };
    macro_rules! hypercall {
        ($instruction:literal) => {
            asm!(
                $instruction,
                inout("rcx") control.0 => _,
                inout("rdx") input => _,
                inout("r8") output => _,
                lateout("rax") result,
                options(nostack),
            )
        };
    }
    // SAFETY: The CPU's vendor selects the instruction that it doesn't fault on. The hypervisor
    // reads and writes only the input and output pages that the call names, and preserves every
    // register except RCX, RDX, R8, and RAX, which the asm clobbers.
    unsafe {
        if vmmcall {
            hypercall!("vmmcall");
        } else {
            hypercall!("vmcall");
        }
    }
    // SAFETY: As above.
    unsafe {
        shim::hv_spike_irq_restore(flags);
        shim::hv_spike_preempt_enable();
    }
    CallResult(result)
}

/// A 12-character CPUID vendor string as the three registers that hold it, in the string's order.
const fn words(name: &[u8; 12]) -> [u32; 3] {
    [
        u32::from_le_bytes([name[0], name[1], name[2], name[3]]),
        u32::from_le_bytes([name[4], name[5], name[6], name[7]]),
        u32::from_le_bytes([name[8], name[9], name[10], name[11]]),
    ]
}
