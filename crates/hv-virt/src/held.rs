// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a CPU holds in the registers that hv switches itself around a child's runs (T6, #3026).
//!
//! A backend leaves some of the registers that a child uses alone (`ControlBlock::untouched`), such as
//! XCR0 and the XSAVE components, so hv loads the child's before its runs, and the root's after them.
//! No value of hv's stands for a processor's register, so a token says what the CPU holds there
//! (`Held`). It goes along with each call that may change one, an entry among them
//! (`Processor::enter`): the guest finds what the CPU holds, and the CPU then holds what the guest
//! left.
//!
//! Only trusted code makes a token, of what its CPU holds then, and only trusted code changes one, as
//! it writes the registers or enters a guest. Verified code can do neither, since the token's field is
//! private. It hands the token on, and so proves whose values each run found.

use hv_hwspec::regs::Reg;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::block::ControlBlock;
#[cfg(verus_only)]
use crate::block::spec::{IA32_TSC_AUX, IA32_XSS, syscall_msr};

verus! {

/// Register `r` is one that hv switches itself around a child's runs, where the backend leaves it alone
/// (`ControlBlock::untouched`): XCR0, the XSAVE components that a child may have (x87, SSE, AVX,
/// AVX-512's opmask, ZMM_Hi256, and Hi16_ZMM, and PKRU), IA32_TSC_AUX, IA32_XSS, and the SYSCALL MSRs
/// and IA32_KERNEL_GS_BASE (`syscall_msr`). They change only where software writes them. The other
/// components aren't in it, since the processor writes some of them by itself, such as the LBRs'.
pub open spec fn software(r: Reg) -> bool {
    match r {
        Reg::Xcr0 => true,
        Reg::Xstate(i) => i <= 2 || 5 <= i <= 7 || i == 9,
        Reg::Msr(index) => index == IA32_TSC_AUX || index == IA32_XSS || syscall_msr(r),
        _ => false,
    }
}

/// What a CPU holds in the registers that hv switches itself (`software`) and that its backend leaves
/// alone. Of the ones that the backend moves, it tells nothing (`same`).
pub tracked struct Held {
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost regs: spec_fn(Reg) -> int,
}

impl Held {
    /// What the CPU holds in register `r`, as a number: the value of XCR0 and of an MSR, and of an
    /// XSAVE component, one that stands for its state, as XSAVEC would store it. On an AMD CPU, that may
    /// leave out x87's error pointers, its last opcode among them, where no #MF is pending (APM Vol. 2
    /// §11.5.10).
    pub closed spec fn at(self, r: Reg) -> int {
        (self.regs)(r)
    }
}

/// Tokens `a` and `b` say the same of each register that hv switches itself and backend `B` leaves alone.
pub open spec fn same<B: ControlBlock>(a: Held, b: Held) -> bool {
    forall|r: Reg|
        #![trigger a.at(r)]
        #![trigger b.at(r)]
        software(r) && B::untouched(r) ==> a.at(r) == b.at(r)
}

/// From token `a` to `b`, the CPU keeps what it holds in XCR0, and in IA32_XSS if `xss`. A guest's runs keep
/// a register that only an instruction that exits writes: XSETBV always does, and a WRMSR of IA32_XSS where
/// the guest's filter says so (`Processor::enter`).
pub open spec fn keeps(a: Held, b: Held, xss: bool) -> bool {
    &&& b.at(Reg::Xcr0) == a.at(Reg::Xcr0)
    &&& xss ==> b.at(Reg::Msr(IA32_XSS)) == a.at(Reg::Msr(IA32_XSS))
}

/// Every backend leaves alone each register that hv switches itself, but for the SYSCALL MSRs and
/// IA32_KERNEL_GS_BASE, where it switches those (`ControlBlock::switches_syscall`).
pub proof fn lemma_software<B: ControlBlock>(r: Reg)
    requires
        software(r),
    ensures
        B::untouched(r) || B::switches_syscall() && syscall_msr(r),
{
    B::lemma_switches(r, false);
}

} // verus!
