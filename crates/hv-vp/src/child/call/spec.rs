// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers of a child's VP as its call passes them (`CallRegs`), against the model's, and
//! its guest once hv returns from the call.

use vstd::prelude::*;

use hv_abi_verus::register::register_name;
use hv_spec::abi::decode::vp::xmm;
use hv_spec::abi::{long_mode, reg, reg_value};
use hv_spec::prim::Regs;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;

use super::CallRegs;
use crate::root::spec::{long_mode as runs_64_bit, with_edx_eax};

verus! {

/// `r` holds what a call reads of `regs`, the model's registers of the VP that makes it: whether
/// the VP runs in 64-bit mode, the general registers of either form, and XMM0 to XMM5.
pub open spec fn agrees(r: CallRegs, regs: Regs) -> bool {
    &&& long_mode(regs) == r.long_mode
    &&& reg_value(regs, reg(register_name::RAX)) == r.rax as int
    &&& reg_value(regs, reg(register_name::RBX)) == r.rbx as int
    &&& reg_value(regs, reg(register_name::RCX)) == r.rcx as int
    &&& reg_value(regs, reg(register_name::RDX)) == r.rdx as int
    &&& reg_value(regs, reg(register_name::RSI)) == r.rsi as int
    &&& reg_value(regs, reg(register_name::RDI)) == r.rdi as int
    &&& reg_value(regs, reg(register_name::R8)) == r.r8 as int
    &&& forall|k: nat| k < 6 ==> #[trigger] reg_value(regs, xmm(k)) == r.xmm[k as int] as int
}

/// The TLFS's result value of a call that completes with status `st` and `reps` reps completed.
pub open spec fn result_value(st: u16, reps: u16) -> u64 {
    (st as u64) | ((reps as u64) << 32u64)
}

/// Guest `g` with result value `v` in RAX in 64-bit mode, and in EDX:EAX otherwise, each half
/// zero-extended.
pub open spec fn with_result(g: Guest, v: u64) -> Guest {
    if runs_64_bit(g) {
        g.with_reg(Reg::Gpr(0), v)
    } else {
        with_edx_eax(g, v)
    }
}

} // verus!
