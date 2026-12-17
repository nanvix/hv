// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers of a child's VP as its call passes them (`CallRegs`), against the model's, and
//! its guest once hv returns from the call.

use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_abi_verus::register::register_name;
use hv_spec::abi::decode::vp::xmm;
use hv_spec::abi::{child, field, long_mode, reg, reg_value};
use hv_spec::exit::flush::ChildCall;
use hv_spec::prim::Regs;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;

use super::CallRegs;
use super::flush::Call;
use crate::directory::{MAX_VPS, VP_WORDS};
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

/// The registers that a child's VMCALL from a VP with guest state `g` passes its call in, with
/// XMM0 to XMM5 `xmm`, which the CPU holds while the VP runs, rather than its control block.
pub open spec fn of_guest(g: Guest, xmm: [u128; 6]) -> CallRegs {
    CallRegs {
        long_mode: runs_64_bit(g),
        rax: g.reg(Reg::Gpr(0)),
        rbx: g.reg(Reg::Gpr(3)),
        rcx: g.reg(Reg::Gpr(1)),
        rdx: g.reg(Reg::Gpr(2)),
        rsi: g.reg(Reg::Gpr(6)),
        rdi: g.reg(Reg::Gpr(7)),
        r8: g.reg(Reg::Gpr(8)),
        xmm,
    }
}

/// Model registers that hold what `r` passes (`agrees`): its registers, with IA32_EFER.LMA and
/// CS.L both set in 64-bit mode, and both clear otherwise.
pub open spec fn model(r: CallRegs) -> Regs {
    Map::empty().insert(reg(register_name::RAX), r.rax as int).insert(
        reg(register_name::RBX),
        r.rbx as int,
    ).insert(reg(register_name::RCX), r.rcx as int).insert(
        reg(register_name::RDX),
        r.rdx as int,
    ).insert(reg(register_name::RSI), r.rsi as int).insert(
        reg(register_name::RDI),
        r.rdi as int,
    ).insert(reg(register_name::R8), r.r8 as int).insert(
        reg(register_name::EFER),
        if r.long_mode {
            0x400
        } else {
            0
        },
    ).insert(
        reg(register_name::CS),
        if r.long_mode {
            pow2(125) as int
        } else {
            0
        },
    ).insert(xmm(0), r.xmm[0] as int).insert(xmm(1), r.xmm[1] as int).insert(
        xmm(2),
        r.xmm[2] as int,
    ).insert(xmm(3), r.xmm[3] as int).insert(xmm(4), r.xmm[4] as int).insert(
        xmm(5),
        r.xmm[5] as int,
    )
}

/// The status and the reps completed with which a child's flush call `c` returns: `SUCCESS` and
/// its reps once its flush is done (hv-spec's `flush_done`), and a failure's own (`fast_call`).
pub open spec fn returns(c: Call) -> (u16, u16) {
    match c {
        Call::Flush { reps, .. } => (status::SUCCESS.0, reps),
        Call::Failed { status: st, reps } => (st, reps),
    }
}

/// Call `c` completes at most 0xfff reps, as the control word's 12-bit fields hold them.
pub open spec fn bounded(c: Call) -> bool {
    returns(c).1 <= 0xfff
}

/// VP set `targets`, a bit per VP index, names VP `t`.
pub open spec fn names(targets: [u64; VP_WORDS], t: nat) -> bool {
    field(targets[(t / 64) as int] as nat, t % 64, 2) == 1
}

/// Bank `k` of a sparse VP set whose valid-banks mask is `banks`, in the input of a child's call
/// from a VP with registers `regs`, with `p` from its input page: its word if `banks` has it, and
/// no VPs otherwise.
pub open spec fn bank(regs: Regs, p: Seq<u8>, banks: nat, k: nat) -> u64 {
    if field(banks, k, 2) == 1 {
        child::word(regs, p, 4 + child::rank(banks, k))
    } else {
        0
    }
}

/// Flush call `c` is hv-spec's `m`: the same failure, or the same flush, whose targets agree on
/// every VP index that a partition can have.
pub open spec fn models(c: Call, m: ChildCall) -> bool {
    match c {
        Call::Flush { targets, all, reps } => match m {
            ChildCall::Flush { targets: t, all: a, reps: n } => {
                &&& a == all
                &&& n == reps as nat
                &&& forall|i: nat| i < MAX_VPS ==> (#[trigger] names(targets, i) <==> t.contains(i))
            },
            ChildCall::Failed { .. } => false,
        },
        Call::Failed { status, reps } => m == ChildCall::Failed {
            status: status as nat,
            reps: reps as nat,
        },
    }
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
