// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's return from a child's call that it serves in the run (`child::fast`), a flush or a call
//! that it refuses, is hv-spec's registers for the call's own steps (`exit::flush::fast_return`,
//! which `fast_call` and `flush_done` write) (#2774), over the registers that the VP's record holds
//! (`vps::regs::spec::held`), which are its view in stage A, and over its model in stage B
//! (`Record::view_b`): the TLFS's result in RAX, or in EDX:EAX outside 64-bit mode, and RIP past
//! the VMCALL (`lemma_fast_return`). Which status and reps hv returns, those of hv-spec's
//! `child_call` of the call's registers and the input that hv read, is
//! `child::spec::call_returned`'s, not this lemma's.

use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{apic_names, vlapic_names, written_regs};
use hv_spec::abi::{child, long_mode, past_vmcall, reg, reg_value};
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::dword;
use hv_spec::exit::flush::fast_return;
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;

use crate::apic::history::LocalView;
use crate::child::call::proofs::lemma_result;
use crate::child::call::spec::{result_value, with_result};
use crate::child::spec::call_answered;
use crate::record::Record;
use crate::root::spec::long_mode as runs_64_bit;
use crate::switch::stage_b::hlt::{
    completes, lemma_completed_held, lemma_long_mode_held, lemma_past_written,
};
use crate::switch::synthetic::{edx_eax_written, lemma_edx_eax_held, lemma_edx_eax_written};
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names};

verus! {

/// The TLFS's result `v` in registers `regs`, as hv writes it (`call::spec::with_result`): in RAX
/// if `long`, in 64-bit mode, and otherwise its halves in EAX and EDX, each zero-extended
/// (`synthetic::edx_eax_written`).
pub open spec fn result_written(regs: Regs, v: u64, long: bool) -> Regs {
    if long {
        regs.insert(reg(name::RAX), v as int)
    } else {
        edx_eax_written(regs, v)
    }
}

/// hv's writes of result `v` (`call::spec::with_result`), from record `before` to `mid`, are
/// `result_written`'s over the registers that the record holds.
proof fn lemma_result_held<B: ControlBlock>(before: Record<B>, mid: Record<B>, v: u64)
    requires
        mid == (Record { block: mid.block, ..before }),
        mid.block.guest() == with_result(before.block.guest(), v),
    ensures
        held(mid, mid.limits.features) == result_written(
            held(before, before.limits.features),
            v,
            runs_64_bit(before.block.guest()),
        ),
{
    if runs_64_bit(before.block.guest()) {
        let f = before.limits.features;
        let rax = name::RAX.0 as nat;
        let (h, p) = (held(mid, f), result_written(held(before, f), v, true));
        assert(names().contains(rax));
        assert forall|n: nat|
            #![trigger names().contains(n)]
            names().contains(n) && n != rax implies h[n] == held(before, f)[n] by {
            if n != hv_spec::abi::xsave::XSAVE_REST {
                lemma_loc(n);
            }
        }
        assert(h.dom() =~= p.dom());
        assert(h[rax] == p[rax]);
        assert(h =~= p);
    } else {
        lemma_edx_eax_held(before, mid, v);
    }
}

/// `result_written`'s writes of RAX and RDX, none of the vLAPIC's registers, commute with
/// `Record::view_b`'s writes of APIC side `l` over registers `regs`, which keep IA32_EFER and CS,
/// and so the registers' 64-bit mode.
proof fn lemma_result_view(regs: Regs, l: LocalView, v: u64, long: bool)
    ensures
        ({
            let (id, x) = (reg(name::INITIAL_APIC_ID), l.apic.x2apic_id as int);
            let w = written_regs(regs, l.apic, l.base, l.deadline, l.count).insert(id, x);
            &&& written_regs(
                result_written(regs, v, long),
                l.apic,
                l.base,
                l.deadline,
                l.count,
            ).insert(id, x) == result_written(w, v, long)
            &&& long_mode(w) == long_mode(regs)
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (efer, cs, id) = (reg(name::EFER), reg(name::CS), reg(name::INITIAL_APIC_ID));
    assert(name::EFER.0 == 0x8_0001 && name::CS.0 == 0x6_0001 && name::INITIAL_APIC_ID.0
        == 0x8_000c) by (compute_only);
    assert(!vlapic_names().contains(efer) && !apic_names().contains(efer));
    assert(!vlapic_names().contains(cs) && !apic_names().contains(cs));
    let w = written_regs(regs, l.apic, l.base, l.deadline, l.count).insert(
        id,
        l.apic.x2apic_id as int,
    );
    assert(reg_value(w, efer) == reg_value(regs, efer));
    assert(reg_value(w, cs) == reg_value(regs, cs));
    if long {
        let rax = reg(name::RAX);
        assert(!vlapic_names().contains(rax) && !apic_names().contains(rax));
        assert(written_regs(
            result_written(regs, v, long),
            l.apic,
            l.base,
            l.deadline,
            l.count,
        ).insert(id, l.apic.x2apic_id as int) =~= result_written(w, v, long));
    } else {
        lemma_edx_eax_written(regs, l, v);
    }
}

/// hv-spec's return from a call with status `st` and `reps` reps completed, from a VMCALL `len`
/// bytes long (`abi::child::returned`), of registers `regs` that are in 64-bit mode exactly if
/// `long`, is `past_vmcall` of the registers with the TLFS's result written (`result_written`).
proof fn lemma_returned_regs(regs: Regs, st: u16, reps: u16, len: nat, long: bool)
    requires
        long_mode(regs) == long,
        reps <= 0xfff,
    ensures
        past_vmcall(result_written(regs, result_value(st, reps), long), len) == child::returned(
            regs,
            st as nat,
            reps as nat,
            len,
        ),
{
    let v = result_value(st, reps);
    let w = result_written(regs, v, long);
    lemma_result(st, reps);
    lemma2_to64();
    assert(name::RAX.0 == 0x2_0000 && name::RDX.0 == 0x2_0002 && name::RIP.0 == 0x2_0010
        && name::RFLAGS.0 == 0x2_0011 && name::INTERRUPT_STATE.0 == 0x1_0003
        && name::PENDING_DEBUG_EXCEPTION.0 == 0x1_0007 && name::EFER.0 == 0x8_0001 && name::CS.0
        == 0x6_0001) by (compute_only);
    assert(hv_spec::abi::DEBUGCTL != 0x2_0000 && hv_spec::abi::DEBUGCTL != 0x2_0002);
    if !long {
        assert(v as nat / 0x1_0000_0000 < 0x1_0000_0000);
        assert(dword(v as nat) == v as nat % 0x1_0000_0000);
        assert(dword(v as nat / pow2(32)) == v as nat / 0x1_0000_0000);
    }
    assert(long_mode(w) == long);
    assert(past_vmcall(w, len) =~= child::returned(regs, st as nat, reps as nat, len));
}

/// hv's return from a child's call with status `st` and `reps` reps completed, from its VMCALL
/// `len` bytes long, from record `before` to `after`, with the result written through record
/// `mid` (`child::spec::call_answered`), with IA32_DEBUGCTL at 0, as a child's always is, is
/// hv-spec's `fast_return` for exit `m` of that length: of the registers that `before` holds, and
/// of its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_fast_return<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    st: u16,
    reps: u16,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        mid == (Record { block: mid.block, ..before }),
        after == (Record { block: after.block, ..before }),
        call_answered(before.block, mid.block, after.block, st, reps, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        m.instruction_length == len as nat,
    ensures
        held(after, after.limits.features) == fast_return(
            held(before, before.limits.features),
            st as nat,
            reps as nat,
            m,
        ),
        after.view_b(l, pic).regs == fast_return(
            before.view_b(l, pic).regs,
            st as nat,
            reps as nat,
            m,
        ),
{
    let (g, f) = (before.block.guest(), before.limits.features);
    let (regs, v, long) = (held(before, f), result_value(st, reps), runs_64_bit(g));
    lemma_result_held(before, mid, v);
    assert(mid.block.guest().reg(Reg::DebugCtl) == 0);
    assert(completes(mid, after, len));
    lemma_completed_held(mid, after, len);
    lemma_long_mode_held(before);
    lemma_returned_regs(regs, st, reps, len as nat, long);
    lemma_past_written(held(mid, f), l, len as nat);
    lemma_result_view(regs, l, v, long);
    lemma_returned_regs(before.view_b(l, pic).regs, st, reps, len as nat, long);
    reveal(fast_return);
}

} // verus!
