// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's answers to a child's RDMSR and WRMSR of the synthetic MSRs that it serves in the run
//! (`child::synthetic`), the hypercall page's (`child::page_access`) and the VP index's and
//! reference time's (`child::read_only_access`), are hv-spec's registers for the MSRs' own steps
//! (`exit::page_access`, `exit::time::time_access`) (#2774), over the registers that the VP's record
//! holds (`vps::regs::spec::held`), which are its view in stage A, and over its model in stage B
//! (`Record::view_b`):
//! - an RDMSR that hv answers with a value in EDX:EAX and completes (`child::spec::msr_answered`)
//!   is hv-spec's `msr_read` of that value (`lemma_msr_read`);
//! - a WRMSR that the partition takes, which hv completes (`stage_b::hlt::completes`), is
//!   `msr_written` (`lemma_msr_written`);
//! - an access that hv refuses with #GP(0) (`child::Handled::Raise`) is `msr_refused`
//!   (`lemma_msr_refused`).
//!
//! Each builds on hv's ways to finish an exit (`switch::handled`). Which value an RDMSR reads, and
//! whether the partition takes a WRMSR's, is the host's (`child::Host::page_read`,
//! `child::Host::page_msr`) or the run's (`child::read_only_value`), not these lemmas'.

use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{apic_names, vlapic_names, written_regs};
use hv_spec::abi::reg;
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::{dword, msr_read, msr_refused, msr_written};
use hv_spec::prim::Regs;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::guest::Reg;
use hv_virt::reflect::RFLAGS_RF;

use crate::apic::history::LocalView;
use crate::child::spec::msr_answered;
use crate::record::Record;
use crate::switch::exited::cut_held;
use crate::switch::handled::{lemma_completed, lemma_raised};
use crate::switch::stage_b::hlt::completes;
use crate::vps::regs::proofs::lemma_loc;
use crate::vps::regs::spec::{held, names};

verus! {

/// RDMSR's result `v` in EDX:EAX, as hv-spec writes it to registers `regs`: RAX takes its low
/// half, and RDX its high half, each zero-extended (`exit::dword`).
pub open spec fn edx_eax_written(regs: Regs, v: u64) -> Regs {
    regs.insert(reg(name::RAX), dword(v as nat)).insert(reg(name::RDX), dword(v as nat / pow2(32)))
}

/// hv's halves of `v` (`root::spec::with_edx_eax`) are hv-spec's (`exit::dword`).
proof fn lemma_halves(v: u64)
    ensures
        (v & 0xffff_ffff) as int == dword(v as nat),
        (v >> 32) as int == dword(v as nat / pow2(32)),
{
    lemma2_to64();
    assert(v & 0xffff_ffff == v % 0x1_0000_0000 && v >> 32 == v / 0x1_0000_0000) by (bit_vector);
    assert(v as nat / 0x1_0000_0000 < 0x1_0000_0000);
}

/// RDMSR's writes of `v` to EDX:EAX (`root::spec::with_edx_eax`), from record `before` to `mid`,
/// are hv-spec's (`edx_eax_written`) over the registers that the record holds.
pub proof fn lemma_edx_eax_held<B: ControlBlock>(before: Record<B>, mid: Record<B>, v: u64)
    requires
        mid == (Record { block: mid.block, ..before }),
        mid.block.guest() == crate::root::spec::with_edx_eax(before.block.guest(), v),
    ensures
        held(mid, mid.limits.features) == edx_eax_written(held(before, before.limits.features), v),
{
    let f = before.limits.features;
    let (rax, rdx) = (name::RAX.0 as nat, name::RDX.0 as nat);
    let (h, p) = (held(mid, f), edx_eax_written(held(before, f), v));
    assert(names().contains(rax) && names().contains(rdx));
    lemma_halves(v);
    assert forall|n: nat|
        #![trigger names().contains(n)]
        names().contains(n) && n != rax && n != rdx implies h[n] == held(before, f)[n] by {
        if n != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(n);
        }
    }
    assert(h.dom() =~= p.dom());
    assert(h[rax] == p[rax]);
    assert(h[rdx] == p[rdx]);
    assert(h =~= p);
}

/// RAX and RDX are none of the vLAPIC's registers, so hv-spec's writes of them commute with
/// `Record::view_b`'s writes of APIC side `l` over registers `regs`.
pub proof fn lemma_edx_eax_written(regs: Regs, l: LocalView, v: u64)
    ensures
        ({
            let id = reg(name::INITIAL_APIC_ID);
            let x = l.apic.x2apic_id as int;
            written_regs(edx_eax_written(regs, v), l.apic, l.base, l.deadline, l.count).insert(
                id,
                x,
            ) == edx_eax_written(
                written_regs(regs, l.apic, l.base, l.deadline, l.count).insert(id, x),
                v,
            )
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (rax, rdx) = (reg(name::RAX), reg(name::RDX));
    assert(!vlapic_names().contains(rax) && !apic_names().contains(rax));
    assert(!vlapic_names().contains(rdx) && !apic_names().contains(rdx));
    assert(written_regs(edx_eax_written(regs, v), l.apic, l.base, l.deadline, l.count).insert(
        reg(name::INITIAL_APIC_ID),
        l.apic.x2apic_id as int,
    ) =~= edx_eax_written(
        written_regs(regs, l.apic, l.base, l.deadline, l.count).insert(
            reg(name::INITIAL_APIC_ID),
            l.apic.x2apic_id as int,
        ),
        v,
    ));
}

/// hv's answer to an RDMSR, `len` bytes long, from record `before` to `after`, with `v` in EDX:EAX
/// and the instruction completed, through record `mid` (`child::spec::msr_answered`), with
/// IA32_DEBUGCTL at 0, as a child's always is, is hv-spec's `msr_read` of `v` for exit `m` of that
/// length, where `before`'s registers hold the delivery that the exit cut short (`cut_held`): of
/// the registers that `before` holds, and of its stage B model with any APIC side `l` and the PIC's
/// vector `pic`.
pub proof fn lemma_msr_read<B: ControlBlock>(
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    v: u64,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        mid == (Record { block: mid.block, ..before }),
        after == (Record { block: after.block, ..before }),
        msr_answered(before.block, mid.block, after.block, v, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        m.instruction_length == len as nat,
        cut_held(held(before, before.limits.features), m),
    ensures
        held(after, after.limits.features) == msr_read(
            held(before, before.limits.features),
            v as nat,
            m,
        ),
        after.view_b(l, pic).regs == msr_read(before.view_b(l, pic).regs, v as nat, m),
{
    let regs = held(before, before.limits.features);
    lemma_edx_eax_held(before, mid, v);
    let (pending, origin) = (
        reg(name::PENDING_INTERRUPTION),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
    );
    assert(edx_eax_written(regs, v)[pending] == regs[pending]);
    assert(edx_eax_written(regs, v)[origin] == regs[origin]);
    assert(cut_held(held(mid, mid.limits.features), m));
    assert(mid.block.guest().reg(Reg::DebugCtl) == 0);
    assert(completes(mid, after, len));
    lemma_completed(mid, after, len, m, l, pic);
    lemma_edx_eax_written(regs, l, v);
    reveal(msr_read);
}

/// hv's completion of a WRMSR that the partition takes, `len` bytes long, from record `before` to
/// `after` (`hlt::completes`), with IA32_DEBUGCTL at 0, is hv-spec's `msr_written` for exit `m` of
/// that length, where `before`'s registers hold the delivery that the exit cut short (`cut_held`):
/// of the registers that `before` holds, and of its stage B model with any APIC side `l` and the
/// PIC's vector `pic`.
pub proof fn lemma_msr_written<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        completes(before, after, len),
        before.block.guest().reg(Reg::DebugCtl) == 0,
        m.instruction_length == len as nat,
        cut_held(held(before, before.limits.features), m),
    ensures
        held(after, after.limits.features) == msr_written(held(before, before.limits.features), m),
        after.view_b(l, pic).regs == msr_written(before.view_b(l, pic).regs, m),
{
    lemma_completed(before, after, len, m, l, pic);
    reveal(msr_written);
}

/// hv's refusal of an access with #GP(0), from record `before` to `after` (`child::handle_exit`'s
/// `Handled::Raise`, `handled::lemma_raised`), where hv owns no CR0.PE, is hv-spec's
/// `msr_refused` for any exit `m`: of the registers that `before` holds, and of its stage B model
/// with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_msr_refused<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        before.block.guest().cr0_owned.mask & 1 == 0,
        ({
            let g = before.block.guest();
            let kept = if g.reg(Reg::Cr0) & 1 != 0 {
                Some(0u32)
            } else {
                None
            };
            &&& after == Record {
                block: after.block,
                redo: Some(Injection::Exception { vector: 13, error_code: kept }),
                redo_pic: after.redo_pic,
                ..before
            }
            &&& after.block.guest() == g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | RFLAGS_RF)
        }),
    ensures
        held(after, after.limits.features) == msr_refused(held(before, before.limits.features), m),
        after.view_b(l, pic).regs == msr_refused(before.view_b(l, pic).regs, m),
{
    lemma_raised(before, after, 13, Some(0u32), l, pic);
    reveal(msr_refused);
}

} // verus!
