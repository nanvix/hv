// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's RDMSR or WRMSR that hv answers itself, as `child::msr_exit` routes it, gives the
//! registers that hv-spec's `exit::handled::msr::msr_effect` gives (#2232), over the registers that
//! the VP's record holds (`vps::regs::spec::held`), and over its stage B model (`Record::view_b`),
//! as `switch::handled`'s lemmas state them:
//! - `lemma_debugctl`: a WRMSR to IA32_DEBUGCTL that `exits::debugctl_ok` accepts completes
//!   (`child::write_debugctl`), as `msr_written`;
//! - `lemma_mtrr_written`: a WRMSR to an MTRR that SetVpRegisters would take
//!   (`child::mtrr::spec::access`) sets its register and completes, as `msr_written`;
//! - `lemma_refused`: the accesses that hv refuses with #GP(0) (`refuses`), as `msr_refused`: a
//!   WRMSR to IA32_DEBUGCTL that `debugctl_ok` rejects, IA32_SPEC_CTRL, a WRMSR to IA32_XSS of a
//!   value other than 0, which hv refuses (`exits::write_xss`), the accesses to IA32_PRED_CMD
//!   that hv refuses (`exits::pred_cmd`), and the accesses to the MTRRs,
//!   IA32_MTRRCAP and SYSCFG that `access` refuses;
//! - `lemma_mtrr_read`: an RDMSR of an MTRR, IA32_MTRRCAP or SYSCFG that `access` answers loads
//!   EDX:EAX with the MTRR's value in the record, `MTRR_CAP` or 0 (`mtrr_read`) and completes, as
//!   `msr_read`;
//! - `lemma_pred_cmd`: a WRMSR of 0 or 1 to IA32_PRED_CMD, which hv takes where the
//!   children's CPUID announces IBPB (`exits::pred_cmd`), completes, as `msr_written`.
//!
//! Each holds under `serves`'s premises, about a child's VP whose record hv-spec's state holds.
//! `switch::xsave_exit` proves IA32_XSS's other accesses on these. The lemmas take the records that
//! hv's handlers go through (`child::own::spec::effect` for IA32_XSS and IA32_PRED_CMD); that the
//! handlers meet the lemmas' premises waits for #2232's composition.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_partition::root::mtrr::MTRRCAP;
use hv_spec::abi::apic::{apic_names, vlapic_names};
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::reg_value;
use hv_spec::exit::ExitInfo as Report;
use hv_spec::exit::handled::msr::proofs::lemma_view_mtrr_valid;
use hv_spec::exit::handled::msr::{has_ibpb, msr_effect};
use hv_spec::exit::{cpuid_view, msr_refused, msr_written, wrmsr_value};
use hv_spec::prim::{ROOT, RegId, Regs, VpRef};
use hv_spec::state::{Backend, State};
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;

use crate::apic::history::LocalView;
use crate::apic::regs::spec::side_regs;
use crate::child::Handled;
use crate::child::mtrr::spec::{access, answered, slot, tlfs_name};
use crate::child::mtrr::{MTRR_CAP, SYSCFG};
use crate::child::spec::{gp, msr_answered};
use crate::exits::{IA32_DEBUGCTL, IA32_PRED_CMD, debugctl_ok};
use crate::record::Record;
use crate::root::spec::{completed, edx_eax, with_edx_eax};
use crate::switch::exited::cut_held;
use crate::switch::handled::{lemma_completed, lemma_cut_held_b, lemma_raised, lemma_redo};
use crate::switch::stage_b::access::lemma_wrmsr_b;
use crate::switch::stage_b::hlt::{lemma_completed_from, lemma_past_written};
use crate::switch::stage_b::lemma_view_b_regs;
use crate::switch::synthetic::lemma_msr_read;
use crate::switch::view::lemma_held;
use crate::switch::{IA32_SPEC_CTRL, IA32_XSS};
use crate::vps::policy::spec::{lemma_mtrr_allowed, limits_ok};
use crate::vps::regs::Loc;
use crate::vps::regs::proofs::{lemma_loc, lemma_mtrr_name};
use crate::vps::regs::spec::{held, loc, names};

verus! {

/// hv-spec's effect of the RDMSR, or the WRMSR if `write`, of `msr` by VP `v` of state `s`, which
/// exit `m` reports, on registers `regs` (`exit::handled`'s, for `Exit::Msr`).
pub open spec fn effect(s: State, v: VpRef, msr: u32, write: bool, m: Report, regs: Regs) -> Regs {
    msr_effect(
        msr as nat,
        write,
        m,
        regs,
        cpuid_view(s, v),
        s.partitions[v.partition].policy,
        s.platform.backend,
    )
}

/// The premises of this module's lemmas, for record `rec` of child VP `v` of state `s`, and exit
/// `m` of an instruction `len` bytes long: the record's CPUID limits are those of the VP's CPUID
/// table (`vps::policy::spec::limits_ok`), its IA32_DEBUGCTL is 0, as a child's always is, hv owns
/// no CR0.PE, and its registers hold the delivery that the exit cut short (`cut_held`).
pub open spec fn serves<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    m: Report,
    len: u8,
) -> bool {
    &&& v.partition != ROOT
    &&& limits_ok(s.vp(v).cpuid, rec.limits)
    &&& rec.block.guest().reg(Reg::DebugCtl) == 0
    &&& rec.block.guest().cr0_owned.mask & 1 == 0
    &&& m.instruction_length == len as nat
    &&& cut_held(held(rec, rec.limits.features), m)
}

/// hv refuses the RDMSR, or the WRMSR if `write`, of `msr` by the VP of record `rec`, with #GP(0),
/// as `child::msr_exit` routes it, on CPUs that have SYSCFG if `syscfg`: a WRMSR to IA32_DEBUGCTL
/// that `debugctl_ok` rejects, IA32_SPEC_CTRL, a WRMSR to IA32_XSS of a value other than 0, an
/// access to IA32_PRED_CMD other than a WRMSR of 0 or 1 where the children's CPUID announces IBPB
/// (`exits::pred_cmd`, given the glue's IBPB as `has_ibpb`), or an access that
/// `child::mtrr::access` refuses.
pub open spec fn refuses<B: ControlBlock>(
    rec: Record<B>,
    msr: u32,
    write: bool,
    len: u8,
    syscfg: bool,
) -> bool {
    let g = rec.block.guest();
    if write && msr == IA32_DEBUGCTL {
        !debugctl_ok(edx_eax(g))
    } else if msr == IA32_SPEC_CTRL {
        true
    } else if msr == IA32_XSS {
        write && edx_eax(g) != 0
    } else if msr == IA32_PRED_CMD {
        !(write && has_ibpb() && edx_eax(g) <= 1)
    } else {
        answered(msr) && access(g, rec.mtrrs@, rec.limits, msr, write, len, syscfg).2 == gp()
    }
}

/// EDX:EAX, as hv reads it from record `rec`, is hv-spec's `wrmsr_value` of the registers that the
/// record holds, and of its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub(crate) proof fn lemma_value<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>)
    ensures
        wrmsr_value(held(rec, rec.limits.features)) == edx_eax(rec.block.guest()) as int,
        wrmsr_value(rec.view_b(l, pic).regs) == edx_eax(rec.block.guest()) as int,
{
    let (rax, rdx) = (name::RAX.0 as nat, name::RDX.0 as nat);
    let w = rec.view_b(l, pic);
    lemma_wrmsr_b(rec, l, pic);
    lemma_view_b_regs(rec, l, pic, rax);
    lemma_view_b_regs(rec, l, pic, rdx);
    assert(rec.view(w.events).regs == held(rec, rec.limits.features));
}

/// The MTRR `msr` that hv keeps at index `k` of a record's `mtrrs` (`child::mtrr::spec::slot`) is
/// hv-spec's `mtrr_reg`, whose register is the one at `k` (`tlfs_name`), which the record holds
/// there; IA32_MTRRCAP and SYSCFG are neither.
proof fn lemma_slot(msr: u32)
    ensures
        slot(msr) is Some == hv_spec::exit::handled::msr::mtrr_reg(msr as nat) is Some,
        msr == MTRRCAP || msr == SYSCFG ==> slot(msr) is None,
        slot(msr) matches Some(k) ==> {
            &&& k < 28
            &&& hv_spec::exit::handled::msr::mtrr_reg(msr as nat) == Some(tlfs_name(k as int))
            &&& names().contains(tlfs_name(k as int))
            &&& loc(tlfs_name(k as int)) == Loc::Mtrr(k)
            &&& name::MTRR_DEF_TYPE.0 <= tlfs_name(k as int) < name::TSC_AUX.0
            &&& !vlapic_names().contains(tlfs_name(k as int))
            &&& !apic_names().contains(tlfs_name(k as int))
        },
{
    broadcast use vstd::set_lib::range_set_properties;

    if let Some(k) = slot(msr) {
        let n = tlfs_name(k as int);
        assert(0x8_000e <= n <= 0x8_007a);
        assert(known_register(n));
        assert(names().contains(n));
    }
}

/// Registers `regs` with register `id`, outside the vLAPIC's names, set to `x`, under APIC side
/// `l` (`side_regs`), are `regs` under that side with `id` set to `x`.
pub(crate) proof fn lemma_side_insert(regs: Regs, l: LocalView, id: RegId, x: int)
    requires
        !vlapic_names().contains(id),
        !apic_names().contains(id),
    ensures
        side_regs(regs.insert(id, x), l) == side_regs(regs, l).insert(id, x),
{
    assert(side_regs(regs.insert(id, x), l) =~= side_regs(regs, l).insert(id, x));
}

/// hv-spec's effect of an access that hv refuses (`refuses`) is `msr_refused`, on registers `regs`
/// whose `wrmsr_value` is EDX:EAX as hv reads it from record `rec`.
proof fn lemma_effect_refused<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    msr: u32,
    write: bool,
    len: u8,
    syscfg: bool,
    m: Report,
    regs: Regs,
)
    requires
        v.partition != ROOT,
        limits_ok(s.vp(v).cpuid, rec.limits),
        syscfg == (s.platform.backend == Backend::Svm),
        refuses(rec, msr, write, len, syscfg),
        wrmsr_value(regs) == edx_eax(rec.block.guest()) as int,
    ensures
        effect(s, v, msr, write, m, regs) == msr_refused(regs, m),
{
    reveal(msr_effect);
    let value = edx_eax(rec.block.guest());
    if write && msr == IA32_DEBUGCTL {
        assert(!(value & !(1u64 | 2u64) == 0) ==> value >= 4) by (bit_vector);
    } else if msr != IA32_SPEC_CTRL {
        reveal(answered);
        reveal(access);
        lemma_slot(msr);
        if let Some(k) = slot(msr) {
            let n = tlfs_name(k as int);
            lemma_mtrr_allowed(s.vp(v).cpuid, rec.limits, n as u32, value);
            lemma_view_mtrr_valid(s, v, n, value as int);
        }
    }
}

/// hv's handling of a WRMSR to IA32_DEBUGCTL of a value that `debugctl_ok` accepts, of `len`
/// bytes, from record `before` to `after` (`child::write_debugctl`): IA32_DEBUGCTL stays 0 and the
/// instruction completes, which is hv-spec's `msr_written`, of the registers that `before` holds,
/// and of its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_debugctl<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    after: Record<B>,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        debugctl_ok(edx_eax(before.block.guest())),
        after == (Record { block: after.block, ..before }),
        after.block.guest() == completed(before.block.guest().with_reg(Reg::DebugCtl, 0), len),
    ensures
        held(after, after.limits.features) == effect(
            s,
            v,
            IA32_DEBUGCTL,
            true,
            m,
            held(before, before.limits.features),
        ),
        after.view_b(l, pic).regs == effect(
            s,
            v,
            IA32_DEBUGCTL,
            true,
            m,
            before.view_b(l, pic).regs,
        ),
{
    let g = before.block.guest();
    let regs = held(before, before.limits.features);
    let value = edx_eax(g);
    let g0 = g.with_reg(Reg::DebugCtl, 0);
    assert forall|r: Reg| #[trigger] g0.reg(r) == g.reg(r) by {}
    lemma_completed_from(before, after, g0, len);
    lemma_redo(regs, m);
    lemma_cut_held_b(before, m, l, pic);
    lemma_redo(before.view_b(l, pic).regs, m);
    lemma_past_written(regs, l, len as nat);
    lemma_value(before, l, pic);
    assert(value & !(1u64 | 2u64) == 0 ==> value < 4) by (bit_vector);
    reveal(msr_effect);
    reveal(msr_written);
}

/// hv's refusal of an access with #GP(0) (`refuses`), from record `before` to `after`, as
/// `switch::handled::lemma_raised` takes it, is hv-spec's `msr_refused`, of the registers that
/// `before` holds, and of its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_refused<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    after: Record<B>,
    msr: u32,
    write: bool,
    len: u8,
    syscfg: bool,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        syscfg == (s.platform.backend == Backend::Svm),
        refuses(before, msr, write, len, syscfg),
        ({
            let g = before.block.guest();
            let kept = if g.reg(Reg::Cr0) & 1 != 0 {
                Some(0u32)
            } else {
                None
            };
            &&& after == Record {
                block: after.block,
                redo: Some(hv_virt::event::Injection::Exception { vector: 13, error_code: kept }),
                redo_pic: after.redo_pic,
                ..before
            }
            &&& after.block.guest() == g.with_reg(
                Reg::Rflags,
                g.reg(Reg::Rflags) | hv_virt::reflect::RFLAGS_RF,
            )
        }),
    ensures
        held(after, after.limits.features) == effect(
            s,
            v,
            msr,
            write,
            m,
            held(before, before.limits.features),
        ),
        after.view_b(l, pic).regs == effect(s, v, msr, write, m, before.view_b(l, pic).regs),
{
    lemma_raised(before, after, 13, Some(0), l, pic);
    lemma_value(before, l, pic);
    lemma_effect_refused(
        s,
        v,
        before,
        msr,
        write,
        len,
        syscfg,
        m,
        held(before, before.limits.features),
    );
    lemma_effect_refused(s, v, before, msr, write, len, syscfg, m, before.view_b(l, pic).regs);
    reveal(msr_refused);
}

/// hv's WRMSR of EDX:EAX to the MTRR `msr`, of `len` bytes, which SetVpRegisters would take, from
/// record `before` to `after` (`child::mtrr::access`'s `Handled::Done`, on CPUs that have SYSCFG
/// if `syscfg`): the record's MTRR takes the value, and the instruction completes, which is
/// hv-spec's `msr_written` of the registers with the MTRR's set, of the registers that `before`
/// holds, and of its stage B model with any APIC side `l` and the PIC's vector `pic`.
pub proof fn lemma_mtrr_written<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    after: Record<B>,
    msr: u32,
    len: u8,
    syscfg: bool,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        syscfg == (s.platform.backend == Backend::Svm),
        answered(msr),
        (after.block.guest(), after.mtrrs@, Handled::Done) == access(
            before.block.guest(),
            before.mtrrs@,
            before.limits,
            msr,
            true,
            len,
            syscfg,
        ),
        after == (Record { block: after.block, mtrrs: after.mtrrs, ..before }),
    ensures
        held(after, after.limits.features) == effect(
            s,
            v,
            msr,
            true,
            m,
            held(before, before.limits.features),
        ),
        after.view_b(l, pic).regs == effect(s, v, msr, true, m, before.view_b(l, pic).regs),
{
    reveal(answered);
    reveal(access);
    lemma_slot(msr);
    let k = slot(msr)->Some_0;
    let n = tlfs_name(k as int);
    let g = before.block.guest();
    let value = edx_eax(g);
    let (f, regs) = (before.limits.features, held(before, before.limits.features));
    let mid = Record { mtrrs: after.mtrrs, ..before };
    lemma_mtrr_name(k);
    assert forall|i: nat|
        #![trigger names().contains(i)]
        names().contains(i) && i != n implies held(mid, f)[i] == regs[i] by {
        if i != hv_spec::abi::xsave::XSAVE_REST {
            lemma_loc(i);
        }
    }
    assert(held(mid, f) =~= regs.insert(n, value as int));
    lemma_completed(mid, after, len, m, l, pic);
    lemma_value(before, l, pic);
    lemma_side_insert(regs, l, n, value as int);
    assert(mid.view_b(l, pic).regs == before.view_b(l, pic).regs.insert(n, value as int));
    lemma_mtrr_allowed(s.vp(v).cpuid, before.limits, n as u32, value);
    lemma_view_mtrr_valid(s, v, n, value as int);
    reveal(msr_effect);
    reveal(msr_written);
}

/// What hv answers in EDX:EAX to an RDMSR of `msr`, one that it answers itself
/// (`child::mtrr::spec::answered`), from record `rec`: `MTRR_CAP` for IA32_MTRRCAP, 0 for SYSCFG,
/// and an MTRR's value in the record.
pub open spec fn mtrr_read<B: ControlBlock>(rec: Record<B>, msr: u32) -> u64 {
    if msr == MTRRCAP {
        MTRR_CAP
    } else if msr == SYSCFG {
        0
    } else {
        rec.mtrrs@[slot(msr)->Some_0 as int]
    }
}

/// hv's answer to an RDMSR of IA32_MTRRCAP, SYSCFG, or an MTRR that it keeps, `msr`, of `len`
/// bytes, which it doesn't refuse (`child::mtrr::access`'s `Handled::Done`, on CPUs that have
/// SYSCFG if `syscfg`), from record `before` to `after`, with `mtrr_read` in EDX:EAX and the
/// instruction completed, through record `mid` (`child::spec::msr_answered`): hv-spec's
/// `mtrr_effect`, which reads `MTRR_CAP`, 0, or the MTRR's register, of the registers that `before`
/// holds, and of its stage B model with any APIC side `l` and the PIC's vector `pic`. `mtrr_read`
/// is the value that `access` answers, so the guest that `access` gives is the one that
/// `msr_answered` ends in.
pub proof fn lemma_mtrr_read<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    mid: Record<B>,
    after: Record<B>,
    msr: u32,
    len: u8,
    syscfg: bool,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        syscfg == (s.platform.backend == Backend::Svm),
        answered(msr),
        access(before.block.guest(), before.mtrrs@, before.limits, msr, false, len, syscfg).2
            == Handled::Done,
        mid == (Record { block: mid.block, ..before }),
        after == (Record { block: after.block, ..before }),
        msr_answered(before.block, mid.block, after.block, mtrr_read(before, msr), len),
    ensures
        held(after, after.limits.features) == effect(
            s,
            v,
            msr,
            false,
            m,
            held(before, before.limits.features),
        ),
        after.view_b(l, pic).regs == effect(s, v, msr, false, m, before.view_b(l, pic).regs),
        access(before.block.guest(), before.mtrrs@, before.limits, msr, false, len, syscfg).0
            == completed(with_edx_eax(before.block.guest(), mtrr_read(before, msr)), len),
{
    reveal(answered);
    reveal(access);
    lemma_slot(msr);
    let regs = held(before, before.limits.features);
    let w = before.view_b(l, pic);
    lemma_msr_read(before, mid, after, mtrr_read(before, msr), len, m, l, pic);
    if let Some(k) = slot(msr) {
        let n = tlfs_name(k as int);
        assert(0x8_000e <= n <= 0x8_007a);
        assert(known_register(n));
        lemma_held(before, w.events, n);
        assert(before.view(w.events).regs == regs);
        assert(reg_value(w.regs, n) == reg_value(regs, n));
    }
    reveal(msr_effect);
}

/// hv's handling of a WRMSR of 0 or 1 to IA32_PRED_CMD, of `len` bytes, from record `before` to
/// `after`, where the children's CPUID announces IBPB (`has_ibpb`), which the glue takes
/// (`exits::pred_cmd`'s `Ibpb` or `Nothing`, given the glue's IBPB as `has_ibpb`): IBPB, for 1,
/// changes no register, and the instruction completes, which is hv-spec's `msr_written`, of the
/// registers that `before` holds, and of its stage B model with any APIC side `l` and the PIC's
/// vector `pic`.
pub proof fn lemma_pred_cmd<B: ControlBlock>(
    s: State,
    v: VpRef,
    before: Record<B>,
    after: Record<B>,
    len: u8,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        serves(s, v, before, m, len),
        has_ibpb(),
        edx_eax(before.block.guest()) <= 1,
        after == (Record { block: after.block, ..before }),
        after.block.guest() == completed(before.block.guest(), len),
    ensures
        held(after, after.limits.features) == effect(
            s,
            v,
            IA32_PRED_CMD,
            true,
            m,
            held(before, before.limits.features),
        ),
        after.view_b(l, pic).regs == effect(
            s,
            v,
            IA32_PRED_CMD,
            true,
            m,
            before.view_b(l, pic).regs,
        ),
{
    let g = before.block.guest();
    let regs = held(before, before.limits.features);
    lemma_completed_from(before, after, g, len);
    lemma_redo(regs, m);
    lemma_cut_held_b(before, m, l, pic);
    lemma_redo(before.view_b(l, pic).regs, m);
    lemma_past_written(regs, l, len as nat);
    lemma_value(before, l, pic);
    reveal(msr_effect);
    reveal(msr_written);
}

} // verus!
