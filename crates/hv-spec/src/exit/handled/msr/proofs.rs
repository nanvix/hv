// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the effects of a child's XSETBV and MSR accesses (`super`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;

use super::*;
use crate::abi::decode::vp::in_names;
use crate::abi::register_value_valid;
use crate::abi::registers::{EAX, EDX, word};
use crate::abi::xsave::table_result;
use crate::exit::{cpuid_dynamic, cpuid_result, cpuid_view};

verus! {

/// The table of view `cpuid` (`view_table`) gives what the view gives for each leaf and subleaf
/// that it holds.
pub proof fn lemma_view_table(
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    leaf: nat,
    subleaf: nat,
)
    requires
        ({
            ||| leaf == 1 && subleaf == 0
            ||| leaf == 7 && subleaf <= 1
            ||| leaf == 0xd && subleaf == 0
            ||| leaf == 0x8000_0001 && subleaf == 0
            ||| leaf == 0x8000_0008 && subleaf == 0
        }),
    ensures
        table_result(view_table(cpuid), leaf, subleaf) == cpuid(leaf, subleaf),
{
}

/// For a child's VP `v` in `s`, the table of its CPUID view (`view_table`) gives the MTRRs the
/// rules that its own table gives them (`abi::registers::mtrr_valid`): leaf 1's EDX and 8000_0008h's
/// EAX reach the view as the table has them, since neither reflects the VP's registers
/// (`exit::cpuid_dynamic`).
pub proof fn lemma_view_mtrr_valid(s: State, v: VpRef, id: RegId, value: int)
    requires
        v.partition != ROOT,
    ensures
        mtrr_valid(view_table(cpuid_view(s, v)), id, value) == mtrr_valid(s.vp(v).cpuid, id, value),
{
    let (view, t) = (view_table(cpuid_view(s, v)), s.vp(v).cpuid);
    lemma_view_table(cpuid_view(s, v), 1, 0);
    lemma_view_table(cpuid_view(s, v), 0x8000_0008, 0);
    reveal(cpuid_dynamic);
    assert(cpuid_view(s, v)(1, 0) == cpuid_result(s, v, 1, 0));
    assert(cpuid_view(s, v)(0x8000_0008, 0) == cpuid_result(s, v, 0x8000_0008, 0));
    assert(word(view, 1, 0, EDX) == word(t, 1, 0, EDX));
    assert(word(view, 0x8000_0008, 0, EAX) == word(t, 0x8000_0008, 0, EAX));
}

/// For a child's VP `v` in `s`, the table of its CPUID view (`view_table`) gives XCR0 the rule that
/// its own table gives it (`abi::registers::xcr0_valid`): leaf 0Dh's subleaf 0 reaches the view
/// with the EAX that the table has, the components that XCR0 may enable, since only its EBX follows
/// the VP's registers (`exit::cpuid_dynamic`).
pub proof fn lemma_view_xcr0_valid(s: State, v: VpRef, value: int)
    requires
        v.partition != ROOT,
    ensures
        xcr0_valid(view_table(cpuid_view(s, v)), value) == xcr0_valid(s.vp(v).cpuid, value),
{
    let (view, t) = (view_table(cpuid_view(s, v)), s.vp(v).cpuid);
    lemma_view_table(cpuid_view(s, v), 0xd, 0);
    reveal(cpuid_dynamic);
    assert(cpuid_view(s, v)(0xd, 0) == cpuid_result(s, v, 0xd, 0));
    assert(table_result(view, 0xd, 0).0 == table_result(t, 0xd, 0).0);
}

/// The register of an MTRR (`mtrr_reg`) is one of the MTRRs' names, which `abi::registers::valid`
/// checks with `abi::registers::mtrr_valid`, and no two MTRRs share one.
pub proof fn lemma_mtrr_reg(a: nat, b: nat)
    ensures
        mtrr_reg(a) matches Some(id) ==> {
            ||| id == reg(name::MTRR_DEF_TYPE)
            ||| in_names(id, name::MTRR_PHYS_BASE0, 7)
            ||| in_names(id, name::MTRR_PHYS_MASK0, 7)
            ||| in_names(id, name::MTRR_FIX64K_00000, 10)
        },
        mtrr_reg(a) is Some && mtrr_reg(a) == mtrr_reg(b) ==> a == b,
{
}

/// The values that hv's own writes give XCR0, IA32_XSS, and the MTRRs are ones that
/// SetVpRegisters takes for them, by the table of the VP's CPUID view (`view_table`): an XCR0
/// that `abi::registers::xcr0_valid` allows, IA32_XSS 0, and an MTRR's value that
/// `abi::registers::mtrr_valid` allows.
pub proof fn lemma_written_valid(t: Table, a: nat, id: RegId, value: int)
    requires
        ({
            ||| id == reg(name::XFEM) && xcr0_valid(t, value)
            ||| id == reg(name::XSS) && value == 0
            ||| mtrr_reg(a) == Some(id) && mtrr_valid(t, id, value)
        }),
    ensures
        register_value_valid(t, id, value),
{
    reveal(register_value_valid);
    lemma_mtrr_reg(a, a);
}

/// XSETBV keeps XCR0 one that SetVpRegisters takes for the table of the VP's CPUID view: it sets
/// only a value that `abi::registers::xcr0_valid` allows, or leaves XCR0 as it was.
pub proof fn lemma_xsetbv_valid(
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
)
    requires
        register_value_valid(view_table(cpuid), reg(name::XFEM), reg_value(regs, reg(name::XFEM))),
    ensures
        register_value_valid(
            view_table(cpuid),
            reg(name::XFEM),
            reg_value(xsetbv_effect(info, regs, cpuid), reg(name::XFEM)),
        ),
{
    reveal(xsetbv_effect);
    let xfem = reg(name::XFEM);
    let value = wrmsr_value(regs);
    if ecx(regs) == 0 && xcr0_valid(view_table(cpuid), value as int) {
        lemma_written_valid(view_table(cpuid), 0, xfem, value as int);
    } else {
        super::super::proofs::lemma_raised_frame(regs, GP_VECTOR, Some(0), xfem);
    }
}

} // verus!
