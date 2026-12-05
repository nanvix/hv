// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about intercepts: a guest exits on an instruction or an exception only with a code that
//! `exit::code_allowed` admits, INVLPGB's intercept keeps INVLPGB from running in a guest, a guest
//! that VMRUN enters always exits on VMRUN, the permission maps' lookups read only words within the
//! maps that VMRUN checks, and the exits that can skip LOCK's or the privilege checks are
//! instruction intercepts'.

use vstd::prelude::*;

use super::*;
use crate::svm::caps::SvmCaps;
use crate::svm::vmrun::{IOPM_SIZE, MSRPM_SIZE, control_ok};

verus! {

/// An instruction exits only through an intercept that the controls set, so with a code that
/// `exit::code_allowed` admits.
pub proof fn lemma_outcome_allowed(c: Control, i: Instruction)
    requires
        instruction_wf(i),
    ensures
        instruction_outcome(c, i) matches Outcome::Exits(code) ==> code < 0xc0 && intercepted(
            c,
            code,
        ) && code_allowed(c, code),
{
}

/// An exception exits only through its intercept, with its exception's exit code, which
/// `exit::code_allowed` admits.
pub proof fn lemma_exception_allowed(c: Control, vector: u64, icebp: bool)
    requires
        vector < 32,
        exception_exits(c, vector, icebp),
    ensures
        exception_exit((VMEXIT_EXCP0 + vector) as u64),
        code_allowed(c, (VMEXIT_EXCP0 + vector) as u64),
{
}

/// INVLPGB and TLBSYNC exit only through INVLPGB's intercept, with a code that
/// `exit::code_allowed` admits, and with that intercept set, INVLPGB never runs in the guest.
pub proof fn lemma_tlbi_allowed(c: Control, sync: bool, invlpgb: bool, tlbi_ctl: bool)
    ensures
        tlbi_outcome(c, sync, invlpgb, tlbi_ctl) matches Outcome::Exits(code) ==> code
            == VMEXIT_INVLPGB && code_allowed(c, code),
        bit(c.intercept_misc3 as u64, 0) ==> tlbi_outcome(c, false, invlpgb, tlbi_ctl)
            != Outcome::Native,
{
}

/// A guest whose controls pass VMRUN's checks exits whenever it executes VMRUN, since the checks
/// require VMRUN's intercept (Table 15-7).
pub proof fn lemma_vmrun_exits(caps: SvmCaps, c: Control, save: Save)
    requires
        control_ok(caps, c, save),
    ensures
        instruction_outcome(c, Instruction::Vmrun) == Outcome::Exits(VMEXIT_VMRUN),
{
}

/// The words that `io_exits` and `msr_exits` read lie within the maps whose last bytes VMRUN
/// checks (`vmrun::map_ok`): an access of at most 4 ports reads IOPM bits below 10003h, and the
/// MSRPM's bits for the MSRs that it covers lie below C000h, within its first 6 KBytes.
pub proof fn lemma_lookups_in_maps(port: u16, i: u64, msr: u32, write: bool)
    requires
        i < 4,
    ensures
        port as u64 + i < 0x1_0003,
        (port as u64 + i) / 64 * 8 + 8 <= IOPM_SIZE,
        msrpm_range(msr) matches Some(r) ==> msrpm_bit(r, msr, write) < 0xc000 && msrpm_bit(
            r,
            msr,
            write,
        ) / 64 * 8 + 8 <= MSRPM_SIZE,
{
}

/// The exits that can carry an invalid LOCK prefix, or come from where the instruction's
/// privilege checks would stop it, are instruction intercepts' (`exit::instruction_exit`), whose
/// saved RIP addresses the instruction.
pub proof fn lemma_may_exit_instructions(code: u64)
    requires
        lock_may_exit(code) || privilege_may_exit(code),
    ensures
        instruction_exit(code),
{
}

} // verus!
