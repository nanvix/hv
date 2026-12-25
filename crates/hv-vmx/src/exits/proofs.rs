// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The fields of a VM exit's report as hv-spec reads them (`abi::field`) are the bits that the
//! decoder reads of them, so its report describes the exit that it decodes (hv-virt's
//! `Exit::described`).

use hv_hwspec::bits::{bits, mask};
use hv_hwspec::vmx::exit_info::{
    EXIT_CPUID, EXIT_CR_ACCESS, EXIT_ENCLS, EXIT_EPT_MISCONFIG, EXIT_EPT_VIOLATION,
    EXIT_EXCEPTION_OR_NMI, EXIT_EXTERNAL_INTERRUPT, EXIT_GETSEC, EXIT_HLT, EXIT_INIT,
    EXIT_INTERRUPT_WINDOW, EXIT_INVD, EXIT_INVEPT, EXIT_INVVPID, EXIT_IO_INSTRUCTION,
    EXIT_MACHINE_CHECK, EXIT_MONITOR, EXIT_MWAIT, EXIT_NMI_WINDOW, EXIT_PAUSE,
    EXIT_PREEMPTION_TIMER, EXIT_RDMSR, EXIT_RDPMC, EXIT_TRIPLE_FAULT, EXIT_VMCALL, EXIT_VMCLEAR,
    EXIT_VMXON, EXIT_WBINVD, EXIT_WRMSR, EXIT_XSETBV,
};
use hv_spec::abi::field;
use hv_spec::exit as model;
use hv_virt::exit::Exit;
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

use crate::run;

verus! {

/// Interruption information `info` has its vector in bits 7:0, its type in bits 10:8, and its
/// error-code bit in bit 11 (§30.2.2), as hv-spec reads them, and an error code `code` is all of
/// its 32 bits.
pub(super) proof fn lemma_interruption(info: u32, code: u32)
    ensures
        field(info as nat, 0, 0x100) == (info & 0xff) as nat,
        field(info as nat, 8, 8) == ((info >> 8) & 7) as nat,
        (field(info as nat, 11, 2) == 1) == (info & 0x800 != 0),
        (field(info as nat, 31, 2) == 1) == (info & 0x8000_0000 != 0),
        field(code as nat, 0, 0x1_0000_0000) == code as nat,
{
    lemma2_to64();
    assert(info & 0xff == info % 0x100 && (info >> 8) & 7 == (info / 0x100) % 8 && (info & 0x800
        != 0) == ((info / 0x800) % 2 == 1) && (info & 0x8000_0000 != 0) == ((info / 0x8000_0000) % 2
        == 1)) by (bit_vector);
    assert(info as nat / 1 == info as nat) by (nonlinear_arith);
    assert(code as nat / 1 == code as nat) by (nonlinear_arith);
    lemma_small_mod(code as nat, 0x1_0000_0000);
}

/// A qualification `q` is all of its 64 bits, and its control register access's fields
/// (hv-hwspec's `vmx::exit_info::cr_access`) are its bits 3:0, 5:4, and 11:8 (Table 30-3).
pub(super) proof fn lemma_qualification(q: u64)
    ensures
        field(q as nat, 0, pow2(64)) == q as nat,
        bits(q, 3, 0) == q & 0xf,
        bits(q, 5, 4) == (q >> 4) & 3,
        bits(q, 11, 8) == (q >> 8) & 0xf,
{
    lemma2_to64();
    lemma2_to64_rest();
    assert(q as nat / 1 == q as nat) by (nonlinear_arith);
    lemma_small_mod(q as nat, pow2(64));
    assert(mask(3, 0) == 0xf && mask(5, 4) == 0x30 && mask(11, 8) == 0xf00) by (compute);
    assert((q & 0xf) >> 0u64 == q & 0xf && (q & 0x30) >> 4u64 == (q >> 4) & 3 && (q & 0xf00) >> 8u64
        == (q >> 8) & 0xf) by (bit_vector);
}

/// The basic exit reasons that `Exit::described` reads (Appendix C).
pub(crate) proof fn lemma_reasons()
    ensures
        EXIT_EXTERNAL_INTERRUPT == 1 && EXIT_TRIPLE_FAULT == 2 && EXIT_INIT == 3
            && EXIT_INTERRUPT_WINDOW == 7 && EXIT_NMI_WINDOW == 8 && EXIT_CPUID == 10,
        EXIT_GETSEC == 11 && EXIT_HLT == 12 && EXIT_INVD == 13 && EXIT_RDPMC == 15 && EXIT_VMCALL
            == 18 && EXIT_VMCLEAR == 19 && EXIT_VMXON == 27 && EXIT_CR_ACCESS == 28,
        EXIT_IO_INSTRUCTION == 30 && EXIT_RDMSR == 31 && EXIT_WRMSR == 32 && EXIT_MWAIT == 36
            && EXIT_MONITOR == 39 && EXIT_PAUSE == 40 && EXIT_EPT_VIOLATION == 48,
        EXIT_EPT_MISCONFIG == 49 && EXIT_INVEPT == 50 && EXIT_INVVPID == 53 && EXIT_WBINVD == 54
            && EXIT_XSETBV == 55 && EXIT_ENCLS == 60,
        EXIT_EXCEPTION_OR_NMI == 0 && EXIT_MACHINE_CHECK == 41 && EXIT_PREEMPTION_TIMER == 52,
{
    assert(EXIT_EXCEPTION_OR_NMI == 0 && EXIT_MACHINE_CHECK == 41 && EXIT_PREEMPTION_TIMER == 52)
        by (compute_only);
    assert(EXIT_EXTERNAL_INTERRUPT == 1 && EXIT_TRIPLE_FAULT == 2 && EXIT_INIT == 3
        && EXIT_INTERRUPT_WINDOW == 7 && EXIT_NMI_WINDOW == 8 && EXIT_CPUID == 10)
        by (compute_only);
    assert(EXIT_GETSEC == 11 && EXIT_HLT == 12 && EXIT_INVD == 13 && EXIT_RDPMC == 15 && EXIT_VMCALL
        == 18 && EXIT_VMCLEAR == 19 && EXIT_VMXON == 27 && EXIT_CR_ACCESS == 28) by (compute_only);
    assert(EXIT_IO_INSTRUCTION == 30 && EXIT_RDMSR == 31 && EXIT_WRMSR == 32 && EXIT_MWAIT == 36
        && EXIT_MONITOR == 39 && EXIT_PAUSE == 40 && EXIT_EPT_VIOLATION == 48) by (compute_only);
    assert(EXIT_EPT_MISCONFIG == 49 && EXIT_INVEPT == 50 && EXIT_INVVPID == 53 && EXIT_WBINVD == 54
        && EXIT_XSETBV == 55 && EXIT_ENCLS == 60) by (compute_only);
}

/// An exit `e` that ran the guest, with an NMI's or a machine check's report `m`, is that exit, or
/// an unsupported one, of which `Exit::described` says nothing.
pub(crate) proof fn lemma_acted_on(m: model::ExitInfo, e: Exit)
    requires
        e.described(m),
        e.entered(),
        e.wf(),
        !(e is Unsupported),
    ensures
        Exit::Nmi.described(m) <==> e is Nmi,
        (Exit::MachineCheck { entry: false }).described(m) <==> e is MachineCheck,
{
    lemma_reasons();
}

/// Every report `m` of exit `raw` (`run::spec::reported`) describes exit `e` where `raw`'s own
/// report does: the two agree on every field but the VM-exit instruction information, which
/// `Exit::described` doesn't read.
pub(super) proof fn lemma_reported(raw: run::Exit, e: Exit)
    requires
        e.described(run::spec::report(raw)),
    ensures
        forall|m: model::ExitInfo| #[trigger] run::spec::reported(raw, m) ==> e.described(m),
{
    assert forall|m: model::ExitInfo| #[trigger] run::spec::reported(raw, m) implies e.described(
        m,
    ) by {
        assert(m == model::ExitInfo {
            instruction_info: m.instruction_info,
            ..run::spec::report(raw)
        });
    }
}

} // verus!
