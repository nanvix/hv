// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The fields of a VM exit's report as hv-spec reads them (`abi::field`) are the bits that the
//! decoder reads of them, so its report describes the exit that it decodes (hv-virt's
//! `Exit::described`).

use hv_hwspec::bits::{bits, mask};
use hv_hwspec::vmx::exit_info::{
    EXIT_GETSEC, EXIT_INVD, EXIT_MONITOR, EXIT_MWAIT, EXIT_PAUSE, EXIT_RDPMC, EXIT_WBINVD,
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
        field(code as nat, 0, 0x1_0000_0000) == code as nat,
{
    lemma2_to64();
    assert(info & 0xff == info % 0x100 && (info >> 8) & 7 == (info / 0x100) % 8 && (info & 0x800
        != 0) == ((info / 0x800) % 2 == 1)) by (bit_vector);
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
pub(super) proof fn lemma_reasons()
    ensures
        EXIT_GETSEC == 11 && EXIT_INVD == 13 && EXIT_RDPMC == 15 && EXIT_MWAIT == 36 && EXIT_MONITOR
            == 39 && EXIT_PAUSE == 40 && EXIT_WBINVD == 54,
{
    assert(EXIT_GETSEC == 11 && EXIT_INVD == 13 && EXIT_RDPMC == 15 && EXIT_MWAIT == 36
        && EXIT_MONITOR == 39 && EXIT_PAUSE == 40 && EXIT_WBINVD == 54) by (compute_only);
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
