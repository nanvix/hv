// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about IPIs under SVM: GIF 0 holds the IPIs that `svm::delivery` says it holds; with
//! R_INIT set, no IPI makes a processor take INIT; and AMD's ICR check is the SDM's with bit 12
//! added.

use vstd::prelude::*;

use super::*;
use crate::apic::DeliveryMode;
use crate::bits::*;
use crate::svm::delivery::*;

verus! {

/// In host mode with GIF 0, an INIT, an NMI, and a fixed interrupt stay pending, as
/// `svm::delivery::while_gif_clear` says of INITs, NMIs, and physical maskable interrupts.
pub proof fn lemma_gif_clear(r_init: bool, vector: u64)
    ensures
        ipi_effect(SvmCpuState::Host { gif: false, r_init }, DeliveryMode::Init, vector) == Some(
            SvmIpiEffect::Pending,
        ),
        ipi_effect(SvmCpuState::Host { gif: false, r_init }, DeliveryMode::Nmi, vector) == Some(
            SvmIpiEffect::Pending,
        ),
        ipi_effect(SvmCpuState::Host { gif: false, r_init }, DeliveryMode::Fixed, vector) == Some(
            SvmIpiEffect::Pending,
        ),
        while_gif_clear(GifEvent::Init) == WhileGifClear::HeldPending,
        while_gif_clear(GifEvent::Nmi) == WhileGifClear::HeldPending,
        while_gif_clear(GifEvent::Intr) == WhileGifClear::HeldPending,
{
}

/// With R_INIT set, no IPI makes a processor take INIT, in host mode or in a guest, whatever GIF
/// and the intercepts: an INIT is held pending, exits, or becomes #SX.
pub proof fn lemma_r_init_keeps_processor(cpu: SvmCpuState, mode: DeliveryMode, vector: u64)
    requires
        match cpu {
            SvmCpuState::Host { r_init, .. } => r_init,
            SvmCpuState::Guest { r_init, .. } => r_init,
        },
    ensures
        ipi_effect(cpu, mode, vector) != Some(SvmIpiEffect::Init),
{
}

/// The x2APIC ICR values that a WRMSR accepts on AMD processors are those that the SDM's check
/// accepts with bit 12 clear.
pub proof fn lemma_icr_reserved(icr: u64)
    ensures
        icr_reserved_clear(icr) == (crate::apic::icr_reserved_clear(icr) && !bit(icr, 12)),
{
    assert(mask(31, 20) == (u64::MAX >> 32u64) & (u64::MAX << 20u64));
    assert(mask(17, 16) == (u64::MAX >> 46u64) & (u64::MAX << 16u64));
    assert(mask(13, 12) == (u64::MAX >> 50u64) & (u64::MAX << 12u64));
    assert(mask(13, 13) == (u64::MAX >> 50u64) & (u64::MAX << 13u64));
    assert((icr & (((u64::MAX >> 32u64) & (u64::MAX << 20u64)) | ((u64::MAX >> 46u64) & (u64::MAX
        << 16u64)) | ((u64::MAX >> 50u64) & (u64::MAX << 12u64))) == 0) == (icr & (((u64::MAX
        >> 32u64) & (u64::MAX << 20u64)) | ((u64::MAX >> 46u64) & (u64::MAX << 16u64)) | ((u64::MAX
        >> 50u64) & (u64::MAX << 13u64))) == 0 && icr & (1u64 << 12u64) == 0)) by (bit_vector);
}

} // verus!
