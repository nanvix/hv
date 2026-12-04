// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Events: interrupts for a VP, and translations of its guest-virtual addresses.

use hv_abi::event::{
    AssertInterruptInput, InterruptType, TranslateFlags, TranslateGvaInput, TranslateGvaOutput,
    TranslateResult,
};
use hv_abi::hypercall::CallCode;
use hv_abi::vp::VpIndex;

use crate::hvcall::{bytes, bytes_mut, hvcall};
use crate::{Partition, Result, Vp};

/// An event to make pending for a VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interrupt {
    /// A fixed interrupt, with a vector from 16 to 255.
    Fixed(u8),
    Nmi,
}

/// How a translation ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Translation {
    pub result: TranslateResult,
    /// The guest-physical address, if the walk succeeded.
    pub gpa: u64,
}

impl Partition {
    /// Makes `interrupt` pending for VP `vp`, from any thread and whatever the VP's state: hv
    /// injects it once the VP can take it.
    pub fn assert_interrupt(&self, vp: u32, interrupt: Interrupt) -> Result<()> {
        let (kind, vector) = match interrupt {
            Interrupt::Fixed(vector) => (InterruptType::FIXED, vector.into()),
            Interrupt::Nmi => (InterruptType::NMI, 0),
        };
        let input = AssertInterruptInput {
            partition: self.id,
            vp: VpIndex(vp),
            kind,
            vector,
            reserved: 0,
        };
        let (name, code) = ("ASSERT_INTERRUPT", CallCode::ASSERT_INTERRUPT);
        // SAFETY: Pending events aren't in the run page.
        unsafe { hvcall(&*self.device, name, code, bytes(&input), &mut []) }
    }
}

impl Vp {
    /// Translates `gva` as an access with `flags` would, in the state of the VP, which must be
    /// idle. The walk only reads the guest's page tables, and a walk that fails is a result.
    pub fn translate_gva(&self, gva: u64, flags: TranslateFlags) -> Result<Translation> {
        let input = TranslateGvaInput {
            partition: self.partition,
            vp: self.index,
            reserved: 0,
            flags,
            gva_page: gva >> 12,
        };
        let mut output = TranslateGvaOutput {
            result: TranslateResult::SUCCESS,
            reserved: 0,
            gpa_page: 0,
        };
        let (name, code) = ("TRANSLATE_GVA", CallCode::TRANSLATE_GVA);
        // SAFETY: A translation changes no state.
        unsafe {
            hvcall(
                &*self.device,
                name,
                code,
                bytes(&input),
                bytes_mut(&mut output),
            )
        }?;
        Ok(Translation {
            result: output.result,
            gpa: output.gpa_page << 12 | gva & 0xfff,
        })
    }
}
