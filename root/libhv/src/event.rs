// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Events: interrupts for a VP, and translations of its guest-virtual addresses.

use hv_abi::event::{
    AssertInterruptInput, AssertVirtualInterruptInput, InterruptControl, InterruptType,
    TranslateFlags, TranslateGvaInput, TranslateGvaOutput, TranslateResult,
};
use hv_abi::hypercall::CallCode;
use hv_abi::vp::{VpIndex, WakeSet};

use crate::hvcall::{bytes, bytes_mut, hvcall};
use crate::{Partition, Result, Vp};

/// An event to make pending for a VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interrupt {
    /// A fixed interrupt, with a vector from 16 to 255.
    Fixed(u8),
    Nmi,
}

/// An interrupt for the VPs whose APICs a destination names, in a stage B partition, as an IOAPIC
/// route or an MSI delivers it: TLFS `HvCallAssertVirtualInterrupt`'s (docs/abi.md, "Stage B").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirtualInterrupt {
    /// Fixed, lowest priority, NMI, or a pulse of LINT0 or LINT1.
    pub kind: InterruptType,
    /// Level-triggered, which sets the vector's TMR bit; edge-triggered otherwise.
    pub level_triggered: bool,
    /// A logical destination; a physical one, an APIC ID, otherwise.
    pub logical_destination: bool,
    pub destination: u64,
    /// A fixed or lowest-priority interrupt's vector, from 16 to 255; the other types ignore it.
    pub vector: u32,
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

    /// Stage B: asserts `interrupt` for the VPs that its destination names, from any thread, and
    /// returns those that were halted, which hvdrv has woken. A destination that names no VP drops
    /// the interrupt. Fails with `FEATURE_UNAVAILABLE` in a stage A partition.
    pub fn assert_virtual_interrupt(&self, interrupt: VirtualInterrupt) -> Result<WakeSet> {
        let mut control = u64::from(interrupt.kind.0);
        if interrupt.level_triggered {
            control |= InterruptControl::LEVEL_TRIGGERED;
        }
        if interrupt.logical_destination {
            control |= InterruptControl::LOGICAL_DESTINATION;
        }
        let input = AssertVirtualInterruptInput {
            partition: self.id,
            control: InterruptControl(control),
            destination: interrupt.destination,
            vector: interrupt.vector,
            vtl: 0,
            reserved: [0; 3],
        };
        let mut wake = WakeSet::default();
        let (name, code) = (
            "ASSERT_VIRTUAL_INTERRUPT",
            CallCode::ASSERT_VIRTUAL_INTERRUPT,
        );
        // SAFETY: As above.
        unsafe {
            hvcall(
                &*self.device,
                name,
                code,
                bytes(&input),
                bytes_mut(&mut wake),
            )
        }?;
        Ok(wake)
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
