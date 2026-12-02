// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IDT: an interrupt gate for each exception vector, leading to its stub (SDM Vol. 3A
//! §7.10–§7.14). NMI, #DF, and #MC switch to stacks of their own. The bootstrap processor builds
//! the IDT once, and every CPU loads it.

use hv_intrinsics::segment;

use crate::exception::{self, VECTORS};
use crate::gdt::{CODE_SELECTOR, IST_DOUBLE_FAULT, IST_MACHINE_CHECK, IST_NMI};

const NMI: usize = 2;
const DOUBLE_FAULT: usize = 8;
const MACHINE_CHECK: usize = 18;

/// The type and flags of a gate: present, DPL 0, 64-bit interrupt gate.
const INTERRUPT_GATE: u64 = 0x8e;

/// The gates, each a pair of quadwords. Vectors beyond the exceptions are outside the IDT's limit,
/// so delivering one raises #GP.
static mut IDT: [[u64; 2]; VECTORS] = [[0; 2]; VECTORS];

/// Fills in the IDT.
///
/// # Safety
///
/// No other CPU runs, and no other code uses the IDT.
pub unsafe fn build() {
    let idt = &raw mut IDT;
    for (vector, stub) in exception::stubs().into_iter().enumerate() {
        let ist = match vector {
            NMI => IST_NMI,
            DOUBLE_FAULT => IST_DOUBLE_FAULT,
            MACHINE_CHECK => IST_MACHINE_CHECK,
            _ => 0,
        };
        // SAFETY: the caller guarantees that this is the only access to the IDT.
        unsafe { (*idt)[vector] = gate(stub, ist) };
    }
}

/// Loads the IDT on this CPU.
///
/// # Safety
///
/// [`build`] has filled in the IDT, and this CPU's TSS holds the IST stacks.
pub unsafe fn load() {
    // SAFETY: the caller guarantees that every gate leads to its stub, and the IDT is static.
    // NMIs lead to a handler that returns, and every other vector to one that stops hv.
    unsafe {
        segment::load_idt(
            &raw const IDT as u64,
            (size_of::<[[u64; 2]; VECTORS]>() - 1) as u16,
        )
    };
}

/// The IDT's linear address, which every CPU loads.
#[allow(dead_code, reason = "the VMCS host state, from vmx-enable, needs it")]
pub fn base() -> u64 {
    &raw const IDT as u64
}

/// The interrupt gate to `handler`, with the IST slot `ist` (0 for none).
fn gate(handler: u64, ist: u8) -> [u64; 2] {
    let low = (handler & 0xffff)
        | u64::from(CODE_SELECTOR) << 16
        | u64::from(ist) << 32
        | INTERRUPT_GATE << 40
        | (handler & 0xffff_0000) << 32;
    [low, handler >> 32]
}
