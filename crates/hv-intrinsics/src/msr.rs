// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Model-specific registers: `rdmsr` and `wrmsr` (SDM Vol. 4).
//!
//! [`read`]'s `rdmsr` is `nomem`: it touches no memory, so the compiler may move memory accesses
//! across a read, and a read's callers mustn't rely on its order relative to them. `wrmsr` isn't
//! `nomem`, so the compiler doesn't move memory accesses across it: a write can change how memory
//! behaves (PAT, the MTRRs, the FS and GS bases) or reach a device, such as an IPI that the
//! x2APIC's ICR sends to a CPU that reads memory that hv wrote before the write. [`try_read`]'s
//! `rdmsr` and [`try_write`]'s `wrmsr` are neither `nomem` nor `nostack`: the #GP that they may
//! raise pushes a frame onto the stack, and hv's handler reads the fixup table.
//!
//! The wrappers of `rdmsr` and `wrmsr` are in [`crate::hardware`], with the model of what each one
//! does, as `read_msr`, `write_msr`, `try_read_msr`, and `try_write_msr`.

use core::arch::asm;
use vstd::prelude::*;

pub use crate::hardware::{
    read_msr as read, try_read_msr as try_read, try_write_msr as try_write, write_msr as write,
};

verus! {

/// Makes every earlier store globally visible before a later `wrmsr` runs. A `wrmsr` to an x2APIC
/// register isn't serializing, so without this an IPI may reach its target before the stores that
/// it announces do (SDM Vol. 3A §13.12.3: `mfence`, then `lfence`).
#[verifier::external_body]
pub fn fence()
    opens_invariants none
    no_unwind
{
    // SAFETY: `mfence` and `lfence` only order the processor's memory accesses and instructions.
    unsafe { asm!("mfence", "lfence", options(nostack, preserves_flags)) };
}

} // verus!
