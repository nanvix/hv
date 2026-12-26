// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run page: the two root pages of a VP that `CREATE_VP` registers, which hv, hvdrv, and the
//! VMM share. They stay root memory, which hv reaches through its mapping of the root's RAM.
//!
//! - The [`ControlPage`] holds the exit message, the event to inject, the window requests, and
//!   `immediate_exit`, and, in a stage B partition, the APIC timer's deadline and the VPs to
//!   wake.
//! - The [`RegisterPage`] caches the VP's registers in the TLFS layout, so the VMM completes most
//!   exits without a call; `vp` says how hv keeps it coherent.
//!
//! The VMM can write the run page at any time, so hv reads each input that it uses once, when the
//! call that takes it starts, into its own memory, and checks it there; it writes its outputs when
//! the call or the dispatch ends.

use super::hypercall::PAGE_SIZE;
use super::message::Message;
use super::register::{InterruptState, PendingInterruption, SegmentRegister};
use super::vp::WakeSet;

/// Page 0 of a run page.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlPage {
    /// The exit message, once `DISPATCH_VP` returns `EXIT`.
    pub message: Message,
    /// An event for hv to inject, or zero: a [`PendingInterruption`] with only its pending bit,
    /// type, and vector set, for an external interrupt with a vector from 16 to 255 or an NMI
    /// (vector 2). Any other value fails `DISPATCH_VP` with `INVALID_PARAMETER`. hv takes it when
    /// the dispatch starts, as `ASSERT_INTERRUPT` would, and zeroes the field when the dispatch
    /// ends. So in a stage A partition, the external interrupt waits for CR8 as a fixed one does,
    /// even if it's the PIC's, which the VMM then delivers another way (docs/abi.md, "The run
    /// page"). In a stage B partition, an NMI becomes the VP's pending NMI in the same way, but the
    /// external interrupt is the PIC's: hv injects it outside the local APIC's IRR and ISR, only
    /// while the APIC accepts the PIC's interrupts, and takes it only once it has injected it.
    /// Then it zeroes the field when the dispatch ends; until then, the field stays as it is.
    pub injection: PendingInterruption,
    /// Nonzero makes hvdrv return `-EINTR` instead of dispatching. The VMM's kick handler sets it
    /// at any time, and hv never reads it.
    pub immediate_exit: u8,
    /// 1 asks hv to end the dispatch with an `X64_INTERRUPTION_DELIVERABLE` message once the VP
    /// can take an external interrupt of class `interrupt_priority`, and, in a stage B partition,
    /// once its local APIC accepts the PIC's interrupts; 0 doesn't. Other values fail
    /// `DISPATCH_VP` with `INVALID_PARAMETER`.
    pub interrupt_window: u8,
    /// The same as `interrupt_window`, for an NMI: once NMIs aren't blocked.
    pub nmi_window: u8,
    /// The priority class of the interrupt that the VMM waits to inject: its vector's high 4 bits,
    /// as the TLFS deliverability notifications' `InterruptPriority`. The VP can take it once
    /// RFLAGS.IF is set, no interrupt shadow or pending event blocks it, and CR8 is below the
    /// class; class 0, as for ExtINT, skips the CR8 check. An interrupt that hv holds back for CR8
    /// doesn't block it. Values above 15 fail `DISPATCH_VP` with `INVALID_PARAMETER`, and so does
    /// any value but 0 in a stage B partition, whose window waits only for the PIC's interrupt,
    /// which the TPR doesn't hold back.
    pub interrupt_priority: u8,
    /// Zero; hv doesn't read it.
    pub reserved0: [u8; 4],
    /// Stage B: when the VP's APIC timer is due next, in the root's TSC, at its armed TSC deadline
    /// or at the end of its count: the root's TSC at the return plus the cycles left until then,
    /// saturating at `u64::MAX`, or 1 if that has passed; 0 when the timer isn't armed, and for a
    /// count whose LVT entry is masked. It's 0 too for a count whose clock stands still. hv writes
    /// it whenever a `DISPATCH_VP` succeeds, and a failed one leaves it as it was. Zero in stage A.
    pub deadline: u64,
    /// Stage B: the root's TSC value at which hvdrv's timer for the VP is armed, or 0 for none;
    /// `u64::MAX` for a saturated deadline, for which hvdrv arms no timer: that deadline isn't
    /// below it, so the check below doesn't loop. hv reads it once per `DISPATCH_VP`, and ends the
    /// dispatch as `INTERRUPTED`, so that hvdrv re-arms its timer, whenever the VP's deadline, so
    /// converted, is below it, or is set while it's 0: before it enters the VP, and as soon as the
    /// VP moves its deadline while it runs.
    pub armed: u64,
    /// Stage B: the VPs of the partition that got an event while halted or waiting for a SIPI,
    /// which hvdrv wakes at the return that carries them. hv writes it whenever a `DISPATCH_VP`
    /// succeeds. It is empty except on `INTERRUPTED` or an `UNRECOVERABLE_EXCEPTION` exit that
    /// superseded the IPI return. A failed dispatch leaves it as it was.
    pub wake: WakeSet,
    /// Zero; hv doesn't read it.
    pub reserved: [u8; PAGE_SIZE - 320],
}

/// Page 1 of a run page: TLFS `HV_X64_REGISTER_PAGE`. hv rewrites it at every exit, and whenever
/// a call changes the VP's state. The VMM may change the fields that a dirty bit covers, and then
/// sets the bit; the others are read only here.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisterPage {
    /// [`REGISTER_PAGE_VERSION`].
    pub version: u16,
    /// 1: the page holds the VP's registers, as it does from `CREATE_VP` on.
    pub is_valid: u8,
    /// Zero.
    pub vtl: u8,
    /// The `DIRTY_` bits of the fields that the VMM changed; `vp` says which calls take the fields
    /// and clear the bits.
    pub dirty: u32,
    /// RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, and R8 to R15: [`Self::DIRTY_GENERAL_PURPOSE`].
    pub gp: [u64; 16],
    /// [`Self::DIRTY_INSTRUCTION_POINTER`]. The VMM sets RIP when it completes the instruction that
    /// exited, so a call that takes a dirty RIP also ends an STI or MOV SS interrupt shadow, as
    /// executing the instruction would, unless the call names the interrupt state itself.
    pub rip: u64,
    /// [`Self::DIRTY_FLAGS`].
    pub rflags: u64,
    /// Zero.
    pub reserved: u64,
    /// XMM0 to XMM5, which Hyper-V's fast hypercalls use: [`Self::DIRTY_XMM`].
    pub xmm: [u128; 6],
    /// ES, CS, SS, DS, FS, and GS: [`Self::DIRTY_SEGMENTS`].
    pub segments: [SegmentRegister; 6],
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub cr8: u64,
    pub efer: u64,
    pub dr7: u64,
    /// The register of the same name.
    pub pending_interruption: PendingInterruption,
    /// The register of the same name.
    pub interrupt_state: InterruptState,
    /// Zero.
    pub emulation_hints: u64,
    /// Zero.
    pub reserved_end: [u8; PAGE_SIZE - 424],
}

impl RegisterPage {
    pub const DIRTY_GENERAL_PURPOSE: u32 = 1 << 0;
    pub const DIRTY_INSTRUCTION_POINTER: u32 = 1 << 1;
    pub const DIRTY_XMM: u32 = 1 << 2;
    pub const DIRTY_SEGMENTS: u32 = 1 << 3;
    pub const DIRTY_FLAGS: u32 = 1 << 4;
    /// The dirty bits that must be zero.
    pub const DIRTY_RESERVED: u32 = !0b1_1111;
}

/// The version of the register page's layout.
pub const REGISTER_PAGE_VERSION: u16 = 1;

const _: () = {
    assert!(size_of::<ControlPage>() == PAGE_SIZE);
    assert!(core::mem::offset_of!(ControlPage, injection) == 256);
    assert!(core::mem::offset_of!(ControlPage, immediate_exit) == 264);
    assert!(core::mem::offset_of!(ControlPage, interrupt_priority) == 267);
    assert!(core::mem::offset_of!(ControlPage, deadline) == 272);
    assert!(core::mem::offset_of!(ControlPage, armed) == 280);
    assert!(core::mem::offset_of!(ControlPage, wake) == 288);
    assert!(core::mem::offset_of!(ControlPage, reserved) == 320);
    assert!(size_of::<RegisterPage>() == PAGE_SIZE);
    assert!(core::mem::offset_of!(RegisterPage, xmm) == 160);
    assert!(core::mem::offset_of!(RegisterPage, segments) == 256);
    assert!(core::mem::offset_of!(RegisterPage, cr0) == 352);
    assert!(core::mem::offset_of!(RegisterPage, pending_interruption) == 400);
};
