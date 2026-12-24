// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP calls (class 2): create and delete a child's VPs, dispatch them, and read and write their
//! registers and state.
//!
//! Each VP has a run page, two root pages that `CREATE_VP` registers: a control page and a
//! register page (`run_page`). The register page caches the VP's registers, and the VMM marks the
//! fields that it changes there dirty. The calls that read a VP's registers or state see the
//! dirty fields in place of hv's copy, and leave them dirty. The calls that set registers or
//! state, and `DISPATCH_VP`, take the dirty fields as values to set, below the ones that the call
//! names, and clear the dirty bits when they succeed. A reserved dirty bit fails these calls with
//! `INVALID_PARAMETER`, as a reserved bit of their input does. hv rewrites the register page
//! whenever a call changes the VP's state.
//!
//! The calls that set registers or state check each value on its own: its reserved bits, and the
//! features of the VP's CPUID table. The checks that tie registers together, as VM entry's do,
//! wait for `DISPATCH_VP`, so the VMM can restore a VP's state in any order. A stage B
//! partition's local APIC registers are the exception: their checks depend on each other, so
//! they have an order (docs/abi.md, "Stage B").

use super::hypercall::{CallCode, PAGE_SIZE};
use super::partition::PartitionId;
use super::register::RegisterAssoc;

impl CallCode {
    /// [`CreateVpInput`]. Creates a VP of a child in setup: idle, in its reset state (the
    /// architectural state after power-up, which docs/abi.md lists), with an empty CPUID table,
    /// which reports no features, so a VMM sets it before the VP's registers, and with its run
    /// page. Fails with `INVALID_PARAMETER` (reserved bits, or the two run-page frames are the
    /// same), `INVALID_PARTITION_ID` (not a child),
    /// `INVALID_PARTITION_STATE` (finalized), `INVALID_VP_INDEX` (at or above the partition's VP
    /// limit), `OBJECT_IN_USE` (the VP exists, or a frame is shared or a run page),
    /// `ACCESS_DENIED` (a frame isn't root RAM), or `INSUFFICIENT_MEMORY`.
    pub const CREATE_VP: Self = Self(0x0201);
    /// Fast: `RDX` holds the [`PartitionId`] and `R8` the [`VpIndex`]. Deletes an idle VP; its run
    /// page is the root's alone again. Fails with `INVALID_PARTITION_ID` (not a child),
    /// `INVALID_VP_INDEX` (no such VP), or `INVALID_VP_STATE` (running).
    pub const DELETE_VP: Self = Self(0x0202);
    /// Fast: `RDX` holds the [`PartitionId`] and `R8` the [`VpIndex`]; returns a
    /// [`DispatchOutcome`] in `RDX`. Runs the VP on the calling CPU, after it takes the run page's
    /// inputs, until an exit needs the VMM or hv returns the CPU with nothing for the VMM
    /// ([`DispatchOutcome::INTERRUPTED`]), or, in a stage B partition, until the VP halts with
    /// nothing to take ([`DispatchOutcome::HALTED`]). Fails with
    /// `INVALID_PARTITION_ID` (not a child), `INVALID_PARTITION_STATE` (setup),
    /// `INVALID_VP_INDEX`, `INVALID_VP_STATE` (running, or shut down), `FEATURE_UNAVAILABLE`
    /// (children can't run: hv can't switch their state, since its CPUs share no VMX
    /// capabilities for children, lack XSAVEC or XSAVES, lack IA32_TSC_AUX, have protection keys
    /// without XSAVE's PKRU component, or can't hold a child's XSAVE components in a page, or the
    /// calling CPU's IA32_TSC_AUX, XSAVE features or controls of IA32_SPEC_CTRL aren't the boot
    /// CPU's),
    /// `INVALID_PARAMETER` (an
    /// invalid run-page input), or `INVALID_REGISTER_VALUE` (an invalid dirty register, registers
    /// that fail VM entry's checks together, both the `PENDING_INTERRUPTION` and `PENDING_EVENT0`
    /// registers pending, or, in v0, 32-bit PAE paging mode), without entering the VP.
    pub const DISPATCH_VP: Self = Self(0x0203);
    /// [`VpRegistersHeader`], then `count` register names (4 bytes each); the output holds their
    /// values (16 bytes each), in order. Fails with `INVALID_PARAMETER` (reserved bits, or
    /// `count` above [`GET_REGISTERS_MAX`]), `INVALID_PARTITION_ID` (not a child),
    /// `INVALID_VP_INDEX`, `INVALID_VP_STATE` (running), or `UNKNOWN_REGISTER_NAME`.
    pub const GET_VP_REGISTERS: Self = Self(0x0204);
    /// [`VpRegistersHeader`], then `count` [`RegisterAssoc`]s. Sets all of them, in order, or
    /// none; in a stage B partition, each against the state that the earlier ones left. Fails as
    /// `GET_VP_REGISTERS` does (with [`SET_REGISTERS_MAX`]), or with
    /// `INVALID_REGISTER_VALUE` (a value, or a dirty field, that is invalid on its own: with a
    /// reserved bit set, or a feature that the VP's CPUID table doesn't report).
    pub const SET_VP_REGISTERS: Self = Self(0x0205);
    /// [`VpStateHeader`], then `count` root page numbers, which get the state; the output is a
    /// [`VpStateOutput`]. Fails with `INVALID_PARAMETER` (reserved bits, an unknown state, or
    /// `count` above [`VP_STATE_MAX_PAGES`]), `INVALID_PARTITION_ID` (not a child),
    /// `INVALID_VP_INDEX`, `INVALID_VP_STATE` (running), `FEATURE_UNAVAILABLE` (the state needs
    /// hv's APIC), `ACCESS_DENIED` (a page isn't root RAM), or `INSUFFICIENT_BUFFER` (too few
    /// pages). Even then, the output holds the state's size, so a VMM asks for the size with no
    /// pages (`count` 0), as with `WHvGetVirtualProcessorState`. The size follows only from the
    /// VP's CPUID table.
    pub const GET_VP_STATE: Self = Self(0x0206);
    /// [`VpStateHeader`], then `count` root page numbers, which hold the state. Fails as
    /// `GET_VP_STATE` does, with `INVALID_PARAMETER` (the state is malformed, or enables features
    /// that the VP's CPUID table doesn't), or with `INVALID_REGISTER_VALUE` (a dirty field that is
    /// invalid on its own).
    pub const SET_VP_STATE: Self = Self(0x0207);
}

/// A VP's index in its partition, below the per-partition VP limit that discovery reports.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VpIndex(pub u32);

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CreateVpInput {
    pub partition: PartitionId,
    pub vp: VpIndex,
    /// Zero: no flags are defined.
    pub flags: u32,
    /// The root page numbers of the run page's control page and register page.
    pub run_page: [u64; 2],
}

/// How `DISPATCH_VP` ended, in `RDX`. hv rewrites the register page either way.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DispatchOutcome(pub u64);

impl DispatchOutcome {
    /// The run ended with nothing for the VMM: a physical interrupt arrived, or hv reached one of
    /// the bounds that keep a child from holding a CPU in hv. It reflected an exception whose exit
    /// interrupted another event's delivery, which stays pending for the next dispatch, it handled
    /// 64 exits in a row itself, or it came to a second kick's exit in a row, a kick being hv's NMI
    /// from another CPU (provisional). hvdrv takes any pending interrupt, and dispatches again
    /// unless it has reasons to return to the VMM. In a stage B partition, the run page's wake
    /// set names the VPs that hvdrv wakes first. There a run also ends this way as soon as the
    /// VP's IPI gives a halted VP an event, so that hvdrv wakes that VP, and whenever the VP's
    /// timer deadline is below the run page's armed one, before an entry or as the VP moves it,
    /// so that hvdrv re-arms its timer.
    pub const INTERRUPTED: Self = Self(0);
    /// An exit needs the VMM: its message is in the control page.
    pub const EXIT: Self = Self(1);
    /// Stage B: the VP halted, or waits for a SIPI, with nothing that it can take. hvdrv waits
    /// for the run page's deadline, a wake, or a signal before it dispatches the VP again, which
    /// then returns `HALTED` at once if the VP still has nothing to take.
    pub const HALTED: Self = Self(2);
}

/// The VPs of a partition that hvdrv wakes, by index: bit `i % 8` of byte `i / 8` stands for VP
/// `i`, and the bit of an index without a VP is clear. hv reports one in the run page and in
/// `ASSERT_VIRTUAL_INTERRUPT`'s output (stage B).
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WakeSet(pub [u8; 32]);

/// The input header of `GET_VP_REGISTERS` and `SET_VP_REGISTERS`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VpRegistersHeader {
    pub partition: PartitionId,
    pub vp: VpIndex,
    /// The number of registers.
    pub count: u32,
}

/// The most registers that `GET_VP_REGISTERS` reads: its values fill the output page.
pub const GET_REGISTERS_MAX: u32 = (PAGE_SIZE / size_of::<u128>()) as u32;
/// The most registers that `SET_VP_REGISTERS` writes: its entries fill the input page.
pub const SET_REGISTERS_MAX: u32 =
    ((PAGE_SIZE - size_of::<VpRegistersHeader>()) / size_of::<RegisterAssoc>()) as u32;

/// A kind of VP state for `GET_VP_STATE` and `SET_VP_STATE`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StateType(pub u32);

impl StateType {
    /// The XSAVE state, in the compacted format of `XSAVES`, of every feature that the VP's
    /// CPUID table enables in XCR0 or `IA32_XSS`, sized as CPUID leaf 0Dh says.
    pub const XSAVE: Self = Self(1);
    /// The local APIC's registers, an [`InterruptControllerState`]: only with hv's APIC, in a
    /// stage B partition.
    pub const APIC: Self = Self(2);
}

/// The input header of `GET_VP_STATE` and `SET_VP_STATE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VpStateHeader {
    pub partition: PartitionId,
    pub vp: VpIndex,
    pub state: StateType,
    /// The number of pages that follow, from 0 to [`VP_STATE_MAX_PAGES`].
    pub count: u32,
    /// Zero.
    pub reserved: u32,
}

/// The most pages that `GET_VP_STATE` and `SET_VP_STATE` take: their numbers fill the input page.
pub const VP_STATE_MAX_PAGES: u32 =
    ((PAGE_SIZE - size_of::<VpStateHeader>()) / size_of::<u64>()) as u32;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VpStateOutput {
    /// The size of the state, in bytes, from the start of the first page. `GET_VP_STATE` writes
    /// it when it fails with `INSUFFICIENT_BUFFER` too.
    pub size: u64,
}

/// The [`StateType::APIC`] state: TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, the layout of the
/// Microsoft hypervisor's local APIC state, so that `virt_hv` reuses `virt_mshv`'s conversion.
/// Each field is the register as it reads in the VP's APIC mode; docs/abi.md ("Stage B") says
/// what `SET_VP_STATE` takes. The TPR isn't here: it's the VP's `CR8`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InterruptControllerState {
    pub apic_id: u32,
    pub apic_version: u32,
    pub apic_ldr: u32,
    pub apic_dfr: u32,
    pub apic_spurious: u32,
    pub apic_isr: [u32; 8],
    pub apic_tmr: [u32; 8],
    /// The IRR, whose bit 2 stands for a pending NMI, as Hyper-V's saved state keeps it: one that
    /// hv hasn't injected yet. Vectors below 16 never pend, so the bit is free.
    pub apic_irr: [u32; 8],
    pub apic_esr: u32,
    pub apic_icr_high: u32,
    pub apic_icr_low: u32,
    pub apic_lvt_timer: u32,
    pub apic_lvt_thermal: u32,
    pub apic_lvt_perfmon: u32,
    pub apic_lvt_lint0: u32,
    pub apic_lvt_lint1: u32,
    pub apic_lvt_error: u32,
    /// Zero: hv's APIC has no CMCI entry.
    pub apic_lvt_cmci: u32,
    /// The errors that the APIC detected since the last ESR write, which the next one latches.
    pub apic_error_status: u32,
    /// The initial count of the timer's one-shot and periodic modes, and zero in the others.
    pub apic_initial_count: u32,
    /// What's left of the timer's count: zero for a stopped one. `SET_VP_STATE` starts the count
    /// again with that much to go.
    pub apic_counter_value: u32,
    /// The timer's divide configuration.
    pub apic_divide_configuration: u32,
    /// Zero.
    pub apic_remote_read: u32,
}

const _: () = {
    assert!(size_of::<VpIndex>() == 4);
    assert!(size_of::<CreateVpInput>() == 32);
    assert!(size_of::<DispatchOutcome>() == 8);
    assert!(size_of::<VpRegistersHeader>() == 16);
    assert!(GET_REGISTERS_MAX == 256 && SET_REGISTERS_MAX == 127);
    assert!(size_of::<StateType>() == 4);
    assert!(size_of::<VpStateHeader>() == 24);
    assert!(VP_STATE_MAX_PAGES == 509);
    assert!(size_of::<VpStateOutput>() == 8);
    assert!(size_of::<WakeSet>() == 32);
    assert!(size_of::<InterruptControllerState>() == 176);
    assert!(core::mem::offset_of!(InterruptControllerState, apic_isr) == 20);
    assert!(core::mem::offset_of!(InterruptControllerState, apic_irr) == 84);
    assert!(core::mem::offset_of!(InterruptControllerState, apic_esr) == 116);
    assert!(core::mem::offset_of!(InterruptControllerState, apic_lvt_cmci) == 152);
    assert!(core::mem::offset_of!(InterruptControllerState, apic_remote_read) == 172);
};
