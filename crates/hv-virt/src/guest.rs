// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The guest state that a control block holds: registers, activity, and what blocks events.
//! INIT and SIPI are hv-level signals on every platform (`signal::ApSignal`), so hv never enters
//! a VP that waits for a SIPI: it parks the CPU instead, and never depends on the CPU's
//! wait-for-SIPI activity state, which nested VMX lacks (docs/nested-probe.md).

use vstd::prelude::*;

use crate::caps::{Caps, Intercepts};
use crate::event::Injection;
use crate::filter::Filter;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Segment {
    Es,
    Cs,
    Ss,
    Ds,
    Fs,
    Gs,
    Ldtr,
    Tr,
}

/// A guest register in a VP's control block, which also holds the registers that the hardware's
/// control structure lacks (VMX: the general registers but RSP, CR2, DR0 to DR3, and DR6). The
/// world switch saves the others (XCR0 and the XSAVE state, and the system-call MSRs) beside it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reg {
    /// A general-purpose register by number: 0 RAX, 1 RCX, 2 RDX, 3 RBX, 4 RSP, 5 RBP, 6 RSI,
    /// 7 RDI, and 8 to 15 R8 to R15.
    Gpr(u8),
    Rip,
    Rflags,
    Cr0,
    Cr2,
    Cr3,
    Cr4,
    /// A debug-address register by number, 0 to 3.
    Dr(u8),
    Dr6,
    Dr7,
    /// The debug exceptions that wait for delivery, in the TLFS's layout: B0 to B3 (bits 3:0) and
    /// single step (4), with the bits above reserved (the TLFS's pending-debug-exception register;
    /// VMX: the backend converts it to and from the guest's pending debug exceptions). INIT clears
    /// them. No other setter changes them, single step included: hv sets single step itself where
    /// the processor would raise that trap, as it completes an instruction while RFLAGS.TF is set
    /// and IA32_DEBUGCTL.BTF clear.
    PendingDebug,
    Efer,
    Pat,
    DebugCtl,
    SysenterCs,
    SysenterEsp,
    SysenterEip,
    Selector(Segment),
    Base(Segment),
    Limit(Segment),
    /// A segment's attributes, in the layout of VMX's access rights and of the TLFS's segment
    /// attributes. A segment that isn't present is unusable.
    Attributes(Segment),
    GdtrBase,
    GdtrLimit,
    IdtrBase,
    IdtrLimit,
}

impl Reg {
    /// The register exists: general registers are numbered 0 to 15, and debug-address registers
    /// 0 to 3.
    pub open spec fn spec_wf(self) -> bool {
        match self {
            Reg::Gpr(n) => n < 16,
            Reg::Dr(n) => n < 4,
            _ => true,
        }
    }

    #[verifier::when_used_as_spec(spec_wf)]
    pub fn wf(self) -> (r: bool)
        ensures
            r == self.wf(),
    {
        match self {
            Reg::Gpr(n) => n < 16,
            Reg::Dr(n) => n < 4,
            _ => true,
        }
    }

    /// `v` fits in the register: selectors, attributes, and the descriptor-table limits have 16
    /// bits, segment limits and SYSENTER_CS 32, the pending debug exceptions 5, and the others 64.
    pub open spec fn spec_fits(self, v: u64) -> bool {
        match self {
            Reg::Selector(_) | Reg::Attributes(_) | Reg::GdtrLimit | Reg::IdtrLimit => v <= 0xffff,
            Reg::Limit(_) | Reg::SysenterCs => v <= 0xffff_ffff,
            Reg::PendingDebug => v < 0x20,
            _ => true,
        }
    }

    #[verifier::when_used_as_spec(spec_fits)]
    pub fn fits(self, v: u64) -> (r: bool)
        ensures
            r == self.fits(v),
    {
        match self {
            Reg::Selector(_) | Reg::Attributes(_) | Reg::GdtrLimit | Reg::IdtrLimit => v <= 0xffff,
            Reg::Limit(_) | Reg::SysenterCs => v <= 0xffff_ffff,
            Reg::PendingDebug => v < 0x20,
            _ => true,
        }
    }
}

/// The bits of CR0 or CR4 that hv owns (`mask`), and what the guest reads for them (`shadow`).
/// The guest can't change owned bits: its writes that would change what it reads for them exit,
/// and its other writes leave them (VMX: the guest/host mask and the read shadow; SVM: the
/// register's read and write intercepts, with hv emulating the reads).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owned {
    pub mask: u64,
    pub shadow: u64,
}

/// The bits of CR0 that hv owns in every child's block: NW (29) and CD (30). VM entries and exits
/// never load them, so a child that set them would change how the CPU caches memory for the root
/// and for hv.
pub const CHILD_CR0: u64 = (1 << 29) | (1 << 30);

/// The bits of CR4 that hv owns in every child's block: KL (19), CET (23), PKS (24), UINTR (25),
/// and FRED (32). Neither VM transitions nor hv switch these features' state for children (VMX:
/// the IWKey, the CET and PKRS registers, the user-interrupt state, the FRED registers), and
/// hiding a feature from CPUID doesn't stop a MOV to CR4 from enabling it.
pub const CHILD_CR4: u64 = (1 << 19) | (1 << 23) | (1 << 24) | (1 << 25) | (1 << 32);

impl Owned {
    /// hv owns all of `bits`.
    pub open spec fn spec_owns(self, bits: u64) -> bool {
        self.mask & bits == bits
    }

    #[verifier::when_used_as_spec(spec_owns)]
    pub fn owns(self, bits: u64) -> (r: bool)
        ensures
            r == self.owns(bits),
    {
        self.mask & bits == bits
    }

    /// What the guest reads from the register whose actual value is `actual`: the shadow's bits
    /// where hv owns them, and the actual value's elsewhere.
    pub open spec fn spec_visible(self, actual: u64) -> u64 {
        (actual & !self.mask) | (self.shadow & self.mask)
    }

    #[verifier::when_used_as_spec(spec_visible)]
    pub fn visible(self, actual: u64) -> (r: u64)
        ensures
            r == self.visible(actual),
    {
        (actual & !self.mask) | (self.shadow & self.mask)
    }

    /// Whether the guest's MOV of `value` to the register exits: exactly when `value` differs from
    /// what the guest reads in a bit that hv owns. The backend runs the other writes, or completes
    /// them as VMX would run them, and they leave the owned bits (VMX: §28.1.3).
    pub open spec fn write_exits(self, value: u64) -> bool {
        (value ^ self.shadow) & self.mask != 0
    }

    /// Whether the guest's LMSW of `source` to CR0 exits. LMSW writes bits 3:0, PE, MP, EM, and TS,
    /// but never clears PE, so it exits where hv owns PE and `source` sets it while the guest reads
    /// it clear, or where hv owns one of bits 3:1 in which `source` differs from what the guest
    /// reads.
    pub open spec fn lmsw_exits(self, source: u16) -> bool {
        let v = source as u64;
        ||| self.mask & 1 != 0 && v & 1 != 0 && self.shadow & 1 == 0
        ||| (v ^ self.shadow) & self.mask & 0xe != 0
    }

    /// Whether the guest's CLTS exits: CLTS clears CR0's TS (bit 3), so it exits where hv owns TS
    /// and the guest reads it set.
    pub open spec fn clts_exits(self) -> bool {
        self.mask & 8 != 0 && self.shadow & 8 != 0
    }
}

/// A VP's activity state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Activity {
    Active,
    /// Halted until its next interrupt.
    Halted,
    /// Reset by INIT, and waiting for a SIPI.
    WaitForSipi,
    /// Stopped by a triple fault until its VMM resets it.
    Shutdown,
}

impl Activity {
    /// hv can enter a guest in this state: active, or halted on CPUs that support the halted
    /// state (VMX: the HLT activity state). Otherwise hv parks the CPU, or waits itself for a
    /// halted VP's next event.
    pub open spec fn spec_enterable(self, caps: Caps) -> bool {
        match self {
            Activity::Active => true,
            Activity::Halted => caps.halt_state,
            _ => false,
        }
    }

    #[verifier::when_used_as_spec(spec_enterable)]
    pub fn enterable(self, caps: Caps) -> (r: bool)
        ensures
            r == self.enterable(caps),
    {
        match self {
            Activity::Active => true,
            Activity::Halted => caps.halt_state,
            _ => false,
        }
    }
}

/// The bits that a backend keeps set in a guest's actual CR0, CR4, and IA32_EFER, whatever the
/// guest writes, and that the view holds: CR0.NE and CR4.VMXE under VMX, which VMX operation fixes
/// to 1 even with unrestricted guest; none under SVM, whose IA32_EFER.SVME, which VMRUN needs,
/// stays out of the view, which holds the guest's own EFER (svm-control-blocks.md, "EFER.SVME").
/// Each backend's block gives its own (`ControlBlock::fixed`). A guest's reset state holds them
/// beside the architectural values (`spec::real_mode`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fixed {
    pub cr0: u64,
    pub cr4: u64,
    pub efer: u64,
}

/// A control block's guest state and controls, as hv sees them. Only ghost code reads it; it's here,
/// outside `spec`, so that what a backend's block keeps for its contracts can hold it.
pub ghost struct Guest {
    /// The registers. A register absent from the map is 0.
    pub regs: Map<Reg, u64>,
    pub activity: Activity,
    /// Interrupts and NMIs wait for one more instruction, after STI, MOV SS, or POP SS.
    pub shadow: bool,
    /// An NMI handler runs and hasn't returned yet (IRET).
    pub nmi_blocked: bool,
    /// The event that the next entry injects.
    pub injection: Option<Injection>,
    pub interrupt_window: bool,
    pub nmi_window: bool,
    pub intercepts: Intercepts,
    /// The MSR accesses and the port I/O that exit.
    pub filter: Filter,
    /// The bits of CR0 and CR4 that hv owns. `regs` holds the registers' actual values.
    pub cr0_owned: Owned,
    pub cr4_owned: Owned,
    /// The guest timer's deadline, in the CPU's TSC ticks (not the guest's), if hv armed it.
    pub timer: Option<u64>,
    /// What the guest's TSC adds to the CPU's, modulo 2^64 (VMX: TSC offsetting; SVM:
    /// TSC_OFFSET): RDTSC, RDTSCP, and reads of IA32_TIME_STAMP_COUNTER that don't exit return the
    /// CPU's TSC plus the offset. A child's offset is its partition's, and the root's is 0. Writes
    /// aren't offset (VMX: one that doesn't exit sets the CPU's TSC), so a child's filter
    /// intercepts them.
    pub tsc_offset: u64,
    /// The physical address of the root of the partition's nested tables, which is also the tag
    /// under which CPUs cache the partition's translations (VMX: the EPT root; SVM: nCR3).
    pub nested_root: u64,
    /// The VP's tag for its guest-linear translations (VMX: its VPID; SVM: the backend tags them
    /// with ASIDs, each of which stands for one VP tag and one nested root on its CPU).
    pub vp_tag: u64,
}

} // verus!
