// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;
use vstd::set_lib::set_int_range;

use crate::caps::Intercepts;
use crate::event::{Injection, Interruptibility, Plan};
use crate::exit::{CrOp, Exit};
use crate::filter::spec::Filter;

use super::*;

verus! {

/// A guest's SYSCALL MSRs, IA32_STAR, IA32_LSTAR, IA32_CSTAR, and IA32_FMASK, and its
/// IA32_KERNEL_GS_BASE (`block::spec::syscall_msr`).
pub struct SyscallMsrs {
    pub star: u64,
    pub lstar: u64,
    pub cstar: u64,
    pub fmask: u64,
    pub kernel_gs_base: u64,
}

/// A control block's guest state and controls, as hv sees them.
pub struct Guest {
    /// The registers. A register absent from the map is 0.
    pub regs: Map<Reg, u64>,
    /// The SYSCALL MSRs and IA32_KERNEL_GS_BASE, if the backend switches them, so that its block
    /// holds them (SVM). `None` if it leaves them alone (VMX), and hv-vp switches them around a
    /// child's runs (`ControlBlock::switches_syscall`).
    pub syscall: Option<SyscallMsrs>,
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

/// A guest's state as a backend's entry checks read it, without hv's controls: its registers,
/// activity, and blocking (`Guest::state`, `Processor::accepts`).
pub struct GuestState {
    pub reg: spec_fn(Reg) -> u64,
    pub activity: Activity,
    pub shadow: bool,
    pub nmi_blocked: bool,
}

impl GuestState {
    /// The guest pages in 32-bit PAE mode: CR0.PG and CR4.PAE set, outside IA-32e mode
    /// (IA32_EFER.LMA clear). The entry checks then also read the page-directory pointers that
    /// the processor holds beside the registers (VMX: the PDPTEs), so hv refuses such a VP state
    /// in v0 rather than accept it by its registers alone.
    pub open spec fn pae(self) -> bool {
        &&& (self.reg)(Reg::Cr0) & 0x8000_0000 != 0
        &&& (self.reg)(Reg::Cr4) & 0x20 != 0
        &&& (self.reg)(Reg::Efer) & 0x400 == 0
    }
}

/// An LMSW that takes CR0 from `o` to `p` with IA32_EFER from `f` to `e`: it writes only bits 3:0,
/// never clears PE, and leaves IA32_EFER alone (SDM Vol. 2A, LMSW).
pub open spec fn lmsw_switch(o: u64, p: u64, f: u64, e: u64) -> bool {
    &&& p & !0xf == o & !0xf
    &&& o & 1 != 0 ==> p & 1 != 0
    &&& e == f
}

/// A MOV to CR0 that doesn't fault takes guest state `s`'s CR0 to `p` and its IA32_EFER to `e`
/// (SDM Vol. 3A §2.5, §11.8.5; Vol. 2B, MOV to control registers), with NE and ET set, NW clear, as
/// hv keeps it, and bits 63:32 clear:
/// - PG (bit 31) only with PE (bit 0), and WP (bit 16) where CR4.CET (bit 23) is set;
/// - IA32_EFER.LMA (bit 10) becomes LME (bit 8) ANDed with PG, and its other bits stay;
/// - IA-32e mode's activation, PG set with LME and the old PG clear, needs CR4.PAE (bit 5), CS.L
///   (bit 13 of its attributes) clear, and a TSS in TR that isn't 16-bit (type 1 or 3);
/// - clearing PG needs CR4.PCIDE (bit 17) clear, and not 64-bit mode (LMA with CS.L).
pub open spec fn mov_cr0_switch(s: GuestState, p: u64, e: u64) -> bool {
    let (o, f, cr4) = ((s.reg)(Reg::Cr0), (s.reg)(Reg::Efer), (s.reg)(Reg::Cr4));
    let cs_l = (s.reg)(Reg::Attributes(Segment::Cs)) & 0x2000 != 0;
    let tr = (s.reg)(Reg::Attributes(Segment::Tr)) & 0xf;
    &&& p & !0xc005_000f == 0x30
    &&& p & 0x8000_0000 != 0 ==> p & 1 != 0
    &&& cr4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0
    &&& e & !0x400 == f & !0x400
    &&& (e & 0x400 != 0) == (f & 0x100 != 0 && p & 0x8000_0000 != 0)
    &&& f & 0x100 != 0 && o & 0x8000_0000 == 0 && p & 0x8000_0000 != 0 ==> {
        &&& cr4 & 0x20 != 0 && !cs_l
        &&& tr != 1 && tr != 3
    }
    &&& p & 0x8000_0000 == 0 ==> cr4 & 0x2_0000 == 0 && !(f & 0x400 != 0 && cs_l)
}

/// Guest state `t` is the one that a mode switch leaves of `s` at CPL 0, outside virtual-8086 mode
/// (`Guest::cpl0`): an LMSW or a MOV to CR0 that the processor would complete
/// (`lmsw_switch`, `mov_cr0_switch`), which changes CR0 and IA32_EFER and nothing else
/// (`Processor::lemma_cr0_switch`).
pub open spec fn cr0_switch(s: GuestState, t: GuestState) -> bool {
    let (o, p) = ((s.reg)(Reg::Cr0), (t.reg)(Reg::Cr0));
    let (f, e) = ((s.reg)(Reg::Efer), (t.reg)(Reg::Efer));
    &&& t.activity == s.activity && t.shadow == s.shadow && t.nmi_blocked == s.nmi_blocked
    &&& forall|r: Reg| r != Reg::Cr0 && r != Reg::Efer ==> #[trigger] (t.reg)(r) == (s.reg)(r)
    &&& (s.reg)(Reg::Attributes(Segment::Ss)) & 0x60 == 0 && (s.reg)(Reg::Rflags) & 0x2_0000 == 0
    &&& lmsw_switch(o, p, f, e) || mov_cr0_switch(s, p, e)
}

/// Segment register `s` as one number, for what a processor holds in it (`processor::Run`): its base,
/// limit, selector, and attributes, each at its place in the TLFS's value of a segment register. Of
/// one that isn't usable, whose P (bit 7) is clear in hv-virt's view, only its selector, that it isn't
/// usable, and SS's DPL (bits 6:5), the guest's CPL. The processors' transitions may leave the rest
/// undefined, which no instruction observes (SDM Vol. 3C §29.3.2.2, §30.3.2), but for FS's and GS's
/// bases, which are MSRs too, with numbers of their own.
pub open spec fn segment_held(
    s: Segment,
    selector: u16,
    attributes: u16,
    limit: u32,
    base: u64,
) -> int {
    if attributes & 0x80 != 0 {
        base + 0x1_0000_0000_0000_0000 * limit + 0x1_0000_0000_0000_0000_0000_0000 * selector
            + 0x1_0000_0000_0000_0000_0000_0000_0000 * attributes
    } else {
        0x1_0000_0000_0000_0000_0000_0000 * selector + 0x1_0000_0000_0000_0000_0000_0000_0000 * (
        if s is Ss {
            attributes & 0x60
        } else {
            0
        })
    }
}

/// GDTR or IDTR as one number, for what a processor holds in it: its limit and base, each at its place
/// in the TLFS's value of a table register.
pub open spec fn table_held(limit: u32, base: u64) -> int {
    0x1_0000_0000_0000 * limit + 0x1_0000_0000_0000_0000 * base
}

impl Guest {
    pub open spec fn reg(self, r: Reg) -> u64 {
        if self.regs.contains_key(r) {
            self.regs[r]
        } else {
            0
        }
    }

    pub open spec fn with_reg(self, r: Reg, v: u64) -> Guest {
        Guest { regs: self.regs.insert(r, v), ..self }
    }

    /// The guest's state as the entry checks read it, without hv's controls (`GuestState`).
    pub open spec fn state(self) -> GuestState {
        GuestState {
            reg: |r: Reg| self.reg(r),
            activity: self.activity,
            shadow: self.shadow,
            nmi_blocked: self.nmi_blocked,
        }
    }

    /// What blocks events: RFLAGS.IF (bit 9), the shadow, and NMI blocking.
    pub open spec fn interruptibility(self) -> Interruptibility {
        Interruptibility {
            interrupt_flag: self.reg(Reg::Rflags) & 0x200 != 0,
            shadow: self.shadow,
            nmi_blocked: self.nmi_blocked,
        }
    }

    /// The guest with plan `p` for its next entry.
    pub open spec fn with_plan(self, p: Plan) -> Guest {
        Guest {
            injection: p.inject,
            interrupt_window: p.interrupt_window,
            nmi_window: p.nmi_window,
            ..self
        }
    }

    /// hv owns the bits of CR0 and CR4 that a child must never change natively (`CHILD_CR0`,
    /// `CHILD_CR4`).
    pub open spec fn child_owned(self) -> bool {
        self.cr0_owned.owns(CHILD_CR0) && self.cr4_owned.owns(CHILD_CR4)
    }

    /// A run of the guest can end in exit `e`: the exits that hv turns on or off happen only
    /// while on, the windows and the guest timer only when requested, MSR accesses and port I/O
    /// only where the filter intercepts them, and control-register accesses only to CR8 while its
    /// exits are on, or to CR0 or CR4 while hv owns some of its bits. A machine check exits during
    /// a run only where the exception bitmap has #MC, but can fail any entry.
    pub open spec fn allows_exit(self, e: Exit) -> bool {
        match e {
            Exit::ExternalInterrupt => self.intercepts.external_interrupt,
            Exit::Nmi => self.intercepts.nmi,
            Exit::Hlt => self.intercepts.hlt,
            Exit::Mwait => self.intercepts.mwait,
            Exit::Monitor => self.intercepts.monitor,
            Exit::Pause => self.intercepts.pause,
            Exit::Wbinvd => self.intercepts.wbinvd,
            Exit::Rdpmc => self.intercepts.rdpmc,
            Exit::Exception { vector, .. } => vector < 32 && self.intercepts.exceptions & (1u32
                << vector) != 0,
            Exit::MachineCheck { entry } => entry || self.intercepts.exceptions & (1u32 << 18u8)
                != 0,
            Exit::InterruptWindow => self.interrupt_window,
            Exit::NmiWindow => self.nmi_window,
            Exit::TimerExpired => self.timer is Some,
            Exit::Msr { msr, write } => (self.filter.msr)(msr, write),
            Exit::PortIo { port, size, .. } => self.filter.port_io_exits(port, size),
            Exit::CrAccess { cr, .. } => {
                ||| cr == 8 && self.intercepts.cr8
                ||| cr == 0 && self.cr0_owned.mask != 0
                ||| cr == 4 && self.cr4_owned.mask != 0
            },
            _ => true,
        }
    }

    /// The guest runs in 64-bit mode: IA-32e mode (IA32_EFER.LMA, bit 10) with CS.L (bit 13 of its
    /// attributes), as hv-hwspec's `CrState::mode64` has it.
    pub open spec fn mode64(self) -> bool {
        self.reg(Reg::Efer) & 0x400 != 0 && self.reg(Reg::Attributes(Segment::Cs)) & 0x2000 != 0
    }

    /// The source operand of the guest's MOV to a control register from general register `gpr`:
    /// the register in 64-bit mode, and its low 32 bits outside it.
    pub open spec fn cr_operand(self, gpr: u8) -> u64 {
        if self.mode64() {
            self.reg(Reg::Gpr(gpr))
        } else {
            self.reg(Reg::Gpr(gpr)) & 0xffff_ffff
        }
    }

    /// The guest's access `op` to CR0 (`cr` 0) or CR4 exits, as the interface says (`Owned`): a
    /// MOV to the register where its operand differs from what the guest reads in a bit that hv
    /// owns, LMSW and CLTS, which write only CR0, by `Owned::lmsw_exits` and `clts_exits`, and
    /// never a read, which takes hv's bits from the read shadow.
    pub open spec fn cr_access_exits(self, cr: u8, op: CrOp) -> bool {
        let owned = if cr == 0 {
            self.cr0_owned
        } else {
            self.cr4_owned
        };
        match op {
            CrOp::Write { gpr } => owned.write_exits(self.cr_operand(gpr)),
            CrOp::Read { .. } => false,
            CrOp::Lmsw { source } => cr == 0 && owned.lmsw_exits(source),
            CrOp::Clts => cr == 0 && owned.clts_exits(),
        }
    }

    /// The guest runs at CPL 0, outside virtual-8086 mode: SS's DPL (bits 6:5 of its attributes),
    /// which is the CPL, is 0, and RFLAGS.VM (bit 17) is clear. MOV to CR0, LMSW, and CLTS fault
    /// anywhere else before they can exit (SDM Vol. 3C §28.1.1; APM Vol. 2 Table 15-7).
    pub open spec fn cpl0(self) -> bool {
        self.reg(Reg::Attributes(Segment::Ss)) & 0x60 == 0 && self.reg(Reg::Rflags) & 0x2_0000 == 0
    }

    /// Exit `e`, where it's an access to CR0 or CR4, is one that exits as the interface says
    /// (`cr_access_exits`), with the guest state that the exit saved, an access to CR0 exits
    /// only at CPL 0 (`cpl0`), as the processor's own checks have it, and an access to CR8 is a
    /// MOV, since LMSW and CLTS write only CR0. The backend checks these rather than trusts them.
    pub open spec fn cr_exit_ok(self, e: Exit) -> bool {
        match e {
            Exit::CrAccess { cr, op } => {
                &&& (cr == 0 || cr == 4) ==> self.cr_access_exits(cr, op)
                &&& cr == 0 ==> self.cpl0()
                &&& cr == 8 ==> (op is Read || op is Write)
            },
            _ => true,
        }
    }
}

/// What an entry and the guest's run until the next exit change: the registers, the SYSCALL MSRs
/// that the block holds among them, the activity, and the blocking, which the guest's own execution
/// changes, and the injection, which the entry delivers or the exit reports as interrupted
/// (`ExitInfo::interrupted`). The controls stay, and so do the bits of CR0 and CR4 that hv owns,
/// which the guest can't change (`Owned`).
pub open spec fn ran(pre: Guest, post: Guest) -> bool {
    &&& post.injection is None
    &&& post.interrupt_window == pre.interrupt_window
    &&& post.nmi_window == pre.nmi_window
    &&& post.intercepts == pre.intercepts
    &&& post.filter == pre.filter
    &&& post.cr0_owned == pre.cr0_owned
    &&& post.cr4_owned == pre.cr4_owned
    &&& post.reg(Reg::Cr0) & pre.cr0_owned.mask == pre.reg(Reg::Cr0) & pre.cr0_owned.mask
    &&& post.reg(Reg::Cr4) & pre.cr4_owned.mask == pre.reg(Reg::Cr4) & pre.cr4_owned.mask
    &&& post.timer == pre.timer
    &&& post.tsc_offset == pre.tsc_offset
    &&& post.nested_root == pre.nested_root
    &&& post.vp_tag == pre.vp_tag
}

/// Segment register `s` of guest `g` has base `base`, limit `limit`, and attributes `attributes`.
pub open spec fn has_segment(g: Guest, s: Segment, base: u64, limit: u64, attributes: u64) -> bool {
    &&& g.reg(Reg::Base(s)) == base && g.reg(Reg::Limit(s)) == limit
    &&& g.reg(Reg::Attributes(s)) == attributes
}

/// Guest `g` is in real mode as RESET, INIT and a SIPI, and `CreateVp` leave a processor (SDM Vol.
/// 3A Table 12-1, §11.4), on a backend that keeps the bits of `fixed` set:
/// - active, with no shadow, NMI blocking, injection, or pending debug exception;
/// - CR0 with ET and `fixed.cr0` set, CD and NW as they may be, and no other bit; CR4 and IA32_EFER
///   with `fixed`'s bits alone; CR3 0, RFLAGS 2, DR7 400H, and RIP below 4 GBytes;
/// - CS with limit FFFFH, a base below 4 GBytes, and attributes 93H, as INIT leaves them, or 9BH,
///   an accessed execute/read code segment, as `CreateVp` gives them;
/// - SS, DS, ES, FS, and GS at 0, with limit FFFFH and attributes 93H, accessed read/write data;
///   LDTR at 0, with limit FFFFH and attributes 82H, an LDT; TR with selector 0, at 0, with limit
///   FFFFH and attributes 8BH, a busy 32-bit TSS; and GDTR and IDTR at 0 with limit FFFFH.
/// INIT keeps IA32_PAT, the SYSENTER MSRs, and IA32_DEBUGCTL, and `CreateVp` resets them, so the
/// predicate leaves them to the callers.
pub open spec fn real_mode(g: Guest, fixed: Fixed) -> bool {
    &&& g.activity == Activity::Active && !g.shadow && !g.nmi_blocked && g.injection is None
    &&& g.reg(Reg::PendingDebug) == 0
    &&& g.reg(Reg::Cr0) & !0x6000_0000 == 0x10 | fixed.cr0
    &&& g.reg(Reg::Cr4) == fixed.cr4 && g.reg(Reg::Efer) == fixed.efer
    &&& g.reg(Reg::Cr3) == 0 && g.reg(Reg::Rflags) == 2 && g.reg(Reg::Dr7) == 0x400
    &&& g.reg(Reg::Rip) < 0x1_0000_0000
    &&& g.reg(Reg::Limit(Segment::Cs)) == 0xffff && g.reg(Reg::Base(Segment::Cs)) < 0x1_0000_0000
    &&& g.reg(Reg::Attributes(Segment::Cs)) == 0x93 || g.reg(Reg::Attributes(Segment::Cs)) == 0x9b
    &&& has_segment(g, Segment::Ss, 0, 0xffff, 0x93) && has_segment(g, Segment::Ds, 0, 0xffff, 0x93)
    &&& has_segment(g, Segment::Es, 0, 0xffff, 0x93) && has_segment(g, Segment::Fs, 0, 0xffff, 0x93)
    &&& has_segment(g, Segment::Gs, 0, 0xffff, 0x93)
    &&& has_segment(g, Segment::Ldtr, 0, 0xffff, 0x82) && g.reg(Reg::Selector(Segment::Ldtr)) == 0
    &&& has_segment(g, Segment::Tr, 0, 0xffff, 0x8b) && g.reg(Reg::Selector(Segment::Tr)) == 0
    &&& g.reg(Reg::GdtrBase) == 0 && g.reg(Reg::GdtrLimit) == 0xffff
    &&& g.reg(Reg::IdtrBase) == 0 && g.reg(Reg::IdtrLimit) == 0xffff
}

impl View for Activity {
    type V = hv_spec::state::Activity;

    /// hv-spec's activity: a halted VP is active there, since halting is the guest's own
    /// business until an event wakes it.
    open spec fn view(&self) -> hv_spec::state::Activity {
        match self {
            Activity::Active | Activity::Halted => hv_spec::state::Activity::Active,
            Activity::WaitForSipi => hv_spec::state::Activity::WaitForSipi,
            Activity::Shutdown => hv_spec::state::Activity::Shutdown,
        }
    }
}

/// The number of segment register `s`, 0 to 7.
pub open spec fn segment_number(s: Segment) -> int {
    match s {
        Segment::Es => 0,
        Segment::Cs => 1,
        Segment::Ss => 2,
        Segment::Ds => 3,
        Segment::Fs => 4,
        Segment::Gs => 5,
        Segment::Ldtr => 6,
        Segment::Tr => 7,
    }
}

/// The segment register with number `i`.
pub open spec fn numbered_segment(i: int) -> Segment {
    match i as u8 {
        0 => Segment::Es,
        1 => Segment::Cs,
        2 => Segment::Ss,
        3 => Segment::Ds,
        4 => Segment::Fs,
        5 => Segment::Gs,
        6 => Segment::Ldtr,
        _ => Segment::Tr,
    }
}

/// A number for each well-formed register, 0 to 70: the general registers, the debug-address
/// registers, the parts of the segment registers, then the others.
pub open spec fn reg_number(r: Reg) -> int {
    match r {
        Reg::Gpr(n) => n as int,
        Reg::Dr(n) => 16 + n,
        Reg::Selector(s) => 20 + segment_number(s),
        Reg::Base(s) => 28 + segment_number(s),
        Reg::Limit(s) => 36 + segment_number(s),
        Reg::Attributes(s) => 44 + segment_number(s),
        Reg::Rip => 52,
        Reg::Rflags => 53,
        Reg::Cr0 => 54,
        Reg::Cr2 => 55,
        Reg::Cr3 => 56,
        Reg::Cr4 => 57,
        Reg::Dr6 => 58,
        Reg::Dr7 => 59,
        Reg::Efer => 60,
        Reg::Pat => 61,
        Reg::DebugCtl => 62,
        Reg::SysenterCs => 63,
        Reg::SysenterEsp => 64,
        Reg::SysenterEip => 65,
        Reg::GdtrBase => 66,
        Reg::GdtrLimit => 67,
        Reg::IdtrBase => 68,
        Reg::IdtrLimit => 69,
        Reg::PendingDebug => 70,
    }
}

/// The register with number `i`.
pub open spec fn numbered_reg(i: int) -> Reg {
    if i < 16 {
        Reg::Gpr(i as u8)
    } else if i < 20 {
        Reg::Dr((i - 16) as u8)
    } else if i < 52 {
        let s = numbered_segment((i - 20) % 8);
        match ((i - 20) / 8) as u8 {
            0 => Reg::Selector(s),
            1 => Reg::Base(s),
            2 => Reg::Limit(s),
            _ => Reg::Attributes(s),
        }
    } else {
        match i as u8 {
            52 => Reg::Rip,
            53 => Reg::Rflags,
            54 => Reg::Cr0,
            55 => Reg::Cr2,
            56 => Reg::Cr3,
            57 => Reg::Cr4,
            58 => Reg::Dr6,
            59 => Reg::Dr7,
            60 => Reg::Efer,
            61 => Reg::Pat,
            62 => Reg::DebugCtl,
            63 => Reg::SysenterCs,
            64 => Reg::SysenterEsp,
            65 => Reg::SysenterEip,
            66 => Reg::GdtrBase,
            67 => Reg::GdtrLimit,
            68 => Reg::IdtrBase,
            69 => Reg::IdtrLimit,
            _ => Reg::PendingDebug,
        }
    }
}

/// The registers that a backend's view of a block maps (`Guest::regs`): every well-formed one
/// (`proofs::lemma_regs`), as a finite set, which vstd's maps need.
pub open spec fn regs() -> Set<Reg> {
    set_int_range(0, 71).map_by(|i: int| numbered_reg(i), |r: Reg| reg_number(r))
}

} // verus!
