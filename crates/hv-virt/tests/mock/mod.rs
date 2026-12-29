// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A mock backend: control blocks in memory, and CPUs whose guests follow a script. It asserts
//! the traits' preconditions as it runs, so a test fails when hv's code breaks one.

use std::collections::VecDeque;

use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts};
use hv_virt::event::{Injection, Interruptibility, Plan};
use hv_virt::exit::{CrOp, Exit, ExitInfo, GivenUp};
use hv_virt::filter::FilterPolicy;
use hv_virt::flush::{Flush, Refreshed};
use hv_virt::guest::{Activity, CHILD_CR0, CHILD_CR4, CHILD_MCE, Fixed, Owned, Reg, Segment};
use hv_virt::held::Held;
use hv_virt::processor::Processor;
use hv_virt::reflect::DEBUG_CONDITIONS;
use vstd::prelude::Tracked;

/// RFLAGS.IF.
pub const IF: u64 = 1 << 9;

/// A filter can let accesses to `msr` through, as VMX's MSR bitmap can.
fn covered(msr: u32) -> bool {
    msr <= 0x1fff || (0xc000_0000..=0xc000_1fff).contains(&msr)
}

/// An intercept filter: the accesses to covered MSRs and the ports that a policy intercepts, or
/// every access, as in a new block.
#[derive(Clone)]
pub struct Filter {
    msrs: Vec<(u32, bool)>,
    ports: Vec<u16>,
    all: bool,
}

impl Filter {
    pub fn build(policy: &impl FilterPolicy) -> Self {
        let msrs = (0..=0x1fff)
            .chain(0xc000_0000..=0xc000_1fff)
            .flat_map(|msr| [(msr, false), (msr, true)])
            .filter(|&(msr, write)| policy.msr_exits(msr, write))
            .collect();
        let ports = (0..=u16::MAX).filter(|&p| policy.port_exits(p)).collect();
        Self {
            msrs,
            ports,
            all: false,
        }
    }

    fn all() -> Self {
        Self {
            msrs: Vec::new(),
            ports: Vec::new(),
            all: true,
        }
    }

    /// An access to `msr`, a write if `write`, exits.
    pub fn msr(&self, msr: u32, write: bool) -> bool {
        self.all || !covered(msr) || self.msrs.contains(&(msr, write))
    }

    /// Port I/O of `size` bytes at `port` exits.
    pub fn port_io(&self, port: u16, size: u8) -> bool {
        let wraps = u32::from(port) + u32::from(size) > 0x1_0000;
        self.all || wraps || (0..size).any(|i| self.ports.contains(&(port + u16::from(i))))
    }
}

/// A control block.
pub struct Block {
    pub id: u64,
    /// The CPU on which the block is active.
    pub cpu: Option<u32>,
    pub launched: bool,
    /// The block holds a child's VP.
    child: bool,
    regs: Vec<(Reg, u64)>,
    activity: Activity,
    shadow: bool,
    nmi_blocked: bool,
    /// The injection that the last plan set, which the next entry takes.
    pub injection: Option<Injection>,
    /// The interrupt-window control that the last plan set.
    pub interrupt_window: bool,
    /// The NMI-window control that the last plan set.
    pub nmi_window: bool,
    intercepts: Intercepts,
    filter: Filter,
    cr0_owned: Owned,
    cr4_owned: Owned,
    timer: Option<u64>,
    /// The guest's TSC offset, which every new block starts at 0.
    pub tsc_offset: u64,
    nested_root: u64,
    vp_tag: u64,
    /// The activity in which each entry found the block.
    pub entered: Vec<Activity>,
    /// The events that entries injected, in order.
    pub injected: Vec<Injection>,
}

impl Block {
    /// A root VP's block at `id`, for a VP with tag 1, active and with IF set, which runs with
    /// `intercepts`. Every MSR access and port I/O exits, and hv owns no bits of CR0 or CR4.
    pub fn new(id: u64, intercepts: Intercepts) -> Self {
        let unowned = Owned { mask: 0, shadow: 0 };
        Self {
            id,
            cpu: None,
            launched: false,
            child: false,
            regs: vec![(Reg::Rflags, IF | 2)],
            activity: Activity::Active,
            shadow: false,
            nmi_blocked: false,
            injection: None,
            interrupt_window: false,
            nmi_window: false,
            intercepts,
            filter: Filter::all(),
            cr0_owned: unowned,
            cr4_owned: unowned,
            timer: None,
            tsc_offset: 0,
            nested_root: 0,
            vp_tag: 1,
            entered: Vec::new(),
            injected: Vec::new(),
        }
    }

    /// A child VP's block, otherwise as `new`.
    pub fn for_child(id: u64, intercepts: Intercepts) -> Self {
        Self {
            child: true,
            ..Self::new(id, intercepts)
        }
    }

    /// The mock's entry checks: a canonical RIP, a VP tag other than 0 (which VMX keeps for its
    /// root mode), and an injection that the guest can take.
    fn valid(&self) -> bool {
        let rip = self.reg(Reg::Rip) as i64;
        let takes = self
            .injection
            .is_none_or(|e| self.interruptibility().can_take(e));
        rip << 16 >> 16 == rip && self.vp_tag != 0 && takes
    }

    /// A run can end in `e`: the exits that the controls enable.
    fn allows(&self, e: Exit) -> bool {
        let x = self.intercepts;
        match e {
            Exit::ExternalInterrupt => x.external_interrupt,
            Exit::Nmi => x.nmi,
            Exit::Hlt => x.hlt,
            Exit::Mwait => x.mwait,
            Exit::Monitor => x.monitor,
            Exit::Pause => x.pause,
            Exit::Wbinvd => x.wbinvd,
            Exit::Rdpmc => x.rdpmc,
            Exit::Exception { vector, .. } => vector < 32 && x.exceptions & (1 << vector) != 0,
            Exit::MachineCheck { entry } => entry || x.exceptions & (1 << 18) != 0,
            Exit::InterruptWindow => self.interrupt_window,
            Exit::NmiWindow => self.nmi_window,
            Exit::TimerExpired => self.timer.is_some(),
            Exit::Msr { msr, write } => self.filter.msr(msr, write),
            Exit::PortIo { port, size, .. } => self.filter.port_io(port, size),
            Exit::CrAccess { cr, .. } => {
                (cr == 8 && x.cr8)
                    || (cr == 0 && self.cr0_owned.mask != 0)
                    || (cr == 4 && self.cr4_owned.mask != 0)
            }
            _ => true,
        }
    }
}

impl ControlBlock for Block {
    type Filter = Filter;

    fn fixed() -> Fixed {
        Fixed {
            cr0: 0x20,
            cr4: 0x2000,
            efer: 0,
        }
    }

    fn syscall_in_block() -> bool {
        false
    }

    fn reg(&self, r: Reg) -> u64 {
        assert!(r.wf());
        self.regs
            .iter()
            .find(|(x, _)| *x == r)
            .map_or(0, |&(_, v)| v)
    }

    fn set_reg(&mut self, r: Reg, v: u64) {
        assert!(r.wf() && r.fits(v));
        self.regs.retain(|(x, _)| *x != r);
        self.regs.push((r, v));
    }

    fn activity(&self) -> Activity {
        self.activity
    }

    fn set_activity(&mut self, a: Activity) {
        self.activity = a;
    }

    fn interruptibility(&self) -> Interruptibility {
        Interruptibility {
            interrupt_flag: self.reg(Reg::Rflags) & IF != 0,
            shadow: self.shadow,
            nmi_blocked: self.nmi_blocked,
        }
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool) {
        (self.shadow, self.nmi_blocked) = (shadow, nmi_blocked);
    }

    fn set_plan(&mut self, p: Plan) {
        self.injection = p.inject;
        (self.interrupt_window, self.nmi_window) = (p.interrupt_window, p.nmi_window);
    }

    fn set_intercepts(&mut self, x: Intercepts) {
        self.intercepts = x;
    }

    fn set_filter(&mut self, filter: &Filter) {
        self.filter = filter.clone();
    }

    fn cr_ownership(&self) -> (Owned, Owned) {
        (self.cr0_owned, self.cr4_owned)
    }

    fn set_cr_ownership(&mut self, cr0: Owned, cr4: Owned) {
        (self.cr0_owned, self.cr4_owned) = (cr0, cr4);
    }

    fn set_timer(&mut self, deadline: Option<u64>) {
        self.timer = deadline;
    }

    fn set_tsc_offset(&mut self, offset: u64) {
        self.tsc_offset = offset;
    }

    fn nested_root(&self) -> u64 {
        self.nested_root
    }

    fn vp_tag(&self) -> u64 {
        self.vp_tag
    }

    fn set_translation(&mut self, nested_root: u64, vp_tag: u64) {
        (self.nested_root, self.vp_tag) = (nested_root, vp_tag);
    }
}

/// What a guest does in one run: it writes registers, and then it exits.
pub struct Run {
    pub writes: Vec<(Reg, u64)>,
    pub exit: ExitInfo,
}

/// An exit as `Processor::enter` promises it (`ExitInfo::wf`): general registers 0 to 15, port
/// I/O of 1, 2, or 4 bytes, exceptions as `Exit::wf` bounds their vectors and payloads, and an
/// instruction of at most 15 bytes.
fn well_formed(info: &ExitInfo) -> bool {
    let exit = match info.exit {
        Exit::CrAccess {
            op: CrOp::Write { gpr } | CrOp::Read { gpr },
            ..
        } => gpr < 16,
        Exit::PortIo { size, .. } => matches!(size, 1 | 2 | 4),
        Exit::Exception {
            vector,
            error_code,
            payload,
            software,
        } => {
            vector < 32
                && vector != 18
                && (vector != 1 || payload & !DEBUG_CONDITIONS == 0)
                && (matches!(vector, 1 | 14) || payload == 0)
                && (!software
                    || (matches!(vector, 1 | 3 | 4) && error_code.is_none() && payload == 0))
        }
        _ => true,
    };
    exit && info.insn_len <= 15
}

impl Run {
    pub fn exit(exit: Exit, insn_len: u8) -> Self {
        Self {
            writes: Vec::new(),
            exit: ExitInfo {
                exit,
                insn_len,
                interrupted: None,
                reason: 0,
            },
        }
    }
}

/// A CPU.
pub struct Cpu {
    pub id: u32,
    caps: Caps,
    pub current: Option<u64>,
    /// The tags under which the CPU may cache translations.
    pub cached: Vec<u64>,
    /// The VP tags under which the CPU may cache guest-linear translations.
    pub linear: Vec<u64>,
    /// The VP tags whose guest-linear translations the CPU dropped (`Flush::Vp`), in order.
    pub vp_flushes: Vec<u64>,
    /// The flushes that the CPU executed, in order.
    pub flushes: Vec<Flush>,
    /// The entry checks fail for a control block whose RIP is this one, as for a state that a VM
    /// entry refuses.
    pub invalid_rip: Option<u64>,
    /// hv switches IA32_SPEC_CTRL on the CPU.
    pub spec_ctrl: bool,
    /// What the script's unsupported exits are, if the CPU gave them up.
    pub gives_up: Option<GivenUp>,
    given_up: Option<GivenUp>,
    script: VecDeque<Run>,
}

impl Cpu {
    pub fn new(id: u32, caps: Caps) -> Self {
        Self {
            id,
            caps,
            current: None,
            cached: Vec::new(),
            linear: Vec::new(),
            vp_flushes: Vec::new(),
            flushes: Vec::new(),
            invalid_rip: None,
            spec_ctrl: true,
            gives_up: None,
            given_up: None,
            script: VecDeque::new(),
        }
    }

    /// Appends runs to the script that the guests entered on this CPU follow.
    pub fn script(&mut self, runs: impl IntoIterator<Item = Run>) {
        self.script.extend(runs);
    }

    /// The runs left in the script.
    pub fn left(&self) -> usize {
        self.script.len()
    }
}

impl Processor for Cpu {
    type Block = Block;
    type EntryCaps = ();

    type Run = ();
    type On = ();

    fn capabilities(&self) -> Caps {
        self.caps
    }

    fn spec_ctrl_switched(&self) -> bool {
        self.spec_ctrl
    }

    fn check(&self, block: &Block) -> bool {
        block.valid() && self.invalid_rip != Some(block.reg(Reg::Rip))
    }

    fn load(&mut self, block: &mut Block) {
        assert!(
            block.cpu.is_none_or(|c| c == self.id),
            "load an active block"
        );
        block.cpu = Some(self.id);
        self.current = Some(block.id);
    }

    fn clear(&mut self, block: &mut Block) {
        assert_eq!(block.cpu, Some(self.id), "clear a block active elsewhere");
        (block.cpu, block.launched) = (None, false);
        if self.current == Some(block.id) {
            self.current = None;
        }
    }

    fn enter(
        &mut self,
        block: &mut Block,
        _: Tracked<Refreshed<'_>>,
        _: &mut Tracked<Held>,
    ) -> ExitInfo {
        assert_eq!(
            self.current,
            Some(block.id),
            "enter a block that isn't current"
        );
        assert_eq!(block.cpu, Some(self.id));
        assert!(block.valid(), "enter an invalid block");
        assert!(block.activity.enterable(self.caps));
        assert!(self.caps.allows(block.intercepts));
        assert!(block.intercepts.nmi, "enter a block without NMI exits");
        assert!(
            !block.child || block.intercepts.child_safe(),
            "enter a child's block without the child's intercepts"
        );
        assert!(
            !block.child
                || (block.cr0_owned.owns(CHILD_CR0) && block.cr4_owned.owns(CHILD_CR4 | CHILD_MCE)),
            "enter a child's block without hv owning the child's CR0 and CR4 bits"
        );
        assert!(
            !block.child || block.reg(Reg::Cr4) & CHILD_MCE != 0,
            "enter a child whose machine checks wouldn't exit"
        );
        let filter = &block.filter;
        assert!(
            !block.child || self.spec_ctrl || (filter.msr(0x48, false) && filter.msr(0x48, true)),
            "enter a child that reaches IA32_SPEC_CTRL on a CPU that doesn't switch it"
        );
        let run = self.script.pop_front().expect("a scripted run");
        assert!(
            block.allows(run.exit.exit),
            "an exit that the controls disable"
        );
        assert!(well_formed(&run.exit), "a malformed exit");
        self.given_up = match run.exit.exit {
            Exit::Unsupported { .. } => self.gives_up,
            _ => None,
        };
        if !self.cached.contains(&block.nested_root) {
            self.cached.push(block.nested_root);
        }
        if !self.linear.contains(&block.vp_tag) {
            self.linear.push(block.vp_tag);
        }
        // Nothing runs after a gated entry or a machine check that fails the entry: the block keeps
        // its launch state, and the planned injection comes back.
        if matches!(
            run.exit.exit,
            Exit::Gated | Exit::MachineCheck { entry: true }
        ) {
            return ExitInfo {
                interrupted: block.injection.take(),
                ..run.exit
            };
        }
        let activity = block.activity;
        block.entered.push(activity);
        let injected = block.injection.take();
        block.injected.extend(injected);
        block.activity = Activity::Active;
        let owned = [
            (Reg::Cr0, block.cr0_owned.mask, block.reg(Reg::Cr0)),
            (Reg::Cr4, block.cr4_owned.mask, block.reg(Reg::Cr4)),
        ];
        let debugctl = block.reg(Reg::DebugCtl);
        for (r, v) in run.writes {
            block.set_reg(r, v);
        }
        for (r, mask, v) in owned {
            assert_eq!(
                block.reg(r) & mask,
                v & mask,
                "a run that changes owned bits"
            );
        }
        assert!(
            !block.child || block.reg(Reg::DebugCtl) & !debugctl == 0,
            "a run that sets a child's DEBUGCTL bits"
        );
        assert!(
            !matches!(run.exit.exit, Exit::CrAccess { cr: 0, .. })
                || (block.reg(Reg::Attributes(Segment::Ss)) & 0x60 == 0
                    && block.reg(Reg::Rflags) & 0x2_0000 == 0),
            "an access to CR0 that exits outside CPL 0"
        );
        assert!(
            !block.child || block.activity == Activity::Active || block.activity == activity,
            "a run that halts a child, or shuts it down"
        );
        // Delivering an NMI blocks NMIs until its handler returns, and the backend drops that
        // blocking when an exit cut the delivery short.
        if injected == Some(Injection::Nmi) {
            block.nmi_blocked = true;
        }
        if run.exit.interrupted == Some(Injection::Nmi) {
            block.nmi_blocked = false;
        }
        // An NMI window's exit comes once NMIs are unblocked and no shadow holds them back.
        if matches!(run.exit.exit, Exit::NmiWindow) {
            (block.shadow, block.nmi_blocked) = (false, false);
        }
        assert!(block.valid(), "a run that leaves the block invalid");
        block.launched = true;
        run.exit
    }

    fn given_up(&self) -> Option<GivenUp> {
        self.given_up
    }

    fn flush(&mut self, f: Flush) {
        self.flushes.push(f);
        match f {
            Flush::Partition(tag) => self.cached.retain(|&t| t != tag),
            Flush::Vp(tag) => {
                self.linear.retain(|&t| t != tag);
                self.vp_flushes.push(tag);
            }
            Flush::All => {
                self.cached.clear();
                self.linear.clear();
            }
        }
    }
}
