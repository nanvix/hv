// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's runs, on virt-arch-abstraction's mock backend.

#[path = "../../hv-virt/tests/mock/mod.rs"]
#[allow(dead_code)]
mod mock;

use std::alloc::{Layout, alloc};
use std::cell::{Cell, OnceCell};

use hv_abi_verus::vp::WakeSet;
use hv_guest::memo::RawReader;
use hv_guest::regs::Features;
use hv_hypercall::page::Page;
use hv_partition::ports::vps::CpuidEntry;
use hv_partition::ports::{HostRam, NestedRoot, Stores};
use hv_shootdown::partition::Kick;
use hv_spec::prim::{Gfn, Mapping};
use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts, Native, TimeBound};
use hv_virt::event::Injection;
use hv_virt::exit::{CrOp, Exit, ExitInfo, GivenUp, HANDLED_LIMIT};
use hv_virt::flush::{CheckSlot, Flush, Refreshed, check_slot};
use hv_virt::guest::{Activity, CHILD_MCE, Reg, Segment};
use hv_virt::held::Held;
use hv_virt::nested::Rights;
use hv_virt::processor::Processor;
use hv_virt::reflect::RFLAGS_RF;
use hv_vp::apic::{Activity as Side, Local, store};
use hv_vp::child::calls::Calls;
use hv_vp::child::fetch::Port;
use hv_vp::child::{ApicBus, HeldBus, Host, Stop, Windows, delivery_ok, take_event};
use hv_vp::directory::interrupt::Fixed;
use hv_vp::directory::rearm::RearmCpus;
use hv_vp::directory::slot::{Observed, Slot, Stats};
use hv_vp::directory::{Directory, Records};
use hv_vp::dispatch::{Binding, CHILD_VP_TAG, Dispatched, Refusal, dispatch};
use hv_vp::exits::{IA32_PRED_CMD, MsrRules};
use hv_vp::inputs::{Inputs, MAX_FIELDS};
use hv_vp::record::{CPUID_ENTRIES, CpuidTable, Record, XsaveArea};
use hv_vp::switch::held::RootHeld;
use hv_vp::switch::{ChildFilter, IA32_XSS};
use hv_vp::tags::child_vp_tag;
use hv_vp::vps::blocks::Blocks;
use hv_vp::vps::policy::{Limits, RESET_LIMITS};
use hv_vp::vps::xsave::{RESET_FEATURES, reset_area};
use vstd::prelude::{Ghost, Map, Tracked};
use vstd::raw_ptr::PointsTo;

use mock::{Block, Cpu, IF, Run};

/// What nested VMX under QEMU/WHPX offers (docs/nested-probe.md).
fn caps() -> Caps {
    let forced = Intercepts {
        external_interrupt: false,
        nmi: false,
        hlt: true,
        mwait: true,
        monitor: true,
        pause: false,
        wbinvd: false,
        rdpmc: false,
        cr8: false,
        exceptions: 0,
    };
    Caps {
        forced,
        available: Intercepts {
            pause: true,
            exceptions: u32::MAX,
            ..forced.for_child()
        },
        time_bound: TimeBound::ExternalInterrupt,
        halt_state: true,
        native: Native {
            rdtscp: true,
            invpcid: true,
            xsaves: true,
            user_wait: true,
        },
        apic_virtualization: false,
        posted_interrupts: false,
        shadowing: false,
        dirty_logging: false,
        phys_width: 46,
        max_vp_tag: 0xffff,
    }
}

/// A child's VP, loaded on a CPU that runs `script`.
fn child(script: impl IntoIterator<Item = Run>) -> (Cpu, Record<Block>) {
    let mut cpu = Cpu::new(0, caps());
    let mut rec = record();
    cpu.load(&mut rec.block);
    cpu.script(script);
    (cpu, rec)
}

/// A new child's VP's record, with an XSAVE area in its initial configuration, which a dispatch
/// checks after each run, an empty CPUID table, and a run page that no test reaches.
fn record() -> Record<Block> {
    let area: &'static mut XsaveArea = Box::leak(Box::new(reset_area(RESET_FEATURES)));
    let empty = CpuidEntry {
        leaf: 0,
        subleaf: 0,
        significant: false,
        result: [0; 4],
    };
    let table: &'static mut CpuidTable = Box::leak(Box::new([empty; CPUID_ENTRIES]));
    Record::new(
        block(),
        Tracked::assume_new(),
        [0; 2],
        area as *mut XsaveArea as u64,
        Tracked::assume_new(),
        table as *mut CpuidTable as u64,
        Tracked::assume_new(),
        false,
    )
}

/// A child's control block: the intercepts that a child can't turn off, hv's ownership of the
/// child's bits of CR0 and CR4 and the children's filter, as hv builds it (`record::spec::child_exits`),
/// and the children's shared VP tag.
fn block() -> Block {
    use hv_virt::guest::Owned;
    use hv_vp::exits::{OWNED_CR0, OWNED_CR4};
    let mut block = Block::for_child(0x1000, caps().forced.for_child());
    let owned = |mask| Owned { mask, shadow: 0 };
    block.set_cr_ownership(owned(OWNED_CR0), owned(OWNED_CR4));
    block.set_reg(Reg::Cr4, CHILD_MCE);
    block.set_filter(&mock::Filter::build(&Heap::child_filter()));
    block.set_translation(0, CHILD_VP_TAG);
    block
}

/// The VP tag of its own of VP `i` of the tests' partition, which no other of its VPs has.
fn own_tag(i: u64) -> u64 {
    CHILD_VP_TAG + 1 + i
}

/// hv's side of a run: its VMM's windows, and handlers that complete XSETBV and raise #GP for
/// RDPMC. The VP's asserted events are its slot's (`give`, `events`).
#[derive(Default)]
struct Hv<'a> {
    windows: Option<Windows>,
    /// The NMI exits served.
    nmis: u32,
    closing: bool,
    /// The partitions and nested roots that the run handed the shootdown protocol before its entries.
    roots: Vec<(u64, u64)>,
    /// The nested tables now allow what faulted.
    widened: bool,
    /// An entry of the nested tables sets a reserved bit.
    malformed: bool,
    /// The VMM's inputs for the dispatch are invalid.
    bad_inputs: bool,
    /// The register-page fields that the VMM changed, by TLFS name.
    fields: Vec<(u32, u128)>,
    /// The times that a dispatch took the inputs.
    took: u32,
    /// The times that hv switched to the VP's software-switched state and back.
    entered: u32,
    left: u32,
    /// The times that hv showed a VP that sleeps without a state switch.
    published: u32,
    /// The CR8 that the VP's record held as each switch back, or each show of a VP that sleeps,
    /// wrote its register page and exit message.
    cr8s: Vec<u8>,
    /// The switch back writes the VP's XSAVE area with a header that XRSTORS wouldn't take.
    garbles: bool,
    /// The entries made.
    entries: u32,
    /// The raw reasons of the exits that reached the processor.
    reasons: Vec<u32>,
    /// The partition's TSC offset.
    offset: u64,
    /// A TSC offset that a call on another CPU sets while hv handles the next XSETBV.
    retsc: Option<u64>,
    /// The XCR0s that hv loaded into the CPU, and the times it cleared IA32_XSS and took an IBPB.
    xcr0s: Vec<u64>,
    cleared_xss: u32,
    ibpbs: u32,
    /// The CPU has IBPB, and the partition's MSR policy holds IA32_XSS and IA32_PRED_CMD.
    has_ibpb: bool,
    xss: bool,
    /// VP 0's slot, which CPU 7 looks at as each run ends.
    slot: Option<&'a Slot<Record<Block>, Heap>>,
    /// What CPU 7 found in the slot as each run ended: none if it held the VP itself.
    ended: Vec<Option<Observed>>,
    /// The dispatches that hv refused once it held the VP.
    refused: u32,
    /// The partition's MSR policy holds IA32_DEBUGCTL.
    debugctl: bool,
    /// The partition's MSR policy holds IA32_SPEC_CTRL, whose accesses exit where hv doesn't
    /// switch it.
    spec_ctrl: bool,
    /// The partition's MSR policy holds the hypercall page's MSRs.
    page: bool,
    /// The partition's MSR policy holds the VP index's and reference time's MSRs that the guest
    /// only reads.
    read_only: bool,
    /// The partition's MSR policy holds the reference TSC MSR.
    tsc_page: bool,
    /// The partition's MSR policy holds the MTRRs, IA32_MTRRCAP, and SYSCFG.
    mtrrs: bool,
    /// The CPUs have AMD's SYSCFG.
    syscfg: bool,
    /// The TSC's frequency, in Hz.
    hz: u64,
    /// The partition's guest OS ID and hypercall MSR, as the VP directory's mirror holds them.
    page_msrs: (u64, u64),
    /// The partition's reference TSC MSR, as the VP directory's mirror holds it.
    reference_tsc: u64,
    /// The partition table refuses the page's MSR writes.
    refuses: bool,
    /// The page's MSR writes that reached the partition table, by MSR and value.
    page_writes: Vec<(u32, u64)>,
    /// A directory of its own, whose VP 0's slot holds the VP's APIC side, and its bus's kicks.
    own: OnceCell<(&'static Directory<Record<Block>, Heap>, &'static Kicks)>,
    /// Use the dispatch's directory for a multi-VP run.
    bus: Option<&'a Directory<Record<Block>, Heap>>,
    /// The VP of the bus's partition whose slot the dispatch holds: VP 0 unless a test dispatches
    /// another.
    vp: u8,
    /// The VP's APIC side leaves its slot at each exit, which no dispatch finds.
    drops: bool,
    /// The INIT, if set, and the SIPI, if any, that another VP latches at the VP's APIC side at each
    /// exit.
    latches: Option<(bool, Option<u8>)>,
    /// The VP's APIC side says halted at each exit, as if a halt earlier in the run had left it so,
    /// which hv's halt hold never does to a VP that it enters.
    halts: bool,
    /// The event that the run page asks hv to inject.
    injection: Option<Injection>,
    /// The PIC's vector that each dispatch left in the run page.
    pics: Vec<Option<u8>>,
    /// The root's TSC, and the run page's `armed`.
    tsc: u64,
    armed: u64,
    /// The deadline that each dispatch left in the run page.
    deadlines: Vec<u64>,
    wakes: Vec<WakeSet>,
    /// The stop that each dispatch ended for.
    stops: Vec<Stop>,
    /// The partition's hypercall policy lists every call.
    calls: bool,
    /// The VP's XMM0 to XMM5.
    xmm: [u128; 6],
    /// The partition's RAM that a call's input reads from, at guest-physical address 0, and the
    /// reads that reached it, by address and length.
    ram: Vec<u8>,
    reads: Vec<(u64, u64)>,
    /// What other CPUs bring right before the run opens the CPU's gate, each once the VP has had
    /// this many NMI exits: a vector for the VP, the mark of another VP's TLB flush, and something
    /// that hv owes the root.
    sends: Option<(u32, u8)>,
    marks: Option<u32>,
    owes: Option<u32>,
    /// A vector for the VP that another CPU sends it before the kick that makes the VP exit for an
    /// NMI this many times, so that it waits for the VP as hv handles that exit.
    waits: Option<(u32, u8)>,
    /// The cycles of the root's TSC that pass at each NMI exit.
    nmi_takes: u64,
}

/// The notification of the tests' APIC buses: the CPU that it kicked, at most once.
#[derive(Default)]
struct Kicks(Cell<Option<usize>>);

impl Kick for Kicks {
    fn kick(&self, cpu: usize) {
        assert!(self.0.replace(Some(cpu)).is_none());
    }
}

impl<'a> Hv<'a> {
    /// The directory of the VP that a dispatch holds, the dispatch's (`bus`) or one of its own,
    /// and its APIC bus's kicks. It borrows nothing of `self`, which the dispatch takes as its
    /// host.
    fn parts(&self) -> (&'a Directory<Record<Block>, Heap>, &'a Kicks) {
        let (own, kicks) = *self.own.get_or_init(|| {
            // Its slots take the children's shared tag, which the tests' records carry
            // (`block`) unless a test gives one a tag of its own.
            let directory: &'static Directory<Record<Block>, Heap> =
                Box::leak(Box::new(Directory::new(1, 1, RULES, false)));
            (directory, Box::leak(Box::new(Kicks::default())))
        });
        (self.bus.unwrap_or(own), kicks)
    }

    /// The APIC bus of the VP that a dispatch on CPU `cpu` holds, VP `vp` of partition 0 of the
    /// directory (`parts`).
    fn apic_bus(&self, cpu: u64) -> ApicBus<'a, Record<Block>, Heap, Kicks> {
        let (directory, kicks) = self.parts();
        ApicBus::new(directory, 0, self.vp, cpu, kicks)
    }

    /// Sends the VP the interrupt `vector`, as another CPU does.
    fn send(&mut self, vector: u8) {
        let (mut cell, handle) = self.held_slot().local().0.acquire_write();
        match cell.local.as_mut() {
            Some(l) => {
                l.vlapic.assert_fixed(vector, false);
            }
            None => self.give(Injection::Interrupt { vector }),
        }
        handle.release_write(cell);
    }

    /// The slot of that VP, whose APIC side its dispatch serves.
    fn held_slot(&self) -> &'a Slot<Record<Block>, Heap> {
        self.parts().0.slot(0, u64::from(self.vp))
    }

    /// Asserts `e`, an NMI or an external interrupt, in that slot's event words.
    fn give(&self, e: Injection) {
        self.held_slot()
            .give(e, Tracked::assume_new(), Tracked::assume_new());
    }

    /// The events asserted in that slot's event words: whether an NMI is, and the vectors of the
    /// external interrupts that are, from the highest.
    fn events(&self) -> (bool, Vec<u8>) {
        let slot = self.held_slot();
        let nmi = slot
            .snapshot(Tracked::assume_new(), Tracked::assume_new())
            .0
            .nmi;
        let mut vectors = Vec::new();
        while let Some(vector) = slot
            .snapshot(Tracked::assume_new(), Tracked::assume_new())
            .0
            .interrupt
        {
            let e = Injection::Interrupt { vector };
            slot.take(e, Tracked::assume_new(), Tracked::assume_new());
            vectors.push(vector);
        }
        for &vector in &vectors {
            self.give(Injection::Interrupt { vector });
        }
        (nmi, vectors)
    }
}

/// The partition's memory, by 8-byte word: its RAM (`ram`), and nothing above it.
impl RawReader for Hv<'_> {
    fn read(&self, gpa: u64) -> Option<u64> {
        let start = usize::try_from(gpa).ok()?;
        let word = self.ram.get(start..start.checked_add(8)?)?;
        Some(u64::from_le_bytes(word.try_into().unwrap()))
    }
}

impl Port for Hv<'_> {
    fn read_on<P: Processor>(&self, gpa: u64, _: &P) -> Option<u64> {
        self.read(gpa)
    }
}

impl Host<Block> for Hv<'_> {
    type Memory = Heap;
    type Kicks = Kicks;

    fn inputs(&mut self, _: &Record<Block>) -> Option<Inputs> {
        if self.bad_inputs {
            return None;
        }
        let mut fields = [(0, 0); MAX_FIELDS];
        fields[..self.fields.len()].copy_from_slice(&self.fields);
        Some(Inputs {
            fields,
            len: self.fields.len(),
            event: self.injection,
        })
    }

    fn took(&mut self) {
        self.took += 1;
    }

    fn enter(
        &mut self,
        _: &mut Record<Block>,
        _: Ghost<MsrRules>,
        _: &mut Tracked<Held>,
        _: &mut Tracked<RootHeld>,
    ) {
        assert_eq!(self.entered, self.left, "a run switches in once");
        self.entered += 1;
    }

    fn leave(&mut self, rec: &mut Record<Block>, _: &mut Tracked<Held>, _: &mut Tracked<RootHeld>) {
        self.left += 1;
        self.cr8s.push(rec.cr8);
        if self.garbles {
            // SAFETY: the record's area is a frame that only the holder of the VP reaches.
            unsafe { (*(rec.xsave as *mut XsaveArea))[520] = 0 };
        }
    }

    fn publish(&mut self, rec: &Record<Block>) {
        assert_eq!(
            self.entered, self.left,
            "a VP that sleeps has nothing switched in"
        );
        self.published += 1;
        self.cr8s.push(rec.cr8);
    }

    fn refused(&mut self) {
        self.refused += 1;
    }

    fn ended(&mut self, stop: Stop, pic: Option<u8>, deadline: u64, wake: WakeSet) {
        self.stops.push(stop);
        self.pics.push(pic);
        self.deadlines.push(deadline);
        self.wakes.push(wake);
        if let Some(slot) = self.slot {
            let seen = slot.hold(7).map(|claim| slot.park(claim)).err();
            self.ended.push(seen);
        }
    }

    fn windows(&self) -> Windows {
        self.windows.unwrap_or(Windows {
            interrupt: false,
            class: 0,
            nmi: false,
        })
    }

    fn asked(&self, _: &mut Tracked<Calls>) -> Windows {
        self.windows()
    }

    fn refresh<'a>(
        &mut self,
        p: u64,
        root: u64,
        _: Ghost<Block>,
        _: Tracked<&NestedRoot>,
        _: &'a mut CheckSlot,
        _: &mut Tracked<Calls>,
    ) -> Option<Tracked<Refreshed<'a>>> {
        self.roots.push((p, root));
        (!self.closing).then(Tracked::assume_new)
    }

    fn tsc_offset(&self) -> u64 {
        self.offset
    }

    fn tsc(&self) -> u64 {
        self.tsc
    }

    fn tsc_frequency(&self) -> u64 {
        self.hz
    }

    fn nested(&self) -> bool {
        false
    }

    fn armed(&self) -> u64 {
        self.armed
    }

    fn entering(&mut self, _: &mut Tracked<Calls>) {
        self.entries += 1;
    }

    fn exited(&mut self, info: &ExitInfo, _: &mut Tracked<Calls>) {
        self.reasons.push(info.reason);
        if info.exit == Exit::Xsetbv
            && let Some(offset) = self.retsc.take()
        {
            self.offset = offset;
        }
        if self.drops {
            let (lock, history) = self.held_slot().local();
            store(lock, history, None, Tracked::assume_new());
        }
        if let Some((init, sipi)) = self.latches {
            let (mut cell, handle) = self.held_slot().local().0.acquire_write();
            if let Some(l) = cell.local.as_mut() {
                (l.init, l.sipi) = (init, sipi);
            }
            handle.release_write(cell);
        }
        if self.halts {
            let (mut cell, handle) = self.held_slot().local().0.acquire_write();
            if let Some(l) = cell.local.as_mut() {
                l.activity = Side::Halted;
            }
            handle.release_write(cell);
        }
    }

    fn nmi(&mut self, _: &mut Tracked<Calls>) {
        self.nmis += 1;
        if let Some((_, vector)) = self.waits.take_if(|&mut (nmis, _)| nmis == self.nmis) {
            self.send(vector);
        }
        self.tsc += self.nmi_takes;
    }

    fn reopen(&mut self, _: &mut Tracked<Calls>) -> bool {
        if let Some((_, vector)) = self.sends.take_if(|&mut (nmis, _)| nmis == self.nmis) {
            self.send(vector);
        }
        if self.marks == Some(self.nmis) {
            self.parts().0.mark_stale(0, u64::from(self.vp));
        }
        self.owes != Some(self.nmis)
    }

    fn covered(&self, msr: u32, _: &mut Tracked<Calls>) -> bool {
        (msr == 0x1d9 && self.debugctl)
            || (msr == 0x48 && self.spec_ctrl)
            || (msr >> 1 == GUEST_OS_ID >> 1 && self.page)
            || (READ_ONLY.contains(&msr) && self.read_only)
            || (msr == REFERENCE_TSC && self.tsc_page)
            || (hv_vp::child::mtrr::answered(msr) && self.mtrrs)
            || ((msr == IA32_XSS || msr == IA32_PRED_CMD) && self.xss)
    }

    fn syscfg(&self) -> bool {
        self.syscfg
    }

    fn page_read(&self, msr: u32, _: &mut Tracked<Calls>) -> u64 {
        match msr {
            GUEST_OS_ID => self.page_msrs.0,
            REFERENCE_TSC => self.reference_tsc,
            _ => self.page_msrs.1,
        }
    }

    fn page_msr(&mut self, msr: u32, value: u64) -> bool {
        self.page_writes.push((msr, value));
        if self.refuses {
            return false;
        }
        match msr {
            GUEST_OS_ID => self.page_msrs.0 = value,
            REFERENCE_TSC => self.reference_tsc = value,
            _ => self.page_msrs.1 = value,
        }
        true
    }

    fn spurious(&mut self, _: u64, _: Rights) -> bool {
        self.widened
    }

    fn malformed(&mut self, _: u64) -> bool {
        self.malformed
    }

    fn fast_call(&self, _: u16, _: &mut Tracked<Calls>) -> bool {
        self.calls
    }

    fn xmm(&self) -> [u128; 6] {
        self.xmm
    }

    fn read_input(&mut self, gpa: u64, len: u64, input: &mut [u8; 4096]) -> bool {
        self.reads.push((gpa, len));
        let (start, end) = (gpa as usize, (gpa + len) as usize);
        match self.ram.get(start..end) {
            Some(bytes) => {
                input[..bytes.len()].copy_from_slice(bytes);
                true
            }
            None => false,
        }
    }

    fn features(&self) -> Features {
        Features {
            maxphyaddr: 46,
            page_1g: true,
            pse36: true,
            amd: false,
        }
    }

    fn xsetbv(&mut self, xcr0: u64, _: &mut Tracked<Held>) {
        self.xcr0s.push(xcr0);
    }

    fn clear_xss(&mut self, _: &mut Tracked<Held>) {
        self.cleared_xss += 1;
    }

    fn has_ibpb(&self) -> bool {
        self.has_ibpb
    }

    fn ibpb(&mut self, _: &mut Tracked<Calls>) {
        self.ibpbs += 1;
    }
}

fn exit(exit: Exit, insn_len: u8) -> Stop {
    Stop::Exit(Run::exit(exit, insn_len).exit)
}

/// `child::run` of a VP whose run page holds no PIC vector, which it leaves so.
fn run(cpu: &mut Cpu, rec: &mut Record<Block>, hv: &mut Hv) -> (Stop, u32, bool) {
    let bus = hv.apic_bus(0);
    let (stop, handled, entered, pic, wake) = hv_vp::child::run(
        cpu,
        rec,
        hv,
        &HeldBus::new(
            &bus,
            Ghost::assume_new(),
            Tracked::assume_new(),
            Tracked::assume_new(),
        )
        .0,
        None,
        &mut Tracked::assume_new(),
        &mut check_slot(Ghost::assume_new()),
        &mut Ghost::assume_new(),
        &mut Tracked::assume_new(),
        &mut Tracked::assume_new(),
    );
    assert_eq!(pic, None);
    assert_eq!(wake, None);
    (stop, handled, entered)
}

/// An exception exit whose delivery interrupted `interrupted`.
fn raised(vector: u8, error_code: Option<u32>, payload: u64, interrupted: Injection) -> Run {
    let exception = Exit::Exception {
        vector,
        error_code,
        payload,
        software: false,
    };
    let mut run = Run::exit(exception, 0);
    run.exit.interrupted = Some(interrupted);
    run
}

#[test]
fn a_child_runs_until_an_exit_needs_the_vmm() {
    let io = Exit::PortIo {
        port: 0x3f8,
        size: 1,
        write: true,
        string: false,
        rep: false,
    };
    let (mut cpu, mut rec) = child([Run::exit(Exit::Cpuid, 2), Run::exit(io, 1)]);
    signature(&mut rec, 0x1f);
    rec.block.set_reg(Reg::Gpr(0), 0xdead_0000_0000_0001);
    rec.block.set_reg(Reg::Gpr(3), u64::MAX);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (exit(io, 1), 1, true),
        "hv handled the CPUID itself"
    );
    assert_eq!(
        (
            rec.block.reg(Reg::Gpr(0)),
            rec.block.reg(Reg::Gpr(3)),
            rec.block.reg(Reg::Rip)
        ),
        (0x1f, 0, 2),
        "from the VP's table, with the high halves clear"
    );
}

/// The port write that ends the runs below.
const IO: Exit = Exit::PortIo {
    port: 0x3f8,
    size: 1,
    write: true,
    string: false,
    rep: false,
};

#[test]
fn a_tsc_write_on_another_cpu_reaches_the_running_vp_at_its_next_entry() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Xsetbv, 3), Run::exit(IO, 1)]);
    let mut hv = Hv {
        offset: 0x1000,
        retsc: Some(0x2000),
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!(rec.block.tsc_offset, 0x2000);
}

const GP: Injection = Injection::Exception {
    vector: 13,
    error_code: Some(0),
};

#[test]
fn hv_handles_a_childs_xsetbv_and_its_accesses_to_ia32_xss_and_ia32_pred_cmd_itself() {
    // XCR0 of x87 and SSE, which the reset limits and hv's CPUs hold, and then AVX, which they
    // don't; IA32_XSS of 0; and IBPB, which the CPU has and the tests' CPUID announces, then 2.
    let (mut cpu, mut rec) = child([
        with_edx_eax(3, Exit::Xsetbv, 3),
        with_edx_eax(7, Exit::Xsetbv, 3),
        with_edx_eax(0, msr_exit(IA32_XSS, true), 2),
        with_edx_eax(1, msr_exit(IA32_PRED_CMD, true), 2),
        with_edx_eax(2, msr_exit(IA32_PRED_CMD, true), 2),
        Run::exit(IO, 1),
    ]);
    rec.block.set_reg(Reg::Cr0, 0x11);
    let mut hv = Hv {
        has_ibpb: true,
        xss: true,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!((rec.xcr0, hv.xcr0s), (3, vec![3]));
    assert_eq!((hv.cleared_xss, hv.ibpbs), (1, 1));
    assert_eq!(rec.block.reg(Reg::Rip), 7);
    assert_eq!(rec.block.injected, [GP, GP]);
}
#[test]
fn each_entry_hands_the_shootdown_protocol_the_root_that_it_runs_the_vp_under() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Cpuid, 2), Run::exit(IO, 1)]);
    rec.block.set_translation(0x7000, CHILD_VP_TAG);
    let mut hv = Hv::default();
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!(hv.roots, [(0, 0x7000), (0, 0x7000)]);
    assert_eq!(cpu.cached, [0x7000]);
}

#[test]
fn a_fault_that_hv_raises_has_rf_set_as_its_delivery_would() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Rdpmc, 2), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Cr0, 0x11);
    assert_eq!(rec.block.reg(Reg::Rflags) & RFLAGS_RF, 0);
    assert_eq!(run(&mut cpu, &mut rec, &mut Hv::default()).0, exit(IO, 1));
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0),
    };
    assert_eq!(rec.block.injected, [gp]);
    assert_ne!(rec.block.reg(Reg::Rflags) & RFLAGS_RF, 0);
}

#[test]
fn a_completed_hlt_leaves_the_single_step_trap_that_tf_raises() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    // RFLAGS.IF and TF.
    rec.block.set_reg(Reg::Rflags, 0x302);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()).0,
        exit(Exit::Hlt, 1)
    );
    assert_eq!(
        rec.block.reg(Reg::PendingDebug),
        0x10,
        "the VMM's next dispatch delivers the trap"
    );
}

#[test]
fn a_machine_check_stops_hv() {
    // At an exit, and one that failed the entry, which ran nothing.
    for entry in [false, true] {
        let (mut cpu, mut rec) = child([Run::exit(Exit::MachineCheck { entry }, 0)]);
        let (stop, _, entered) = run(&mut cpu, &mut rec, &mut Hv::default());
        assert_eq!(
            (stop, entered),
            (Stop::MachineCheck, !entry),
            "entry: {entry}"
        );
    }
}

#[test]
fn a_physical_interrupt_returns_to_the_root() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::ExternalInterrupt, 0)]);
    let mut hv = Hv::default();
    let stopped = (Stop::Interrupted, 0, true);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), stopped);
    assert_eq!(hv.nmis, 0);
}

/// The run of a VP, a stage B one if `apic`, that a kick's NMI makes exit `nmis` times, and that
/// then writes a port.
fn kicked(nmis: u32, apic: bool, hv: &mut Hv) -> ((Stop, u32, bool), Vec<Injection>) {
    let kicks = (0..nmis).map(|_| Run::exit(Exit::Nmi, 0));
    let (mut cpu, mut rec) = child(kicks.chain([Run::exit(IO, 1)]));
    if apic {
        stage_b(&mut rec, hv, Some(x2apic(&[])));
    }
    let ran = run(&mut cpu, &mut rec, hv);
    (ran, rec.block.injected.to_vec())
}

#[test]
fn a_vp_takes_what_a_kick_came_for_in_the_same_run() {
    // The interrupt comes with a kick that makes the VP exit, or before the run's first plan, while
    // the dispatch still prepares it.
    for (nmis, apic) in [(1, true), (0, true), (1, false), (0, false)] {
        let mut hv = Hv {
            sends: Some((nmis, 0x51)),
            ..Hv::default()
        };
        let (ran, injected) = kicked(nmis, apic, &mut hv);
        assert_eq!(ran, (exit(IO, 1), nmis, true));
        assert_eq!(injected, [Injection::Interrupt { vector: 0x51 }]);
        assert_eq!(hv.nmis, nmis, "hv serves its requests after an NMI exit");
    }
}

#[test]
fn a_count_that_ends_at_a_kicks_exit_interrupts_the_vp_once_in_the_same_run() {
    // The guest starts a count of 10, two ticks a step, with vector 60H, one-shot or periodic. The
    // clock ticks once every two cycles of the root's TSC, so the count ends 40 cycles later, where
    // hvdrv's timer is armed. A kick's exit takes that long, or a cycle less, and the kick may bring
    // 51H too, a vector of a lower class. The VP takes `first` in the kick's run, and `later` once
    // it has written its EOI.
    for lvt in [0x60, 0x2_0060] {
        for (takes, sends, first, later) in [
            (39, false, vec![], vec![]),
            (39, true, vec![0x51], vec![]),
            (40, false, vec![0x60], vec![]),
            (40, true, vec![0x60], vec![0x51]),
        ] {
            let (mut cpu, mut rec) = child([
                with_edx_eax(lvt, msr_exit(0x832, true), 2),
                with_edx_eax(10, msr_exit(0x838, true), 2),
                Run::exit(Exit::Nmi, 0),
                Run::exit(IO, 1),
                Run::exit(IO, 1),
                with_edx_eax(0, msr_exit(0x80b, true), 2),
                Run::exit(IO, 1),
            ]);
            let mut hv = Hv {
                tsc: 800,
                nmi_takes: takes,
                sends: sends.then_some((1, 0x51)),
                ..Hv::default()
            };
            let mut local = x2apic(&[]);
            local.rate = 1 << 63;
            stage_b(&mut rec, &hv, Some(local));
            rec.block.set_reg(Reg::Rflags, IF | 2);
            // hvdrv's timer isn't armed, so the run ends before the entry after the count's start.
            let started = run(&mut cpu, &mut rec, &mut hv);
            assert_eq!(started, (Stop::Interrupted, 2, true));
            hv.armed = 840;
            let kicked = run(&mut cpu, &mut rec, &mut hv);
            assert_eq!(kicked, (exit(IO, 1), 1, true));
            let took = |rec: &Record<Block>, vectors: &[u8]| {
                let vectors = vectors
                    .iter()
                    .map(|&vector| Injection::Interrupt { vector });
                let case = (lvt, takes, sends);
                assert_eq!(rec.block.injected, vectors.collect::<Vec<_>>(), "{case:?}");
            };
            took(&rec, &first);
            // The next run, at the same time, brings nothing more.
            assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
            took(&rec, &first);
            assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
            took(&rec, &[first, later].concat());
        }
    }
}

#[test]
fn a_kick_ends_a_run_for_what_hv_owes_the_root_and_for_another_vps_flush() {
    for (nmis, apic) in [(1, true), (0, true), (1, false), (0, false)] {
        for flush in [false, true] {
            let mut hv = Hv {
                vp: 70,
                sends: Some((nmis, 0x51)),
                owes: (!flush).then_some(nmis),
                marks: flush.then_some(nmis),
                ..Hv::default()
            };
            let (ran, injected) = kicked(nmis, apic, &mut hv);
            assert_eq!(
                ran,
                (Stop::Interrupted, nmis, nmis > 0),
                "flush: {flush}, stage B: {apic}"
            );
            assert!(injected.is_empty());
            if apic {
                assert_eq!(read(&hv, |l| l.vlapic.pending()), Some(0x51));
            } else {
                assert_eq!(hv.events().1, [0x51]);
            }
            let marked = hv.parts().0.take_stale(0, 70);
            assert_eq!(marked, flush, "the mark stays for the next dispatch");
        }
    }
}

#[test]
fn a_delivery_that_a_kick_cuts_short_is_made_again_in_the_same_run() {
    for apic in [true, false] {
        let interrupt = Injection::Interrupt { vector: 0x51 };
        let mut kick = Run::exit(Exit::Nmi, 0);
        kick.exit.interrupted = Some(interrupt);
        let (mut cpu, mut rec) = child([kick, Run::exit(IO, 1)]);
        let mut hv = Hv {
            sends: Some((0, 0x51)),
            ..Hv::default()
        };
        if apic {
            stage_b(&mut rec, &hv, Some(x2apic(&[])));
        }
        assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(IO, 1), 1, true));
        assert_eq!(rec.block.injected.as_slice(), [interrupt, interrupt]);
        assert_eq!(rec.redo, None);
    }
}

#[test]
fn a_second_kick_in_a_row_returns_to_the_root_and_the_next_run_takes_its_interrupt() {
    for apic in [true, false] {
        let kicks = (0..3).map(|_| Run::exit(Exit::Nmi, 0));
        let (mut cpu, mut rec) = child(kicks.chain([Run::exit(IO, 1)]));
        let mut hv = Hv {
            waits: Some((2, 0x51)),
            ..Hv::default()
        };
        if apic {
            stage_b(&mut rec, &hv, Some(x2apic(&[])));
        }
        let first = run(&mut cpu, &mut rec, &mut hv);
        assert_eq!(first, (Stop::Interrupted, 2, true), "stage B: {apic}");
        assert_eq!((hv.nmis, rec.block.injected.len()), (2, 0));
        if apic {
            assert_eq!(read(&hv, |l| l.vlapic.pending()), Some(0x51));
        } else {
            assert_eq!(hv.events().1, [0x51]);
        }
        // The next run counts its kicks from the start again.
        let next = run(&mut cpu, &mut rec, &mut hv);
        assert_eq!(next, (exit(IO, 1), 1, true), "stage B: {apic}");
        let interrupt = Injection::Interrupt { vector: 0x51 };
        assert_eq!(rec.block.injected.as_slice(), [interrupt]);
    }
}

#[test]
fn a_second_kick_in_a_row_leaves_its_cut_delivery_and_the_pics_vector_to_the_next_run() {
    // LINT0 is masked, so the PIC's 30H stays in the run page. The second kick cuts 51H short.
    let interrupt = Injection::Interrupt { vector: 0x51 };
    let mut cut = Run::exit(Exit::Nmi, 0);
    cut.exit.interrupted = Some(interrupt);
    let (mut cpu, mut rec) = child([Run::exit(Exit::Nmi, 0), cut, Run::exit(IO, 1)]);
    let mut hv = Hv {
        sends: Some((1, 0x51)),
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(x2apic(&[])));
    for stop in [Stop::Interrupted, exit(IO, 1)] {
        let ran = run_b(&mut cpu, &mut rec, &mut hv, Some(0x30));
        assert_eq!(ran, (stop, Some(0x30)));
        assert!(!rec.redo_pic, "51H isn't the PIC's");
    }
    assert_eq!(rec.block.injected.as_slice(), [interrupt, interrupt]);
}

#[test]
fn a_vp_that_ends_each_kicks_interrupt_takes_the_next_one_in_the_same_run() {
    // The first kick finds the VP in its handler of 51H, which writes its EOI before the second kick
    // brings 52H: to the x2APIC's MSR, or to the xAPIC's page with MOV [FEE000B0H], EBX.
    for page in [false, true] {
        let eoi = if page {
            Run::exit(page_fault(0xfee0_00b0, true), 0)
        } else {
            with_edx_eax(0, msr_exit(0x80b, true), 2)
        };
        let script = [
            Run::exit(Exit::Nmi, 0),
            eoi,
            Run::exit(Exit::Nmi, 0),
            Run::exit(IO, 1),
        ];
        let (mut cpu, mut rec, mut hv) = if page {
            let mut local = xapic();
            local.vlapic.assert_fixed(0x51, false);
            xapic_child(&[0x89, 0x1d, 0xb0, 0x00, 0xe0, 0xfe], script, local)
        } else {
            let (cpu, mut rec) = child(script);
            let hv = Hv::default();
            stage_b(&mut rec, &hv, Some(x2apic(&[0x51])));
            (cpu, rec, hv)
        };
        rec.block.set_reg(Reg::Rflags, IF | 2);
        hv.sends = Some((2, 0x52));
        let ran = run(&mut cpu, &mut rec, &mut hv);
        assert_eq!(ran, (exit(IO, 1), 3, true), "the xAPIC page: {page}");
        let took = [0x51, 0x52].map(|vector| Injection::Interrupt { vector });
        assert_eq!(rec.block.injected.as_slice(), took);
    }
}

#[test]
fn kicks_cant_keep_the_cpu_from_the_root() {
    // The VP makes another exit after each kick's, so no two are in a row.
    let (mut cpu, mut rec) = child((0..=HANDLED_LIMIT).map(|n| match n % 2 {
        0 => Run::exit(Exit::Nmi, 0),
        _ => Run::exit(Exit::Cpuid, 2),
    }));
    let mut hv = Hv::default();
    let ran = run(&mut cpu, &mut rec, &mut hv);
    assert_eq!(ran, (Stop::Interrupted, HANDLED_LIMIT, true));
    assert_eq!(hv.nmis, HANDLED_LIMIT / 2);
}

#[test]
fn hv_acts_on_an_nmi_and_a_machine_check_whose_exit_the_backend_gave_up() {
    for (gives_up, stop, nmis) in [
        (None, Stop::Shutdown, 0),
        (Some(GivenUp::Nmi), Stop::Shutdown, 1),
        (Some(GivenUp::MachineCheck), Stop::MachineCheck, 0),
    ] {
        let (mut cpu, mut rec) = child([Run::exit(Exit::Unsupported { reason: u32::MAX }, 0)]);
        cpu.gives_up = gives_up;
        let mut hv = Hv::default();
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, stop, "{gives_up:?}");
        assert_eq!(hv.nmis, nmis, "{gives_up:?}");
    }
}

#[test]
fn a_held_back_entry_keeps_its_injection_for_the_next_dispatch() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Gated, 0), Run::exit(Exit::Hlt, 1)]);
    let mut hv = Hv::default();
    let interrupt = Injection::Interrupt { vector: 0x30 };
    hv.give(interrupt);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, Stop::Interrupted);
    assert_eq!((rec.redo, hv.events()), (Some(interrupt), (false, vec![])));
    assert!(rec.block.injected.is_empty());
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert_eq!(
        (rec.block.injected.as_slice(), rec.redo),
        ([interrupt].as_slice(), None)
    );
}

#[test]
fn hv_learns_of_each_entry_and_of_each_exit_that_reached_the_processor() {
    let mut cpuid = Run::exit(Exit::Cpuid, 2);
    cpuid.exit.reason = 10;
    let mut hlt = Run::exit(Exit::Hlt, 1);
    hlt.exit.reason = 12;
    let (mut cpu, mut rec) = child([Run::exit(Exit::Gated, 0), cpuid, hlt]);
    let mut hv = Hv::default();
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, Stop::Interrupted);
    assert_eq!(
        (hv.entries, hv.reasons.as_slice()),
        (1, [].as_slice()),
        "a held-back entry never left hv"
    );
    assert!(matches!(
        run(&mut cpu, &mut rec, &mut hv).0,
        Stop::Exit(ExitInfo {
            exit: Exit::Hlt,
            ..
        })
    ));
    assert_eq!(
        (hv.entries, hv.reasons.as_slice()),
        (3, [10, 12].as_slice())
    );
}

#[test]
fn an_exception_delivery_loop_returns_to_the_root_at_each_turn() {
    let ac = Injection::Exception {
        vector: 17,
        error_code: Some(0),
    };
    let (mut cpu, mut rec) = child([raised(17, Some(0), 0, ac), raised(17, Some(0), 0, ac)]);
    let mut hv = Hv::default();
    for left in [1, 0] {
        let (stop, handled, _) = run(&mut cpu, &mut rec, &mut hv);
        assert_eq!(
            (stop, handled),
            (Stop::Interrupted, 1),
            "hv handled the #AC that it reflected"
        );
        assert_eq!((cpu.left(), rec.redo), (left, Some(ac)));
    }
}

#[test]
fn an_exception_that_cut_an_interrupt_short_asserts_it_again() {
    let interrupt = Injection::Interrupt { vector: 0x30 };
    let (mut cpu, mut rec) = child([raised(1, None, 0x4000, interrupt)]);
    let mut hv = Hv::default();
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, Stop::Interrupted);
    let db = Injection::Exception {
        vector: 1,
        error_code: None,
    };
    assert_eq!((rec.redo, hv.events()), (Some(db), (false, vec![0x30])));
    assert_ne!(
        rec.block.reg(Reg::Dr6) & 0x4000,
        0,
        "the delivery records DR6.BS"
    );
}

/// VP 0's APIC side in x2APIC mode, software-enabled, with `vectors` requested.
fn x2apic(vectors: &[u8]) -> Local {
    let mut local = Local::power_up(0);
    assert!(local.vlapic.set_apic_base(0xfee0_0d00, 39));
    assert!(local.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    for &v in vectors {
        local.vlapic.assert_fixed(v, false);
    }
    local
}

/// Makes `rec` a stage B VP's whose slot, `hv`'s, holds `local`, or no APIC side.
fn stage_b(rec: &mut Record<Block>, hv: &Hv, local: Option<Local>) {
    rec.apic = true;
    let (lock, history) = hv.held_slot().local();
    store(lock, history, local, Tracked::assume_new());
}

/// What `f` reads of the APIC side in `hv`'s slot.
fn read<R>(hv: &Hv, f: impl FnOnce(&Local) -> R) -> R {
    let handle = hv.held_slot().local().0.acquire_read();
    let r = f(handle.borrow().local.as_ref().expect("an APIC side"));
    handle.release_read();
    r
}

#[test]
fn a_stage_b_vp_plans_from_its_apic_side_and_takes_in_the_same_hold() {
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    let mut hv = Hv {
        windows: Some(Windows {
            interrupt: true,
            class: 0,
            nmi: true,
        }),
        ..Hv::default()
    };
    hv.give(Injection::Interrupt { vector: 0x60 });
    stage_b(&mut rec, &hv, Some(x2apic(&[0x30, 0x51])));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    let vector = Injection::Interrupt { vector: 0x51 };
    assert_eq!(
        rec.block.injected.as_slice(),
        [vector].as_slice(),
        "the vLAPIC's highest vector, not the slot's words"
    );
    assert_eq!(
        hv.events().1,
        [0x60],
        "the slot's words stay a stage A VP's"
    );
    read(&hv, |l| {
        // 51H is in service, and 30H, of a lower class, waits in the IRR.
        assert_eq!(l.vlapic.rdmsr(0x812), Some(1 << 17));
        assert_eq!(l.vlapic.rdmsr(0x821), Some(1 << 16));
    });
    assert!(
        !rec.block.interrupt_window,
        "no window for the VMM's PIC while LINT0 is masked"
    );
    assert!(rec.block.nmi_window, "the VMM's NMI window, as in stage A");
}

#[test]
fn an_exception_that_cut_a_stage_b_vector_short_gives_it_back_to_the_vlapic() {
    let interrupt = Injection::Interrupt { vector: 0x51 };
    let (mut cpu, mut rec) = child([raised(1, None, 0x4000, interrupt)]);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(x2apic(&[0x51])));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, Stop::Interrupted);
    assert!(hv.events().1.is_empty(), "not to the slot's words");
    read(&hv, |l| {
        assert_eq!(l.vlapic.rdmsr(0x812), Some(0), "out of service");
        assert_eq!(l.vlapic.pending(), Some(0x51), "and requested again");
    });
}

#[test]
fn a_stage_b_run_whose_slot_holds_no_apic_side_returns_with_the_vp_as_it_was() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, None);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (Stop::Interrupted, 0, false)
    );
    assert_eq!((hv.entries, rec.redo), (0, None));
}

#[test]
fn a_latched_init_or_sipi_ends_a_stage_b_run_for_the_vps_next_dispatch() {
    // A latch before the run: nothing enters the VP, whose side keeps it.
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    let mut hv = Hv::default();
    let mut l = x2apic(&[0x51]);
    l.init = true;
    stage_b(&mut rec, &hv, Some(l));
    let returned = (Stop::Interrupted, 0, false);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), returned);
    assert_eq!(hv.entries, 0);
    read(&hv, |l| assert!(l.init && l.vlapic.pending() == Some(0x51)));
    // One that another VP latches while the VP runs, before an `sti; hlt`: the HLT, which ends the
    // STI shadow, halts the VP, which can take its vector then, but the latch goes first and ends
    // the run.
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    rec.block.set_blocking(true, false);
    let mut hv = Hv {
        latches: Some((false, Some(0x9a))),
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(x2apic(&[0x51])));
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (Stop::Interrupted, 1, true)
    );
    assert_eq!(rec.block.reg(Reg::Rip), 1, "hv completed the HLT");
    read(&hv, |l| {
        assert_eq!((l.activity, l.sipi), (Side::Halted, Some(0x9a)));
        assert_eq!(l.vlapic.pending(), Some(0x51));
    });
}

/// `x2apic`'s APIC side, with LINT0 unmasked in ExtINT mode, so that it accepts the PIC's
/// interrupts.
fn extint(vectors: &[u8]) -> Local {
    let mut local = x2apic(vectors);
    assert!(local.vlapic.wrmsr(0x835, 0x700).is_some());
    local
}

/// A stage B VP's run, on `cpu`, with PIC vector `pic` in its run page: what it returns, with the
/// PIC vector that it leaves there.
fn run_b(
    cpu: &mut Cpu,
    rec: &mut Record<Block>,
    hv: &mut Hv,
    pic: Option<u8>,
) -> (Stop, Option<u8>) {
    let bus = hv.apic_bus(0);
    let (stop, _, _, left, _) = hv_vp::child::run(
        cpu,
        rec,
        hv,
        &HeldBus::new(
            &bus,
            Ghost::assume_new(),
            Tracked::assume_new(),
            Tracked::assume_new(),
        )
        .0,
        pic,
        &mut Tracked::assume_new(),
        &mut check_slot(Ghost::assume_new()),
        &mut Ghost::assume_new(),
        &mut Tracked::assume_new(),
        &mut Tracked::assume_new(),
    );
    (stop, left)
}

#[test]
fn the_pics_vector_goes_ahead_of_the_vlapics_while_lint0_takes_extint() {
    // LINT0 masked, as at power-up: the vLAPIC's vector goes, and the PIC's stays in the run page.
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(x2apic(&[0x51])));
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, Some(0x30)),
        (exit(IO, 1), Some(0x30))
    );
    assert_eq!(rec.block.injected, [Injection::Interrupt { vector: 0x51 }]);
    // LINT0 in ExtINT mode: the PIC's vector goes first, out of the run page, and the vLAPIC's
    // waits, with its window.
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(extint(&[0x51])));
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, Some(0x30)),
        (exit(IO, 1), None)
    );
    assert_eq!(rec.block.injected, [Injection::Interrupt { vector: 0x30 }]);
    assert!(rec.block.interrupt_window);
    read(&hv, |l| assert_eq!(l.vlapic.pending(), Some(0x51)));
}

#[test]
fn a_pic_vector_that_an_exit_displaces_goes_back_to_the_run_page() {
    // A #DB that hv reflects cuts the PIC's vector short.
    let interrupt = Injection::Interrupt { vector: 0x30 };
    let (mut cpu, mut rec) = child([raised(1, None, 0x4000, interrupt)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(extint(&[])));
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, Some(0x30)),
        (Stop::Interrupted, Some(0x30))
    );
    assert!(!rec.redo_pic, "the #DB goes first");
    read(&hv, |l| {
        assert_eq!(l.vlapic.pending(), None, "not in the IRR");
        assert_eq!(l.vlapic.rdmsr(0x811), Some(0), "nor in the ISR");
    });
}

#[test]
fn a_pic_vector_that_an_exit_cuts_short_stays_the_pics_across_dispatches() {
    let interrupt = Injection::Interrupt { vector: 0x30 };
    let mut cut = Run::exit(Exit::ExternalInterrupt, 0);
    cut.exit.interrupted = Some(interrupt);
    let (mut cpu, mut rec) = child([cut, raised(1, None, 0x4000, interrupt)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(extint(&[])));
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, Some(0x30)),
        (Stop::Interrupted, None),
        "taken from the run page"
    );
    assert_eq!((rec.redo, rec.redo_pic), (Some(interrupt), true));
    // The next run delivers it again, and the #DB that cuts it short sends it back to the run
    // page.
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, None),
        (Stop::Interrupted, Some(0x30))
    );
    read(&hv, |l| assert_eq!(l.vlapic.pending(), None));
}

#[test]
fn a_pic_vector_whose_entry_ran_nothing_stays_the_pics() {
    // The gate holds the entry back, a machine check fails it, or its block fails the entry checks.
    let interrupt = Injection::Interrupt { vector: 0x30 };
    for (exit, stop) in [
        (Some(Exit::Gated), Stop::Interrupted),
        (Some(Exit::MachineCheck { entry: true }), Stop::MachineCheck),
        (None, Stop::Invalid),
    ] {
        let (mut cpu, mut rec) = child(exit.map(|exit| Run::exit(exit, 0)));
        rec.block.set_reg(Reg::Rflags, IF | 2);
        if exit.is_none() {
            rec.block.set_reg(Reg::Rip, 0x8000_0000_0000);
        }
        let mut hv = Hv::default();
        stage_b(&mut rec, &hv, Some(extint(&[])));
        assert_eq!(
            run_b(&mut cpu, &mut rec, &mut hv, Some(0x30)),
            (stop, None),
            "taken from the run page"
        );
        assert_eq!(
            (rec.redo, rec.redo_pic),
            (Some(interrupt), true),
            "{stop:?}"
        );
    }
}

#[test]
fn a_displaced_pic_vector_is_lost_where_the_vmm_left_another_in_the_run_page() {
    // The record owes the PIC's 30H, and the VMM put 31H in the run page without waiting for its
    // window: the #DB that cuts 30H short displaces it, and 30H never reaches the IRR.
    let interrupt = Injection::Interrupt { vector: 0x30 };
    let (mut cpu, mut rec) = child([raised(1, None, 0x4000, interrupt)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    (rec.redo, rec.redo_pic) = (Some(interrupt), true);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(extint(&[])));
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, Some(0x31)),
        (Stop::Interrupted, Some(0x31))
    );
    read(&hv, |l| assert_eq!(l.vlapic.pending(), None));
}

/// The ISR's and the IRR's words of the vLAPIC in `hv`'s slot.
fn isr_irr(hv: &Hv) -> Vec<Option<u64>> {
    read(hv, |l| {
        (0x810..0x818)
            .chain(0x820..0x828)
            .map(|m| l.vlapic.rdmsr(m))
            .collect()
    })
}

#[test]
fn a_restored_delivery_that_an_exit_displaces_goes_where_its_pic_origin_says() {
    // The record as the VP port's restore leaves it (`vps.rs`), owing the delivery that the save
    // read: the PIC's where the save read an origin of 1, and the vLAPIC's where it read 0. A #DB
    // that hv reflects then displaces it: the PIC's goes back to the run page and leaves the
    // vLAPIC's ISR and IRR as they were, and the vLAPIC's goes into the IRR.
    let interrupt = Injection::Interrupt { vector: 0x30 };
    for pic in [true, false] {
        let (mut cpu, mut rec) = child([raised(1, None, 0x4000, interrupt)]);
        rec.block.set_reg(Reg::Rflags, IF | 2);
        (rec.redo, rec.redo_pic) = (Some(interrupt), pic);
        let mut hv = Hv::default();
        stage_b(&mut rec, &hv, Some(extint(&[])));
        let before = isr_irr(&hv);
        let (stop, page) = run_b(&mut cpu, &mut rec, &mut hv, None);
        assert_eq!(stop, Stop::Interrupted);
        if pic {
            assert_eq!(page, Some(0x30));
            assert_eq!(isr_irr(&hv), before);
        } else {
            assert_eq!(page, None);
            read(&hv, |l| {
                assert_eq!(l.vlapic.pending(), Some(0x30));
                assert_eq!(l.vlapic.rdmsr(0x811), Some(0), "not in the ISR");
            });
        }
    }
}

#[test]
fn a_stage_b_vmms_window_waits_for_lint0_and_the_run_pages_vector_and_is_the_vmms() {
    let windows = Some(Windows {
        interrupt: true,
        class: 0,
        nmi: false,
    });
    // LINT0 masked: no window for the PIC.
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    let mut hv = Hv {
        windows,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(x2apic(&[])));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert!(!rec.block.interrupt_window);
    // LINT0 in ExtINT mode: the window's exit goes to the VMM, whose PIC goes first, even while hv
    // waits for the window for the vLAPIC's vector.
    let (mut cpu, mut rec) = child([Run::exit(Exit::InterruptWindow, 0)]);
    rec.block.set_reg(Reg::Rflags, 2);
    let mut hv = Hv {
        windows,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(extint(&[0x51])));
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv).0,
        exit(Exit::InterruptWindow, 0)
    );
    read(&hv, |l| assert_eq!(l.vlapic.pending(), Some(0x51)));
    // A vector that waits in the run page shuts the VMM's window: hv's own brings the VP back for
    // it, and the VMM's opens once it's gone.
    let opened = Run {
        writes: vec![(Reg::Rflags, IF | 2)],
        ..Run::exit(Exit::InterruptWindow, 0)
    };
    let (mut cpu, mut rec) = child([opened, Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, 2);
    let mut hv = Hv {
        windows,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(extint(&[])));
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, Some(0x30)),
        (exit(IO, 1), None)
    );
    assert_eq!(rec.block.injected, [Injection::Interrupt { vector: 0x30 }]);
    assert!(rec.block.interrupt_window, "the VMM's");
}

/// A child's RDMSR, or its WRMSR, of `msr`.
const fn msr_exit(msr: u32, write: bool) -> Exit {
    Exit::Msr { msr, write }
}

/// A child's MOV from or to CR8 (`op`).
const fn cr8(op: CrOp) -> Exit {
    Exit::CrAccess { cr: 8, op }
}

#[test]
fn a_stage_b_vps_vlapic_serves_its_apic_msrs_and_cr8() {
    let (mut cpu, mut rec) = child([
        Run::exit(msr_exit(0x808, true), 2),
        Run::exit(cr8(CrOp::Read { gpr: 3 }), 4),
        Run::exit(msr_exit(0x803, false), 2),
        Run::exit(cr8(CrOp::Write { gpr: 1 }), 4),
        Run::exit(IO, 1),
    ]);
    rec.block.set_reg(Reg::Gpr(0), 0x50);
    rec.block.set_reg(Reg::Gpr(1), 2);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(x2apic(&[])));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(IO, 1), 4, true));
    // The TPR's class in RBX, and the version register in EDX:EAX.
    let regs = [0, 2, 3].map(|n| rec.block.reg(Reg::Gpr(n)));
    assert_eq!(regs, [0x5_0014, 0, 5]);
    assert_eq!(rec.block.reg(Reg::Rip), 12);
    read(&hv, |l| assert_eq!(l.vlapic.cr8(), 2));
    assert!(rec.block.injected.is_empty());
    assert_eq!(rec.cr8, 0, "the record's task priority is stage A's");
    // In stage A, the VMM gets the APIC's MSRs.
    let tpr = msr_exit(0x808, true);
    let (mut cpu, mut rec) = child([Run::exit(tpr, 2)]);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (exit(tpr, 2), 0, true)
    );
}

/// A run that leaves `value` in the VP's EDX:EAX and exits with `exit`, of `len` bytes.
fn with_edx_eax(value: u64, exit: Exit, len: u8) -> Run {
    Run {
        writes: vec![
            (Reg::Gpr(0), value & 0xffff_ffff),
            (Reg::Gpr(2), value >> 32),
        ],
        ..Run::exit(exit, len)
    }
}

#[test]
fn a_stage_b_vps_wrmsr_and_rdmsr_take_and_give_edx_eax_whole() {
    // TSC-deadline mode with vector 30H, a deadline above 2^32, and the deadline read back.
    let (mut cpu, mut rec) = child([
        with_edx_eax(0x4_0030, msr_exit(0x832, true), 2),
        with_edx_eax(0x1_0000_0010, msr_exit(0x6e0, true), 2),
        with_edx_eax(0, msr_exit(0x6e0, false), 2),
        Run::exit(IO, 1),
    ]);
    // hvdrv's timer is armed at that deadline, so the run goes on.
    let mut hv = Hv {
        armed: 0x1_0000_0010,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(x2apic(&[])));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(IO, 1), 3, true));
    let regs = [0, 2].map(|n| rec.block.reg(Reg::Gpr(n)));
    assert_eq!(regs, [0x10, 1]);
    read(&hv, |l| {
        assert_eq!(l.vlapic.armed_deadline(), Some(0x1_0000_0010));
    });
}

/// `x2apic`'s APIC side, with `vectors` requested and its timer in TSC-deadline mode, with vector
/// 60H, armed at the VP's TSC `deadline`.
fn timed(vectors: &[u8], deadline: u64) -> Local {
    let mut local = x2apic(vectors);
    assert!(local.vlapic.wrmsr(0x832, 0x4_0060).is_some());
    local.vlapic.set_tsc_deadline(deadline);
    local
}

#[test]
fn a_stage_b_vps_timer_expires_at_its_tsc_before_the_entry() {
    // The root's TSC, 900, plus the partition's offset, 100, reaches the deadline.
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    let mut hv = Hv {
        tsc: 900,
        offset: 100,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(timed(&[], 1000)));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!(rec.block.injected, [Injection::Interrupt { vector: 0x60 }]);
    read(&hv, |l| {
        assert_eq!(l.vlapic.armed_deadline(), None, "disarmed")
    });
}

#[test]
fn a_stage_b_run_ends_first_where_hvdrvs_timer_would_miss_the_deadline() {
    // The deadline, at the VP's TSC 1000, is at the root's 900, 100 cycles ahead.
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    let mut hv = Hv {
        tsc: 800,
        offset: 100,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(timed(&[0x51], 1000)));
    // hvdrv's timer isn't armed, or is armed later: the run ends before the entry, and what the
    // plan took waits in the record.
    for armed in [0, 901] {
        hv.armed = armed;
        assert_eq!(
            run(&mut cpu, &mut rec, &mut hv),
            (Stop::Interrupted, 0, false)
        );
    }
    let vector = Injection::Interrupt { vector: 0x51 };
    assert_eq!((hv.entries, rec.redo), (0, Some(vector)));
    // hvdrv's timer is armed at the deadline: the VP runs.
    hv.armed = 900;
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!(rec.block.injected, [vector]);
}

#[test]
fn a_pic_vector_that_a_run_took_before_it_ends_for_the_deadline_stays_owed_as_the_pics() {
    let (mut cpu, mut rec) = child([Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    let mut hv = Hv {
        tsc: 800,
        offset: 100,
        ..Hv::default()
    };
    let mut local = extint(&[]);
    assert!(local.vlapic.wrmsr(0x832, 0x4_0060).is_some());
    local.vlapic.set_tsc_deadline(1000);
    stage_b(&mut rec, &hv, Some(local));
    let interrupt = Injection::Interrupt { vector: 0x30 };
    // Taken from the run page, and owed as the PIC's.
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, Some(0x30)),
        (Stop::Interrupted, None)
    );
    assert_eq!((rec.redo, rec.redo_pic), (Some(interrupt), true));
    hv.armed = 900;
    assert_eq!(
        run_b(&mut cpu, &mut rec, &mut hv, None),
        (exit(IO, 1), None)
    );
    assert_eq!(rec.block.injected, [interrupt]);
    read(&hv, |l| {
        assert_eq!((l.vlapic.pending(), l.vlapic.rdmsr(0x811)), (None, Some(0)));
    });
}

#[test]
fn a_deadline_that_the_vp_moves_earlier_ends_its_run_before_the_next_entry() {
    // hvdrv's timer is armed at the root's 900, for the VP's 1000, which the VP moves to 950.
    let (mut cpu, mut rec) = child([
        with_edx_eax(950, msr_exit(0x6e0, true), 2),
        Run::exit(Exit::Hlt, 1),
    ]);
    let mut hv = Hv {
        tsc: 800,
        offset: 100,
        armed: 900,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(timed(&[], 1000)));
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (Stop::Interrupted, 1, true)
    );
    assert_eq!(hv.entries, 1);
}

#[test]
fn hv_raises_gp_where_a_stage_b_vps_vlapic_faults() {
    // The ID register is read-only, and CR8 takes bits 3:0 only.
    for (access, len) in [(msr_exit(0x802, true), 2), (cr8(CrOp::Write { gpr: 0 }), 4)] {
        let (mut cpu, mut rec) = child([Run::exit(access, len), Run::exit(IO, 1)]);
        rec.block.set_reg(Reg::Cr0, 0x11);
        rec.block.set_reg(Reg::Gpr(0), 0x10);
        let mut hv = Hv::default();
        stage_b(&mut rec, &hv, Some(x2apic(&[])));
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
        let gp = Injection::Exception {
            vector: 13,
            error_code: Some(0),
        };
        assert_eq!(rec.block.injected, [gp], "{access:?}");
        assert_eq!(rec.block.reg(Reg::Rip), 0, "the access doesn't complete");
        read(&hv, |l| assert_eq!(l.vlapic.cr8(), 0));
    }
}

#[test]
fn an_eoi_that_a_stage_b_vps_vlapic_broadcasts_ends_the_run_for_the_vmm() {
    let (mut cpu, mut rec) = child([Run::exit(msr_exit(0x80b, true), 2), Run::exit(IO, 1)]);
    let mut hv = Hv::default();
    let mut local = x2apic(&[]);
    local.vlapic.assert_fixed(0x51, true);
    local.vlapic.dispatch(0x51);
    stage_b(&mut rec, &hv, Some(local));
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (Stop::ApicEoi { vector: 0x51 }, 1, true)
    );
    assert_eq!(rec.block.reg(Reg::Rip), 2, "hv completed the EOI");
    read(&hv, |l| assert_eq!(l.vlapic.rdmsr(0x812), Some(0)));
}

#[test]
fn a_stage_b_access_that_finds_no_apic_side_returns_with_the_vp_as_it_was() {
    let (mut cpu, mut rec) = child([Run::exit(msr_exit(0x808, true), 2)]);
    rec.block.set_reg(Reg::Gpr(0), 0x50);
    let mut hv = Hv {
        drops: true,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(x2apic(&[])));
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (Stop::Interrupted, 0, true)
    );
    assert_eq!(
        (rec.block.reg(Reg::Rip), rec.redo),
        (0, None),
        "the VP makes the access again"
    );
}

/// A nested fault of a read, or of a write if `write`, at `gpa`.
const fn page_fault(gpa: u64, write: bool) -> Exit {
    Exit::NestedFault {
        gpa,
        access: Rights {
            read: !write,
            write,
            execute: false,
        },
        linear: None,
        final_translation: true,
        reserved: false,
    }
}

/// VP 0's APIC side in xAPIC mode, at the reset page FEE00000H, software-enabled.
fn xapic() -> Local {
    let mut local = Local::power_up(0);
    assert!(local.vlapic.xapic_write(0xf, 0x1ff).is_some());
    local
}

/// A stage B VP in 32-bit flat protected mode, at RIP 100H, whose partition's RAM holds `code`
/// there, that runs `script`, with its slot holding `local`.
fn xapic_child(
    code: &[u8],
    script: impl IntoIterator<Item = Run>,
    local: Local,
) -> (Cpu, Record<Block>, Hv<'static>) {
    let (cpu, mut rec) = child(script);
    rec.block.set_reg(Reg::Cr0, 0x11);
    rec.block.set_reg(Reg::Attributes(Segment::Cs), 0xc09b);
    rec.block.set_reg(Reg::Limit(Segment::Cs), 0xffff_ffff);
    rec.block.set_reg(Reg::Rip, 0x100);
    let mut ram = vec![0u8; 0x200];
    ram[0x100..0x100 + code.len()].copy_from_slice(code);
    let hv = Hv {
        ram,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(local));
    (cpu, rec, hv)
}

#[test]
fn a_stage_b_vps_vlapic_serves_its_xapic_pages_movs() {
    // MOV DWORD [FEE00080H], 20H; MOV EBX, [FEE00080H]: the TPR, set and read back.
    let code = [
        0xc7, 0x05, 0x80, 0x00, 0xe0, 0xfe, 0x20, 0x00, 0x00, 0x00, // store
        0x8b, 0x1d, 0x80, 0x00, 0xe0, 0xfe, // load
    ];
    let script = [
        Run::exit(page_fault(0xfee0_0080, true), 0),
        Run::exit(page_fault(0xfee0_0080, false), 0),
        Run::exit(IO, 1),
    ];
    let (mut cpu, mut rec, mut hv) = xapic_child(&code, script, xapic());
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(IO, 1), 2, true));
    assert_eq!(
        (rec.block.reg(Reg::Gpr(3)), rec.block.reg(Reg::Rip)),
        (0x20, 0x110)
    );
    read(&hv, |l| assert_eq!(l.vlapic.cr8(), 2));
}

#[test]
fn a_stage_b_vps_count_runs_from_the_hosts_tsc_through_either_interface() {
    // Each guest starts a periodic count of 10, two ticks a step, with vector 60H. The clock ticks
    // once every two cycles of the root's TSC, so the period is 40 cycles.
    let timer = |mut local: Local| {
        local.rate = 1 << 63;
        local
    };
    let then = || [Run::exit(IO, 1), Run::exit(IO, 1)];
    let script = [
        with_edx_eax(0x2_0060, msr_exit(0x832, true), 2),
        with_edx_eax(10, msr_exit(0x838, true), 2),
    ];
    let (cpu, mut rec) = child(script.into_iter().chain(then()));
    let hv = Hv::default();
    stage_b(&mut rec, &hv, Some(timer(x2apic(&[]))));
    let msrs = (cpu, rec, hv);
    // MOV DWORD [FEE00320H], 20060H; MOV DWORD [FEE00380H], 0AH.
    let code = [
        0xc7, 0x05, 0x20, 0x03, 0xe0, 0xfe, 0x60, 0x00, 0x02, 0x00, // the LVT timer entry
        0xc7, 0x05, 0x80, 0x03, 0xe0, 0xfe, 0x0a, 0x00, 0x00, 0x00, // the initial count
    ];
    let script = [0xfee0_0320, 0xfee0_0380].map(|gpa| Run::exit(page_fault(gpa, true), 0));
    let page = xapic_child(&code, script.into_iter().chain(then()), timer(xapic()));
    for (mut cpu, mut rec, mut hv) in [msrs, page] {
        rec.block.set_reg(Reg::Rflags, IF | 2);
        hv.tsc = 800;
        // hvdrv's timer isn't armed, so the run ends before the entry after the count's start.
        assert_eq!(
            run(&mut cpu, &mut rec, &mut hv),
            (Stop::Interrupted, 2, true)
        );
        // Armed at the count's end, it ends a run there, and the next one takes the interrupt.
        hv.armed = 840;
        for (tsc, injected) in [(839, vec![]), (840, vec![0x60])] {
            hv.tsc = tsc;
            assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
            let vectors = injected
                .into_iter()
                .map(|vector| Injection::Interrupt { vector });
            assert_eq!(rec.block.injected, vectors.collect::<Vec<_>>());
        }
    }
}

#[test]
fn a_running_vps_periodic_tick_takes_one_run_where_hvdrvs_timer_is_armed_for_the_next_end() {
    // A periodic count of 10, two ticks a step, with vector 60H, as above: it ends each 40 cycles.
    for (armed, late) in [
        (840, false),
        (879, false),
        (880, false),
        (881, true),
        (0, true),
    ] {
        let mut local = x2apic(&[]);
        local.rate = 1 << 63;
        let script = [
            with_edx_eax(0x2_0060, msr_exit(0x832, true), 2),
            with_edx_eax(10, msr_exit(0x838, true), 2),
            Run::exit(IO, 1),
            Run::exit(IO, 1),
        ];
        let (mut cpu, mut rec) = child(script);
        let mut hv = Hv::default();
        stage_b(&mut rec, &hv, Some(local));
        rec.block.set_reg(Reg::Rflags, IF | 2);
        (hv.tsc, hv.armed) = (800, 840);
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
        // The VP is active as the count's end passes, and its next run expires the timer.
        (hv.tsc, hv.armed) = (841, armed);
        if late {
            assert_eq!(
                run(&mut cpu, &mut rec, &mut hv),
                (Stop::Interrupted, 0, false),
                "armed at {armed}"
            );
            hv.armed = 880;
        }
        assert_eq!(
            run(&mut cpu, &mut rec, &mut hv),
            (exit(IO, 1), 0, true),
            "armed at {armed}"
        );
        assert_eq!(rec.block.injected, [Injection::Interrupt { vector: 0x60 }]);
    }
}

#[test]
fn an_eoi_that_a_stage_b_vps_xapic_store_broadcasts_ends_the_run_for_the_vmm() {
    // MOV [FEE000B0H], EBX.
    let code = [0x89, 0x1d, 0xb0, 0x00, 0xe0, 0xfe];
    let mut local = xapic();
    local.vlapic.assert_fixed(0x51, true);
    local.vlapic.dispatch(0x51);
    let script = [Run::exit(page_fault(0xfee0_00b0, true), 0)];
    let (mut cpu, mut rec, mut hv) = xapic_child(&code, script, local);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (Stop::ApicEoi { vector: 0x51 }, 1, true)
    );
    assert_eq!(rec.block.reg(Reg::Rip), 0x106, "hv completed the EOI");
}

#[test]
fn a_stage_b_vp_runs_its_mov_again_where_its_direction_isnt_the_faults() {
    // MOV EAX, [FEE00080H], for a fault of a write: the bytes changed since the exit.
    let code = [0x8b, 0x05, 0x80, 0x00, 0xe0, 0xfe];
    let script = [
        Run::exit(page_fault(0xfee0_0080, true), 0),
        Run::exit(IO, 1),
    ];
    let (mut cpu, mut rec, mut hv) = xapic_child(&code, script, xapic());
    rec.block.set_reg(Reg::Gpr(0), 7);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(IO, 1), 1, true));
    assert_eq!(
        (rec.block.reg(Reg::Gpr(0)), rec.block.reg(Reg::Rip)),
        (7, 0x100)
    );
}

#[test]
fn the_vmm_gets_an_xapic_page_access_that_hv_doesnt_serve() {
    let tpr = page_fault(0xfee0_0080, true);
    // A byte store, a misaligned load, a load from another page, and a store in x2APIC mode.
    let byte = [0xc6, 0x05, 0x80, 0x00, 0xe0, 0xfe, 0x20];
    let misaligned = [0x8b, 0x05, 0x84, 0x00, 0xe0, 0xfe];
    let other = [0x8b, 0x05, 0x80, 0x00, 0xd0, 0xfe];
    let dword = [0xc7, 0x05, 0x80, 0x00, 0xe0, 0xfe, 0x20, 0x00, 0x00, 0x00];
    for (code, fault, local) in [
        (&byte[..], tpr, xapic()),
        (&misaligned[..], page_fault(0xfee0_0084, false), xapic()),
        (&other[..], page_fault(0xfed0_0080, false), xapic()),
        (&dword[..], tpr, x2apic(&[])),
    ] {
        let (mut cpu, mut rec, mut hv) = xapic_child(code, [Run::exit(fault, 0)], local);
        assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(fault, 0), 0, true));
        assert_eq!(rec.block.reg(Reg::Rip), 0x100, "{fault:?}");
        read(&hv, |l| assert_eq!(l.vlapic.cr8(), 0));
    }
    // A slot that holds no APIC side: the VP makes the access again.
    let (mut cpu, mut rec, mut hv) = xapic_child(&dword, [Run::exit(tpr, 0)], xapic());
    hv.drops = true;
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (Stop::Interrupted, 0, true)
    );
    assert_eq!(rec.block.reg(Reg::Rip), 0x100);
}

#[test]
fn hv_serves_no_xapic_page_fault_of_an_events_delivery_nor_a_spurious_one() {
    let dword = [0xc7, 0x05, 0x80, 0x00, 0xe0, 0xfe, 0x20, 0x00, 0x00, 0x00];
    let tpr = page_fault(0xfee0_0080, true);
    // An interrupt's delivery that faults at the page, as its stack push would: the VMM gets it.
    let mut cut = Run::exit(tpr, 0);
    cut.exit.interrupted = Some(Injection::Interrupt { vector: 0x40 });
    let stop = Stop::Exit(cut.exit);
    let (mut cpu, mut rec, mut hv) = xapic_child(&dword, [cut], xapic());
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (stop, 0, true));
    assert_eq!(rec.block.reg(Reg::Rip), 0x100, "no MOV ran");
    read(&hv, |l| assert_eq!(l.vlapic.cr8(), 0));
    // Nested tables that now allow the access: the VP makes it again.
    let script = [Run::exit(tpr, 0), Run::exit(IO, 1)];
    let (mut cpu, mut rec, mut hv) = xapic_child(&dword, script, xapic());
    hv.widened = true;
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(IO, 1), 1, true));
    assert_eq!(rec.block.reg(Reg::Rip), 0x100);
    read(&hv, |l| assert_eq!(l.vlapic.cr8(), 0));
}

#[test]
fn an_ipi_through_a_stage_b_vps_xapic_page_reaches_the_vp_that_it_names() {
    // MOV DWORD [FEE00310H], 09000000H; MOV DWORD [FEE00300H], 51H: vector 51H to xAPIC ID 9.
    let code = [
        0xc7, 0x05, 0x10, 0x03, 0xe0, 0xfe, 0x00, 0x00, 0x00, 0x09, // ICR bits 63:32
        0xc7, 0x05, 0x00, 0x03, 0xe0, 0xfe, 0x51, 0x00, 0x00, 0x00, // ICR bits 31:0
    ];
    let dir = idle(|rec| {
        rec.apic = true;
        rec.block.set_reg(Reg::Cr0, 0x11);
        rec.block.set_reg(Reg::Attributes(Segment::Cs), 0xc09b);
        rec.block.set_reg(Reg::Limit(Segment::Cs), 0xffff_ffff);
        rec.block.set_reg(Reg::Rip, 0x100);
    });
    add(&dir, 9, |rec| rec.apic = true);
    let (lock, history) = dir.slot(0, 0).local();
    store(lock, history, Some(xapic()), Tracked::assume_new());
    let (lock, history) = dir.slot(0, 9).local();
    let mut local = Local::power_up(9);
    assert!(local.vlapic.xapic_write(0xf, 0x1ff).is_some());
    local.activity = Side::Halted;
    store(lock, history, Some(local), Tracked::assume_new());
    let mut ram = vec![0u8; 0x200];
    ram[0x100..0x100 + code.len()].copy_from_slice(&code);
    let mut hv = Hv {
        ram,
        bus: Some(&dir),
        ..Hv::default()
    };
    let mut cpu = Cpu::new(0, caps());
    cpu.script([
        Run::exit(page_fault(0xfee0_0310, true), 0),
        Run::exit(page_fault(0xfee0_0300, true), 0),
        Run::exit(IO, 1),
    ]);
    let mut binding = Binding { cpu: 0, last: None };
    let stop = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(stop, Ok(Stop::Interrupted), "the sender ends for the wake");
    let hold = lock.acquire_read();
    let pending = hold.borrow().local.as_ref().unwrap().vlapic.pending();
    hold.release_read();
    let mut expected = WakeSet::default();
    expected.0[1] = 1 << 1; // VP 9.
    assert_eq!((pending, hv.wakes), (Some(0x51), vec![expected]));
}

#[test]
fn an_access_that_runs_into_a_stage_b_vps_xapic_page_goes_to_the_vmm() {
    // MOV DWORD [FEDFFFFEH], 11223344H: its last two bytes are the page's first two, where it
    // faults.
    let code = [0xc7, 0x05, 0xfe, 0xff, 0xdf, 0xfe, 0x44, 0x33, 0x22, 0x11];
    let fault = page_fault(0xfee0_0000, true);
    let script = [Run::exit(fault, 0), Run::exit(IO, 1)];
    let (mut cpu, mut rec, mut hv) = xapic_child(&code, script, xapic());
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(fault, 0), 0, true));
    assert_eq!(rec.block.reg(Reg::Rip), 0x100);
}

#[test]
fn a_stage_b_vps_load_from_its_xapic_page_in_64_bit_code_fills_the_whole_register() {
    // MOV R8D, [FEE00080H] (sign-extended), through 4-level paging that maps linear page 0 to
    // frame 5000H.
    let code = [0x44, 0x8b, 0x04, 0x25, 0x80, 0x00, 0xe0, 0xfe];
    let mut local = xapic();
    assert!(local.vlapic.xapic_write(0x8, 0x20).is_some());
    let script = [
        Run::exit(page_fault(0xfee0_0080, false), 0),
        Run::exit(IO, 1),
    ];
    let (mut cpu, mut rec, mut hv) = xapic_child(&[], script, local);
    hv.ram = vec![0u8; 0x6000];
    for (table, entry) in [
        (0x1000, 0x2003u64),
        (0x2000, 0x3003),
        (0x3000, 0x4003),
        (0x4000, 0x5003),
    ] {
        hv.ram[table..table + 8].copy_from_slice(&entry.to_le_bytes());
    }
    hv.ram[0x5100..0x5100 + code.len()].copy_from_slice(&code);
    rec.block.set_reg(Reg::Cr0, 0x8000_0011);
    rec.block.set_reg(Reg::Cr3, 0x1000);
    rec.block.set_reg(Reg::Cr4, 0x20 | CHILD_MCE);
    rec.block.set_reg(Reg::Efer, 0xd01);
    rec.block.set_reg(Reg::Attributes(Segment::Cs), 0xa09b);
    rec.block.set_reg(Reg::Gpr(8), !0);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv), (exit(IO, 1), 1, true));
    assert_eq!(
        (rec.block.reg(Reg::Gpr(8)), rec.block.reg(Reg::Rip)),
        (0x20, 0x108),
        "the load clears R8's upper half"
    );
}

#[test]
fn hv_returns_after_a_run_of_handled_exits() {
    let cpuids = (0..=HANDLED_LIMIT).map(|_| Run::exit(Exit::Cpuid, 2));
    let (mut cpu, mut rec) = child(cpuids);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (Stop::Interrupted, HANDLED_LIMIT, true)
    );
    assert_eq!(cpu.left(), 1);
    assert_eq!(rec.block.reg(Reg::Rip), 2 * u64::from(HANDLED_LIMIT));
}

#[test]
fn hv_completes_hlt_before_the_vmm_sees_it() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    rec.block.set_reg(Reg::Rip, 0x100);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()).0,
        exit(Exit::Hlt, 1)
    );
    assert_eq!(rec.block.reg(Reg::Rip), 0x101);
}

/// The exit of a MOV of RAX to control register `cr`, which hv handles.
fn mov_to_cr(cr: u8) -> Run {
    let write = Exit::CrAccess {
        cr,
        op: CrOp::Write { gpr: 0 },
    };
    Run::exit(write, 3)
}

#[test]
fn a_cr0_write_that_switches_paging_and_a_cr4_write_drop_the_vps_translations() {
    // Under the children's shared tag and under a tag of the VP's own: the flush drops exactly the
    // VP's tag. The CR4 write sets PSE, MCE, and PGE.
    for (tag, cr, value) in [
        (CHILD_VP_TAG, 0, 0x8000_0011),
        (own_tag(3), 0, 0x8000_0011),
        (CHILD_VP_TAG, 4, 0xd0),
        (own_tag(3), 4, 0xd0),
    ] {
        let (mut cpu, mut rec) = child([mov_to_cr(cr), Run::exit(Exit::Hlt, 1)]);
        rec.block.set_reg(Reg::Gpr(0), value);
        rec.block.set_translation(0, tag);
        assert_eq!(
            run(&mut cpu, &mut rec, &mut Hv::default()).0,
            exit(Exit::Hlt, 1)
        );
        assert_eq!(cpu.vp_flushes, [tag], "CR{cr}: the VP's tag, {tag}");
        let (cr0, cr4) = rec.block.cr_ownership();
        let read = match cr {
            0 => cr0.visible(rec.block.reg(Reg::Cr0)),
            _ => cr4.visible(rec.block.reg(Reg::Cr4)),
        };
        assert_eq!((read, rec.block.reg(Reg::Rip)), (value, 4), "CR{cr}");
    }
}

#[test]
fn a_child_reads_its_own_mce_and_runs_with_the_bit_set() {
    // The child sets MCE with PSE, clears both, and turns paging on, which leaves CR4 alone.
    let (mut cpu, mut rec) = child([]);
    for (cr, value, reads, runs) in [
        (4, 0x50, 0x50, 0x50),
        (0, 0x8000_0011, 0x50, 0x50),
        (4, 0, 0, 0x40),
    ] {
        cpu.script([mov_to_cr(cr), Run::exit(IO, 1)]);
        rec.block.set_reg(Reg::Gpr(0), value);
        assert_eq!(run(&mut cpu, &mut rec, &mut Hv::default()).0, exit(IO, 1));
        let (_, cr4) = rec.block.cr_ownership();
        let actual = rec.block.reg(Reg::Cr4);
        assert_eq!(
            (cr4.visible(actual), actual & 0xff),
            (reads, runs),
            "CR{cr}"
        );
    }
}

#[test]
fn a_childs_cr0_runs_with_hvs_bits_and_reads_back_what_it_wrote() {
    // CD and NW set, NE clear: the child runs with CD and NW clear and NE set.
    let (mut cpu, mut rec) = child([mov_to_cr(0), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Gpr(0), 0x6000_0011);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (exit(IO, 1), 1, true)
    );
    let (cr0, _) = rec.block.cr_ownership();
    assert_eq!(rec.block.reg(Reg::Cr0), 0x31);
    assert_eq!(cr0.visible(rec.block.reg(Reg::Cr0)), 0x6000_0011);
    assert_eq!((cpu.vp_flushes.len(), rec.block.reg(Reg::Rip)), (0, 3));
    // PG without PE raises #GP, without an error code in real mode, and changes nothing.
    let (mut cpu, mut rec) = child([mov_to_cr(0), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Gpr(0), 0x8000_0010);
    assert_eq!(run(&mut cpu, &mut rec, &mut Hv::default()).0, exit(IO, 1));
    let gp = Injection::Exception {
        vector: 13,
        error_code: None,
    };
    assert_eq!(rec.block.injected, [gp]);
    assert_eq!((rec.block.reg(Reg::Cr0), rec.block.reg(Reg::Rip)), (0, 0));
}

#[test]
fn hv_keeps_a_childs_task_priority_and_its_cr4_bits() {
    let read = Exit::CrAccess {
        cr: 8,
        op: CrOp::Read { gpr: 3 },
    };
    let (mut cpu, mut rec) = child([mov_to_cr(8), Run::exit(read, 4), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Gpr(0), 5);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (exit(IO, 1), 2, true)
    );
    assert_eq!(
        (rec.cr8, rec.block.reg(Reg::Gpr(3)), rec.block.reg(Reg::Rip)),
        (5, 5, 7)
    );
    // A priority beyond bits 3:0, and a CR4 write that sets VMXE, raise #GP and change nothing.
    for (cr, value) in [(8, 0x10), (4, 1 << 13)] {
        let (mut cpu, mut rec) = child([mov_to_cr(cr), Run::exit(IO, 1)]);
        rec.block.set_reg(Reg::Gpr(0), value);
        assert_eq!(run(&mut cpu, &mut rec, &mut Hv::default()).0, exit(IO, 1));
        assert_eq!(
            (rec.cr8, rec.block.injected.len(), rec.block.reg(Reg::Rip)),
            (0, 1, 0),
            "CR{cr}"
        );
    }
}

#[test]
fn a_run_never_enters_a_vp_in_32_bit_pae_paging_mode() {
    // The VP turns paging on with CR4.PAE set and IA32_EFER.LME clear.
    let (mut cpu, mut rec) = child([mov_to_cr(0), Run::exit(Exit::Hlt, 1)]);
    rec.block.set_reg(Reg::Cr4, 0x20 | CHILD_MCE);
    rec.block.set_reg(Reg::Gpr(0), 0x8000_0011);
    assert_eq!(run(&mut cpu, &mut rec, &mut Hv::default()).0, Stop::Invalid);
    assert_eq!(cpu.left(), 1, "hv didn't enter the VP again");
}

#[test]
fn a_triple_fault_shuts_the_vp_down() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::TripleFault, 0)]);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()).0,
        Stop::Shutdown
    );
    assert_eq!(rec.block.activity(), Activity::Shutdown);
}

#[test]
fn rdpmc_raises_gp_in_the_child_with_an_error_code_in_protected_mode_only() {
    for (cr0, error_code) in [(0x11, Some(0)), (0x10, None)] {
        let (mut cpu, mut rec) = child([Run::exit(Exit::Rdpmc, 2), Run::exit(Exit::Hlt, 1)]);
        rec.block.set_reg(Reg::Cr0, cr0);
        assert_eq!(
            run(&mut cpu, &mut rec, &mut Hv::default()).0,
            exit(Exit::Hlt, 1)
        );
        let gp = Injection::Exception {
            vector: 13,
            error_code,
        };
        assert_eq!(rec.block.injected, [gp], "CR0 {cr0:#x}");
    }
}

/// A child's WRMSR to IA32_DEBUGCTL.
const DEBUGCTL: Exit = Exit::Msr {
    msr: 0x1d9,
    write: true,
};

#[test]
fn hv_handles_a_childs_debugctl_write_where_the_policy_holds_debugctl() {
    let policy = || Hv {
        debugctl: true,
        ..Hv::default()
    };
    let (mut cpu, mut rec) = child([Run::exit(DEBUGCTL, 2), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Gpr(0), 3);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut policy()),
        (exit(IO, 1), 1, true),
        "hv handled the write itself"
    );
    assert_eq!(
        (rec.block.reg(Reg::DebugCtl), rec.block.reg(Reg::Rip)),
        (0, 2),
        "LBR and BTF read back clear"
    );
    // Any other bit raises #GP, and changes nothing.
    let (mut cpu, mut rec) = child([Run::exit(DEBUGCTL, 2), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Cr0, 0x11);
    rec.block.set_reg(Reg::Gpr(0), 2 | (1 << 7));
    assert_eq!(run(&mut cpu, &mut rec, &mut policy()).0, exit(IO, 1));
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0),
    };
    assert_eq!(rec.block.injected, [gp]);
    assert_eq!(
        (rec.block.reg(Reg::DebugCtl), rec.block.reg(Reg::Rip)),
        (0, 0)
    );
    // Without IA32_DEBUGCTL in the policy, the VMM gets the write.
    let (mut cpu, mut rec) = child([Run::exit(DEBUGCTL, 2)]);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (exit(DEBUGCTL, 2), 0, true)
    );
}

#[test]
fn hv_raises_gp_for_a_childs_spec_ctrl_access_where_the_policy_holds_it() {
    // A child's accesses to IA32_SPEC_CTRL exit only where hv doesn't switch it, by the children's
    // filter for such CPUs.
    let unswitched = mock::Filter::build(&ChildFilter { spec_ctrl: false });
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0),
    };
    for write in [false, true] {
        let spec_ctrl = Exit::Msr { msr: 0x48, write };
        let (mut cpu, mut rec) = child([Run::exit(spec_ctrl, 2), Run::exit(IO, 1)]);
        rec.block.set_filter(&unswitched);
        rec.block.set_reg(Reg::Cr0, 0x11);
        let mut hv = Hv {
            spec_ctrl: true,
            ..Hv::default()
        };
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
        assert_eq!(rec.block.injected, [gp], "write {write}");
        assert_eq!(rec.block.reg(Reg::Rip), 0, "the access doesn't complete");
    }
    // Without IA32_SPEC_CTRL in the policy, the VMM gets the access.
    let spec_ctrl = Exit::Msr {
        msr: 0x48,
        write: false,
    };
    let (mut cpu, mut rec) = child([Run::exit(spec_ctrl, 2)]);
    rec.block.set_filter(&unswitched);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (exit(spec_ctrl, 2), 0, true)
    );
}

/// The hypercall page's MSRs: the guest OS ID and the hypercall MSR.
const GUEST_OS_ID: u32 = 0x4000_0000;
const HYPERCALL: u32 = 0x4000_0001;

/// A child's access to the hypercall page's MSR `msr`.
const fn page(msr: u32, write: bool) -> Exit {
    Exit::Msr { msr, write }
}

#[test]
fn hv_reads_the_hypercall_pages_msrs_from_the_partitions_mirror() {
    for (msr, value) in [
        (GUEST_OS_ID, 0x8100_0000_0000_0001),
        (HYPERCALL, 0x1_2345_6001),
    ] {
        let (mut cpu, mut rec) = child([Run::exit(page(msr, false), 2), Run::exit(IO, 1)]);
        rec.block.set_reg(Reg::Gpr(0), u64::MAX);
        rec.block.set_reg(Reg::Gpr(1), 7);
        let mut hv = Hv {
            page: true,
            page_msrs: (0x8100_0000_0000_0001, 0x1_2345_6001),
            ..Hv::default()
        };
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
        // EDX:EAX holds the value, with their high halves clear, and only RIP moved besides.
        let regs = [0, 1, 2].map(|n| rec.block.reg(Reg::Gpr(n)));
        assert_eq!(regs, [value & 0xffff_ffff, 7, value >> 32], "MSR {msr:#x}");
        assert_eq!(rec.block.reg(Reg::Rip), 2);
        assert!(rec.block.injected.is_empty() && hv.page_writes.is_empty());
    }
}

#[test]
fn hv_completes_a_page_msr_write_that_the_partition_takes_and_raises_gp_otherwise() {
    let (mut cpu, mut rec) = child([Run::exit(page(HYPERCALL, true), 2), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Gpr(0), 0xffff_ffff_0000_1001);
    rec.block.set_reg(Reg::Gpr(2), 0x2);
    let mut hv = Hv {
        page: true,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!(hv.page_writes, [(HYPERCALL, 0x2_0000_1001)]);
    // The WRMSR completes, and leaves EDX:EAX as they were.
    let regs = [0, 2].map(|n| rec.block.reg(Reg::Gpr(n)));
    assert_eq!(regs, [0xffff_ffff_0000_1001, 0x2]);
    assert_eq!(rec.block.reg(Reg::Rip), 2);
    assert!(rec.block.injected.is_empty());
    // A value that the partition refuses raises #GP, and the WRMSR doesn't complete.
    let (mut cpu, mut rec) = child([Run::exit(page(GUEST_OS_ID, true), 2), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Cr0, 0x11);
    let mut hv = Hv {
        page: true,
        refuses: true,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0),
    };
    assert_eq!(rec.block.injected, [gp]);
    assert_eq!(rec.block.reg(Reg::Rip), 0);
    // Without the page's MSRs in the policy, the VMM gets the access, and hv doesn't look.
    let (mut cpu, mut rec) = child([Run::exit(page(HYPERCALL, true), 2)]);
    let mut hv = Hv::default();
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv),
        (exit(page(HYPERCALL, true), 2), 0, true)
    );
    assert!(hv.page_writes.is_empty());
}

/// The synthetic MSRs that the guest only reads: the VP index, the reference counter, and the TSC
/// frequency.
const VP_INDEX: u32 = 0x4000_0002;
const TIME_REF_COUNT: u32 = 0x4000_0020;
const TSC_FREQUENCY: u32 = 0x4000_0022;
const READ_ONLY: [u32; 3] = [VP_INDEX, TIME_REF_COUNT, TSC_FREQUENCY];

#[test]
fn hv_answers_the_vp_index_the_tsc_frequency_and_reference_time() {
    // The guest's TSC is the host's, 3 * 10^9, plus an offset of -10^9, wrapping: 2 * 10^9 ticks of
    // a 1 GHz TSC, a hair under 2 * 10^7 units of 100 ns, since the scale rounds down.
    let cases = [
        (VP_INDEX, 5),
        (TSC_FREQUENCY, 1_000_000_000),
        (TIME_REF_COUNT, 19_999_999),
    ];
    for (msr, value) in cases {
        let (mut cpu, mut rec) = child([Run::exit(page(msr, false), 2), Run::exit(IO, 1)]);
        rec.block.set_reg(Reg::Gpr(0), u64::MAX);
        rec.block.set_reg(Reg::Gpr(2), u64::MAX);
        let mut hv = Hv {
            read_only: true,
            vp: 5,
            hz: 1_000_000_000,
            tsc: 3_000_000_000,
            offset: 1_000_000_000u64.wrapping_neg(),
            ..Hv::default()
        };
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
        let regs = [0, 2].map(|n| rec.block.reg(Reg::Gpr(n)));
        assert_eq!(regs, [value & 0xffff_ffff, value >> 32], "MSR {msr:#x}");
        assert_eq!(rec.block.reg(Reg::Rip), 2);
        assert!(rec.block.injected.is_empty());
    }
}

#[test]
fn hv_raises_gp_for_a_write_to_an_msr_that_the_guest_only_reads() {
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0),
    };
    for msr in READ_ONLY {
        let (mut cpu, mut rec) = child([Run::exit(page(msr, true), 2), Run::exit(IO, 1)]);
        rec.block.set_reg(Reg::Cr0, 0x11);
        let mut hv = Hv {
            read_only: true,
            ..Hv::default()
        };
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
        assert_eq!(rec.block.injected, [gp], "MSR {msr:#x}");
        assert_eq!(rec.block.reg(Reg::Rip), 0);
        // Without them in the policy, the VMM gets the access.
        let (mut cpu, mut rec) = child([Run::exit(page(msr, false), 2)]);
        let mut hv = Hv::default();
        assert_eq!(
            run(&mut cpu, &mut rec, &mut hv),
            (exit(page(msr, false), 2), 0, true)
        );
    }
}

/// The reference TSC MSR, which places the reference TSC page.
const REFERENCE_TSC: u32 = 0x4000_0021;

#[test]
fn hv_reads_the_reference_tsc_msr_from_the_mirror_and_writes_it_through_the_partition_table() {
    let (mut cpu, mut rec) = child([Run::exit(page(REFERENCE_TSC, false), 2), Run::exit(IO, 1)]);
    let mut hv = Hv {
        tsc_page: true,
        reference_tsc: 0x5_6789_a001,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    let regs = [0, 2].map(|n| rec.block.reg(Reg::Gpr(n)));
    assert_eq!(regs, [0x6789_a001, 0x5]);
    assert_eq!(rec.block.reg(Reg::Rip), 2);
    // A WRMSR that the partition table takes completes.
    let (mut cpu, mut rec) = child([Run::exit(page(REFERENCE_TSC, true), 2), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Gpr(0), 0x1001);
    let mut hv = Hv {
        tsc_page: true,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!(hv.page_writes, [(REFERENCE_TSC, 0x1001)]);
    assert_eq!((hv.reference_tsc, rec.block.reg(Reg::Rip)), (0x1001, 2));
    // One that it refuses raises #GP, and the WRMSR doesn't complete.
    let (mut cpu, mut rec) = child([Run::exit(page(REFERENCE_TSC, true), 2), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Cr0, 0x11);
    let mut hv = Hv {
        tsc_page: true,
        refuses: true,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0),
    };
    assert_eq!(rec.block.injected, [gp]);
    assert_eq!(rec.block.reg(Reg::Rip), 0);
}

/// IA32_MTRRCAP, IA32_MTRR_DEF_TYPE, IA32_MTRR_PHYSMASK1, IA32_MTRR_FIX4K_F8000, and AMD's SYSCFG.
const MTRRCAP: u32 = 0xfe;
const MTRR_DEF_TYPE: u32 = 0x2ff;
const MTRR_PHYSMASK1: u32 = 0x203;
const MTRR_FIX4K_F8000: u32 = 0x26f;
const SYSCFG: u32 = 0xc001_0010;

/// The value of IA32_MTRR_PHYSMASK1, at index 10 of a VP's record's `mtrrs`, in `mtrr_access`.
const MASK1: u64 = 0xf_c000_0800;

/// Runs a protected-mode child through its RDMSR of `msr`, or its WRMSR of `write`, where the
/// partition's MSR policy holds the MTRRs, its CPUID table reports them if `mtrr` (with a 36-bit
/// physical address), and the CPUs have SYSCFG if `syscfg`, up to its next exit, which the VMM
/// takes. Returns the VP's record.
fn mtrr_access(msr: u32, write: Option<u64>, mtrr: bool, syscfg: bool) -> Record<Block> {
    let access = match write {
        Some(value) => with_edx_eax(value, msr_exit(msr, true), 2),
        None => Run::exit(msr_exit(msr, false), 2),
    };
    let (mut cpu, mut rec) = child([access, Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Cr0, 0x11);
    rec.block.set_reg(Reg::Gpr(0), u64::MAX);
    rec.block.set_reg(Reg::Gpr(2), u64::MAX);
    rec.mtrrs[10] = MASK1;
    if mtrr {
        rec.set_limits(Limits {
            mtrr: true,
            ..RESET_LIMITS
        });
    }
    let mut hv = Hv {
        mtrrs: true,
        syscfg,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    rec
}

#[test]
fn hv_answers_a_childs_mtrrs_mtrrcap_and_syscfg_where_the_policy_holds_them() {
    // Reads give an MTRR from its slot in the ABI's order; IA32_MTRRCAP's 8 variable ranges, fixed
    // ranges, and write combining; and SYSCFG's 0 on CPUs that have it.
    for (msr, value) in [(MTRR_PHYSMASK1, MASK1), (MTRRCAP, 0x508), (SYSCFG, 0)] {
        let rec = mtrr_access(msr, None, true, true);
        let regs = [0, 2].map(|n| rec.block.reg(Reg::Gpr(n)));
        assert_eq!(regs, [value & 0xffff_ffff, value >> 32], "MSR {msr:#x}");
        assert_eq!(rec.block.reg(Reg::Rip), 2);
    }
    // A write that SetVpRegisters would take sets the MTRR, and completes.
    let rec = mtrr_access(MTRR_FIX4K_F8000, Some(0x0505_0505_0606_0606), true, false);
    assert_eq!(
        (rec.mtrrs[27], rec.block.reg(Reg::Rip)),
        (0x0505_0505_0606_0606, 2)
    );
    // #GP, which changes nothing: a write of an undefined memory type, of a mask beyond MAXPHYADDR,
    // or of anything but 0 where the CPUID table doesn't report the MTRRs; a write to IA32_MTRRCAP
    // or SYSCFG; and any access to SYSCFG on CPUs without it.
    let gp = Injection::Exception {
        vector: 13,
        error_code: Some(0),
    };
    let mut kept = [0; 28];
    kept[10] = MASK1;
    for (msr, write, mtrr, syscfg) in [
        (MTRR_DEF_TYPE, Some(0xc02), true, true),
        (MTRR_PHYSMASK1, Some(0x10_0000_0800), true, true),
        (MTRR_DEF_TYPE, Some(0xc06), false, true),
        (MTRRCAP, Some(0x508), true, true),
        (SYSCFG, Some(0), true, true),
        (SYSCFG, None, true, false),
    ] {
        let rec = mtrr_access(msr, write, mtrr, syscfg);
        assert_eq!(rec.block.injected, [gp], "MSR {msr:#x} {write:x?}");
        assert_eq!((rec.mtrrs, rec.block.reg(Reg::Rip)), (kept, 0));
    }
    // Without them in the policy, the VMM gets the access.
    let (mut cpu, mut rec) = child([Run::exit(msr_exit(MTRR_DEF_TYPE, true), 2)]);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()),
        (exit(msr_exit(MTRR_DEF_TYPE, true), 2), 0, true)
    );
}

#[test]
fn hv_raises_ud_for_a_vmcall_that_the_tlfs_refuses_while_it_keeps_the_page() {
    const ENABLED: u64 = 0x1001;
    let ud = Injection::Exception {
        vector: 6,
        error_code: None,
    };
    // Outside protected mode, above CPL 0, and with the page disabled.
    for (cr0, ss, msr) in [
        (0x10, 0, ENABLED),
        (0x11, 3 << 5, ENABLED),
        (0x11, 0, 0x1000),
    ] {
        let (mut cpu, mut rec) = child([Run::exit(Exit::Hypercall, 3), Run::exit(IO, 1)]);
        rec.block.set_reg(Reg::Cr0, cr0);
        rec.block.set_reg(Reg::Attributes(Segment::Ss), ss);
        let mut hv = Hv {
            page: true,
            page_msrs: (0, msr),
            ..Hv::default()
        };
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
        assert_eq!(
            rec.block.injected,
            [ud],
            "CR0 {cr0:#x}, SS {ss:#x}, MSR {msr:#x}"
        );
        assert_eq!(rec.block.reg(Reg::Rip), 0, "RIP stays at the VMCALL");
    }
    // A VMCALL that the TLFS allows goes to the VMM, and without the page, so does every VMCALL.
    for (page, cr0) in [(true, 0x11), (false, 0x10)] {
        let (mut cpu, mut rec) = child([Run::exit(Exit::Hypercall, 3)]);
        rec.block.set_reg(Reg::Cr0, cr0);
        let mut hv = Hv {
            page,
            page_msrs: (0, ENABLED),
            ..Hv::default()
        };
        assert_eq!(
            run(&mut cpu, &mut rec, &mut hv),
            (exit(Exit::Hypercall, 3), 0, true),
            "page {page}"
        );
        assert!(rec.block.injected.is_empty());
    }
}

#[test]
fn hv_serves_a_flush_call_that_the_policy_lists_and_drops_the_callers_translations() {
    // A 32-bit flush of the VP's address space (code 0x0002), whose input at 0x100 names the
    // address space, the flags, and the processor mask; hv returns from it past the VMCALL.
    let input = |flags: u64, mask: u64| {
        let mut ram = vec![0u8; 0x100];
        for word in [0xabcd_0000, flags, mask] {
            ram.extend_from_slice(&u64::to_le_bytes(word));
        }
        ram
    };
    // The caller in its mask, all processors, another VP only, and an input that isn't RAM, under
    // the children's shared tag and under a tag of the VP's own: a flush drops the VP's tag.
    for tag in [CHILD_VP_TAG, own_tag(3)] {
        for (ram, status, flushes) in [
            (input(0, 1), 0, 1),
            (input(1, 0), 0, 1),
            (input(0, 2), 0, 0),
            (vec![0u8; 0x100], 3, 0),
        ] {
            let (mut cpu, mut rec) = child([Run::exit(Exit::Hypercall, 3), Run::exit(IO, 1)]);
            rec.block.set_translation(0, tag);
            rec.block.set_reg(Reg::Cr0, 0x11);
            rec.block.set_reg(Reg::Gpr(0), 0x0002);
            rec.block.set_reg(Reg::Gpr(1), 0x100);
            rec.block.set_reg(Reg::Rip, 0x1000);
            let mut hv = Hv {
                page: true,
                page_msrs: (0, 0x1001),
                calls: true,
                ram,
                ..Hv::default()
            };
            assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
            assert_eq!(hv.reads, [(0x100, 24)]);
            assert!(rec.block.injected.is_empty());
            assert_eq!(
                (
                    rec.block.reg(Reg::Gpr(0)),
                    rec.block.reg(Reg::Gpr(2)),
                    rec.block.reg(Reg::Rip)
                ),
                (status, 0, 0x1003)
            );
            assert_eq!(
                cpu.vp_flushes,
                vec![tag; flushes],
                "status {status}, tag {tag}"
            );
        }
    }
}

#[test]
fn hv_returns_from_a_childs_call_in_rax_or_in_edx_eax_past_the_vmcall() {
    use hv_virt::guest::Segment;
    use hv_vp::child::call::{result, returned};
    assert_eq!(
        result(0x12, 3),
        0x0000_0003_0000_0012,
        "the reps in bits 43:32"
    );
    // In 64-bit mode, RAX takes the result value, and RDX keeps its own.
    let mut b = block();
    b.set_reg(Reg::Efer, 0x500);
    b.set_reg(Reg::Attributes(Segment::Cs), 0x2000);
    b.set_reg(Reg::Gpr(0), !0);
    b.set_reg(Reg::Gpr(2), 0x1234);
    b.set_reg(Reg::Rip, 0x1000);
    returned(&mut b, 0x12, 3, 3);
    assert_eq!(
        (b.reg(Reg::Gpr(0)), b.reg(Reg::Gpr(2)), b.reg(Reg::Rip)),
        (0x3_0000_0012, 0x1234, 0x1003)
    );
    // Outside it, EDX:EAX takes it, each half zero-extended, and RIP wraps at 32 bits.
    let mut b = block();
    b.set_reg(Reg::Gpr(0), !0);
    b.set_reg(Reg::Gpr(2), !0);
    b.set_reg(Reg::Rip, 0xffff_fffe);
    returned(&mut b, 0x12, 3, 3);
    assert_eq!(
        (b.reg(Reg::Gpr(0)), b.reg(Reg::Gpr(2)), b.reg(Reg::Rip)),
        (0x12, 3, 1)
    );
}

#[test]
fn hv_enters_neither_a_closing_partition_nor_an_invalid_block() {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    let mut hv = Hv {
        closing: true,
        ..Hv::default()
    };
    hv.give(Injection::Interrupt { vector: 0x30 });
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, Stop::Interrupted);
    hv.closing = false;
    rec.block.set_reg(Reg::Rip, 0x8000_0000_0000);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, Stop::Invalid);
    assert_eq!(rec.redo, Some(Injection::Interrupt { vector: 0x30 }));
    assert_eq!(
        rec.block.injection, None,
        "the VP parks with no injection planned"
    );
    assert_eq!((cpu.left(), rec.block.launched), (1, false));
}

#[test]
fn the_vmm_gets_the_window_it_asked_for_once_cr8_allows_it() {
    let mut hv = Hv {
        windows: Some(Windows {
            interrupt: true,
            class: 3,
            nmi: false,
        }),
        ..Hv::default()
    };
    let window = Run::exit(Exit::InterruptWindow, 0);
    let (mut cpu, mut rec) = child([window]);
    rec.block.set_reg(Reg::Rflags, 2);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut hv).0,
        exit(Exit::InterruptWindow, 0)
    );
    // A task priority at the class keeps the window shut, so the CPU runs the child to its HLT.
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    rec.cr8 = 3;
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert!(!rec.block.interrupt_window, "CR8 at the class: no window");
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    rec.cr8 = 2;
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert!(
        rec.block.interrupt_window,
        "CR8 below the class: the window"
    );
}

#[test]
fn cr8_holds_an_asserted_interrupt_back_until_the_child_lowers_it() {
    let interrupt = Injection::Interrupt { vector: 0x41 };
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    rec.cr8 = 5;
    let mut hv = Hv::default();
    hv.give(interrupt);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert!(rec.block.injected.is_empty());
    assert_eq!(hv.events().1, [0x41], "the interrupt stays asserted");
    assert!(
        !rec.block.interrupt_window,
        "the window would open at once, whatever CR8 is"
    );
    // The child lowers CR8 to the vector's class, which still holds it back, and then below.
    for (cr8, injected) in [(4, vec![]), (3, vec![interrupt])] {
        cpu.script([mov_to_cr(8), Run::exit(Exit::Hlt, 1)]);
        rec.block.set_reg(Reg::Gpr(0), cr8);
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
        assert_eq!(rec.block.injected, injected, "CR8 {cr8}");
    }
    assert!(hv.events().1.is_empty());
}

#[test]
fn an_interrupt_that_cr8_holds_back_keeps_nothing_else_waiting() {
    let (mut cpu, mut rec) = child([]);
    rec.cr8 = 5;
    let mut hv = Hv::default();
    hv.give(Injection::Interrupt { vector: 0x41 });
    // An NMI goes past it, then an interrupt of a higher class, and then a delivery that an exit cut
    // short, whose class doesn't matter.
    let [above, under_way] = [0x61, 0x31].map(|vector| Injection::Interrupt { vector });
    for event in [Injection::Nmi, above, under_way] {
        match event {
            Injection::Nmi | Injection::Interrupt { vector: 0x61 } => hv.give(event),
            _ => rec.redo = Some(event),
        }
        rec.block.injected.clear();
        cpu.script([Run::exit(Exit::Hlt, 1)]);
        assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
        assert_eq!(rec.block.injected, [event]);
        assert_eq!(hv.events(), (false, vec![0x41]));
    }
    // The VMM gets its window for an interrupt of a higher class, and for its PIC's, of class 0.
    for class in [6, 0] {
        hv.windows = Some(Windows {
            interrupt: true,
            class,
            nmi: false,
        });
        cpu.script([Run::exit(Exit::InterruptWindow, 0)]);
        assert_eq!(
            run(&mut cpu, &mut rec, &mut hv).0,
            exit(Exit::InterruptWindow, 0),
            "class {class}"
        );
    }
    assert_eq!(hv.events(), (false, vec![0x41]));
}

#[test]
fn hvs_own_window_delivers_its_event_before_the_vmm_sees_one() {
    let opened = Run {
        writes: vec![(Reg::Rflags, IF | 2)],
        ..Run::exit(Exit::InterruptWindow, 0)
    };
    let (mut cpu, mut rec) = child([opened, Run::exit(Exit::Hlt, 1)]);
    rec.block.set_reg(Reg::Rflags, 2);
    let mut hv = Hv {
        windows: Some(Windows {
            interrupt: true,
            class: 0,
            nmi: false,
        }),
        ..Hv::default()
    };
    hv.give(Injection::Interrupt { vector: 0x30 });
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert_eq!(rec.block.injected, [Injection::Interrupt { vector: 0x30 }]);
}

#[test]
fn a_held_delivery_keeps_the_vmms_other_window_shut() {
    // An interrupt that an exit cut short waits for RFLAGS.IF while NMIs aren't blocked: hv opens
    // its interrupt window, and the VMM's NMI window waits until that delivery is done.
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    rec.block.set_reg(Reg::Rflags, 2);
    rec.redo = Some(Injection::Interrupt { vector: 0x30 });
    let mut hv = Hv {
        windows: Some(Windows {
            interrupt: false,
            class: 0,
            nmi: true,
        }),
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert!(rec.block.interrupt_window, "hv's window for the interrupt");
    assert!(!rec.block.nmi_window, "the VMM's NMI window waits");
    assert_eq!(rec.redo, Some(Injection::Interrupt { vector: 0x30 }));
    // An NMI that waits for NMIs to unblock keeps the VMM's interrupt window shut the same way.
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    rec.block.set_blocking(false, true);
    rec.redo = Some(Injection::Nmi);
    hv.windows = Some(Windows {
        interrupt: true,
        class: 0,
        nmi: false,
    });
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert!(rec.block.nmi_window, "hv's window for the NMI");
    assert!(
        !rec.block.interrupt_window,
        "the VMM's interrupt window waits"
    );
    assert_eq!(rec.redo, Some(Injection::Nmi));
}

#[test]
fn the_vmm_gets_the_exit_of_its_nmi_window_and_not_of_hvs_own() {
    let mut hv = Hv {
        windows: Some(Windows {
            interrupt: false,
            class: 0,
            nmi: true,
        }),
        ..Hv::default()
    };
    let (mut cpu, mut rec) = child([Run::exit(Exit::NmiWindow, 0)]);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::NmiWindow, 0));
    // An NMI of hv's own waits for NMIs to unblock: the window is hv's, so its exit doesn't reach
    // the VMM, and the run enters again with the NMI, and goes on to the child's HLT.
    let (mut cpu, mut rec) = child([Run::exit(Exit::NmiWindow, 0), Run::exit(Exit::Hlt, 1)]);
    rec.block.set_blocking(false, true);
    hv.give(Injection::Nmi);
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert_eq!(rec.block.injected, [Injection::Nmi]);
    // A stage B VP's NMI window is the VMM's where hv waits for none, as in stage A.
    let (mut cpu, mut rec) = child([Run::exit(Exit::NmiWindow, 0)]);
    stage_b(&mut rec, &hv, Some(x2apic(&[])));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::NmiWindow, 0));
    // But it's hv's where hv waits for it, unlike a stage B VP's interrupt window.
    let (mut cpu, mut rec) = child([Run::exit(Exit::NmiWindow, 0), Run::exit(IO, 1)]);
    rec.block.set_blocking(true, true);
    let mut local = x2apic(&[]);
    local.nmi = true;
    stage_b(&mut rec, &hv, Some(local));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(IO, 1));
    assert_eq!(rec.block.injected, [Injection::Nmi]);
}

#[test]
fn a_pending_single_step_trap_goes_before_an_asserted_interrupt() {
    // The trap of the VP's last instruction, which the entry delivers first: hv holds the
    // interrupt back and opens its window, which brings the VP back once it has taken the trap.
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1)]);
    rec.block.set_reg(Reg::Rflags, 0x100 | IF | 2);
    rec.block.set_reg(Reg::PendingDebug, 0x10);
    let mut hv = Hv::default();
    hv.give(Injection::Interrupt { vector: 0x30 });
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    assert!(
        rec.block.injected.is_empty(),
        "nothing fresh before the trap"
    );
    assert!(rec.block.interrupt_window, "the interrupt's window");
    assert_eq!(hv.events().1, [0x30], "the interrupt stays asserted");
}

#[test]
fn a_spurious_nested_fault_resumes_the_child() {
    let fault = page_fault(0x20_0000, true);
    let (mut cpu, mut rec) = child([Run::exit(fault, 0), Run::exit(Exit::Hlt, 1)]);
    let mut hv = Hv {
        widened: true,
        ..Hv::default()
    };
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, exit(Exit::Hlt, 1));
    let (mut cpu, mut rec) = child([Run::exit(fault, 0)]);
    assert_eq!(
        run(&mut cpu, &mut rec, &mut Hv::default()).0,
        exit(fault, 0)
    );
}

#[test]
fn a_fault_with_a_reserved_bit_goes_to_the_vmm_unless_hvs_tables_set_it() {
    // Past the reach of a 4-level walk, in AMD's reserved range, and at the TPR in the xAPIC page,
    // where the stage B VP runs MOV EBX, [FEE00080H], which its vLAPIC serves without the bit.
    let mov = [0x8b, 0x1d, 0x80, 0x00, 0xe0, 0xfe];
    for gpa in [1 << 48, 0xfffd_0000_0000, 0xfee0_0080] {
        let fault = Exit::NestedFault {
            gpa,
            access: Rights {
                read: true,
                write: false,
                execute: false,
            },
            linear: None,
            final_translation: true,
            reserved: true,
        };
        // Whatever the tables hold there, as the VP would only fault again.
        for widened in [false, true] {
            for (malformed, stop) in [(false, exit(fault, 0)), (true, Stop::Reset)] {
                let hv = || Hv {
                    widened,
                    malformed,
                    ..Hv::default()
                };
                let (mut cpu, mut rec) = child([Run::exit(fault, 0)]);
                assert_eq!(run(&mut cpu, &mut rec, &mut hv()).0, stop, "{gpa:#x}");
                let (mut cpu, mut rec, mut served) =
                    xapic_child(&mov, [Run::exit(fault, 0)], xapic());
                (served.widened, served.malformed) = (widened, malformed);
                assert_eq!(run(&mut cpu, &mut rec, &mut served).0, stop, "{gpa:#x}");
            }
        }
    }
}

/// Test records: a record at the start of each frame, which hv reaches at the frame's address.
struct Heap;

impl Records<Record<Block>> for Heap {
    fn exec_page<T>(frame: u64) -> *mut T {
        frame as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

/// Test CPUs, of which a run asks only CPUID, for XSAVE components that no test's VP enables, and
/// the filter of the tests' blocks (`block`).
impl Blocks<Block> for Heap {
    fn child_filter() -> ChildFilter {
        ChildFilter { spec_ctrl: true }
    }

    unsafe fn fresh(_: u64) -> Block {
        unreachable!()
    }

    fn retire(_: Block) {
        unreachable!()
    }

    fn forced() -> Intercepts {
        unreachable!()
    }

    fn read_root(_: u64, _: &mut Page) {
        unreachable!()
    }

    unsafe fn write_root(_: u64, _: &[u8]) {
        unreachable!()
    }

    unsafe fn write_root_word(_: &mut Stores, _: usize, _: u64) {
        unreachable!()
    }

    fn hypercall_instruction() -> [u8; 3] {
        unreachable!()
    }

    fn cpuid(leaf: u32, _: u32) -> [u32; 4] {
        // The children's CPUID announces IBPB (leaf 7's EDX bit 26) and nothing else.
        [0, 0, 0, if leaf == 7 { 1 << 26 } else { 0 }]
    }

    fn tsc() -> u64 {
        unreachable!()
    }

    fn kick_runner(_: usize) {
        unreachable!()
    }

    fn defer_tsc_rearms(_: &[u64], _: RearmCpus) {
        unreachable!()
    }

    type Ram = NoRam;

    fn ram() -> NoRam {
        unreachable!()
    }

    fn stop() {
        panic!("hv stops");
    }
}

/// Host RAM, which a run never reads.
struct NoRam;

impl HostRam for NoRam {
    fn load_ram(&self, _: u64, _: Ghost<Map<Gfn, Mapping>>, _: Ghost<u64>) -> u64 {
        unreachable!()
    }
}

/// A directory of one partition, whose VP 0 is idle, with a new child's record and `vp` done to it
/// in setup. Its slots take VP tags of their own if VP 0's record has one, as the slots that
/// CreateVp fills have the kind of tag that its records carry.
fn idle(vp: impl FnOnce(&mut Record<Block>)) -> Directory<Record<Block>, Heap> {
    let mut rec = record();
    vp(&mut rec);
    let dir = Directory::new(1, 8, RULES, rec.block.vp_tag() != CHILD_VP_TAG);
    park(&dir, 0, rec);
    dir
}

/// Adds VP `i` of partition 0 to `dir`, idle, with a new child's record and `vp` done to it in
/// setup.
fn add(dir: &Directory<Record<Block>, Heap>, i: u64, vp: impl FnOnce(&mut Record<Block>)) {
    let mut rec = record();
    vp(&mut rec);
    park(dir, i, rec);
}

/// Parks `rec` as VP `i` of partition 0 of `dir`, idle, in a new frame. The record must carry its
/// slot's VP tag, which the slot's park requires, though plain builds don't check it.
fn park(dir: &Directory<Record<Block>, Heap>, i: u64, rec: Record<Block>) {
    assert_eq!(
        rec.block.vp_tag(),
        child_vp_tag(dir.own_tags(), 0, i as u32),
        "VP {i}'s record carries its slot's tag"
    );
    let layout = Layout::from_size_align(size_of::<Record<Block>>().max(4096), 4096).unwrap();
    // SAFETY: the layout has a nonzero size.
    let frame = unsafe { alloc(layout) } as *mut Record<Block>;
    assert!(!frame.is_null());
    // SAFETY: the frame is new, and large and aligned enough for a record, which the test leaks.
    unsafe { frame.write(rec) };
    let slot = dir.slot(0, i);
    slot.park(
        slot.create(frame as u64, Tracked::assume_new())
            .ok()
            .unwrap()
            .0,
    );
}

/// The rules of the CPUs that the tests run children on for the switched MSRs: Intel's, with
/// 4-level paging.
const RULES: MsrRules = MsrRules {
    la57: false,
    star_low_reserved: true,
};

/// Dispatches VP 0 of `dir` on `cpu`, in a partition with TSC offset 0x1000, and parks shut a VP
/// that comes back shut down.
fn go(
    cpu: &mut Cpu,
    binding: &mut Binding,
    dir: &Directory<Record<Block>, Heap>,
) -> Result<Stop, Refusal> {
    let mut hv = Hv {
        offset: 0x1000,
        ..Hv::default()
    };
    go_with(cpu, binding, dir, &mut hv)
}

/// `go`, with `hv` as hv's side.
fn go_with<'a>(
    cpu: &mut Cpu,
    binding: &mut Binding,
    dir: &'a Directory<Record<Block>, Heap>,
    hv: &mut Hv<'a>,
) -> Result<Stop, Refusal> {
    let (outcome, shut, _) = dispatch_in(cpu, binding, dir, hv);
    if let Some(claim) = shut {
        let _token = dir
            .slot(0, u64::from(hv.vp))
            .park_shut(claim, Tracked::assume_new());
    }
    outcome
}

/// Dispatches VP `hv.vp` of partition 0 of `dir` on `cpu`: on an APIC bus that names `dir`, as
/// `hv`'s bus does from then on, and the CPU that `binding` describes. The host hears once of the stop
/// that the dispatch returns, for which it writes the VMM's message, and of none if the dispatch refuses
/// the VP.
fn dispatch_in<'a>(
    cpu: &mut Cpu,
    binding: &mut Binding,
    dir: &'a Directory<Record<Block>, Heap>,
    hv: &mut Hv<'a>,
) -> Dispatched<Block, Heap> {
    hv.bus = Some(dir);
    let bus = hv.apic_bus(binding.cpu);
    let before = hv.stops.len();
    let dispatched = dispatch(
        cpu,
        binding,
        &bus,
        hv,
        RULES,
        Ghost::assume_new(),
        &mut check_slot(Ghost::assume_new()),
        &mut Tracked::assume_new(),
        &mut Tracked::assume_new(),
        &mut Tracked::assume_new(),
    );
    let ended = dispatched.0.as_ref().ok().copied();
    assert_eq!(hv.stops[before..], *ended.as_slice());
    dispatched
}

/// What `look` sees in VP 0's record of `dir`, which it holds meanwhile.
fn held<T>(dir: &Directory<Record<Block>, Heap>, look: impl FnOnce(&mut Record<Block>) -> T) -> T {
    let slot = dir.slot(0, 0);
    let mut claim = slot.hold(0).expect("an idle VP");
    let seen = look(claim.get_mut());
    slot.park(claim);
    seen
}

#[test]
fn a_dispatch_runs_an_idle_vp_and_parks_it_clear_for_any_cpu() {
    let dir = idle(|_| {});
    for id in [0, 1] {
        let mut cpu = Cpu::new(id, caps());
        let mut binding = Binding {
            cpu: u64::from(id),
            last: None,
        };
        cpu.script([Run::exit(Exit::Hlt, 1)]);
        assert_eq!(go(&mut cpu, &mut binding, &dir), Ok(exit(Exit::Hlt, 1)));
        assert_eq!((cpu.current, binding.last), (None, Some(0)));
        let parked = held(&dir, |rec| {
            let b = &rec.block;
            (b.cpu, b.launched, b.tsc_offset, rec.last_cpu)
        });
        assert_eq!(parked, (None, false, 0x1000, Some(u64::from(id))));
    }
}

#[test]
fn a_vps_slot_counts_its_dispatches() {
    let dir = idle(|_| {});
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let interrupt = Run::exit(Exit::ExternalInterrupt, 0);
    cpu.script([Run::exit(Exit::Cpuid, 2), interrupt]);
    assert_eq!(go(&mut cpu, &mut binding, &dir), Ok(Stop::Interrupted));
    cpu.script([Run::exit(Exit::Cpuid, 2), Run::exit(Exit::Hlt, 1)]);
    assert_eq!(go(&mut cpu, &mut binding, &dir), Ok(exit(Exit::Hlt, 1)));
    let counted = Stats {
        dispatches: 2,
        vmm_exits: 1,
        interrupted: 1,
        hv_exits: 2,
    };
    assert_eq!(dir.slot(0, 0).stats(), counted);
    let mut closing = Hv {
        closing: true,
        ..Hv::default()
    };
    let slot = dir.slot(0, 0);
    let (ran, shut, _) = dispatch_in(&mut cpu, &mut binding, &dir, &mut closing);
    assert_eq!((ran, shut.is_none()), (Ok(Stop::Interrupted), true));
    cpu.script([Run::exit(Exit::Gated, 0)]);
    assert_eq!(go(&mut cpu, &mut binding, &dir), Ok(Stop::Interrupted));
    assert_eq!(
        slot.stats(),
        counted,
        "a dispatch that never entered the VP doesn't count"
    );
}

#[test]
fn a_dispatch_refuses_a_running_a_shut_down_and_an_invalid_vp() {
    let dir = idle(|_| {});
    let slot = dir.slot(0, 0);
    let running = slot.run(slot.hold(0).ok().unwrap(), 5);
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let refused = go(&mut cpu, &mut binding, &dir);
    assert_eq!(refused, Err(Refusal::Slot(Observed::Running { cpu: 5 })));
    slot.park(running);
    let shut = idle(|rec| rec.block.set_activity(Activity::Shutdown));
    assert_eq!(go(&mut cpu, &mut binding, &shut), Err(Refusal::Shutdown));
    let invalid = idle(|rec| rec.block.set_reg(Reg::Rip, 0x8000_0000_0000));
    assert_eq!(go(&mut cpu, &mut binding, &invalid), Err(Refusal::Invalid));
    assert!(held(&invalid, |rec| rec.block.cpu.is_none()), "still idle");
    assert_eq!(binding.last, None);
    let refusals = [&dir, &shut, &invalid].map(|d| d.slot(0, 0).stats().dispatches);
    assert_eq!(refusals, [0; 3], "a refused dispatch doesn't count");
}

#[test]
fn a_dispatch_refuses_a_cpu_that_doesnt_switch_the_childrens_spec_ctrl() {
    // The children's filter lets them reach IA32_SPEC_CTRL, so a CPU has to switch it to run one.
    let dir = idle(|_| {});
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    cpu.spec_ctrl = false;
    assert_eq!(go(&mut cpu, &mut binding, &dir), Err(Refusal::Cpu));
    let slot = dir.slot(0, 0);
    assert_eq!((slot.stats().dispatches, binding.last), (0, None));
    // The refusal comes before it looks at the slot.
    let running = slot.run(slot.hold(0).ok().unwrap(), 5);
    assert_eq!(go(&mut cpu, &mut binding, &dir), Err(Refusal::Cpu));
    slot.park(running);
    cpu.spec_ctrl = true;
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(go(&mut cpu, &mut binding, &dir), Ok(exit(Exit::Hlt, 1)));
}

#[test]
fn a_dispatch_holds_and_serves_the_slot_that_its_apic_bus_names() {
    // Two directories, each with a stage B VP 0 whose APIC side requests a vector of its own.
    let vp = |rec: &mut Record<Block>| {
        rec.apic = true;
        rec.block.set_reg(Reg::Rflags, IF | 2);
    };
    let (named, other) = (idle(vp), idle(vp));
    for (dir, vector) in [(&named, 0x51), (&other, 0x52)] {
        let (lock, history) = dir.slot(0, 0).local();
        store(
            lock,
            history,
            Some(x2apic(&[vector])),
            Tracked::assume_new(),
        );
    }
    // The dispatch on a bus that names one runs that directory's VP, from its slot's side.
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    cpu.script([Run::exit(IO, 1)]);
    let mut hv = Hv::default();
    assert_eq!(
        go_with(&mut cpu, &mut binding, &named, &mut hv),
        Ok(exit(IO, 1))
    );
    let interrupt = Injection::Interrupt { vector: 0x51 };
    assert_eq!(held(&named, |rec| rec.block.injected.clone()), [interrupt]);
    assert!(held(&other, |rec| rec.block.injected.is_empty()));
    let (lock, _) = other.slot(0, 0).local();
    let hold = lock.acquire_read();
    let pending = hold.borrow().local.as_ref().unwrap().vlapic.pending();
    hold.release_read();
    assert_eq!(pending, Some(0x52), "the other side keeps its vector");
}

#[test]
fn a_completed_icr_wakes_its_receivers_even_if_the_sender_shuts_down() {
    for (activity, garbles, nmi) in [
        (Side::Active, false, false),
        (Side::Halted, false, false),
        (Side::WaitForSipi, true, true),
    ] {
        let dir = idle(|rec| rec.apic = true);
        add(&dir, 9, |rec| rec.apic = true);
        let (lock, history) = dir.slot(0, 0).local();
        store(lock, history, Some(x2apic(&[])), Tracked::assume_new());
        let receiver = dir.slot(0, 9);
        let (lock, history) = receiver.local();
        let mut local = Local::power_up(9);
        assert!(
            local
                .vlapic
                .set_apic_base(local.vlapic.apic_base() | 0x400, 39)
        );
        assert!(local.vlapic.wrmsr(0x80f, 0x1ff).is_some());
        local.activity = activity;
        store(lock, history, Some(local), Tracked::assume_new());
        let active = activity == Side::Active;
        let remote = active.then(|| receiver.run(receiver.hold(1).unwrap(), 1));
        let mut hv = Hv {
            garbles,
            bus: Some(&dir),
            ..Hv::default()
        };
        let mut cpu = Cpu::new(0, caps());
        let mut binding = Binding { cpu: 0, last: None };
        let icr = (9u64 << 32) | if nmi { 0x400 } else { 0x51 };
        cpu.script([
            with_edx_eax(icr, msr_exit(0x830, true), 2),
            Run::exit(IO, 1),
        ]);
        let stop = if garbles {
            Stop::Shutdown
        } else if active {
            exit(IO, 1)
        } else {
            Stop::Interrupted
        };
        assert_eq!(go_with(&mut cpu, &mut binding, &dir, &mut hv), Ok(stop));
        let hold = lock.acquire_read();
        let l = hold.borrow().local.as_ref().unwrap();
        assert_eq!(l.nmi, nmi);
        assert_eq!(l.vlapic.pending(), (!nmi).then_some(0x51));
        hold.release_read();
        assert_eq!(hv.entries, if active { 2 } else { 1 });
        assert_eq!(hv.parts().1.0.get(), active.then_some(1));
        let mut expected = WakeSet::default();
        if !active {
            expected.0[1] = 1 << 1; // VP 9, not CPU 1.
        }
        assert_eq!(hv.wakes, [expected]);
        if garbles {
            assert_eq!(
                go_with(&mut cpu, &mut binding, &dir, &mut hv),
                Err(Refusal::Shutdown)
            );
            assert_eq!(hv.wakes, [expected], "a refused dispatch publishes nothing");
        }
        if let Some(claim) = remote {
            receiver.park(claim);
        }
    }
}

#[test]
fn a_stage_b_vp_starts_another_with_init_and_sipi() {
    let waits = Some(Injection::Interrupt { vector: 0x40 });
    let dir = idle(|rec| {
        rec.apic = true;
        // VP 0 can't take this one through its runs.
        rec.block.set_reg(Reg::Rflags, 2);
        rec.redo = waits;
    });
    add(&dir, 9, |rec| {
        rec.apic = true;
        signature(rec, 0x806c1);
        rec.block.set_reg(Reg::Rip, 0x1234);
    });
    let (lock, history) = dir.slot(0, 0).local();
    store(lock, history, Some(x2apic(&[])), Tracked::assume_new());
    let (lock, history) = dir.slot(0, 9).local();
    let mut local = Local::power_up(9);
    assert!(
        local
            .vlapic
            .set_apic_base(local.vlapic.apic_base() | 0x400, 39)
    );
    local.activity = Side::Halted;
    store(lock, history, Some(local), Tracked::assume_new());
    let latches = || {
        let hold = lock.acquire_read();
        let l = hold.borrow().local.as_ref().unwrap();
        let seen = (l.init, l.sipi, l.activity);
        hold.release_read();
        seen
    };
    let mut hv = Hv {
        bus: Some(&dir),
        ..Hv::default()
    };
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let write = msr_exit(0x830, true);
    let mut wake = WakeSet::default();
    wake.0[1] = 1 << 1; // VP 9.
    // VP 0 sends VP 9 an INIT as Linux does, level-triggered and asserted: it latches at VP 9,
    // which halted, so it joins the wake set and VP 0's run ends interrupted.
    cpu.script([with_edx_eax((9 << 32) | 0xc500, write, 2)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Interrupted)
    );
    assert_eq!(latches(), (true, None, Side::Halted));
    // The INIT level de-assert that follows delivers nothing, and VP 0 runs on.
    cpu.script([with_edx_eax((9 << 32) | 0x8500, write, 2), Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(latches(), (true, None, Side::Halted));
    // The SIPI latches after the INIT.
    cpu.script([with_edx_eax((9 << 32) | 0x69a, write, 2)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Interrupted)
    );
    assert_eq!(latches(), (true, Some(0x9a), Side::Halted));
    assert_eq!(hv.wakes, [wake, WakeSet::default(), wake]);
    // Each of VP 0's WRMSRs completed once, also where the wake ended its run, and its interrupt waits.
    let sender = held(&dir, |rec| (rec.block.reg(Reg::Rip), rec.redo));
    assert_eq!(sender, (6, waits));
    // VP 9's next dispatch applies both, and runs it in real mode at the SIPI's page.
    let mut receiver = Hv {
        bus: Some(&dir),
        vp: 9,
        ..Hv::default()
    };
    let mut cpu = Cpu::new(1, caps());
    let mut binding = Binding { cpu: 1, last: None };
    cpu.script([Run::exit(IO, 1)]);
    let (outcome, shut, _) = dispatch_in(&mut cpu, &mut binding, &dir, &mut receiver);
    assert_eq!((outcome, shut.is_none()), (Ok(exit(IO, 1)), true));
    assert_eq!(latches(), (false, None, Side::Active));
    let slot = dir.slot(0, 9);
    let mut claim = slot.hold(1).expect("an idle VP");
    let b = &claim.get_mut().block;
    let started = (
        b.reg(Reg::Selector(Segment::Cs)),
        b.reg(Reg::Base(Segment::Cs)),
        b.reg(Reg::Rip),
        b.reg(Reg::Gpr(2)),
    );
    slot.park(claim);
    assert_eq!(started, (0x9a00, 0x9_a000, 0, 0x806c1));
}

#[test]
fn a_sipi_wakes_a_stage_b_vp_that_its_init_left_waiting_for_one() {
    let dir = idle(|rec| rec.apic = true);
    add(&dir, 9, |rec| {
        rec.apic = true;
        signature(rec, 0x806c1);
        rec.block.set_reg(Reg::Rip, 0x1234);
    });
    let (lock, history) = dir.slot(0, 0).local();
    store(lock, history, Some(x2apic(&[])), Tracked::assume_new());
    let (lock, history) = dir.slot(0, 9).local();
    let mut local = Local::power_up(9);
    assert!(
        local
            .vlapic
            .set_apic_base(local.vlapic.apic_base() | 0x400, 39)
    );
    local.activity = Side::Halted;
    store(lock, history, Some(local), Tracked::assume_new());
    let latches = || {
        let hold = lock.acquire_read();
        let l = hold.borrow().local.as_ref().unwrap();
        let seen = (l.init, l.sipi, l.activity);
        hold.release_read();
        seen
    };
    let mut hv = Hv {
        bus: Some(&dir),
        ..Hv::default()
    };
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let write = msr_exit(0x830, true);
    let mut wake = WakeSet::default();
    wake.0[1] = 1 << 1; // VP 9.
    // VP 0's INIT latches at the halted VP 9 and wakes it.
    cpu.script([with_edx_eax((9 << 32) | 0xc500, write, 2)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Interrupted)
    );
    // hvdrv dispatches VP 9 before the SIPI comes, as Linux's AP startup gives it time to: the
    // dispatch applies the INIT, and VP 9 waits for a SIPI, so it returns halted without an entry.
    let mut receiver = Hv {
        bus: Some(&dir),
        vp: 9,
        ..Hv::default()
    };
    let mut other = Cpu::new(1, caps());
    let mut other_binding = Binding { cpu: 1, last: None };
    let (outcome, shut, _) = dispatch_in(&mut other, &mut other_binding, &dir, &mut receiver);
    assert_eq!((outcome, shut.is_none()), (Ok(Stop::Halted), true));
    assert_eq!(receiver.entries, 0);
    assert_eq!(latches(), (false, None, Side::WaitForSipi));
    // VP 0's SIPI finds VP 9 waiting for one: it latches, and wakes VP 9 again.
    cpu.script([with_edx_eax((9 << 32) | 0x69a, write, 2)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Interrupted)
    );
    assert_eq!(latches(), (false, Some(0x9a), Side::WaitForSipi));
    assert_eq!(hv.wakes, [wake, wake]);
    // VP 9's next dispatch starts it at the SIPI's page, and runs it.
    other.script([Run::exit(IO, 1)]);
    let (outcome, shut, _) = dispatch_in(&mut other, &mut other_binding, &dir, &mut receiver);
    assert_eq!((outcome, shut.is_none()), (Ok(exit(IO, 1)), true));
    assert_eq!(receiver.entries, 1);
    assert_eq!(latches(), (false, None, Side::Active));
    let slot = dir.slot(0, 9);
    let mut claim = slot.hold(1).expect("an idle VP");
    let b = &claim.get_mut().block;
    let started = (
        b.reg(Reg::Selector(Segment::Cs)),
        b.reg(Reg::Base(Segment::Cs)),
        b.reg(Reg::Rip),
    );
    slot.park(claim);
    assert_eq!(started, (0x9a00, 0x9_a000, 0));
}

#[test]
fn a_stage_a_icr_still_goes_to_the_vmm_without_waking_anyone() {
    let dir = idle(|_| {});
    // Both slots hold x2APIC sides, so VP 9 would take the ICR's vector, were it sent.
    add(&dir, 9, |_| {});
    let (lock, history) = dir.slot(0, 0).local();
    store(lock, history, Some(x2apic(&[])), Tracked::assume_new());
    let (lock, history) = dir.slot(0, 9).local();
    let mut local = Local::power_up(9);
    assert!(
        local
            .vlapic
            .set_apic_base(local.vlapic.apic_base() | 0x400, 39)
    );
    assert!(local.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    store(lock, history, Some(local), Tracked::assume_new());
    let mut hv = Hv::default();
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let write = msr_exit(0x830, true);
    cpu.script([with_edx_eax((3 << 18) | 0x51, write, 2)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(write, 2))
    );
    let hold = lock.acquire_read();
    let pending = hold.borrow().local.as_ref().unwrap().vlapic.pending();
    hold.release_read();
    assert_eq!(pending, None, "stage A's ICR reaches no APIC side");
    assert_eq!(hv.wakes, [WakeSet::default()]);
}

#[test]
fn a_stage_b_vp_that_shut_down_takes_the_vmms_interrupts_without_a_wake() {
    // A HLT with interrupts disabled and nothing to take halts the VP, whose side then says so, and
    // the XSAVE area's check after the run shuts it down. A shutdown in the run, such as a triple
    // fault, finds the side active, since the hold that wakes a halted VP makes it so before the run
    // enters it: the harness makes the side say halted at the exit (`halts`), so that both cases
    // need the dispatch's write.
    for (exit, garbles, halts) in [(Exit::Hlt, true, false), (Exit::TripleFault, false, true)] {
        let dir = idle(|rec| rec.apic = true);
        let (lock, history) = dir.slot(0, 0).local();
        store(lock, history, Some(x2apic(&[])), Tracked::assume_new());
        let mut hv = Hv {
            garbles,
            halts,
            ..Hv::default()
        };
        let mut cpu = Cpu::new(0, caps());
        let mut binding = Binding { cpu: 0, last: None };
        cpu.script([Run::exit(exit, 1)]);
        assert_eq!(
            go_with(&mut cpu, &mut binding, &dir, &mut hv),
            Ok(Stop::Shutdown)
        );
        assert_eq!(read(&hv, |l| l.activity), Side::Active, "not halted");
        // Parked shut, the VP takes the VMM's fixed interrupt and NMI, which name it, but neither
        // puts it in the call's wake set.
        let fixed = Fixed {
            dest: 0,
            logical: false,
            vector: 0x51,
            level: false,
        };
        let (out, _) = dir.deliver_fixed(0, 0, fixed, &Kicks::default());
        assert_eq!(
            (out.wake, out.empty_destination),
            (WakeSet::default(), false)
        );
        let (out, _) = dir.deliver_nmi(0, 0, 0, false, &Kicks::default());
        assert_eq!(
            (out.wake, out.empty_destination),
            (WakeSet::default(), false)
        );
        read(&hv, |l| {
            assert_eq!(l.vlapic.pending(), Some(0x51));
            assert!(l.nmi);
        });
        assert_eq!(
            dir.slot(0, 0).hold(0).err(),
            Some(Observed::Shutdown),
            "the VP is parked shut"
        );
    }
}

#[test]
fn a_run_that_leaves_an_area_that_xrstors_would_not_take_ends_as_a_shutdown() {
    // XMM0's first byte, which the register page publishes, and which the reset keeps.
    let xmm0 = |rec: &mut Record<Block>| {
        // SAFETY: the record's area is a frame that only the holder of the VP reaches.
        unsafe { (*(rec.xsave as *mut XsaveArea))[160] = 0x5a };
    };
    let dir = idle(xmm0);
    let area = held(&dir, |rec| rec.xsave as *const XsaveArea);
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    cpu.script([Run::exit(Exit::Gated, 0)]);
    let mut hv = Hv {
        garbles: true,
        ..Hv::default()
    };
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Shutdown)
    );
    // SAFETY: the test leaks the area, and the VP is parked shut, so nothing writes it.
    let mut after = unsafe { *area };
    assert_eq!(after[160], 0x5a, "the XMM registers keep their values");
    after[160] = 0;
    assert!(
        after == reset_area(RESET_FEATURES),
        "the rest of the area is back in its initial configuration"
    );
    assert_eq!(
        dir.slot(0, 0).hold(0).err(),
        Some(Observed::Shutdown),
        "the VP is parked shut"
    );
    let kept = idle(|_| {});
    cpu.script([Run::exit(Exit::Gated, 0)]);
    assert_eq!(
        go(&mut cpu, &mut binding, &kept),
        Ok(Stop::Interrupted),
        "a run that keeps the area ends as it would"
    );
    let checked = idle(|_| {});
    cpu.script([Run::exit(Exit::MachineCheck { entry: false }, 0)]);
    let mut hv = Hv {
        garbles: true,
        ..Hv::default()
    };
    assert_eq!(
        go_with(&mut cpu, &mut binding, &checked, &mut hv),
        Ok(Stop::MachineCheck),
        "a machine check still takes hv's fatal path"
    );
}

#[test]
fn a_dispatch_refuses_switched_msrs_that_the_cpus_would_not_load() {
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let lstar = idle(|rec| rec.msrs[1] = 0x0000_8000_0000_0000);
    assert_eq!(go(&mut cpu, &mut binding, &lstar), Err(Refusal::Invalid));
    assert_eq!(
        held(&lstar, |rec| (rec.msrs[1], rec.block.cpu.is_none())),
        (0x0000_8000_0000_0000, true),
        "the record keeps its value and stays idle"
    );
    let star = idle(|rec| rec.msrs[0] = 0x0023_0010_0000_0004);
    assert_eq!(
        go(&mut cpu, &mut binding, &star),
        Err(Refusal::Invalid),
        "STAR's bits 31:0, which Intel's CPUs reserve"
    );
    let selectors = idle(|rec| rec.msrs[0] = 0x0023_0010_0000_0000);
    cpu.script([Run::exit(Exit::Gated, 0)]);
    assert_eq!(
        go(&mut cpu, &mut binding, &selectors),
        Ok(Stop::Interrupted)
    );
}

#[test]
fn a_dispatch_takes_the_vmms_inputs_first_and_switches_state_around_the_run() {
    let dir = idle(|_| {});
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let mut hv = Hv {
        bad_inputs: true,
        ..Hv::default()
    };
    let refused = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(refused, Err(Refusal::Inputs));
    assert_eq!((hv.entered, hv.left), (0, 0), "nothing runs");
    assert!(held(&dir, |rec| rec.block.cpu.is_none()), "still idle");
    let mut hv = Hv::default();
    cpu.script([Run::exit(Exit::Cpuid, 2), Run::exit(Exit::Hlt, 1)]);
    let stop = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(stop, Ok(exit(Exit::Hlt, 1)));
    assert_eq!(
        (hv.entered, hv.left),
        (1, 1),
        "once each, around the whole run"
    );
}

/// RAX and RIP, by their TLFS names.
const RAX: u32 = 0x2_0000;
const RIP: u32 = 0x2_0010;

#[test]
fn a_dispatch_takes_the_vmms_fields_only_for_a_run() {
    let dir = idle(|rec| {
        rec.block.set_reg(Reg::Gpr(0), 1);
        rec.block.set_blocking(true, false);
    });
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let before = held(&dir, |rec| rec.block.reg(Reg::Rip));
    let mut hv = Hv {
        fields: vec![(RAX, 0x42), (RIP, 0x8000_0000_0000)],
        ..Hv::default()
    };
    let refused = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(refused, Err(Refusal::Invalid), "a non-canonical RIP");
    let kept = held(&dir, |rec| {
        let b = &rec.block;
        (
            b.reg(Reg::Gpr(0)),
            b.reg(Reg::Rip),
            b.interruptibility().shadow,
        )
    });
    assert_eq!(kept, (1, before, true), "a refused dispatch takes nothing");
    assert_eq!(hv.took, 0, "the host keeps the dirty bits and the event");
    let mut hv = Hv {
        fields: vec![(RAX, 0x42), (RIP, 0x1000)],
        ..Hv::default()
    };
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    let stop = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(stop, Ok(exit(Exit::Hlt, 1)));
    let taken = held(&dir, |rec| {
        (rec.block.reg(Reg::Gpr(0)), rec.block.reg(Reg::Rip))
    });
    assert_eq!(
        taken,
        (0x42, 0x1001),
        "the run starts from the VMM's fields"
    );
    assert_eq!(hv.took, 1);
    let mut hv = Hv {
        fields: vec![(0x4_0000, 0)],
        ..Hv::default()
    };
    let refused = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(
        refused,
        Err(Refusal::Inputs),
        "CR0 isn't on the register page"
    );
    let mut hv = Hv {
        fields: vec![(RIP, 0x1000), (RAX, 0x42)],
        ..Hv::default()
    };
    let refused = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(
        refused,
        Err(Refusal::Inputs),
        "the fields come in the register page's order"
    );
}

#[test]
fn a_dispatch_takes_the_run_pages_event_as_its_vps_stage_says() {
    let interrupt = Injection::Interrupt { vector: 0x30 };
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    // Stage A: the event pends as AssertInterrupt would make it pend, and the run injects it.
    let dir = idle(|rec| rec.block.set_reg(Reg::Rflags, IF | 2));
    let mut hv = Hv {
        injection: Some(interrupt),
        ..Hv::default()
    };
    cpu.script([Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(held(&dir, |rec| rec.block.injected.clone()), [interrupt]);
    assert_eq!(hv.pics, [None], "taken from the run page");
    // Stage B: an NMI pends in the VP's APIC side, and the PIC's vector stays in the run page until
    // the run injects it, once LINT0 takes ExtINT: it's masked at power-up.
    for (event, local, injected, pic) in [
        (Injection::Nmi, x2apic(&[]), vec![Injection::Nmi], None),
        (interrupt, x2apic(&[]), vec![], Some(0x30)),
        (interrupt, extint(&[]), vec![interrupt], None),
    ] {
        let dir = idle(|rec| {
            rec.apic = true;
            rec.block.set_reg(Reg::Rflags, IF | 2);
        });
        let mut hv = Hv {
            injection: Some(event),
            bus: Some(&dir),
            ..Hv::default()
        };
        let (lock, history) = hv.held_slot().local();
        store(lock, history, Some(local), Tracked::assume_new());
        cpu.script([Run::exit(IO, 1)]);
        assert_eq!(
            go_with(&mut cpu, &mut binding, &dir, &mut hv),
            Ok(exit(IO, 1))
        );
        assert_eq!(held(&dir, |rec| rec.block.injected.clone()), injected);
        assert_eq!(hv.pics, [pic], "{event:?}");
        assert_eq!(hv.events(), (false, vec![]), "not in the slot's words");
        read(&hv, |l| assert!(!l.nmi && l.vlapic.pending().is_none()));
    }
    // An event that the run page can't ask for refuses the dispatch, which takes nothing.
    let refused = [
        Injection::Interrupt { vector: 15 },
        Injection::Exception {
            vector: 6,
            error_code: None,
        },
    ];
    for event in refused {
        let dir = idle(|_| {});
        let mut hv = Hv {
            injection: Some(event),
            ..Hv::default()
        };
        assert_eq!(
            go_with(&mut cpu, &mut binding, &dir, &mut hv),
            Err(Refusal::Inputs)
        );
        assert_eq!((hv.took, hv.events().1.len(), hv.pics.len()), (0, 0, 0));
    }
}

#[test]
fn a_dispatch_reports_its_vps_timer_deadline_in_the_run_page() {
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    // A stage A VP has none.
    let dir = idle(|_| {});
    let mut hv = Hv::default();
    cpu.script([Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(hv.deadlines, [0]);
    // A stage B VP's, at its TSC 1000, is at the root's 900, whether hvdrv's timer would miss it
    // and the run ends first, or the VP runs.
    for armed in [0, 900] {
        let dir = idle(|rec| rec.apic = true);
        let mut hv = Hv {
            tsc: 800,
            offset: 100,
            armed,
            bus: Some(&dir),
            ..Hv::default()
        };
        let (lock, history) = hv.held_slot().local();
        store(lock, history, Some(timed(&[], 1000)), Tracked::assume_new());
        let stop = if armed == 0 {
            Stop::Interrupted
        } else {
            cpu.script([Run::exit(IO, 1)]);
            exit(IO, 1)
        };
        assert_eq!(go_with(&mut cpu, &mut binding, &dir, &mut hv), Ok(stop));
        assert_eq!(hv.deadlines, [900]);
    }
}

/// The interrupt window's exit, as the VMM gets it for a halted VP.
fn window_exit() -> Stop {
    Stop::Exit(ExitInfo {
        exit: Exit::InterruptWindow,
        insn_len: 0,
        interrupted: None,
        reason: 0,
    })
}

#[test]
fn a_halted_vps_dispatch_runs_it_only_if_it_wakes() {
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let window = Some(Windows {
        interrupt: true,
        class: 0,
        nmi: false,
    });
    let (nmi, vector) = (Injection::Nmi, Injection::Interrupt { vector: 0x40 });
    let cases = [
        // A vector that the VP can take wakes it, and the run injects it.
        (
            x2apic(&[0x40]),
            Side::Halted,
            None,
            None,
            exit(IO, 1),
            vec![vector],
        ),
        // With nothing to take, the dispatch returns halted, without an entry.
        (x2apic(&[]), Side::Halted, None, None, Stop::Halted, vec![]),
        // The VMM gets its window if the VP could take its PIC's interrupt.
        (
            extint(&[]),
            Side::Halted,
            None,
            window,
            window_exit(),
            vec![],
        ),
        // The run page's NMI pends in the dispatch's hold, and wakes the VP.
        (
            x2apic(&[]),
            Side::Halted,
            Some(nmi),
            None,
            exit(IO, 1),
            vec![nmi],
        ),
        // A VP that waits for a SIPI takes nothing.
        (
            extint(&[0x40]),
            Side::WaitForSipi,
            None,
            window,
            Stop::Halted,
            vec![],
        ),
    ];
    for (mut local, activity, injection, windows, stop, injected) in cases {
        local.activity = activity;
        let dir = idle(|rec| {
            rec.apic = true;
            rec.block.set_reg(Reg::Rflags, IF | 2);
        });
        let mut hv = Hv {
            injection,
            windows,
            bus: Some(&dir),
            ..Hv::default()
        };
        let (lock, history) = hv.held_slot().local();
        store(lock, history, Some(local), Tracked::assume_new());
        let wakes = !injected.is_empty();
        if wakes {
            cpu.script([Run::exit(IO, 1)]);
        }
        dir.mark_stale(0, 0);
        assert_eq!(go_with(&mut cpu, &mut binding, &dir, &mut hv), Ok(stop));
        assert_eq!(
            dir.take_stale(0, 0),
            !wakes,
            "only a dispatch that runs the VP takes its stale mark"
        );
        assert_eq!(held(&dir, |rec| rec.block.injected.clone()), injected);
        assert_eq!(hv.entries, u32::from(wakes));
        // Only a dispatch that runs the VP switches its state in and out; one that lets it sleep
        // rewrites the register page from the record, with no switch.
        let runs = u32::from(wakes);
        assert_eq!((hv.entered, hv.left, hv.published), (runs, runs, 1 - runs));
        let left = if wakes { Side::Active } else { activity };
        read(&hv, |l| assert_eq!(l.activity, left));
    }
    // The timer expires before the decision, and its vector wakes the VP; a deadline that's still
    // ahead comes back in the run page.
    for (tsc, stop) in [(899, Stop::Halted), (900, exit(IO, 1))] {
        let dir = idle(|rec| {
            rec.apic = true;
            rec.block.set_reg(Reg::Rflags, IF | 2);
        });
        let mut hv = Hv {
            tsc,
            offset: 100,
            armed: 900,
            bus: Some(&dir),
            ..Hv::default()
        };
        let mut local = timed(&[], 1000);
        local.activity = Side::Halted;
        let (lock, history) = hv.held_slot().local();
        store(lock, history, Some(local), Tracked::assume_new());
        if stop != Stop::Halted {
            cpu.script([Run::exit(IO, 1)]);
        }
        assert_eq!(go_with(&mut cpu, &mut binding, &dir, &mut hv), Ok(stop));
        assert_eq!(hv.deadlines, [if stop == Stop::Halted { 900 } else { 0 }]);
    }
    // A pending exception event wakes a halted VP, whose run delivers it; a VP that waits for a
    // SIPI sleeps, and keeps the event pending.
    let pf = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    for (activity, stop) in [
        (Side::Halted, exit(IO, 1)),
        (Side::WaitForSipi, Stop::Halted),
    ] {
        let dir = idle(|rec| {
            rec.apic = true;
            rec.block.set_reg(Reg::Cr0, 0x11);
            rec.event0 = PF_EVENT;
        });
        let mut hv = Hv {
            bus: Some(&dir),
            ..Hv::default()
        };
        let mut local = x2apic(&[]);
        local.activity = activity;
        let (lock, history) = hv.held_slot().local();
        store(lock, history, Some(local), Tracked::assume_new());
        let wakes = stop != Stop::Halted;
        if wakes {
            cpu.script([Run::exit(IO, 1)]);
        }
        assert_eq!(go_with(&mut cpu, &mut binding, &dir, &mut hv), Ok(stop));
        let pending = held(&dir, |rec| {
            (rec.event0, rec.redo, rec.block.injected.clone())
        });
        let expected = if wakes {
            (0, None, vec![pf])
        } else {
            (PF_EVENT, None, vec![])
        };
        assert_eq!(pending, expected);
    }
}

/// RFLAGS.TF.
const TF: u64 = 1 << 8;

/// Gives `rec` a CPUID table whose leaf 1 reports signature `eax`, as SetVpCpuid would set it.
fn signature(rec: &mut Record<Block>, eax: u32) {
    let entry = CpuidEntry {
        leaf: 1,
        subleaf: 0,
        significant: false,
        result: [eax, 0, 0, 0],
    };
    let table: &'static mut CpuidTable = Box::leak(Box::new([entry; CPUID_ENTRIES]));
    rec.cpuid = table as *mut CpuidTable as u64;
    rec.cpuid_len = 1;
}

/// Latches an INIT if `init`, and a SIPI with vector `sipi` if any, at the APIC side in `hv`'s
/// slot, as another VP's ICR write does.
fn latch(hv: &Hv, init: bool, sipi: Option<u8>) {
    let (mut cell, handle) = hv.held_slot().local().0.acquire_write();
    let local = cell.local.as_mut().expect("an APIC side");
    (local.init, local.sipi) = (init, sipi);
    handle.release_write(cell);
}

/// RIP, RAX, RDX, and CS's selector and base, as the record of VP 0 of `dir` holds them.
fn entry_regs(dir: &Directory<Record<Block>, Heap>) -> (u64, u64, u64, u64, u64) {
    held(dir, |rec| {
        let b = &rec.block;
        (
            b.reg(Reg::Rip),
            b.reg(Reg::Gpr(0)),
            b.reg(Reg::Gpr(2)),
            b.reg(Reg::Selector(Segment::Cs)),
            b.reg(Reg::Base(Segment::Cs)),
        )
    })
}

#[test]
fn a_dispatch_applies_a_stage_b_vps_latched_init_and_sipi_before_it_decides() {
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let dir = idle(|rec| {
        rec.apic = true;
        signature(rec, 0x806c1);
        rec.block.set_reg(Reg::Rip, 0x1234);
        rec.block.set_reg(Reg::Gpr(0), 7);
    });
    // An INIT, with the run page's NMI: the VP takes INIT's state and waits for a SIPI, so the
    // dispatch returns halted, without an entry. The vLAPIC takes its state after INIT but for
    // IA32_APIC_BASE and the ID, and the NMI and the vLAPIC's vector go with the INIT.
    let mut hv = Hv {
        injection: Some(Injection::Nmi),
        bus: Some(&dir),
        ..Hv::default()
    };
    let mut local = x2apic(&[0x51]);
    local.init = true;
    let (lock, history) = hv.held_slot().local();
    store(lock, history, Some(local), Tracked::assume_new());
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Halted)
    );
    assert_eq!((hv.entries, hv.took), (0, 1));
    assert_eq!(entry_regs(&dir), (0xfff0, 0, 0x806c1, 0xf000, 0xffff_0000));
    read(&hv, |l| {
        assert_eq!(
            (l.init, l.sipi, l.nmi, l.activity),
            (false, None, false, Side::WaitForSipi)
        );
        assert_eq!(l.vlapic.apic_base(), 0xfee0_0d00, "IA32_APIC_BASE stays");
        assert_eq!(l.vlapic.rdmsr(0x80f), Some(0xff), "SVR: software-disabled");
        assert_eq!(l.vlapic.pending(), None);
    });
    // A SIPI then starts the VP in real mode at its vector's page, and the dispatch runs it.
    hv.injection = None;
    latch(&hv, false, Some(0x9a));
    cpu.script([Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(hv.entries, 1);
    assert_eq!(entry_regs(&dir), (0, 0, 0x806c1, 0x9a00, 0x9_a000));
    read(&hv, |l| {
        assert_eq!((l.sipi, l.activity), (None, Side::Active))
    });
    // A SIPI that finds the VP active is lost, and the VP runs as it was.
    latch(&hv, false, Some(0x10));
    cpu.script([Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(entry_regs(&dir), (0, 0, 0x806c1, 0x9a00, 0x9_a000));
    read(&hv, |l| {
        assert_eq!((l.sipi, l.activity), (None, Side::Active))
    });
    // An INIT and a SIPI that came after it apply in one dispatch, which runs the VP at the SIPI's
    // page.
    latch(&hv, true, Some(0x10));
    cpu.script([Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(entry_regs(&dir), (0, 0, 0x806c1, 0x1000, 0x1_0000));
    read(&hv, |l| {
        assert_eq!((l.init, l.sipi, l.activity), (false, None, Side::Active))
    });
}

#[test]
fn a_stage_b_vps_dispatch_shows_its_tprs_class_as_cr8() {
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    // The VMM set the TPR's class to 5, at the APIC side, which the record's CR8 doesn't hold.
    let dir = idle(|rec| {
        rec.apic = true;
        rec.cr8 = 9;
        signature(rec, 0x806c1);
        rec.block.set_reg(Reg::Rflags, IF | 2);
        rec.block.set_reg(Reg::Gpr(1), 3);
    });
    let mut hv = Hv {
        bus: Some(&dir),
        ..Hv::default()
    };
    let mut local = x2apic(&[]);
    local.activity = Side::Halted;
    assert!(local.vlapic.set_cr8(5));
    let (lock, history) = hv.held_slot().local();
    store(lock, history, Some(local), Tracked::assume_new());
    // A halted VP that doesn't wake shows the class as its dispatch returns, without a run.
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Halted)
    );
    assert_eq!((hv.entries, hv.cr8s.clone()), (0, vec![5]));
    // The run page's NMI wakes it, and its run writes 3 to CR8, which goes to the side.
    hv.injection = Some(Injection::Nmi);
    cpu.script([Run::exit(cr8(CrOp::Write { gpr: 1 }), 4), Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(hv.cr8s, [5, 3]);
    // An INIT clears the TPR, and leaves the VP waiting for a SIPI, without a run.
    hv.injection = None;
    latch(&hv, true, None);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Halted)
    );
    assert_eq!(hv.cr8s, [5, 3, 0]);
    assert_eq!(held(&dir, |rec| rec.cr8), 0);
    // A stage A VP's record holds its CR8, which its dispatch shows as it is.
    let dir = idle(|rec| rec.cr8 = 9);
    let mut hv = Hv::default();
    cpu.script([Run::exit(IO, 1)]);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(exit(IO, 1))
    );
    assert_eq!(hv.cr8s, [9]);
}

#[test]
fn a_dispatch_refuses_a_latched_state_that_fails_the_checks_and_changes_nothing() {
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let pic = Injection::Interrupt { vector: 0x30 };
    let dir = idle(|rec| {
        rec.apic = true;
        signature(rec, 0x806c1);
        rec.block.set_reg(Reg::Rip, 0x1234);
        (rec.redo, rec.redo_pic) = (Some(pic), true);
    });
    let before = entry_regs(&dir);
    let mut hv = Hv {
        injection: Some(Injection::Nmi),
        fields: vec![(RAX, 0x42)],
        bus: Some(&dir),
        ..Hv::default()
    };
    let mut local = x2apic(&[0x51]);
    local.init = true;
    let (lock, history) = hv.held_slot().local();
    store(lock, history, Some(local), Tracked::assume_new());
    // The state that the INIT gives fails the entry checks: the dispatch fails as for an invalid
    // state, and the record, the VMM's fields, and the APIC side stay as they were.
    cpu.invalid_rip = Some(0xfff0);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Err(Refusal::Invalid)
    );
    assert_eq!((hv.took, hv.refused, hv.entries), (0, 1, 0));
    assert_eq!(entry_regs(&dir), before);
    assert_eq!(
        held(&dir, |rec| (rec.redo, rec.redo_pic)),
        (Some(pic), true)
    );
    read(&hv, |l| {
        assert_eq!(
            (l.init, l.nmi, l.activity),
            (true, false, Side::Active),
            "the INIT stays latched, and the run page's NMI doesn't pend"
        );
        assert_eq!(
            l.vlapic.rdmsr(0x80f),
            Some(0x1ff),
            "the vLAPIC keeps its state"
        );
        assert_eq!(l.vlapic.pending(), Some(0x51));
    });
    // Once that state passes them, the next dispatch applies the INIT.
    cpu.invalid_rip = None;
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Ok(Stop::Halted)
    );
    assert_eq!(hv.took, 1);
    assert_eq!(held(&dir, |rec| (rec.redo, rec.redo_pic)), (None, false));
    read(&hv, |l| {
        assert_eq!((l.init, l.activity), (false, Side::WaitForSipi))
    });
}

#[test]
fn a_dispatch_refuses_a_sipi_state_that_fails_the_checks_and_keeps_both_latches() {
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let pic = Injection::Interrupt { vector: 0x30 };
    let dir = idle(|rec| {
        rec.apic = true;
        signature(rec, 0x806c1);
        rec.block.set_reg(Reg::Rip, 0x1234);
        (rec.redo, rec.redo_pic) = (Some(pic), true);
    });
    let before = entry_regs(&dir);
    let mut hv = Hv {
        injection: Some(Injection::Nmi),
        bus: Some(&dir),
        ..Hv::default()
    };
    let mut local = x2apic(&[0x51]);
    (local.init, local.sipi) = (true, Some(0x9a));
    let (lock, history) = hv.held_slot().local();
    store(lock, history, Some(local), Tracked::assume_new());
    // INIT's state passes the entry checks, but the SIPI's, at RIP 0, fails them: the dispatch
    // fails as for an invalid state, and the record and the APIC side stay as they were, with both
    // latches still latched.
    cpu.invalid_rip = Some(0);
    assert_eq!(
        go_with(&mut cpu, &mut binding, &dir, &mut hv),
        Err(Refusal::Invalid)
    );
    assert_eq!((hv.took, hv.refused, hv.entries), (0, 1, 0));
    assert_eq!(entry_regs(&dir), before);
    assert_eq!(
        held(&dir, |rec| (rec.redo, rec.redo_pic)),
        (Some(pic), true)
    );
    read(&hv, |l| {
        assert_eq!(
            (l.init, l.sipi, l.nmi, l.activity),
            (true, Some(0x9a), false, Side::Active),
            "both latches stay, and the run page's NMI doesn't pend"
        );
        assert_eq!(l.vlapic.pending(), Some(0x51), "the vLAPIC keeps its state");
    });
}

#[test]
fn an_init_that_applies_flushes_the_vps_translations_on_the_cpu_that_ran_it_last() {
    // Under the children's shared tag and under a tag of the VP's own.
    for tag in [CHILD_VP_TAG, own_tag(0)] {
        let mut cpu = Cpu::new(0, caps());
        let mut binding = Binding { cpu: 0, last: None };
        let dir = idle(|rec| {
            rec.apic = true;
            signature(rec, 0x806c1);
            rec.block.set_translation(0, tag);
        });
        let mut hv = Hv {
            bus: Some(&dir),
            ..Hv::default()
        };
        let (lock, history) = hv.held_slot().local();
        store(lock, history, Some(x2apic(&[])), Tracked::assume_new());
        // The VP runs on CPU 0, and then again there, unchanged, without a flush.
        for _ in 0..2 {
            cpu.flushes.clear();
            cpu.script([Run::exit(IO, 1)]);
            assert_eq!(
                go_with(&mut cpu, &mut binding, &dir, &mut hv),
                Ok(exit(IO, 1))
            );
        }
        assert!(cpu.flushes.is_empty(), "tag {tag}");
        // An INIT's dispatch flushes exactly the VP's tag on that CPU, as a processor's INIT
        // flushes its TLBs, so the SIPI's entry after it uses no translation from before the INIT.
        latch(&hv, true, None);
        assert_eq!(
            go_with(&mut cpu, &mut binding, &dir, &mut hv),
            Ok(Stop::Halted)
        );
        assert_eq!(cpu.flushes, [Flush::Vp(tag)], "tag {tag}");
        cpu.flushes.clear();
        latch(&hv, false, Some(0x9a));
        cpu.script([Run::exit(IO, 1)]);
        assert_eq!(
            go_with(&mut cpu, &mut binding, &dir, &mut hv),
            Ok(exit(IO, 1))
        );
        assert!(
            cpu.flushes.is_empty(),
            "nothing ran there since the INIT's flush, tag {tag}"
        );
        assert_eq!(hv.entries, 3);
    }
}

/// A stage B VP's run whose first entry ends at a HLT, and whose next one at a port write, with
/// RFLAGS `rflags`, an STI shadow if `sti`, the APIC side `local`, the PIC's vector `pic` in its
/// run page, and the VMM's windows `windows`: what it returns, what it injects, and the side's
/// activity as it ends.
fn hlt_b(
    rflags: u64,
    sti: bool,
    local: Local,
    pic: Option<u8>,
    windows: Option<Windows>,
) -> (Stop, Vec<Injection>, Side) {
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, rflags | 2);
    rec.block.set_blocking(sti, false);
    let mut hv = Hv {
        windows,
        ..Hv::default()
    };
    stage_b(&mut rec, &hv, Some(local));
    let (stop, _) = run_b(&mut cpu, &mut rec, &mut hv, pic);
    assert_eq!(rec.block.reg(Reg::Rip), 1, "hv completed the HLT");
    (stop, rec.block.injected.clone(), read(&hv, |l| l.activity))
}

#[test]
fn a_stage_b_vps_hlt_wakes_it_only_for_what_it_can_take_now() {
    let vlapic = Injection::Interrupt { vector: 0x51 };
    let pic = Injection::Interrupt { vector: 0x30 };
    // The HLT ends an STI shadow, so `sti; hlt` wakes for a vector, the vLAPIC's or the PIC's,
    // which the next entry injects.
    let woken = (exit(IO, 1), vec![vlapic], Side::Active);
    assert_eq!(hlt_b(IF, true, x2apic(&[0x51]), None, None), woken);
    let woken = (exit(IO, 1), vec![pic], Side::Active);
    assert_eq!(hlt_b(IF, true, extint(&[]), Some(0x30), None), woken);
    // `cli; hlt` sleeps through a vector, but TF's single-step trap wakes it.
    let asleep = (Stop::Halted, vec![], Side::Halted);
    assert_eq!(hlt_b(0, false, x2apic(&[0x51]), None, None), asleep);
    let woken = (exit(IO, 1), vec![], Side::Active);
    assert_eq!(hlt_b(TF, false, x2apic(&[0x51]), None, None), woken);
    // With nothing to take, the VMM gets the window that it asked for, if the VP can take its PIC's
    // interrupt.
    let window = Some(Windows {
        interrupt: true,
        class: 0,
        nmi: false,
    });
    let opened = (window_exit(), vec![], Side::Halted);
    assert_eq!(hlt_b(IF, false, extint(&[]), None, window), opened);
    assert_eq!(hlt_b(IF, false, x2apic(&[]), None, window), asleep);
}

#[test]
fn an_hlt_right_after_a_redo_was_delivered_doesnt_deliver_it_again() {
    // The entry delivers the redo, 40H, whose handler then halts with nothing else to take.
    let vector = Injection::Interrupt { vector: 0x40 };
    let (mut cpu, mut rec) = child([Run::exit(Exit::Hlt, 1), Run::exit(IO, 1)]);
    rec.block.set_reg(Reg::Rflags, IF | 2);
    rec.redo = Some(vector);
    let mut hv = Hv::default();
    stage_b(&mut rec, &hv, Some(x2apic(&[])));
    assert_eq!(run(&mut cpu, &mut rec, &mut hv).0, Stop::Halted);
    assert_eq!((rec.redo, rec.block.injected.clone()), (None, vec![vector]));
}

#[test]
fn a_dispatch_refuses_a_vp_in_32_bit_pae_paging_mode() {
    // CR0.PE and PG, CR4.PAE, and EFER.LME and LMA, or not.
    let paged = |efer: u64| {
        idle(move |rec| {
            rec.block.set_reg(Reg::Cr0, 0x8000_0011);
            rec.block.set_reg(Reg::Cr4, 0x20 | CHILD_MCE);
            rec.block.set_reg(Reg::Efer, efer);
        })
    };
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let pae = paged(0);
    assert_eq!(go(&mut cpu, &mut binding, &pae), Err(Refusal::Invalid));
    assert!(held(&pae, |rec| rec.block.cpu.is_none()), "still idle");
    let long = paged(0x500);
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(
        go(&mut cpu, &mut binding, &long),
        Ok(exit(Exit::Hlt, 1)),
        "IA-32e mode runs"
    );
}

/// A pending #PF event (the ABI's pending event 0, TLFS format) with error code 2 and CR2
/// DEAD_B000h.
const PF_EVENT: u128 = 1 | 0x100 | (14 << 16) | (2 << 32) | (0xdead_b000 << 64);

#[test]
fn a_pending_exception_event_becomes_the_next_entrys_delivery() {
    let mut rec = record();
    rec.block.set_reg(Reg::Cr0, 0x11);
    rec.event0 = PF_EVENT;
    assert!(take_event(&mut rec));
    let pf = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    assert_eq!((rec.redo, rec.event0), (Some(pf), 0));
    assert_eq!(rec.block.reg(Reg::Cr2), 0xdead_b000, "a #PF records CR2");
    assert_ne!(rec.block.reg(Reg::Rflags) & (1 << 16), 0, "a fault sets RF");
    let mut real = record();
    real.block.set_reg(Reg::Cr0, 0x10);
    real.event0 = 1 | 0x100 | (13 << 16) | (0x18 << 32);
    assert!(take_event(&mut real));
    let gp = Injection::Exception {
        vector: 13,
        error_code: None,
    };
    assert_eq!(real.redo, Some(gp), "no error code in real mode");
    let mut db = record();
    db.block.set_reg(Reg::Dr6, 0xffff_0ff0);
    db.event0 = 1 | (1 << 16) | (0x1_0000_4010 << 64);
    assert!(take_event(&mut db));
    assert_eq!(
        db.block.reg(Reg::Dr6),
        0xffff_4ff0,
        "a #DB records BS in DR6, and not its parameter's bits that report no condition"
    );
    let mut none = record();
    let before = (none.redo, none.block.reg(Reg::Cr2));
    assert!(take_event(&mut none));
    assert_eq!((none.redo, none.block.reg(Reg::Cr2)), before);
}

#[test]
fn a_vp_holds_a_delivery_or_an_exception_event_but_not_both() {
    let mut rec = record();
    rec.redo = Some(Injection::Nmi);
    rec.event0 = PF_EVENT;
    assert!(!take_event(&mut rec));
    assert_eq!((rec.redo, rec.event0), (Some(Injection::Nmi), PF_EVENT));
    let both = idle(|rec| {
        rec.redo = Some(Injection::Nmi);
        rec.event0 = PF_EVENT;
    });
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let mut hv = Hv {
        bad_inputs: true,
        ..Hv::default()
    };
    let refused = go_with(&mut cpu, &mut binding, &both, &mut hv);
    assert_eq!(refused, Err(Refusal::Events), "before the VMM's inputs");
    let kept = held(&both, |rec| (rec.redo, rec.event0));
    assert_eq!(kept, (Some(Injection::Nmi), PF_EVENT), "nothing changes");
    let event = idle(|rec| {
        rec.block.set_reg(Reg::Cr0, 0x11);
        rec.event0 = PF_EVENT;
    });
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    assert_eq!(go(&mut cpu, &mut binding, &event), Ok(exit(Exit::Hlt, 1)));
    let pf = Injection::Exception {
        vector: 14,
        error_code: Some(2),
    };
    assert_eq!(
        held(&event, |rec| (rec.event0, rec.block.injected.clone())),
        (0, vec![pf])
    );
}

#[test]
fn a_dispatch_refuses_a_first_delivery_that_vm_entry_cant_make() {
    let pf = |error_code| {
        Some(Injection::Exception {
            vector: 14,
            error_code,
        })
    };
    assert!(delivery_ok(0x11, pf(Some(2)), 0) && delivery_ok(0x10, pf(None), 0));
    assert!(
        !delivery_ok(0x11, pf(None), 0),
        "a #PF pushes an error code outside real mode"
    );
    assert!(
        !delivery_ok(0x10, pf(Some(2)), 0),
        "nothing pushes one in real mode"
    );
    let no_error_code = 1 | (14 << 16);
    assert!(delivery_ok(0x11, None, PF_EVENT) && delivery_ok(0x10, None, no_error_code));
    assert!(!delivery_ok(0x11, None, no_error_code));
    assert!(
        delivery_ok(0x11, None, 1 | (21 << 16)),
        "#CP, which children don't have, takes no error code, as the register policy says"
    );
    let event = idle(|rec| {
        rec.block.set_reg(Reg::Cr0, 0x11);
        rec.event0 = no_error_code;
    });
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    assert_eq!(go(&mut cpu, &mut binding, &event), Err(Refusal::Invalid));
    let kept = held(&event, |rec| (rec.redo, rec.event0));
    assert_eq!(kept, (None, no_error_code), "the event stays pending");
}

#[test]
fn a_dispatch_ends_while_it_still_holds_the_vp() {
    let dir = idle(|_| {});
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    let mut hv = Hv {
        slot: Some(dir.slot(0, 0)),
        ..Hv::default()
    };
    cpu.script([Run::exit(Exit::Hlt, 1)]);
    let stop = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(stop, Ok(exit(Exit::Hlt, 1)));
    assert_eq!(
        hv.ended,
        [Some(Observed::Running { cpu: 0 })],
        "no partition call can take the VP before its run ends"
    );
    hv.bad_inputs = true;
    let refused = go_with(&mut cpu, &mut binding, &dir, &mut hv);
    assert_eq!(refused, Err(Refusal::Inputs));
    assert_eq!(
        (hv.refused, hv.ended.len()),
        (1, 1),
        "a refused dispatch ends too"
    );
}

#[test]
fn a_dispatch_flushes_the_childrens_tag_unless_its_cpu_last_ran_the_vp_unchanged() {
    let dir = idle(|_| {});
    add(&dir, 1, |_| {});
    let mut cpus = [Cpu::new(0, caps()), Cpu::new(1, caps())];
    let mut bindings = [0, 1].map(|cpu| Binding { cpu, last: None });
    // Dispatches VP `vp` on CPU `c`, and returns whether the dispatch flushed the children's tag.
    let mut flushes = |c: usize, vp: u64| {
        cpus[c].script([Run::exit(Exit::Hlt, 1)]);
        cpus[c].flushes.clear();
        let mut hv = Hv {
            vp: vp as u8,
            ..Hv::default()
        };
        let (outcome, shut, _) = dispatch_in(&mut cpus[c], &mut bindings[c], &dir, &mut hv);
        assert!(shut.is_none());
        assert_eq!(outcome, Ok(exit(Exit::Hlt, 1)));
        match cpus[c].flushes.as_slice() {
            [] => false,
            [Flush::Vp(CHILD_VP_TAG)] => true,
            other => panic!("a dispatch flushes only the children's tag, once: {other:?}"),
        }
    };
    assert!(flushes(0, 0), "the VP's first run");
    assert!(
        !flushes(0, 0),
        "the same VP, unchanged, on the CPU that ran it last"
    );
    assert!(flushes(0, 1), "another VP");
    assert!(flushes(0, 0), "a VP after another one ran on the CPU");
    assert!(flushes(1, 0), "a CPU's first run of a child");
    assert!(
        flushes(0, 0),
        "a VP back on a CPU that it left, after it ran on another one"
    );
    assert!(!flushes(0, 0));
    dir.mark_stale(0, 0);
    assert!(
        flushes(0, 0),
        "the same VP, unchanged, on the same CPU, after a remote TLB flush marked it stale"
    );
    assert!(!flushes(0, 0), "the dispatch took the mark");
    held(&dir, |rec| rec.last_cpu = None);
    assert!(
        flushes(0, 0),
        "a VP whose registers were set since its last run"
    );
}

#[test]
fn a_dispatch_flushes_a_vps_own_tag_only_where_its_translations_under_it_may_be_stale() {
    let own = |i| move |rec: &mut Record<Block>| rec.block.set_translation(0, own_tag(i));
    let dir = idle(own(0));
    add(&dir, 1, own(1));
    let mut cpus = [Cpu::new(0, caps()), Cpu::new(1, caps())];
    let mut bindings = [0, 1].map(|cpu| Binding { cpu, last: None });
    // Dispatches VP `vp` on CPU `c`, and returns whether the dispatch flushed the VP's own tag.
    let mut flushes = |c: usize, vp: u64| {
        cpus[c].script([Run::exit(Exit::Hlt, 1)]);
        cpus[c].flushes.clear();
        let mut hv = Hv {
            vp: vp as u8,
            ..Hv::default()
        };
        let (outcome, shut, _) = dispatch_in(&mut cpus[c], &mut bindings[c], &dir, &mut hv);
        assert!(shut.is_none());
        assert_eq!(outcome, Ok(exit(Exit::Hlt, 1)));
        match cpus[c].flushes.as_slice() {
            [] => false,
            [Flush::Vp(tag)] if *tag == own_tag(vp) => true,
            other => panic!("a dispatch flushes only the VP's own tag, once: {other:?}"),
        }
    };
    assert!(flushes(0, 0), "the VP's first run");
    assert!(flushes(0, 1), "another VP's first run");
    assert!(
        !flushes(0, 0),
        "back on the CPU that ran it last, though another VP ran there since"
    );
    assert!(!flushes(0, 1));
    assert!(flushes(1, 0), "a CPU that didn't run the VP last");
    assert!(
        flushes(0, 0),
        "a VP back on a CPU that it left, after it ran on another one"
    );
    assert!(!flushes(0, 0));
    dir.mark_stale(0, 0);
    assert!(flushes(0, 0), "after a remote TLB flush marked it stale");
    held(&dir, |rec| rec.last_cpu = None);
    assert!(
        flushes(0, 0),
        "a VP whose registers were set since its last run"
    );
}

#[test]
fn a_vp_that_shuts_down_comes_back_to_park_behind_its_token() {
    let dir = idle(|_| {});
    let slot = dir.slot(0, 0);
    let mut cpu = Cpu::new(0, caps());
    let mut binding = Binding { cpu: 0, last: None };
    cpu.script([Run::exit(Exit::TripleFault, 0)]);
    let (outcome, shut, _) = dispatch_in(&mut cpu, &mut binding, &dir, &mut Hv::default());
    assert_eq!(outcome, Ok(Stop::Shutdown));
    let claim = shut.expect("the dispatch hands the shut-down VP back");
    assert_eq!(
        slot.hold(1).err(),
        Some(Observed::Running { cpu: 0 }),
        "until its caller parks it, the VP is the dispatching CPU's"
    );
    let token = slot.park_shut(claim, Tracked::assume_new());
    assert_eq!(slot.hold(1).err(), Some(Observed::Shutdown));
    assert_eq!(go(&mut cpu, &mut binding, &dir), Err(Refusal::Shutdown));
    let mut claim = slot.hold_shut(token);
    assert_eq!(claim.get_mut().block.activity(), Activity::Shutdown);
    let _token = slot.park_shut(claim, Tracked::assume_new());
}
