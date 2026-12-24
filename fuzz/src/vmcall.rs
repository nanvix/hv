// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `vmcall` target: the root's VMCALLs as hv's dispatcher runs them (hv-hypercall's
//! `vmcall::handle`), from the registers and input pages that the root chooses, over
//! hv-partition's partition table on the port doubles, set up as `hypercalls` sets it up, on a
//! platform that runs stage B partitions or one that doesn't, as the input picks.
//!
//! Where `hypercalls` makes hv-partition's calls with arguments already decoded, this target starts
//! from the VMCALL itself: the privilege check, the control word, the pages' alignment and frames,
//! the input page's decoding, a rep call's reps, start index, and deadline, and the result in RAX.
//! The partition, memory, and pool calls run on the table through hv-partition's own handlers, and
//! so do the VP, translation, event, and policy calls (`VpCalls`), over hv-partition's VP
//! directory double, which keeps its own copy of the root's pages: the pages that these calls read
//! besides their input page, and those that GetVpState writes. The diagnostics calls read a fixed
//! log, zeroed counters for hv, its exits, and its frames, and the table's counters for its
//! children and their VPs. A run checks:
//! - no panic or overflow, and the doubles' assertions on the ports' preconditions;
//! - a VMCALL from a CPL above 0 gets #UD, and only such a VMCALL does;
//! - DispatchVp, and only it, goes to the world switch, with RDX and R8 as its partition and VP;
//! - a rep call that continues has completed a rep at least, after its deadline passed, and
//!   changes only its control word's rep start index, which stays below the rep count; the root
//!   then runs it again, until it completes;
//! - a completed call's RAX holds only its status and the reps completed: none for a call that
//!   isn't a rep call; for a rep call, its start index, or more up to its rep count, which a
//!   success reaches;
//! - CreatePartition's output names a child that the table has, and GetPartitionProperty's is the
//!   property's value in the table;
//! - a CreatePartition that passes the generic checks fails with INVALID_PARAMETER if it sets a
//!   flag that the platform doesn't take: a reserved one, or the stage B flag without stage B;
//! - an AssertVirtualInterrupt reaches the interrupt ports only for a child whose CreatePartition
//!   set the stage B flag, with the request that its input page holds, which the double checks, and
//!   one that passes the generic checks with a valid request to such a child always does; it
//!   succeeds exactly when it does, with the ports' wake set as its output, and fails with
//!   FEATURE_UNAVAILABLE only for a child whose CreatePartition didn't;
//! - a successful CreateVp adds a VP to its child, and a successful DeleteVp removes one;
//! - a child's Stats reports the empty destinations that the interrupt ports' double counted.
//!
//! The VP directory double's interrupt ports, which a stage B child's AssertVirtualInterrupt
//! reaches, answer only what a run scripts for them: the request that the call's input page holds,
//! with the answer that the input picks, within what hv-vp's scan could give for the child's VPs
//! at the call. The VPs that wake are any of those VPs, and the destination names none of them, an
//! empty destination, only if none wakes, and always for a child without VPs. The double doesn't
//! model which VPs a destination names, which hv-vp's vLAPICs decide, so the answer doesn't follow
//! from the request. The double counts empty destinations, which Stats reports, only for a child
//! in setup, not for a finalized one.
//!
//! An IOTLB drain that times out ends the run, as it stops hv.

use std::collections::{BTreeMap, BTreeSet};

use arbitrary::Arbitrary;
use hv_abi_verus::diag::{ExitStats, FrameStats, HvStats, PartitionStats, StatsScope, VpStats};
use hv_abi_verus::hypercall::{CallCode, CallResult, Control as Word, PAGE_SIZE, Status};
use hv_abi_verus::memory::Access;
use hv_abi_verus::partition::create_partition_input::FLAG_APIC;
use hv_abi_verus::vp::WakeSet;
use hv_hypercall::call::event::Request;
use hv_hypercall::control::{Form, form};
use hv_hypercall::handler::{
    DiagCalls, MemoryCalls, Model, PartitionCalls, RootPages, VpCallResult, VpCalls,
};
use hv_hypercall::page::Page;
use hv_hypercall::rep::Clock;
use hv_hypercall::vmcall::{Return, VmcallRegs, handle};
use hv_partition::ports::interrupt::Outcome;
use hv_partition::ports::vps::MAX_VPS;
use hv_spec::state::State;
use vstd::prelude::Ghost;

use crate::doubles::interrupt::{NEXT, SCAN, Scan};
use crate::partitions::{Frame, HIGH_RAM, Handles, Table, boot};
use crate::ports::Ram;

mod seeds;
#[cfg(test)]
mod tests;

pub use seeds::seeds;

/// SS's attributes for a ring 0 data segment; the DPL, which is the CPL, is in bits 6:5.
const KERNEL: u16 = 0x93;

/// The CPU that the root's VMCALLs run on.
const CPU: u32 = 0;

/// hv's log, which the diagnostics calls read: the ring has kept every byte.
const LOG: &[u8] = b"hv: the log that the vmcall target reads\n";

/// A run: the table's setup at boot, as `hypercalls` takes it, and the root's VMCALLs.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Input {
    slots: u8,
    capacity: u8,
    boot_pool: u8,
    stage_b: bool,
    calls: Vec<Vmcall>,
}

/// One VMCALL of the root, which it runs again while the call continues.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
struct Vmcall {
    control: Control,
    rdx: Register,
    r8: Register,
    privilege: Privilege,
    /// What the root writes to the start of the frame that RDX names, if it's the root's RAM,
    /// before the call: its input page's 8-byte words, for a call that has one.
    input: Vec<u64>,
    /// A rep call's deadline passes at the check after this many, at each of its runs; or never.
    deadline: Option<u8>,
    /// The identity maps' and the IOTLB drain's failures during the call; none if `None`.
    faults: Option<Faults>,
    /// The interrupt ports' answer, if the call is an AssertVirtualInterrupt that reaches them.
    answer: Answer,
}

/// The interrupt ports' answer to an AssertVirtualInterrupt, which [`outcome`] keeps within what
/// hv-vp's scan could give for the child's VPs at the call.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq, Default)]
struct Answer {
    /// The child's `k`th VP, by index from 0, wakes if bit `k % 8` is set: so any subset of a
    /// child's first 8 VPs can wake, and so can each of its VPs.
    wake: u8,
    /// The destination names none of the child's VPs, if none of them wakes.
    empty: bool,
}

/// RCX.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Control {
    /// A call: its code; the fast flag that its form asks for, unless `flip_fast`; and a rep count
    /// and start index, if any.
    Call {
        code: Code,
        flip_fast: bool,
        reps: Option<(u16, u16)>,
    },
    /// Any control word, reserved bits included.
    Raw(u64),
}

impl Control {
    fn value(self) -> u64 {
        match self {
            Control::Call {
                code,
                flip_fast,
                reps,
            } => {
                let code = code.value();
                let fast = matches!(form(code), Some(Form::Fast)) != flip_fast;
                let fast = if fast { Word::FAST } else { 0 };
                let (count, start) = reps.unwrap_or((0, 0));
                let count = u64::from(count & Word::MAX_REPS) << Word::REP_COUNT_SHIFT;
                let start = u64::from(start & Word::MAX_REPS) << Word::REP_START_SHIFT;
                u64::from(code) | fast | count | start
            }
            Control::Raw(rcx) => rcx,
        }
    }
}

/// A call code.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Code {
    /// Call `number % 7 + 1` of class `class % 6`: hv's call codes (docs/abi.md, "Calls"), and
    /// the first few past each class's last.
    Class {
        class: u8,
        number: u8,
    },
    Any(u16),
}

impl Code {
    fn value(self) -> u16 {
        match self {
            Code::Class { class, number } => {
                (u16::from(class % 6) << 8) | u16::from(number % 7 + 1)
            }
            Code::Any(code) => code,
        }
    }
}

/// RDX or R8: a page's address, or a fast call's input.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Register {
    /// The address of a frame's page.
    Page(Frame),
    /// A partition's or a VP's identifier.
    Small(u8),
    Any(u64),
}

impl Register {
    fn value(self) -> u64 {
        match self {
            Register::Page(frame) => frame.value().wrapping_mul(PAGE_SIZE as u64),
            Register::Small(value) => u64::from(value),
            Register::Any(value) => value,
        }
    }
}

/// The CPL that the root calls from.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Privilege {
    Kernel,
    /// CPL 1, 2, or 3.
    Above(u8),
}

impl Privilege {
    fn ss_attributes(self) -> u16 {
        let cpl = match self {
            Privilege::Kernel => 0,
            Privilege::Above(n) => 1 + u16::from(n % 3),
        };
        KERNEL | (cpl << 5)
    }
}

/// What fails during a call: the hides and splits of the root's EPT, the hides of its IOMMU
/// domain, and the IOTLB drain that ends a rep call, which times out.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq, Default)]
struct Faults {
    ept_full: bool,
    iommu_full: bool,
    drain_times_out: bool,
}

/// What the dispatcher calls: the partition table, the root's memory, and whether hv stopped; and
/// the platform's stage, and the children that the run made stage B ones.
struct Hv {
    table: Table,
    /// The root's RAM frames that it or hv wrote to: the others hold zeroes.
    pages: BTreeMap<u64, Box<Page>>,
    /// An IOTLB drain timed out, which stops hv.
    stopped: bool,
    /// Whether the platform runs stage B partitions.
    stage_b: bool,
    /// The children whose CreatePartition set the stage B flag.
    stage_b_children: BTreeSet<u64>,
    /// The empty destinations that the interrupt ports' double counted for each child, which
    /// Stats reports: those of the answers that its setup delivery took.
    empty_destinations: BTreeMap<u64, u64>,
}

impl Hv {
    /// The root's frame `frame`, which it or hv writes to.
    fn page(&mut self, frame: u64) -> &mut Page {
        self.pages
            .entry(frame)
            .or_insert_with(|| Box::new([0; PAGE_SIZE]))
    }

    /// The root writes `words` to the start of frame `frame`, if that's its RAM.
    fn write(&mut self, frame: u64, words: &[u64]) {
        if self.table.root_ram(frame) {
            let (slots, _) = self.page(frame).as_chunks_mut::<8>();
            for (slot, word) in slots.iter_mut().zip(words) {
                *slot = word.to_le_bytes();
            }
        }
    }

    /// The `N` bytes at `offset` in frame `frame`, as the root reads them.
    fn read<const N: usize>(&self, frame: u64, offset: usize) -> [u8; N] {
        let bytes = self.pages.get(&frame).map(|page| &page[offset..offset + N]);
        bytes.map_or([0; N], |bytes| bytes.try_into().unwrap())
    }

    /// The interrupt ports' script for the AssertVirtualInterrupt with `regs`, with answer `answer`
    /// for the child's VPs at the call ([`outcome`]), if its input page, as hv copies it in, holds
    /// a valid request to a child whose CreatePartition set the stage B flag: the only requests
    /// that the table may pass the ports.
    fn virtual_interrupt(&self, regs: VmcallRegs, answer: Answer) -> Option<Script> {
        if regs.rcx as u16 != CallCode::ASSERT_VIRTUAL_INTERRUPT.0 {
            return None;
        }
        let page = self.pages.get(&(regs.rdx / PAGE_SIZE as u64));
        let (p, q) = Request::from_page(page.map_or(&[0; PAGE_SIZE], |page| &**page))?;
        if !q.valid() || !self.stage_b_children.contains(&p) {
            return None;
        }
        let pre = Ghost::assume_new();
        let vps = (0..MAX_VPS).filter(|vp| self.table.vp_counts(p, *vp, pre).is_ok());
        let (wake, empty) = outcome(vps, answer);
        Some(Script { p, q, wake, empty })
    }

    /// Records the children that the VMCALL with `regs` made, before which the table had the
    /// children `before`, as stage B ones if its flags set the stage B flag, and forgets those that
    /// it deleted.
    fn record(&mut self, regs: VmcallRegs, before: &BTreeMap<u64, u32>) {
        let after = children(&self.table);
        let flags = u64::from_le_bytes(self.read(regs.rdx / PAGE_SIZE as u64, 0));
        if flags & FLAG_APIC != 0 {
            let made = after.keys().filter(|p| !before.contains_key(p));
            self.stage_b_children.extend(made);
        }
        self.stage_b_children.retain(|p| after.contains_key(p));
        self.empty_destinations.retain(|p, _| after.contains_key(p));
    }
}

/// The interrupt ports' answer `answer` for a child whose VPs are `vps`, by index, within what
/// hv-vp's scan could give: the wake set, of some of those VPs, and whether the destination names
/// none of them, which it does for a child without VPs, and only if none wakes.
fn outcome(vps: impl Iterator<Item = u32>, answer: Answer) -> (WakeSet, bool) {
    let (mut wake, mut has_vps) = (WakeSet::default(), false);
    for (k, vp) in vps.enumerate() {
        has_vps = true;
        if answer.wake >> (k % 8) & 1 == 1 {
            wake.0[vp as usize / 8] |= 1 << (vp % 8);
        }
    }
    let empty = !has_vps || (answer.empty && wake == WakeSet::default());
    (wake, empty)
}

/// The interrupt ports' answer to child `p`'s request `q`: the VPs in `wake` wake, and the
/// destination names none of the child's VPs if `empty`.
#[derive(Clone, Copy)]
struct Script {
    p: u64,
    q: Request,
    wake: WakeSet,
    empty: bool,
}

impl Model for Hv {}

impl PartitionCalls for Hv {
    fn create_partition(
        &mut self,
        pre: Ghost<State>,
        apic: bool,
    ) -> (Result<u64, Status>, Ghost<State>) {
        PartitionCalls::create_partition(&mut self.table, pre, apic)
    }

    fn delete_partition(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        PartitionCalls::delete_partition(&mut self.table, pre, partition)
    }

    fn get_property(
        &self,
        pre: Ghost<State>,
        partition: u64,
        property: u32,
    ) -> Result<u64, Status> {
        PartitionCalls::get_property(&self.table, pre, partition, property)
    }

    fn set_property(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        property: u32,
        value: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        PartitionCalls::set_property(&mut self.table, pre, partition, property, value)
    }

    fn finalize_partition(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        PartitionCalls::finalize_partition(&mut self.table, pre, partition)
    }
}

impl MemoryCalls for Hv {
    fn begin_reps(&mut self, s: Ghost<State>) {
        MemoryCalls::begin_reps(&mut self.table, s);
    }

    /// hv-partition's handler stops the CPU for good when the drain times out; here hv stops
    /// once the call returns.
    fn end_reps(&mut self, _s: Ghost<State>) {
        if self.table.end_reps().is_err() {
            self.stopped = true;
        }
    }

    fn deposit(&mut self, pre: Ghost<State>, frame: u64) -> (Result<(), Status>, Ghost<State>) {
        MemoryCalls::deposit(&mut self.table, pre, frame)
    }

    fn withdraw(&mut self, pre: Ghost<State>) -> (Result<u64, Status>, Ghost<State>) {
        let withdrawn = MemoryCalls::withdraw(&mut self.table, pre);
        // The pool zeroes a frame that it hands back to the root.
        if let Ok(frame) = withdrawn.0 {
            self.pages.remove(&frame);
        }
        withdrawn
    }

    fn map_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        frame: u64,
        access: Access,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        MemoryCalls::map_gpa(&mut self.table, pre, partition, gfn, frame, access, large)
    }

    fn unmap_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        MemoryCalls::unmap_gpa(&mut self.table, pre, partition, gfn, large)
    }

    fn protect_gpa(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
        access: Access,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        MemoryCalls::protect_gpa(&mut self.table, pre, partition, gfn, access, large)
    }

    fn query_gpa(
        &self,
        pre: Ghost<State>,
        partition: u64,
        gfn: u64,
    ) -> Result<Option<(u64, Access)>, Status> {
        MemoryCalls::query_gpa(&self.table, pre, partition, gfn)
    }
}

impl VpCalls for Hv {
    fn vp_call(
        &mut self,
        pre: Ghost<State>,
        cpu: u32,
        regs: VmcallRegs,
        input: &Page,
        output: &mut Page,
    ) -> VpCallResult {
        VpCalls::vp_call(&mut self.table, pre, cpu, regs, input, output)
    }
}

impl DiagCalls for Hv {
    fn log_read(&self, position: u64, out: &mut Page, at: usize) -> (u64, u64, usize) {
        assert!(at <= PAGE_SIZE);
        let first = position.min(LOG.len() as u64) as usize;
        let length = (LOG.len() - first).min(PAGE_SIZE - at);
        out[at..at + length].copy_from_slice(&LOG[first..first + length]);
        ((first + length) as u64, 0, length)
    }

    fn hv_stats(&self, _pre: Ghost<State>) -> HvStats {
        HvStats::default()
    }

    fn exit_stats(&self) -> ExitStats {
        ExitStats::default()
    }

    fn frame_stats(&self, _pre: Ghost<State>) -> FrameStats {
        FrameStats::default()
    }

    fn partition_stats(&self, pre: Ghost<State>, partition: u64) -> Result<PartitionStats, Status> {
        self.table.partition_stats(pre, partition)
    }

    fn vp_stats(&self, pre: Ghost<State>, partition: u64, vp: u32) -> Result<VpStats, Status> {
        self.table.vp_stats(pre, partition, vp)
    }
}

impl RootPages for Hv {
    fn root_ram(&self, _pre: Ghost<State>, frame: u64) -> bool {
        self.table.root_ram(frame)
    }

    fn copy_in(&self, _pre: Ghost<State>, frame: u64, page: &mut Page) -> bool {
        let ram = self.table.root_ram(frame);
        if ram {
            match self.pages.get(&frame) {
                Some(contents) => page.copy_from_slice(&contents[..]),
                None => page.fill(0),
            }
        }
        ram
    }

    fn copy_out(
        &mut self,
        _pre: Ghost<State>,
        frame: u64,
        page: &Page,
        at: usize,
        len: usize,
    ) -> bool {
        assert!(at.checked_add(len).is_some_and(|end| end <= PAGE_SIZE));
        let ram = self.table.root_ram(frame);
        if ram {
            self.page(frame)[at..at + len].copy_from_slice(&page[at..at + len]);
        }
        ram
    }
}

/// A rep call's deadline, which passes at check `at + 1`, or never; once it has, it stays passed.
struct Deadline {
    at: Option<u8>,
    checks: u16,
    passed: bool,
}

impl Clock for Deadline {
    fn expired(&mut self) -> bool {
        self.checks = self.checks.saturating_add(1);
        self.passed |= self.at.is_some_and(|at| self.checks > u16::from(at));
        self.passed
    }
}

/// Runs `input`'s VMCALLs on a partition table at boot.
pub fn run(input: Input) {
    let ram = Ram::new(HIGH_RAM.end);
    let (table, handles) = boot(
        &ram,
        input.slots,
        input.capacity,
        input.boot_pool,
        input.stage_b,
    );
    let mut hv = Hv {
        table,
        pages: BTreeMap::new(),
        stopped: false,
        stage_b: input.stage_b,
        stage_b_children: BTreeSet::new(),
        empty_destinations: BTreeMap::new(),
    };
    for call in &input.calls {
        if !vmcall(&mut hv, &handles, call) {
            break;
        }
    }
    // The table goes before the memory that its pool zeroes frames through.
    drop(hv);
}

/// Runs `call` as the root does, again while it continues, and returns whether hv goes on.
fn vmcall(hv: &mut Hv, handles: &Handles, call: &Vmcall) -> bool {
    let faults = call.faults.unwrap_or_default();
    handles.ept_full.set(faults.ept_full);
    handles.iommu_full.set(faults.iommu_full);
    handles.stuck.set(faults.drain_times_out);
    let mut regs = VmcallRegs {
        rcx: call.control.value(),
        rdx: call.rdx.value(),
        r8: call.r8.value(),
        ss_attributes: call.privilege.ss_attributes(),
    };
    hv.write(regs.rdx / PAGE_SIZE as u64, &call.input);
    let before = children(&hv.table);
    loop {
        let mut clock = Deadline {
            at: call.deadline,
            checks: 0,
            passed: false,
        };
        let (mut input, mut output) = ([0; PAGE_SIZE], [0; PAGE_SIZE]);
        let scripted = hv.virtual_interrupt(regs, call.answer);
        script(scripted);
        let pre = Ghost::assume_new();
        let (ret, _, _) = handle(hv, &mut clock, pre, CPU, regs, &mut input, &mut output);
        let taken = answered();
        if hv.stopped {
            return false;
        }
        // The table refuses only a request that isn't valid, so a well-formed call with a valid
        // request to a stage B child reaches the ports.
        if scripted.is_some() && ret != Return::Ud && well_formed(hv, regs) {
            assert!(
                taken.is_some(),
                "a well-formed 0303h to a stage B child didn't reach the ports"
            );
        }
        // The double counts an empty destination of its setup delivery, not of its scan.
        if let (Some(s), Some(true)) = (scripted, taken) {
            *hv.empty_destinations.entry(s.p).or_default() += u64::from(s.empty);
        }
        let delivered = scripted.filter(|_| taken.is_some()).map(|s| s.wake);
        match check(hv, regs, ret, clock.passed, delivered, &before) {
            Some(rcx) => regs.rcx = rcx,
            None => break,
        }
    }
    hv.record(regs, &before);
    true
}

/// Gives the interrupt ports (`crate::doubles::interrupt`) their answer to child `p`'s request `q`
/// from `CPU`, whether the child is in setup or finalized, if `scripted` is `Some(Script { p, q,
/// .. })`: its wake set and empty destination. Else they have none, so that a call of either port
/// fails the run.
fn script(scripted: Option<Script>) {
    let answer = |s: Script| Outcome {
        wake: s.wake,
        empty_destination: s.empty,
    };
    NEXT.set(scripted.map(|s| (s.p as u16, s.q, Some(answer(s)))));
    SCAN.set(scripted.map(|s| Scan {
        child: s.p as u16,
        caller: CPU.into(),
        request: s.q,
        out: answer(s),
    }));
}

/// Takes back the answers that [`script`] gave, and returns whether the table took one of them,
/// and if so, whether its setup delivery did: `Some(true)`, or its finalized scan: `Some(false)`.
fn answered() -> Option<bool> {
    let (setup, scan) = (NEXT.take().is_none(), SCAN.take().is_none());
    (setup != scan).then_some(setup)
}

/// The children that `table` has, of the 15 that a run's slots can hold, each with its VPs.
fn children(table: &Table) -> BTreeMap<u64, u32> {
    let vps = |p| Some((p, table.partition_counts(p)?.vps));
    (1..16).filter_map(vps).collect()
}

/// Checks how hv returns to the root from its VMCALL with `regs`, during which the rep call's
/// deadline passed if `passed`, and the table took the interrupt ports' answer, whose wake set is
/// `delivered`, if it did, and before which the table had the children `before`; and returns the
/// control word with which the root runs it again, if the call continues.
fn check(
    hv: &Hv,
    regs: VmcallRegs,
    ret: Return,
    passed: bool,
    delivered: Option<WakeSet>,
    before: &BTreeMap<u64, u32>,
) -> Option<u64> {
    let user = (regs.ss_attributes >> 5) & 3 != 0;
    assert_eq!(ret == Return::Ud, user);
    let dispatch = u64::from(CallCode::DISPATCH_VP.0) | Word::FAST;
    assert_eq!(
        matches!(ret, Return::DispatchVp { .. }),
        !user && regs.rcx == dispatch
    );
    let code = regs.rcx as u16;
    let count = (regs.rcx >> Word::REP_COUNT_SHIFT) as u16 & Word::MAX_REPS;
    let start = (regs.rcx >> Word::REP_START_SHIFT) as u16 & Word::MAX_REPS;
    let rep = matches!(form(code), Some(Form::Rep { .. }));
    match ret {
        Return::Ud => None,
        Return::DispatchVp { partition, vp } => {
            assert_eq!((partition, vp), (regs.rdx, regs.r8));
            None
        }
        Return::Continue { rcx } => {
            let next = (rcx >> Word::REP_START_SHIFT) as u16 & Word::MAX_REPS;
            assert!(passed && rep && start < next && next < count);
            let others = !(u64::from(Word::MAX_REPS) << Word::REP_START_SHIFT);
            assert_eq!(rcx & others, regs.rcx & others);
            Some(rcx)
        }
        Return::Complete { rax, .. } => {
            let result = CallResult(rax);
            let (status, reps) = (result.status(), result.reps_completed());
            assert_eq!(CallResult::new(status, reps), Some(result));
            if rep {
                assert!(reps == start || (start < reps && reps <= count));
                assert!(status != Status::SUCCESS || reps == count);
            } else {
                assert_eq!(reps, 0);
            }
            check_status(hv, regs, code, status, delivered.is_some(), before);
            if status == Status::SUCCESS {
                check_output(hv, regs, code, delivered, before);
            }
            None
        }
    }
}

/// Checks the status `status` of a completed call with `regs` and code `code`, during which the
/// table took the interrupt ports' answer if `delivered`, and before which the table had the
/// children `before`, against what the call asked.
fn check_status(
    hv: &Hv,
    regs: VmcallRegs,
    code: u16,
    status: Status,
    delivered: bool,
    before: &BTreeMap<u64, u32>,
) {
    let input = regs.rdx / PAGE_SIZE as u64;
    let asserted = code == CallCode::ASSERT_VIRTUAL_INTERRUPT.0;
    assert_eq!(delivered, asserted && status == Status::SUCCESS);
    if asserted && status == Status::FEATURE_UNAVAILABLE {
        // A child whose CreatePartition didn't set the stage B flag.
        let p = u64::from_le_bytes(hv.read(input, 0));
        assert!(before.contains_key(&p) && !hv.stage_b_children.contains(&p));
    }
    if code == CallCode::CREATE_PARTITION.0 && well_formed(hv, regs) {
        // hv-spec's decoding refuses a flag that the platform doesn't take.
        let taken = if hv.stage_b { FLAG_APIC } else { 0 };
        if u64::from_le_bytes(hv.read(input, 0)) & !taken != 0 {
            assert_eq!(status, Status::INVALID_PARAMETER);
        }
    }
}

/// Whether the VMCALL with `regs`, of a simple call with an output page, passes the generic checks
/// (hv-spec's `generic_failure`): its control word holds the call's code alone, and its input and
/// output pages are aligned, distinct, and the root's RAM.
fn well_formed(hv: &Hv, regs: VmcallRegs) -> bool {
    let page = |gpa: u64| {
        gpa.is_multiple_of(PAGE_SIZE as u64) && hv.table.root_ram(gpa / PAGE_SIZE as u64)
    };
    regs.rcx >> 16 == 0 && regs.rdx != regs.r8 && page(regs.rdx) && page(regs.r8)
}

/// Checks the output of a successful call with `regs` and code `code`, during which the table took
/// the interrupt ports' answer, whose wake set is `delivered`, if it did, and before which the
/// table had the children `before`, against the table, the answer, and the empty destinations that
/// the double counted.
fn check_output(
    hv: &Hv,
    regs: VmcallRegs,
    code: u16,
    delivered: Option<WakeSet>,
    before: &BTreeMap<u64, u32>,
) {
    let (input, output) = (regs.rdx / PAGE_SIZE as u64, regs.r8 / PAGE_SIZE as u64);
    let value = u64::from_le_bytes(hv.read(output, 0));
    let after = children(&hv.table);
    if code == CallCode::CREATE_PARTITION.0 {
        // A child that the table didn't have before the call.
        assert!(!before.contains_key(&value) && after.contains_key(&value));
    } else if code == CallCode::GET_PARTITION_PROPERTY.0 {
        let partition = u64::from_le_bytes(hv.read(input, 0));
        let property = u32::from_le_bytes(hv.read(input, 8));
        assert_eq!(hv.table.get_property(partition, property), Ok(value));
    } else if code == CallCode::CREATE_VP.0 {
        let partition = u64::from_le_bytes(hv.read(input, 0));
        let one_more = before.get(&partition).map(|vps| vps + 1);
        assert_eq!(after.get(&partition).copied(), one_more);
    } else if code == CallCode::DELETE_VP.0 {
        // A fast call, whose RDX is the child.
        let one_more = after.get(&regs.rdx).map(|vps| vps + 1);
        assert_eq!(one_more, before.get(&regs.rdx).copied());
    } else if code == CallCode::ASSERT_VIRTUAL_INTERRUPT.0 {
        assert_eq!(Some(WakeSet(hv.read(output, 0))), delivered);
    } else if code == CallCode::STATS.0 {
        let partition = u64::from_le_bytes(hv.read(input, 0));
        let scope = u32::from_le_bytes(hv.read(input, 12));
        if scope == StatsScope::PARTITION.0 && before.contains_key(&partition) {
            let counted = hv.empty_destinations.get(&partition).copied();
            assert_eq!(
                u64::from_le_bytes(hv.read(output, 24)),
                counted.unwrap_or(0)
            );
        }
    }
}
