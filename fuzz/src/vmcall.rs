// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `vmcall` target: the root's VMCALLs as hv's dispatcher runs them (hv-hypercall's
//! `vmcall::handle`), from the registers and input pages that the root chooses, over
//! hv-partition's partition table on the port doubles, set up as `hypercalls` sets it up.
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
//! - a successful CreatePartition had no stage B flag, which the harness's platform doesn't take;
//! - a successful CreateVp adds a VP to its child, and a successful DeleteVp removes one.
//!
//! An IOTLB drain that times out ends the run, as it stops hv.

use std::collections::BTreeMap;

use arbitrary::Arbitrary;
use hv_abi_verus::diag::{ExitStats, FrameStats, HvStats, PartitionStats, VpStats};
use hv_abi_verus::hypercall::{CallCode, CallResult, Control as Word, PAGE_SIZE, Status};
use hv_abi_verus::memory::Access;
use hv_hypercall::control::{Form, form};
use hv_hypercall::handler::{
    DiagCalls, MemoryCalls, Model, PartitionCalls, RootPages, VpCallResult, VpCalls,
};
use hv_hypercall::page::Page;
use hv_hypercall::rep::Clock;
use hv_hypercall::vmcall::{Return, VmcallRegs, handle};
use hv_spec::state::State;
use vstd::prelude::Ghost;

use crate::partitions::{Frame, HIGH_RAM, Handles, Table, boot};
use crate::ports::Ram;

mod seeds;
#[cfg(test)]
mod tests;

pub use seeds::seeds;

/// SS's attributes for a ring 0 data segment; the DPL, which is the CPL, is in bits 6:5.
const KERNEL: u16 = 0x93;

/// hv's log, which the diagnostics calls read: the ring has kept every byte.
const LOG: &[u8] = b"hv: the log that the vmcall target reads\n";

/// A run: the table's setup at boot, as `hypercalls` takes it, and the root's VMCALLs.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Input {
    slots: u8,
    capacity: u8,
    boot_pool: u8,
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

/// What the dispatcher calls: the partition table, the root's memory, and whether hv stopped.
struct Hv {
    table: Table,
    /// The root's RAM frames that it or hv wrote to: the others hold zeroes.
    pages: BTreeMap<u64, Box<Page>>,
    /// An IOTLB drain timed out, which stops hv.
    stopped: bool,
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

    fn hv_stats(&self) -> HvStats {
        HvStats::default()
    }

    fn exit_stats(&self) -> ExitStats {
        ExitStats::default()
    }

    fn frame_stats(&self) -> FrameStats {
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
    let (table, handles) = boot(&ram, input.slots, input.capacity, input.boot_pool);
    let mut hv = Hv {
        table,
        pages: BTreeMap::new(),
        stopped: false,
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
        let pre = Ghost::assume_new();
        let (ret, _, _) = handle(hv, &mut clock, pre, 0, regs, &mut input, &mut output);
        if hv.stopped {
            return false;
        }
        match check(hv, regs, ret, clock.passed, &before) {
            Some(rcx) => regs.rcx = rcx,
            None => return true,
        }
    }
}

/// The children that `table` has, of the 15 that a run's slots can hold, each with its VPs.
fn children(table: &Table) -> BTreeMap<u64, u32> {
    let vps = |p| Some((p, table.partition_counts(p)?.vps));
    (1..16).filter_map(vps).collect()
}

/// Checks how hv returns to the root from its VMCALL with `regs`, during which the rep call's
/// deadline passed if `passed`, and before which the table had the children `before`; and returns
/// the control word with which the root runs it again, if the call continues.
fn check(
    hv: &Hv,
    regs: VmcallRegs,
    ret: Return,
    passed: bool,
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
            if status == Status::SUCCESS {
                check_output(hv, regs, code, before);
            }
            None
        }
    }
}

/// Checks the output of a successful call with `regs` and code `code`, before which the table had
/// the children `before`, against the table.
fn check_output(hv: &Hv, regs: VmcallRegs, code: u16, before: &BTreeMap<u64, u32>) {
    let (input, output) = (regs.rdx / PAGE_SIZE as u64, regs.r8 / PAGE_SIZE as u64);
    let value = u64::from_le_bytes(hv.read(output, 0));
    let after = children(&hv.table);
    if code == CallCode::CREATE_PARTITION.0 {
        // A child that the table didn't have before the call, without the stage B flag, which the
        // harness's platform, unlike hv's, doesn't take.
        assert_eq!(u64::from_le_bytes(hv.read(input, 0)), 0);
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
    }
}
