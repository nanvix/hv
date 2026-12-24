// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::diag::{
    EXIT_OTHER, EXIT_REASONS, ExitCounts, ExitStats, FrameStats, HvStats, PartitionStats, VpStats,
};
use hv_abi_verus::hypercall::{CallCode as C, Control, PAGE_SIZE, Status};
use hv_abi_verus::memory::{Access, GpaPagesHeader};
use hv_spec::state::State;
use vstd::prelude::Ghost;

use super::{Return, VmcallRegs, handle};
use crate::handler::{
    DiagCalls, MemoryCalls, Model, PartitionCalls, RootPages, VpCallResult, VpCalls,
};
use crate::page::{Page, read_u64};
use crate::rep::Clock;

/// The root's RAM is frames 1 to `RAM - 1`: frame 0 and the frames from `RAM` on aren't root RAM.
const RAM: u64 = 8;
const P: u64 = PAGE_SIZE as u64;
/// SS's attributes for ring 0 and ring 3 data segments.
const KERNEL: u16 = 0x93;
const USER: u16 = 0xf3;
/// The only child, and hv's log.
const CHILD: u64 = 7;
const LOG: &[u8] = b"hv: hello";
/// The bytes of XSAVE state that a VP's GetVpState needs.
const STATE_SIZE: u64 = 0x1040;

/// hv's components and the root's RAM, recording the calls that reach the components and the
/// guest pages or frames of the reps that run. The rep that names `fail` fails. The platform runs
/// stage B partitions if `stage_b`, and `apic` is the stage B flag of the last CreatePartition that
/// reached the components.
struct Hv {
    ram: [Page; RAM as usize],
    calls: [u16; 8],
    ncalls: usize,
    reps: [u64; 8],
    nreps: usize,
    fail: Option<u64>,
    begun: usize,
    ended: usize,
    large: usize,
    stage_b: bool,
    apic: Option<bool>,
}

impl Hv {
    fn new() -> Self {
        Hv {
            ram: [[0; PAGE_SIZE]; RAM as usize],
            calls: [0; 8],
            ncalls: 0,
            reps: [0; 8],
            nreps: 0,
            fail: None,
            begun: 0,
            ended: 0,
            large: 0,
            stage_b: false,
            apic: None,
        }
    }

    fn call(&mut self, code: C) {
        self.calls[self.ncalls] = code.0;
        self.ncalls += 1;
    }

    fn calls(&self) -> &[u16] {
        &self.calls[..self.ncalls]
    }

    fn rep(&mut self, page: u64, pre: Ghost<State>) -> (Result<(), Status>, Ghost<State>) {
        assert!(
            self.begun > self.ended,
            "a rep outside begin_reps and end_reps"
        );
        if self.fail == Some(page) {
            return (Err(Status::ACCESS_DENIED), pre);
        }
        self.reps[self.nreps] = page;
        self.nreps += 1;
        (Ok(()), pre)
    }

    fn reps(&self) -> &[u64] {
        &self.reps[..self.nreps]
    }

    /// Writes `values`, 8 bytes each, at the start of frame `frame`.
    fn write(&mut self, frame: u64, values: &[u64]) {
        for (i, v) in values.iter().enumerate() {
            self.ram[frame as usize][8 * i..8 * i + 8].copy_from_slice(&v.to_le_bytes());
        }
    }
}

fn root_ram(frame: u64) -> bool {
    (1..RAM).contains(&frame)
}

impl Model for Hv {}

impl PartitionCalls for Hv {
    fn create_partition(
        &mut self,
        pre: Ghost<State>,
        apic: bool,
    ) -> (Result<u64, Status>, Ghost<State>) {
        self.call(C::CREATE_PARTITION);
        self.apic = Some(apic);
        if apic && !self.stage_b {
            return (Err(Status::INVALID_PARAMETER), pre);
        }
        (Ok(CHILD), pre)
    }

    fn delete_partition(
        &mut self,
        pre: Ghost<State>,
        partition: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.call(C::DELETE_PARTITION);
        match partition {
            CHILD => (Ok(()), pre),
            _ => (Err(Status::INVALID_PARTITION_ID), pre),
        }
    }

    fn get_property(&self, _pre: Ghost<State>, _partition: u64, _prop: u32) -> Result<u64, Status> {
        Ok(0x1234)
    }

    fn set_property(
        &mut self,
        pre: Ghost<State>,
        _partition: u64,
        _prop: u32,
        _value: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.call(C::SET_PARTITION_PROPERTY);
        (Ok(()), pre)
    }

    fn finalize_partition(
        &mut self,
        pre: Ghost<State>,
        _partition: u64,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.call(C::FINALIZE_PARTITION);
        (Ok(()), pre)
    }
}

impl MemoryCalls for Hv {
    fn begin_reps(&mut self, _s: Ghost<State>) {
        self.begun += 1;
    }

    fn end_reps(&mut self, _s: Ghost<State>) {
        self.ended += 1;
    }

    fn deposit(&mut self, pre: Ghost<State>, frame: u64) -> (Result<(), Status>, Ghost<State>) {
        self.rep(frame, pre)
    }

    fn withdraw(&mut self, pre: Ghost<State>) -> (Result<u64, Status>, Ghost<State>) {
        let frame = 0x100 + self.nreps as u64;
        let (r, post) = self.rep(frame, pre);
        (r.map(|()| frame), post)
    }

    fn map_gpa(
        &mut self,
        pre: Ghost<State>,
        _partition: u64,
        gfn: u64,
        _frame: u64,
        _access: Access,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.large += large as usize;
        self.rep(gfn, pre)
    }

    fn unmap_gpa(
        &mut self,
        pre: Ghost<State>,
        _partition: u64,
        gfn: u64,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.large += large as usize;
        self.rep(gfn, pre)
    }

    fn protect_gpa(
        &mut self,
        pre: Ghost<State>,
        _partition: u64,
        gfn: u64,
        _access: Access,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.large += large as usize;
        self.rep(gfn, pre)
    }

    fn query_gpa(
        &self,
        _pre: Ghost<State>,
        _partition: u64,
        gfn: u64,
    ) -> Result<Option<(u64, Access)>, Status> {
        Ok(Some((gfn + 0x1000, Access::READ)))
    }
}

impl VpCalls for Hv {
    fn vp_call(
        &mut self,
        pre: Ghost<State>,
        _cpu: u32,
        regs: VmcallRegs,
        _input: &Page,
        output: &mut Page,
    ) -> VpCallResult {
        let code = C(regs.rcx as u16);
        self.call(code);
        // GetVpState's pages are too few: it fails, and writes the size that they need.
        if code == C::GET_VP_STATE {
            output[..8].copy_from_slice(&STATE_SIZE.to_le_bytes());
            return (
                Status::INSUFFICIENT_BUFFER,
                8,
                pre,
                Ghost::assume_new(),
                pre,
                pre,
                Ghost::assume_new(),
            );
        }
        (
            Status::SUCCESS,
            0,
            pre,
            Ghost::assume_new(),
            pre,
            pre,
            Ghost::assume_new(),
        )
    }
}

impl DiagCalls for Hv {
    fn log_read(&self, position: u64, out: &mut Page, at: usize) -> (u64, u64, usize) {
        let first = position.min(LOG.len() as u64) as usize;
        let length = (LOG.len() - first).min(PAGE_SIZE - at);
        out[at..at + length].copy_from_slice(&LOG[first..first + length]);
        ((first + length) as u64, 0, length)
    }

    fn hv_stats(&self, _pre: Ghost<State>) -> HvStats {
        HvStats {
            partitions: 1,
            pool_frames: 2,
            pool_free: 3,
            log_bytes: LOG.len() as u64,
        }
    }

    fn exit_stats(&self) -> ExitStats {
        let mut stats = ExitStats::default();
        stats.reasons[10] = ExitCounts {
            root: 3,
            children: 4,
        };
        stats.reasons[EXIT_REASONS - 1] = ExitCounts {
            root: 5,
            children: 6,
        };
        stats.other = ExitCounts {
            root: 7,
            children: 8,
        };
        stats
    }

    fn frame_stats(&self, _pre: Ghost<State>) -> FrameStats {
        FrameStats {
            frames: 13,
            hv: 1,
            root: 2,
            shared: 3,
            pool_free: 4,
            pool_used: 2,
            reserved: 1,
        }
    }

    fn partition_stats(
        &self,
        _pre: Ghost<State>,
        partition: u64,
    ) -> Result<PartitionStats, Status> {
        match partition {
            CHILD => Ok(PartitionStats {
                vps: 1,
                mapped_pages: 2,
                pool_frames: 3,
                empty_destinations: 4,
            }),
            _ => Err(Status::INVALID_PARTITION_ID),
        }
    }

    fn vp_stats(&self, _pre: Ghost<State>, _partition: u64, _vp: u32) -> Result<VpStats, Status> {
        Err(Status::INVALID_VP_INDEX)
    }
}

impl RootPages for Hv {
    fn root_ram(&self, _pre: Ghost<State>, frame: u64) -> bool {
        root_ram(frame)
    }

    fn copy_in(&self, _pre: Ghost<State>, frame: u64, page: &mut Page) -> bool {
        if root_ram(frame) {
            page.copy_from_slice(&self.ram[frame as usize]);
        }
        root_ram(frame)
    }

    fn copy_out(
        &mut self,
        _pre: Ghost<State>,
        frame: u64,
        page: &Page,
        at: usize,
        len: usize,
    ) -> bool {
        if root_ram(frame) {
            self.ram[frame as usize][at..at + len].copy_from_slice(&page[at..at + len]);
        }
        root_ram(frame)
    }
}

/// A deadline that passes at the `at`th check.
struct Deadline {
    at: usize,
    checks: usize,
}

impl Clock for Deadline {
    fn expired(&mut self) -> bool {
        self.checks += 1;
        self.checks >= self.at
    }
}

fn never() -> Deadline {
    Deadline {
        at: usize::MAX,
        checks: 0,
    }
}

fn rep(code: C, count: u16, start: u16) -> u64 {
    code.0 as u64 | (count as u64) << 32 | (start as u64) << 48
}

/// The root's VMCALL from ring 0, with hv's page buffers filled with garbage.
fn vmcall(hv: &mut Hv, clock: &mut Deadline, rcx: u64, rdx: u64, r8: u64) -> Return {
    let regs = VmcallRegs {
        rcx,
        rdx,
        r8,
        ss_attributes: KERNEL,
    };
    let (mut input, mut output) = ([0xcc; PAGE_SIZE], [0xdd; PAGE_SIZE]);
    handle(
        hv,
        clock,
        Ghost::assume_new(),
        0,
        regs,
        &mut input,
        &mut output,
    )
    .0
}

fn completes(status: Status, reps: u16) -> Return {
    Return::Complete {
        rax: status.0 as u64 | (reps as u64) << 32,
        fast_out: None,
    }
}

#[test]
fn raises_ud_outside_ring_0() {
    let mut hv = Hv::new();
    for ss_attributes in [USER, 0xb3, 0xd3] {
        let regs = VmcallRegs {
            rcx: C::CREATE_PARTITION.0 as u64,
            rdx: P,
            r8: 2 * P,
            ss_attributes,
        };
        let (mut input, mut output) = ([0; PAGE_SIZE], [0; PAGE_SIZE]);
        let r = handle(
            &mut hv,
            &mut never(),
            Ghost::assume_new(),
            0,
            regs,
            &mut input,
            &mut output,
        );
        assert_eq!(r.0, Return::Ud);
    }
    assert!(hv.calls().is_empty());
}

#[test]
fn completes_malformed_vmcalls_with_their_status() {
    let mut hv = Hv::new();
    let create = C::CREATE_PARTITION.0 as u64;
    let cases = [
        (
            create | 1 << 17,
            P,
            2 * P,
            completes(Status::INVALID_HYPERCALL_INPUT, 0),
        ),
        (
            0x0107,
            P,
            2 * P,
            completes(Status::INVALID_HYPERCALL_CODE, 0),
        ),
        (
            rep(C::MAP_GPA_PAGES, 3, 3),
            P,
            0,
            completes(Status::INVALID_HYPERCALL_INPUT, 3),
        ),
        (
            C::STATS.0 as u64,
            P + 8,
            2 * P,
            completes(Status::INVALID_ALIGNMENT, 0),
        ),
        (
            C::GET_VP_STATE.0 as u64,
            P,
            P,
            completes(Status::INVALID_PARAMETER, 0),
        ),
        // Frame 0 and the frames from RAM on aren't root RAM: the input page, then the output.
        (create, 0, 2 * P, completes(Status::ACCESS_DENIED, 0)),
        (create, P, RAM * P, completes(Status::ACCESS_DENIED, 0)),
        (
            rep(C::QUERY_GPA_PAGES, 2, 1),
            P,
            RAM * P,
            completes(Status::ACCESS_DENIED, 1),
        ),
    ];
    for (rcx, rdx, r8, ret) in cases {
        assert_eq!(
            vmcall(&mut hv, &mut never(), rcx, rdx, r8),
            ret,
            "RCX {rcx:#x}"
        );
    }
    assert!(hv.calls().is_empty());
    assert_eq!(hv.begun, 0);
}

#[test]
fn hands_dispatch_vp_to_the_world_switch() {
    let mut hv = Hv::new();
    let dispatch = Control::fast(C::DISPATCH_VP).0;
    let r = vmcall(&mut hv, &mut never(), dispatch, CHILD, 3);
    assert_eq!(
        r,
        Return::DispatchVp {
            partition: CHILD,
            vp: 3
        }
    );
    assert!(hv.calls().is_empty());
}

#[test]
fn acts_on_the_input_page_and_writes_the_output_page() {
    let mut hv = Hv::new();
    hv.ram[2] = [0xaa; PAGE_SIZE];
    let create = C::CREATE_PARTITION.0 as u64;
    assert_eq!(
        vmcall(&mut hv, &mut never(), create, P, 2 * P),
        completes(Status::SUCCESS, 0)
    );
    assert_eq!(read_u64(&hv.ram[2], 0), CHILD);
    assert!(hv.ram[2][8..].iter().all(|&b| b == 0xaa));
    // A reserved flag set in the input page fails before any component, and writes nothing.
    hv.ram[1][0] = 2;
    hv.ram[2] = [0xaa; PAGE_SIZE];
    let r = vmcall(&mut hv, &mut never(), create, P, 2 * P);
    assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
    assert_eq!(hv.ram[2], [0xaa; PAGE_SIZE]);
    // The fast partition calls take the partition in RDX.
    let delete = Control::fast(C::DELETE_PARTITION).0;
    let r = vmcall(&mut hv, &mut never(), delete, CHILD + 1, 0);
    assert_eq!(r, completes(Status::INVALID_PARTITION_ID, 0));
    assert_eq!(hv.calls(), [C::CREATE_PARTITION.0, C::DELETE_PARTITION.0]);
}

#[test]
fn hands_createpartitions_stage_b_flag_to_the_components() {
    let create = C::CREATE_PARTITION.0 as u64;
    for stage_b in [false, true] {
        let mut hv = Hv::new();
        hv.stage_b = stage_b;
        hv.ram[2] = [0xaa; PAGE_SIZE];
        assert_eq!(
            vmcall(&mut hv, &mut never(), create, P, 2 * P),
            completes(Status::SUCCESS, 0)
        );
        assert_eq!(hv.apic, Some(false));
        // The flag reaches the components, which take it only on a platform with stage B.
        hv.ram[1][0] = 1;
        hv.ram[2] = [0xaa; PAGE_SIZE];
        let r = vmcall(&mut hv, &mut never(), create, P, 2 * P);
        assert_eq!(hv.apic, Some(true));
        if stage_b {
            assert_eq!(r, completes(Status::SUCCESS, 0));
            assert_eq!(read_u64(&hv.ram[2], 0), CHILD);
        } else {
            assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
            assert_eq!(hv.ram[2], [0xaa; PAGE_SIZE]);
        }
        // With a reserved bit too, the call fails before any component.
        hv.ram[1][0] = 3;
        hv.apic = None;
        let r = vmcall(&mut hv, &mut never(), create, P, 2 * P);
        assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
        assert_eq!(hv.apic, None);
        assert_eq!(hv.calls(), [C::CREATE_PARTITION.0; 2]);
    }
}

#[test]
fn continues_a_rep_call_until_its_reps_are_done() {
    let mut hv = Hv::new();
    hv.write(1, &[CHILD, 0x40, 0]);
    // The deadline has passed at every check: each execution runs one rep.
    let mut late = Deadline { at: 0, checks: 0 };
    let mut rcx = rep(C::UNMAP_GPA_PAGES, 4, 0);
    for start in 1..4 {
        let r = vmcall(&mut hv, &mut late, rcx, P, 0);
        assert_eq!(
            r,
            Return::Continue {
                rcx: rep(C::UNMAP_GPA_PAGES, 4, start)
            }
        );
        rcx = rep(C::UNMAP_GPA_PAGES, 4, start);
    }
    assert_eq!(
        vmcall(&mut hv, &mut late, rcx, P, 0),
        completes(Status::SUCCESS, 4)
    );
    assert_eq!(hv.reps(), [0x40, 0x41, 0x42, 0x43]);
    assert_eq!((hv.begun, hv.ended), (4, 4));
}

#[test]
fn reports_the_reps_done_before_one_fails() {
    let mut hv = Hv::new();
    hv.write(
        1,
        &[CHILD, 0x40, Access::READ.0, 0x1040, 0x1041, 0x1042, 0x1043],
    );
    hv.fail = Some(0x42);
    let r = vmcall(&mut hv, &mut never(), rep(C::MAP_GPA_PAGES, 4, 0), P, 0);
    assert_eq!(r, completes(Status::ACCESS_DENIED, 2));
    assert_eq!(hv.reps(), [0x40, 0x41]);
    // Reserved rights bits make the header invalid: no rep runs.
    hv.write(1, &[CHILD, 0x40, 1 << 3]);
    let r = vmcall(&mut hv, &mut never(), rep(C::MAP_GPA_PAGES, 4, 1), P, 0);
    assert_eq!(r, completes(Status::INVALID_PARAMETER, 1));
    assert_eq!((hv.nreps, hv.begun), (2, 1));
}

#[test]
fn writes_the_elements_of_the_reps_done() {
    let mut hv = Hv::new();
    hv.write(1, &[CHILD, 0x10, 0]);
    hv.ram[3] = [0xee; PAGE_SIZE];
    let r = vmcall(
        &mut hv,
        &mut never(),
        rep(C::QUERY_GPA_PAGES, 3, 1),
        P,
        3 * P,
    );
    assert_eq!(r, completes(Status::SUCCESS, 3));
    assert_eq!(read_u64(&hv.ram[3], 8), 0x1011 << 12 | 1);
    assert_eq!(read_u64(&hv.ram[3], 16), 0x1012 << 12 | 1);
    assert!(
        hv.ram[3][..8]
            .iter()
            .chain(&hv.ram[3][24..])
            .all(|&b| b == 0xee)
    );
}

#[test]
fn reads_the_log_and_the_counters() {
    let mut hv = Hv::new();
    hv.write(1, &[3]);
    let r = vmcall(&mut hv, &mut never(), C::LOG_READ.0 as u64, P, 2 * P);
    assert_eq!(r, completes(Status::SUCCESS, 0));
    let out = &hv.ram[2];
    assert_eq!(
        (read_u64(out, 0), read_u64(out, 8), read_u64(out, 16)),
        (9, 0, 6)
    );
    assert_eq!(&out[24..30], b" hello");
    let stats = C::STATS.0 as u64;
    hv.write(1, &[0, 0]);
    assert_eq!(
        vmcall(&mut hv, &mut never(), stats, P, 2 * P),
        completes(Status::SUCCESS, 0)
    );
    assert_eq!(read_u64(&hv.ram[2], 24), LOG.len() as u64);
    // The child's three original words keep their offsets; the fourth counts empty destinations.
    hv.ram[2] = [0xee; PAGE_SIZE];
    hv.write(1, &[CHILD, 1 << 32]);
    assert_eq!(
        vmcall(&mut hv, &mut never(), stats, P, 2 * P),
        completes(Status::SUCCESS, 0)
    );
    let out = &hv.ram[2];
    assert_eq!(core::array::from_fn(|i| read_u64(out, i * 8)), [1, 2, 3, 4]);
    assert!(out[32..].iter().all(|&b| b == 0xee));
    hv.write(1, &[CHILD + 1, 1 << 32]);
    let r = vmcall(&mut hv, &mut never(), stats, P, 2 * P);
    assert_eq!(r, completes(Status::INVALID_PARTITION_ID, 0));
    hv.write(1, &[0, 5 << 32]);
    let r = vmcall(&mut hv, &mut never(), stats, P, 2 * P);
    assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
}

#[test]
fn reads_the_exits_and_the_frame_census() {
    let mut hv = Hv::new();
    let stats = C::STATS.0 as u64;
    hv.ram[2] = [0xee; PAGE_SIZE];
    hv.write(1, &[0, 3 << 32]);
    assert_eq!(
        vmcall(&mut hv, &mut never(), stats, P, 2 * P),
        completes(Status::SUCCESS, 0)
    );
    let out = &hv.ram[2];
    let counts = |reason: usize| (read_u64(out, 16 * reason), read_u64(out, 16 * reason + 8));
    assert_eq!(counts(10), (3, 4));
    assert_eq!(counts(EXIT_REASONS - 1), (5, 6));
    assert_eq!(counts(EXIT_OTHER), (7, 8));
    assert_eq!(counts(11), (0, 0));
    assert!(out[16 * (EXIT_OTHER + 1)..].iter().all(|&b| b == 0xee));
    hv.ram[2] = [0xee; PAGE_SIZE];
    hv.write(1, &[0, 4 << 32]);
    assert_eq!(
        vmcall(&mut hv, &mut never(), stats, P, 2 * P),
        completes(Status::SUCCESS, 0)
    );
    let out = &hv.ram[2];
    let census: [u64; 7] = core::array::from_fn(|k| read_u64(out, 8 * k));
    assert_eq!(census, [13, 1, 2, 3, 4, 2, 1]);
    assert!(out[56..].iter().all(|&b| b == 0xee));
    // Both are hv-wide: a partition or a VP index makes the input invalid.
    for words in [
        [CHILD, 3 << 32],
        [0, 3 << 32 | 1],
        [CHILD, 4 << 32],
        [0, 4 << 32 | 1],
    ] {
        hv.write(1, &words);
        let r = vmcall(&mut hv, &mut never(), stats, P, 2 * P);
        assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
    }
}

#[test]
fn hands_the_vp_calls_to_their_component() {
    let mut hv = Hv::new();
    let create = C::CREATE_VP.0 as u64;
    assert_eq!(
        vmcall(&mut hv, &mut never(), create, P, 0),
        completes(Status::SUCCESS, 0)
    );
    let delete = Control::fast(C::DELETE_VP).0;
    assert_eq!(
        vmcall(&mut hv, &mut never(), delete, CHILD, 0),
        completes(Status::SUCCESS, 0)
    );
    assert_eq!(hv.calls(), [C::CREATE_VP.0, C::DELETE_VP.0]);
}

#[test]
fn copies_what_a_failed_vp_call_writes() {
    let mut hv = Hv::new();
    let get_state = C::GET_VP_STATE.0 as u64;
    assert_eq!(
        vmcall(&mut hv, &mut never(), get_state, P, 2 * P),
        completes(Status::INSUFFICIENT_BUFFER, 0)
    );
    assert_eq!(read_u64(&hv.ram[2], 0), STATE_SIZE);
}

#[test]
fn runs_large_page_reps() {
    let mut hv = Hv::new();
    hv.write(1, &[CHILD, 0x200, GpaPagesHeader::LARGE_PAGE]);
    let r = vmcall(&mut hv, &mut never(), rep(C::UNMAP_GPA_PAGES, 2, 0), P, 0);
    assert_eq!(r, completes(Status::SUCCESS, 2));
    assert_eq!((hv.reps(), hv.large), (&[0x200, 0x400][..], 2));
    // A query takes no flags, and an unmap no rights.
    let r = vmcall(
        &mut hv,
        &mut never(),
        rep(C::QUERY_GPA_PAGES, 1, 0),
        P,
        2 * P,
    );
    assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
    hv.write(
        1,
        &[CHILD, 0x200, GpaPagesHeader::LARGE_PAGE | Access::READ.0],
    );
    let r = vmcall(&mut hv, &mut never(), rep(C::UNMAP_GPA_PAGES, 2, 0), P, 0);
    assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
    // Large pages past the guest pages of 64-bit addresses.
    hv.write(1, &[CHILD, (1 << 52) - 512, GpaPagesHeader::LARGE_PAGE]);
    let r = vmcall(&mut hv, &mut never(), rep(C::UNMAP_GPA_PAGES, 2, 0), P, 0);
    assert_eq!(r, completes(Status::INVALID_PARAMETER, 0));
    assert_eq!(hv.nreps, 2);
}
