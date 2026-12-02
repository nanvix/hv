// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::{PAGE_SIZE, Status};
use hv_abi_verus::memory::Access;
use hv_spec::state::State;
use vstd::prelude::Ghost;

use super::{Clock, RepCall, Reps, run};
use crate::handler::{MemoryCalls, Model};
use crate::page::{Page, read_u64};

/// hv's memory calls, recording the reps that they run: the frame or guest page of each, and how
/// many are on large pages. The rep that names `fail` fails with `status`.
struct Memory {
    seen: [u64; 16],
    runs: usize,
    large: usize,
    fail: Option<(u64, Status)>,
    begun: usize,
    ended: usize,
}

impl Memory {
    fn new(fail: Option<(u64, Status)>) -> Self {
        Memory {
            seen: [0; 16],
            runs: 0,
            large: 0,
            fail,
            begun: 0,
            ended: 0,
        }
    }

    fn rep(&mut self, page: u64) -> Result<(), Status> {
        assert!(
            self.begun > self.ended,
            "a rep outside begin_reps and end_reps"
        );
        if let Some((at, status)) = self.fail
            && at == page
        {
            return Err(status);
        }
        self.seen[self.runs] = page;
        self.runs += 1;
        Ok(())
    }

    fn seen(&self) -> &[u64] {
        &self.seen[..self.runs]
    }
}

impl Model for Memory {}

impl MemoryCalls for Memory {
    fn begin_reps(&mut self, _s: Ghost<State>) {
        self.begun += 1;
    }

    fn end_reps(&mut self, _s: Ghost<State>) {
        self.ended += 1;
    }

    fn deposit(&mut self, pre: Ghost<State>, frame: u64) -> (Result<(), Status>, Ghost<State>) {
        (self.rep(frame), pre)
    }

    fn withdraw(&mut self, pre: Ghost<State>) -> (Result<u64, Status>, Ghost<State>) {
        let frame = 0x100 + self.runs as u64;
        (self.rep(frame).map(|()| frame), pre)
    }

    fn map_gpa(
        &mut self,
        pre: Ghost<State>,
        _partition: u64,
        gfn: u64,
        frame: u64,
        _access: Access,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        assert_eq!(frame, gfn + 0x1000);
        self.large += large as usize;
        (self.rep(gfn), pre)
    }

    fn unmap_gpa(
        &mut self,
        pre: Ghost<State>,
        _partition: u64,
        gfn: u64,
        large: bool,
    ) -> (Result<(), Status>, Ghost<State>) {
        self.large += large as usize;
        (self.rep(gfn), pre)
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
        (self.rep(gfn), pre)
    }

    fn query_gpa(
        &self,
        _pre: Ghost<State>,
        _partition: u64,
        gfn: u64,
    ) -> Result<Option<(u64, Access)>, Status> {
        match self.fail {
            Some((at, status)) if at == gfn => Err(status),
            _ if gfn % 2 == 1 => Ok(None),
            _ => Ok(Some((
                gfn + 0x1000,
                Access(Access::READ.0 | Access::WRITE.0),
            ))),
        }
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

/// An input page whose elements, after a header of `header` bytes, are `elements`.
fn input(header: usize, elements: &[u64]) -> Page {
    let mut page = [0; PAGE_SIZE];
    for (i, element) in elements.iter().enumerate() {
        let at = header + 8 * i;
        page[at..at + 8].copy_from_slice(&element.to_le_bytes());
    }
    page
}

/// Runs reps `start..count` of `reps`, and returns the reps completed and the status.
fn exec(
    memory: &mut Memory,
    clock: &mut Deadline,
    reps: Reps,
    (start, count): (u16, u16),
    input: &Page,
    output: &mut Page,
) -> (u16, Option<Status>) {
    let call = RepCall { reps, count, start };
    let r = run(memory, clock, Ghost::assume_new(), call, input, output);
    (r.0, r.1)
}

#[test]
fn runs_every_rep_from_the_start_index() {
    let mut memory = Memory::new(None);
    let input = input(8, &[10, 11, 12, 13]);
    let mut output = [0x55; PAGE_SIZE];
    let r = exec(
        &mut memory,
        &mut never(),
        Reps::Deposit,
        (1, 4),
        &input,
        &mut output,
    );
    assert_eq!(r, (4, Some(Status::SUCCESS)));
    assert_eq!(memory.seen(), [11, 12, 13]);
    assert_eq!((memory.begun, memory.ended), (1, 1));
    assert_eq!(output, [0x55; PAGE_SIZE]);
}

#[test]
fn stops_at_the_first_rep_that_fails() {
    let mut memory = Memory::new(Some((7, Status::INVALID_PARAMETER)));
    let map = Reps::Map {
        partition: 1,
        first: 5,
        access: Access::READ,
        large: false,
    };
    let input = input(24, &[0x1005, 0x1006, 0x1007, 0x1008]);
    let mut output = [0; PAGE_SIZE];
    let r = exec(&mut memory, &mut never(), map, (0, 4), &input, &mut output);
    assert_eq!(r, (2, Some(Status::INVALID_PARAMETER)));
    assert_eq!(memory.seen(), [5, 6]);
    assert_eq!((memory.begun, memory.ended), (1, 1));
}

#[test]
fn writes_the_output_elements_of_the_reps_it_ran() {
    let mut memory = Memory::new(Some((13, Status::INVALID_PARTITION_ID)));
    let query = Reps::Query {
        partition: 0,
        first: 10,
    };
    let mut output = [0xee; PAGE_SIZE];
    let r = exec(
        &mut memory,
        &mut never(),
        query,
        (1, 5),
        &[0; PAGE_SIZE],
        &mut output,
    );
    assert_eq!(r, (3, Some(Status::INVALID_PARTITION_ID)));
    // Guest page 11 is unmapped, and 12 maps frame 0x100c, readable and writable.
    assert_eq!(read_u64(&output, 8), 0);
    assert_eq!(read_u64(&output, 16), 0x100c << 12 | 0b011);
    assert!(output[..8].iter().chain(&output[24..]).all(|&b| b == 0xee));
}

#[test]
fn continues_after_one_rep_once_the_deadline_passed() {
    let mut memory = Memory::new(None);
    let mut output = [0; PAGE_SIZE];
    let mut late = Deadline { at: 0, checks: 0 };
    let empty = [0; PAGE_SIZE];
    let r = exec(
        &mut memory,
        &mut late,
        Reps::Withdraw,
        (2, 6),
        &empty,
        &mut output,
    );
    assert_eq!(r, (3, None));
    assert_eq!(read_u64(&output, 16), 0x100);
    // The root executes the same VMCALL again, from the new start index.
    let r = exec(
        &mut memory,
        &mut never(),
        Reps::Withdraw,
        (r.0, 6),
        &empty,
        &mut output,
    );
    assert_eq!(r, (6, Some(Status::SUCCESS)));
    assert_eq!(memory.seen(), [0x100, 0x101, 0x102, 0x103]);
    assert!((0..4).all(|i| read_u64(&output, 16 + 8 * i) == 0x100 + i as u64));
    assert_eq!((memory.begun, memory.ended), (2, 2));
}

#[test]
fn bounds_each_execution_by_the_deadline() {
    let mut memory = Memory::new(None);
    let unmap = Reps::Unmap {
        partition: 3,
        first: 0x40,
        large: false,
    };
    let mut deadline = Deadline { at: 3, checks: 0 };
    let mut output = [0; PAGE_SIZE];
    let r = exec(
        &mut memory,
        &mut deadline,
        unmap,
        (0, 4095),
        &[0; PAGE_SIZE],
        &mut output,
    );
    assert_eq!(r, (3, None));
    assert_eq!(deadline.checks, 3);
    assert_eq!(memory.seen(), [0x40, 0x41, 0x42]);
}

#[test]
fn completes_when_the_deadline_passes_with_no_rep_left() {
    let mut memory = Memory::new(None);
    let protect = Reps::Protect {
        partition: 3,
        first: 9,
        access: Access::READ,
        large: false,
    };
    let mut deadline = Deadline { at: 1, checks: 0 };
    let mut output = [0; PAGE_SIZE];
    let r = exec(
        &mut memory,
        &mut deadline,
        protect,
        (1, 2),
        &[0; PAGE_SIZE],
        &mut output,
    );
    assert_eq!(r, (2, Some(Status::SUCCESS)));
    assert_eq!(deadline.checks, 0);
}

#[test]
fn steps_large_pages_by_their_guest_pages() {
    let mut memory = Memory::new(None);
    let unmap = Reps::Unmap {
        partition: 3,
        first: 0x400,
        large: true,
    };
    let mut output = [0; PAGE_SIZE];
    let r = exec(
        &mut memory,
        &mut never(),
        unmap,
        (1, 3),
        &[0; PAGE_SIZE],
        &mut output,
    );
    assert_eq!(r, (3, Some(Status::SUCCESS)));
    assert_eq!(memory.seen(), [0x600, 0x800]);
    assert_eq!(memory.large, 2);
}
