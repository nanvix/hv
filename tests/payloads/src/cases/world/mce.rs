// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's CR4.MCE (docs/architecture/partitions-and-world-switch.md, "State-switch
//! obligations"). hv keeps the bit set in the CR4 that a child runs with, so that a machine check
//! that hits the child reaches hv, and the child and its VMM read what the child wrote. The VP
//! writes CR4 in real mode, and what it then reads there to port E9h:
//!
//! | The VP's instruction | What must happen |
//! |---|---|
//! | a MOV that changes MCE | an exit to hv, which completes it |
//! | the same with a reserved bit | #GP, and CR4 stays as it was |
//! | a MOV that changes only other bits | it completes, and hv's handlers see no exit |
//! | a read, after its VMM set MCE or cleared it | the VMM's value, and hv's handlers see no exit |
//!
//! hv counts the exits that its handlers see (Stats' exits scope), so the counts show which bits it
//! owns. Under SVM, every write of a child's CR4 exits, and so does a read while the child's MCE is
//! clear, but hv's backend completes all of them itself, uncounted, but for the first kind.
//!
//! That the bit stays set is what the scenarios with a machine check show.

use hv_abi::hypercall::Status;
use hv_abi::register::RegisterName;

use super::own_exits::{enter, exits_of_children};
use super::{GP_BYTE, LOW, PORT, RUN, SHARED, STACK};
use crate::child::{dispatch, register, set_register};
use crate::harness::Harness;

/// The VP's code at 0000:0780, `mov cr4, ebx; mov eax, cr4; out e9h, eax; jmp $`, and the address
/// of its read.
const CODE: (usize, [u8; 11]) = (
    0x780,
    [
        0x0f, 0x22, 0xe3, // mov cr4, ebx
        0x0f, 0x20, 0xe0, // mov eax, cr4
        0x66, 0xe7, 0xe9, // out e9h, eax
        0xeb, 0xfe, // jmp $
    ],
);
const READ: usize = CODE.0 + 3;
/// CR4's MCE, and two bits that hv doesn't own: PSE, and a reserved one.
const MCE: u64 = 1 << 6;
const PSE: u64 = 1 << 4;
const RESERVED: u64 = 1 << 15;
/// The index of the exits for control-register accesses in Stats' exits scope.
const CR_ACCESS: usize = 28;

/// Has VP 0 of `child` set, keep, and clear its CR4.MCE, in the low page, and checks what it and
/// its VMM read, and what hv saw. The VP ends in real mode, with the reset state's CR0 and CR4.
pub(super) fn run(h: &mut Harness, child: u64) {
    SHARED.write(LOW, CODE);
    let ready = enter(child, false);
    for (what, value, wrote, left, exits) in [
        ("that sets CR4.MCE completes in hv", MCE, MCE, MCE, Some(1)),
        (
            "to CR4 that leaves MCE set doesn't reach hv's handlers",
            MCE | PSE,
            MCE | PSE,
            MCE | PSE,
            Some(0),
        ),
        // AMD's processors check the value before the exit, so hv sees none there.
        (
            "that clears CR4.MCE and sets a reserved bit raises #GP, and changes nothing",
            RESERVED,
            GP_BYTE,
            MCE | PSE,
            None,
        ),
        ("that clears CR4.MCE completes in hv", 0, 0, 0, Some(1)),
    ] {
        let (read, exited) = go(child, CODE.0, value);
        let cr4 = register(child, RegisterName::CR4);
        h.check(
            format_args!(
                "a VP's MOV {what} (ready {ready}, wrote {read:x?}, its VMM reads {cr4:x?}, exits \
                 {exited:?})"
            ),
            ready
                && read == Some(wrote)
                && cr4 == Ok(left)
                && exits.is_none_or(|exits| exited == Some(exits)),
        );
    }
    for value in [MCE, 0] {
        let set = set_register(child, RegisterName::CR4, value) == Status::SUCCESS;
        let (read, exited) = go(child, READ, 0);
        h.check(
            format_args!(
                "a VP reads CR4 {value:#x} as its VMM set it, and hv's handlers see no exit (set \
                 {set}, wrote {read:x?}, exits {exited:?})"
            ),
            set && read == Some(value) && exited == Some(0),
        );
    }
}

/// Dispatches the VP at `ip` with EBX = `ebx`, and returns what it wrote to port E9h, and how many
/// of its accesses to control registers hv's handlers saw.
fn go(child: u64, ip: usize, ebx: u64) -> (Option<u64>, Option<u64>) {
    RUN.set_gp([(0, 0), (3, ebx), (4, STACK)]);
    RUN.set_rip(ip as u64);
    let before = exits_of_children(CR_ACCESS);
    let wrote = RUN.written(PORT, dispatch(child, 0));
    let after = exits_of_children(CR_ACCESS);
    let exited = after
        .zip(before)
        .map(|(after, before)| after.wrapping_sub(before));
    (wrote, exited)
}
