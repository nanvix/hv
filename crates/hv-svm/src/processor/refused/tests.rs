// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::string::ToString;

use hv_guest::fetch::Fetched;
use hv_hwspec::svm::exit::VMEXIT_MSR;

use super::{Cause, Refusal, Refused};

/// A refused exit of 64-bit code at CS:RIP 10h:FFFF_FFFF_8100_1000, with `bytes` fetched at RIP.
fn refused(why: Refusal, code: u64, info1: u64, bytes: &[u8]) -> Refused {
    let mut fetched = Fetched {
        bytes: [0; 15],
        len: bytes.len(),
    };
    fetched.bytes[..bytes.len()].copy_from_slice(bytes);
    Refused {
        why,
        code,
        info1,
        info2: 0,
        events: 0,
        stepped: false,
        cs: 0x10,
        rip: 0xffff_ffff_8100_1000,
        long: true,
        big: false,
        rip_after: 0xffff_ffff_8100_1000,
        rflags: 0x46,
        rax: 0xffff_ffff_0000_08fd,
        rcx: 0x830,
        rdx: 0x3,
        cr0: 0x8005_0033,
        cr3: 0x10_2000,
        cr4: 0x3506f0,
        efer: 0xd01,
        asked: true,
        fetched,
    }
}

#[test]
fn an_msr_exits_lines_name_the_access_and_what_the_bytes_at_rip_decode_to() {
    // A WRMSR with a DS prefix, as Linux's `wrmsrns` pads it, then a NOP.
    let r = refused(Refusal::Route, VMEXIT_MSR, 1, &[0x3e, 0x0f, 0x30, 0x90]);
    assert_eq!(
        r.to_string(),
        "unsupported exit 0x7c, EXITINFO1 0x1, EXITINFO2 0x0, EXITINTINFO 0x0, at CS:RIP \
         0x10:0xffffffff81001000 in 64-bit code: WRMSR of MSR 0x830, EDX:EAX 0x3:0x8fd"
    );
    assert_eq!(
        Cause(r).to_string(),
        "the run gave up: the exit pipeline refused the exit; 4 bytes at RIP 3e 0f 30 90, which \
         decode to WRMSR (3 bytes); RFLAGS 0x46, CR0 0x80050033, CR3 0x102000, CR4 0x3506f0, EFER \
         0xd01"
    );
    // An RDMSR that the pipeline completed, which moved RIP past it, before the checks refused the
    // state.
    let read = Refused {
        rip_after: 0xffff_ffff_8100_1002,
        ..refused(Refusal::Checks, VMEXIT_MSR, 0, &[0x0f, 0x32])
    };
    assert!(read.to_string().ends_with(": RDMSR of MSR 0x830"));
    assert!(Cause(read).to_string().starts_with(
        "the run gave up: the state after the exit fails the entry checks, which moved RIP to \
         0xffffffff81001002; 2 bytes"
    ));
}

#[test]
fn the_lines_of_another_exit_give_its_registers_and_a_fetch_that_found_nothing() {
    // An exit code that the backend doesn't know, which the pipeline reports as unsupported.
    let r = Refused {
        stepped: true,
        long: false,
        big: true,
        ..refused(Refusal::Reported, 0x500, 0, &[])
    };
    assert_eq!(
        r.to_string(),
        "unsupported exit 0x500, EXITINFO1 0x0, EXITINFO2 0x0, EXITINTINFO 0x0, at CS:RIP \
         0x10:0xffffffff81001000 in 32-bit code, RAX 0xffffffff000008fd, RCX 0x830, RDX 0x3"
    );
    assert_eq!(
        Cause(r).to_string(),
        "the exit pipeline reported the exit as unsupported, after a step; 0 bytes at RIP, which \
         decode to no instruction; RFLAGS 0x46, CR0 0x80050033, CR3 0x102000, CR4 0x3506f0, EFER \
         0xd01"
    );
}
