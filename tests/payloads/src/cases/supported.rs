// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv can virtualize for a child's CPUID (docs/abi.md, `GetSupportedCpuid`): the features
//! that hv offers children, from the bootstrap processor's CPUID, which hv records once at boot.
//! The case asks for the leaves that the offer covers, and one outside it, and checks that:
//! - the fields that identify a CPU, or that follow XCR0, are zeros: leaf 1's EAX and EBX,
//!   8000_0008h's ECX, and 0Dh's EBX in subleaf 0;
//! - a 64-bit guest's features are offered: long mode, NX, PAE, and SSE2, and, where the offer
//!   includes XSAVE, x87 and SSE state in leaf 0Dh;
//! - the features that hv doesn't switch stay hidden: XFD, and LA57 where the CPU lacks it;
//! - RDSEED is offered exactly where the root sees it, since hv hides it from both where it may
//!   return a number that isn't random (the cpuid case);
//! - a leaf outside the offer, the brand string's 8000_0002h, is zeros.

use hv_abi::hypercall::{CallCode, Control, Status};

use crate::harness::Harness;
use crate::{hypercall, x86};

/// The queries, as (leaf, subleaf).
const QUERIES: [(u32, u32); 7] = [
    (1, 0),
    (7, 0),
    (0xd, 0),
    (0xd, 1),
    (0x8000_0001, 0),
    (0x8000_0002, 0),
    (0x8000_0008, 0),
];

/// The results for the queries' leaves, by their index in [`QUERIES`].
const LEAF_1: usize = 0;
const LEAF_7: usize = 1;
const LEAF_D0: usize = 2;
const LEAF_D1: usize = 3;
const EXTENDED_1: usize = 4;
const BRAND: usize = 5;
const EXTENDED_8: usize = 6;

/// CPUID.01H:EDX's PAE and SSE2, CPUID.01H:ECX's XSAVE, CPUID.80000001H:EDX's NX and long mode,
/// CPUID.(07H,0):EBX's RDSEED and ECX's LA57, and CPUID.(0DH,1):EAX's XFD.
const PAE: u32 = 1 << 6;
const SSE2: u32 = 1 << 26;
const XSAVE: u32 = 1 << 26;
const NX: u32 = 1 << 20;
const LONG_MODE: u32 = 1 << 29;
const RDSEED: u32 = 1 << 18;
const LA57: u32 = 1 << 16;
const XFD: u32 = 1 << 4;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "GetSupportedCpuid") {
        return;
    }
    let header = QUERIES.len() as u64;
    let queries = QUERIES.map(|(leaf, subleaf)| u64::from(leaf) | (u64::from(subleaf) << 32));
    let control = Control::simple(CallCode::GET_SUPPORTED_CPUID);
    // SAFETY: GetSupportedCpuid writes only the output page.
    let regs = unsafe { hypercall::paged(control, core::iter::once(header).chain(queries)) };
    let (status, _) = hypercall::outcome(regs);
    h.check(
        "GetSupportedCpuid answers the offer's leaves",
        status == Status::SUCCESS,
    );
    if status != Status::SUCCESS {
        return;
    }
    let result = |k: usize| {
        let (low, high) = (hypercall::output(2 * k), hypercall::output(2 * k + 1));
        [
            low as u32,
            (low >> 32) as u32,
            high as u32,
            (high >> 32) as u32,
        ]
    };
    let one = result(LEAF_1);
    h.check(
        "leaf 1's EAX and EBX, the signature and the APIC ID, are zeros",
        one[0] == 0 && one[1] == 0,
    );
    h.check(
        "PAE and SSE2 are offered",
        one[3] & (PAE | SSE2) == PAE | SSE2,
    );
    let extended = result(EXTENDED_1);
    h.check(
        "NX and long mode are offered",
        extended[3] & (NX | LONG_MODE) == NX | LONG_MODE,
    );
    let d0 = result(LEAF_D0);
    // Without XSAVE, leaf 0Dh reports no state components, and the offer follows the CPU.
    let xsave = one[2] & XSAVE != 0;
    h.check(
        "0Dh.0 has x87 and SSE state where XSAVE is offered, and a zero EBX, which follows XCR0",
        (!xsave || d0[0] & 3 == 3) && d0[1] == 0,
    );
    h.check("XFD is hidden", result(LEAF_D1)[0] & XFD == 0);
    let la57 = result(LEAF_7)[2] & LA57 != 0;
    h.check(
        "LA57 is offered only where the CPU has it",
        !la57 || x86::cpuid(7, 0).ecx & LA57 != 0,
    );
    h.check(
        "RDSEED is offered where the root sees it, and only there",
        (result(LEAF_7)[1] ^ x86::cpuid(7, 0).ebx) & RDSEED == 0,
    );
    let widths = result(EXTENDED_8);
    h.check(
        "8000_0008h reports the address widths, without its ECX",
        widths[0] & 0xff >= 36 && widths[2] == 0,
    );
    h.check(
        "8000_0002h, the brand string, isn't offered",
        result(BRAND) == [0; 4],
    );
}
