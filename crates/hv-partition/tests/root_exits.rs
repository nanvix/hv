// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's exits that hv emulates, beside its CPUID, MSR, and I/O policies.

use hv_partition::root::exits::{Effect, Exit, decide, xsetbv};

/// x87, SSE, AVX, AVX-512, PKRU, and AMX: the XCR0 states that the root's view keeps on a CPU
/// with all of them.
const SUPPORTED: u64 = 0x6_02e7;

#[test]
fn xsetbv_loads_valid_xcr0s() {
    for xcr0 in [0x1, 0x3, 0x7, 0x2e7, 0x6_02e7] {
        assert_eq!(
            xsetbv(0, xcr0, SUPPORTED),
            Effect::SetXcr0(xcr0),
            "{xcr0:#x}"
        );
    }
}

/// XSETBV raises #GP for an XCR other than XCR0, a state outside the view (MPX's or APX's), no
/// x87 state, AVX without SSE, part of AVX-512 or AVX-512 without AVX, and half of AMX.
#[test]
fn xsetbv_faults_as_the_processor_would() {
    assert_eq!(xsetbv(1, 0x7, SUPPORTED), Effect::Gp);
    for xcr0 in [0x1f, 0x8_0007, 0x6, 0x5, 0x27, 0xe3, 0x2_02e7, 0x4_02e7] {
        assert_eq!(xsetbv(0, xcr0, SUPPORTED), Effect::Gp, "{xcr0:#x}");
    }
    assert_eq!(xsetbv(0, 0x2e7, 0x7), Effect::Gp);
}

#[test]
fn instructions_that_the_root_does_not_have() {
    for exit in [Exit::Getsec, Exit::Vmx, Exit::Monitor, Exit::Mwait] {
        assert_eq!(decide(exit), Effect::Ud, "{exit:?}");
    }
    assert_eq!(decide(Exit::Invd), Effect::Wbinvd);
    assert_eq!(decide(Exit::Hlt), Effect::Halt);
    assert_eq!(decide(Exit::TripleFault), Effect::Reset);
}
