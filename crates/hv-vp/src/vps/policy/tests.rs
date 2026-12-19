// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// The limits of a table that reports every feature that a register check reads: AVX-512 and
/// PKRU, every CR4 enable that v0 offers, SYSCALL, long mode, and NX, LA57's width, 46-bit
/// physical addresses, LAM, the MTRRs, and RDTSCP.
const WIDE: Limits = Limits {
    features: 0x2e7,
    cr4: 0x1877_1fff,
    efer: 0xd01,
    linear: 57,
    physical: 46,
    lam: true,
    mtrr: true,
    tsc_aux: true,
};

/// Whether a new VP's register `n` may hold `value`, on Intel's CPUs, which reserve STAR's bits
/// 31:0.
fn new_vp(n: u32, value: u128) -> bool {
    check(&RESET_LIMITS, n, value, true, Ghost::assume_new())
}

fn wide(n: u32, value: u128) -> bool {
    check(&WIDE, n, value, true, Ghost::assume_new())
}

#[test]
fn general_registers_hold_64_bits_and_rflags_its_fixed_bit() {
    assert!(new_vp(name::RIP.0, u64::MAX as u128) && !new_vp(name::RAX.0, 1 << 64));
    assert!(new_vp(name::RFLAGS.0, 0x202) && !new_vp(name::RFLAGS.0, 0x200));
    assert!(!new_vp(name::RFLAGS.0, 0x20a));
    assert!(new_vp(name::XMM0.0 + 15, u128::MAX));
}

#[test]
fn the_hypercall_pages_registers_hold_64_bits_but_the_hypercall_msrs_reserved_ones() {
    let (hypercall, guest_os_id) = (name::HYPERCALL.0, name::GUEST_OS_ID.0);
    assert!(new_vp(hypercall, 0x1003) && new_vp(hypercall, 0xffff_ffff_ffff_f003));
    assert!(!new_vp(hypercall, 0x1004) && !new_vp(hypercall, 0x800));
    assert!(!new_vp(hypercall, 1 << 64));
    assert!(new_vp(guest_os_id, u64::MAX as u128) && !new_vp(guest_os_id, 1 << 64));
}

#[test]
fn control_registers_take_the_bits_that_the_table_allows() {
    assert!(new_vp(name::CR0.0, 0x8000_0011));
    assert!(!new_vp(name::CR0.0, 0x8000_0010) && !new_vp(name::CR0.0, 0x2000_0000));
    assert!(new_vp(name::CR4.0, 0x6a0) && !new_vp(name::CR4.0, 0x2000));
    assert!(!new_vp(name::CR4.0, 0x2_0000) && wide(name::CR4.0, 0x2_0000));
    assert!(new_vp(name::CR3.0, 0xf_ffff_f000) && !new_vp(name::CR3.0, 0x10_0000_0000));
    assert!(!new_vp(name::CR3.0, 0x2000_0000_0000_0000));
    assert!(wide(name::CR3.0, 0x6000_3fff_ffff_f000));
    assert!(new_vp(name::CR8.0, 15) && !new_vp(name::CR8.0, 16));
    assert!(new_vp(name::DR7.0, 0x400) && !new_vp(name::DR7.0, 1 << 32));
}

#[test]
fn xcr0_takes_the_tables_components_as_xsetbv_does() {
    assert!(new_vp(name::XFEM.0, 3) && !new_vp(name::XFEM.0, 2));
    assert!(!new_vp(name::XFEM.0, 7) && wide(name::XFEM.0, 0x2e7));
    assert!(!wide(name::XFEM.0, 5) && !wide(name::XFEM.0, 0x27));
}

#[test]
fn segments_and_pending_events_are_checked() {
    assert!(!new_vp(name::FS.0, 0x8000_0000_0000 | 0x93 << 112));
    assert!(new_vp(name::GS.0, 0xffff_8000_0000_0000 | 0x93 << 112));
    assert!(!new_vp(name::IDTR.0, 0x8000_0000_0000u128 << 64));
    assert!(new_vp(name::PENDING_INTERRUPTION.0, 0x2_0005));
    assert!(!new_vp(name::PENDING_EVENT0.0, 0x2_0001));
    assert!(new_vp(name::INTERRUPT_STATE.0, 3) && !new_vp(name::INTERRUPT_STATE.0, 4));
    assert!(!new_vp(name::PENDING_EVENT1.0, 1));
    assert!(new_vp(name::PENDING_DEBUG_EXCEPTION.0, 0x1f));
    assert!(!new_vp(name::PENDING_DEBUG_EXCEPTION.0, 0x20));
}

#[test]
fn star_holds_bits_31_0_only_where_the_cpus_take_them() {
    let star = |value, reserved| {
        check(
            &RESET_LIMITS,
            name::STAR.0,
            value,
            reserved,
            Ghost::assume_new(),
        )
    };
    assert!(
        !star(0x0023_0010_0003_0004, true),
        "Intel's CPUs reserve them"
    );
    assert!(star(0x0023_0010_0003_0004, false), "AMD's CPUs take them");
    assert!(!star(1 << 64, false), "STAR holds 64 bits");
}

#[test]
fn msrs_follow_the_tables_features() {
    assert!(new_vp(name::LSTAR.0, 0xffff_8000_0000_0000));
    assert!(!new_vp(name::LSTAR.0, 0x8000_0000_0000) && wide(name::LSTAR.0, 0x8000_0000_0000));
    assert!(new_vp(name::STAR.0, 0x0023_0010_0000_0000));
    assert!(!new_vp(name::STAR.0, 0x0023_0010_0000_0001));
    assert!(!new_vp(name::EFER.0, 0x500) && wide(name::EFER.0, 0xd01));
    assert!(new_vp(name::PAT.0, 0x0007_0406_0007_0406));
    assert!(new_vp(name::MTRR_DEF_TYPE.0, 0) && !new_vp(name::MTRR_DEF_TYPE.0, 6));
    assert!(wide(name::MTRR_DEF_TYPE.0, 0xc06));
    assert!(!wide(name::MTRR_FIX64K_00000.0, 0x0606_0606_0606_0607));
    assert!(wide(name::MTRR_PHYS_MASK0.0 + 1, 0x3fff_ffff_f800));
    assert!(!wide(name::MTRR_PHYS_MASK0.0 + 1, 0x4000_0000_0800));
    assert!(!new_vp(name::TSC_AUX.0, 1) && wide(name::TSC_AUX.0, 1));
    assert!(wide(name::XSS.0, 0) && !wide(name::XSS.0, 0x100));
    assert!(!wide(name::TSC_DEADLINE.0, 1));
    for n in [name::S_CET, name::SSP, name::INTERRUPT_SSP_TABLE_ADDR] {
        assert!(wide(n.0, 0) && !wide(n.0, 0x8000), "children don't see CET");
    }
}

#[test]
fn handles_needs_every_msr_of_the_range() {
    assert!(handles(0x174, 0x176) && !handles(0x174, 0x177));
    assert!(handles(0xc000_0080, 0xc000_0084));
    assert!(handles(0x48, 0x49));
    assert!(!handles(0x10, 0x10) && !handles(0, u32::MAX));
}

#[test]
fn bits_are_the_handleable_msrs_of_the_ranges() {
    assert_eq!(bits(&[]), 0);
    assert_eq!(bits(&[(0x174, 0x176), (0xc000_0100, 0xc000_0103)]), 0xf007);
    assert_eq!(bits(&[(0xda0, 0xda0), (0x10, 0x20)]), 0x40);
    assert_eq!(bits(&[(0x49, 0x49)]), 1 << 16);
    // The hypervisor range holds six of the list's MSRs: the hypercall page's, the VP index's, and
    // reference time's.
    let hypervisor = HANDLEABLE_MSRS
        .iter()
        .enumerate()
        .filter(|&(_, &msr)| (0x4000_0000..=0x4fff_ffff).contains(&msr))
        .fold(0u64, |b, (i, _)| b | 1 << i);
    assert_eq!(hypervisor.count_ones(), 6);
    assert_eq!(bits(&[(0x4000_0000, 0x4fff_ffff)]), hypervisor);
    assert_eq!(bits(&[(0, u32::MAX)]), (1 << HANDLEABLE_MSRS.len()) - 1);
}

#[test]
fn a_new_childs_policy_holds_v0s_handleable_msrs_and_no_fast_paths() {
    // v0's 17, before the synthetic MSRs of fast paths 0, 3, and 4, and fast path 5's MTRRs.
    assert_eq!(default(), (1 << 17) - 1);
    let mtrrs = [
        (0xfe, 0xfe),
        (0x200, 0x20f),
        (0x250, 0x250),
        (0x258, 0x259),
        (0x268, 0x26f),
        (0x2ff, 0x2ff),
        (0xc001_0010, 0xc001_0010),
    ];
    assert_eq!(bits(&mtrrs), ((1 << 30) - 1) << 23);
    assert_eq!(default() & bits(&[(0x4000_0000, 0x4fff_ffff)]), 0);
}
