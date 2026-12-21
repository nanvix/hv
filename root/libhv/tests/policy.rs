// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUID, MSR, and hypercall policies, and events: interrupts and translations.

use std::io;
use std::sync::Arc;

use libhv::hv_abi::discovery::{FastPaths, Features};
use libhv::hv_abi::event::{InterruptControl, InterruptType, TranslateFlags, TranslateResult};
use libhv::hv_abi::hypercall::{CallCode, Status};
use libhv::hv_abi::partition::CreatePartitionInput;
use libhv::hv_abi::policy::{
    CpuidEntry, CpuidQuery, CpuidResult, FAST_PATHS, HANDLEABLE_MSRS, MSR_GUEST_OS_ID,
    MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT, MSR_TSC_FREQUENCY, MSR_VP_INDEX,
    MTRR_MSRS, MsrRange, TlfsCallCode, child_features,
};
use libhv::hv_abi::vp::WakeSet;
use libhv::{Device, Hv, Interrupt, Ioctl, Translation, VirtualInterrupt, uapi};
use libhv_fake::{FakeHv, VirtualInterruptCall};

#[test]
fn queries_the_supported_cpuid_in_pages() {
    let fake = FakeHv::new();
    fake.set_supported_cpuid(1, 0, [u32::MAX; 4]);
    let queries: Vec<_> = (0..300)
        .map(|leaf| CpuidQuery { leaf, subleaf: 0 })
        .collect();
    let results = Hv::with_device(fake).supported_cpuid(&queries).unwrap();
    assert_eq!(results.len(), 300);
    let [_, _, ecx, edx] = child_features(1, 0);
    let expected = CpuidResult {
        ecx,
        edx,
        ..Default::default()
    };
    assert_eq!(results[1], expected);
    assert!(
        results
            .iter()
            .enumerate()
            .all(|(i, r)| i == 1 || *r == CpuidResult::default())
    );
}

#[test]
fn answers_the_supported_cpuid_as_hv_does() {
    let fake = FakeHv::new();
    let ones = [u32::MAX; 4];
    let offered = |leaf| child_features(leaf, 0);
    // The leaf and subleaf, what the CPU reports there, and what hv answers.
    let cases = [
        // The vendor and the highest basic leaf.
        (0, 0, [0xd, 0x756e_6547, 0x6c65_746e, 0x4965_6e69], [0; 4]),
        // The offered features, without the signature and the topology.
        (1, 0, ones, [0, 0, offered(1)[2], offered(1)[3]]),
        // Without the highest subleaf.
        (7, 0, ones, child_features(7, 0)),
        // The components that a child may enable, and the CPU's largest XSAVE area.
        (0xd, 0, [0x2ff, 0x340, 0x2988, 1], [0x2e7, 0, 0x2988, 0]),
        // The XSAVE instructions, without XFD and the supervisor components.
        (0xd, 1, [0x1f, 0x100, 0x1900, 0], [0xf, 0, 0, 0]),
        // AVX's layout, and none for MPX, which a child can't enable.
        (0xd, 2, [256, 576, 0, 0], [256, 576, 0, 0]),
        (0xd, 3, [64, 960, 0, 0], [0; 4]),
        // The highest extended leaf.
        (0x8000_0000, 0, [0x8000_0008, 0, 0, 0], [0; 4]),
        // The address widths and the offered features, without the topology.
        (
            0x8000_0008,
            0,
            [0x3027, u32::MAX, 0x1007, 0],
            [0x3027, offered(0x8000_0008)[1], 0, 0],
        ),
        // The hypervisor range.
        (0x4000_0000, 0, ones, [0; 4]),
    ];
    for &(leaf, subleaf, cpu, _) in &cases {
        fake.set_supported_cpuid(leaf, subleaf, cpu);
    }
    let queries: Vec<_> = (cases.iter())
        .map(|&(leaf, subleaf, ..)| CpuidQuery { leaf, subleaf })
        .collect();
    let results = Hv::with_device(fake).supported_cpuid(&queries).unwrap();
    for (result, (leaf, subleaf, _, [eax, ebx, ecx, edx])) in results.into_iter().zip(cases) {
        let expected = CpuidResult { eax, ebx, ecx, edx };
        assert_eq!(result, expected, "leaf {leaf:#x}, subleaf {subleaf}");
    }
}

#[test]
fn sets_a_vps_cpuid_in_setup() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    let entry = |leaf: u32| CpuidEntry {
        leaf,
        subleaf: 0,
        flags: 0,
        result: CpuidResult {
            eax: leaf,
            ..Default::default()
        },
        reserved: 0,
    };
    // Over a call's worth of entries. Leaves 7 and 0Dh would need their subleaf named.
    let leaves = (0..130).filter(|&leaf| leaf != 7 && leaf != 0xd);
    let entries: Vec<_> = leaves.map(entry).collect();
    vp.set_cpuid(&entries).unwrap();
    assert_eq!(fake.cpuid(partition.id().0, 0), entries);
    partition.finalize().unwrap();
    let error = vp.set_cpuid(&entries[..1]).unwrap_err();
    assert_eq!(error.request(), "SET_VP_CPUID");
    assert_eq!(error.status(), Some(Status::INVALID_PARTITION_STATE));
}

#[test]
fn refuses_a_cpuid_batch_with_a_malformed_entry() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    let entry = CpuidEntry {
        leaf: 7,
        subleaf: 1,
        flags: CpuidEntry::SUBLEAF_SIGNIFICANT,
        result: CpuidResult::default(),
        reserved: 0,
    };
    vp.set_cpuid(&[entry]).unwrap();
    let valid = CpuidEntry { leaf: 8, ..entry };
    let malformed = [
        CpuidEntry {
            reserved: 1,
            ..entry
        },
        CpuidEntry {
            flags: entry.flags | 1 << 1,
            ..entry
        },
        // A subleaf without the subleaf-significant flag.
        CpuidEntry { flags: 0, ..entry },
        // The same leaf, subleaf, and flags twice.
        valid,
    ];
    for bad in malformed {
        let error = vp.set_cpuid(&[valid, bad]).unwrap_err();
        assert_eq!(
            (error.kind(), error.status()),
            (io::ErrorKind::InvalidInput, Some(Status::INVALID_PARAMETER))
        );
    }
    assert_eq!(fake.cpuid(partition.id().0, 0), [entry]);
}

#[test]
fn refuses_cpuid_features_that_hv_does_not_support() {
    let fake = FakeHv::new();
    // The CPU: VMX, which hv doesn't offer a child, and PAE; 39-bit physical and 48-bit linear
    // addresses; x87, SSE, and AVX, with the XSAVE instructions and XFD, and AVX's size and
    // offset.
    fake.set_supported_cpuid(1, 0, [0, 0, 1 << 5, 1 << 6]);
    fake.set_supported_cpuid(0x8000_0008, 0, [0x3027, 0, 0, 0]);
    fake.set_supported_cpuid(0xd, 0, [0b111, 0, 0, 0]);
    fake.set_supported_cpuid(0xd, 1, [0b1_1111, 0, 0, 0]);
    fake.set_supported_cpuid(0xd, 2, [256, 576, 0, 0]);
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    let entry = |leaf, subleaf, [eax, ebx, ecx, edx]: [u32; 4]| CpuidEntry {
        leaf,
        subleaf,
        flags: if leaf == 7 || leaf == 0xd {
            CpuidEntry::SUBLEAF_SIGNIFICANT
        } else {
            0
        },
        result: CpuidResult { eax, ebx, ecx, edx },
        reserved: 0,
    };
    // The VMM's own bits (leaf 1's signature and hypervisor bit, and the hypervisor range),
    // supported features, narrower address widths, the XSAVE instructions but XFD, and AVX's
    // subleaf as hv reports it.
    let mut accepted = vec![
        entry(1, 0, [0x806f8, 0, 1 << 31, 1 << 6]),
        entry(0x8000_0008, 0, [0x3024, 0, 0, 0]),
        entry(0xd, 0, [0b11, 0, 0, 0]),
        entry(0xd, 1, [0b1111, 0, 0, 0]),
        entry(0xd, 2, [256, 576, 0, 0]),
        entry(0x4000_0000, 0, [u32::MAX; 4]),
    ];
    vp.set_cpuid(&accepted).unwrap();
    let (feature, xsave) = (
        Status::CPUID_FEATURE_VALIDATION_ERROR,
        Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR,
    );
    let refused = [
        (entry(1, 0, [0, 0, 0, 1 << 5]), feature),
        // A feature that the CPU has, but that hv doesn't offer a child.
        (entry(1, 0, [0, 0, 1 << 5, 0]), feature),
        (
            CpuidEntry {
                flags: 0,
                ..entry(7, 0, [0; 4])
            },
            feature,
        ),
        (entry(0x8000_0008, 0, [0x3028, 0, 0, 0]), feature),
        (entry(0xd, 0, [1 << 9, 0, 0, 0]), xsave),
        (entry(0xd, 0, [0, 0, 0, 1]), xsave),
        // XFD, a supervisor component (IA32_XSS), and a component's offset other than hv's.
        (entry(0xd, 1, [1 << 4, 0, 0, 0]), xsave),
        (entry(0xd, 1, [0, 0, 1 << 8, 0]), xsave),
        (entry(0xd, 1, [0, 0, 0, 1]), xsave),
        (entry(0xd, 2, [256, 512, 0, 0]), xsave),
        (entry(0xd, 3, [1, 0, 0, 0]), xsave),
    ];
    for (bad, status) in refused {
        let error = vp.set_cpuid(&[bad]).unwrap_err();
        let expected = (io::ErrorKind::InvalidInput, Some(status));
        assert_eq!((error.kind(), error.status()), expected, "{bad:?}");
    }
    accepted.sort_by_key(|entry| (entry.leaf, entry.subleaf, entry.flags));
    assert_eq!(fake.cpuid(partition.id().0, 0), accepted);
}

#[test]
fn refuses_a_cpuid_table_with_protection_keys_but_no_pkru_component() {
    let fake = FakeHv::new();
    // The CPU: protection keys, and x87, SSE, and PKRU among its XSAVE components.
    fake.set_supported_cpuid(7, 0, [0, 0, 1 << 3, 0]);
    fake.set_supported_cpuid(0xd, 0, [1 << 9 | 0b11, 0, 0, 0]);
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    let entry = |leaf, eax, ecx| CpuidEntry {
        leaf,
        subleaf: 0,
        flags: CpuidEntry::SUBLEAF_SIGNIFICANT,
        result: CpuidResult {
            eax,
            ecx,
            ..Default::default()
        },
        reserved: 0,
    };
    let (pku, pkru) = (entry(7, 0, 1 << 3), entry(0xd, 1 << 9 | 0b11, 0));
    let refused = (
        io::ErrorKind::InvalidInput,
        Some(Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR),
    );
    let error = vp.set_cpuid(&[pku]).unwrap_err();
    assert_eq!((error.kind(), error.status()), refused);
    // The component in the same call, after the leaf 7 entry, or already in the table.
    vp.set_cpuid(&[pku, pkru]).unwrap();
    vp.set_cpuid(&[pku]).unwrap();
    // A later call can't drop it while the table reports protection keys.
    let error = vp.set_cpuid(&[entry(0xd, 0b11, 0)]).unwrap_err();
    assert_eq!((error.kind(), error.status()), refused);
    assert_eq!(fake.cpuid(partition.id().0, 0), [pku, pkru]);
}

#[test]
fn takes_the_tsc_deadline_mode_only_in_stage_b() {
    let fake = FakeHv::new();
    fake.set_info(uapi::Info {
        features: Features::APIC.0,
        max_vps: 256,
        ..Default::default()
    });
    let hv = Hv::with_device(fake.clone());
    // CPUID.01H:ECX's TSC-deadline mode, which hv's `GET_SUPPORTED_CPUID` never reports.
    let deadline = CpuidEntry {
        leaf: 1,
        subleaf: 0,
        flags: 0,
        result: CpuidResult {
            ecx: 1 << 24,
            ..Default::default()
        },
        reserved: 0,
    };
    let stage_b = hv
        .create_partition_with(CreatePartitionInput::FLAG_APIC)
        .unwrap();
    let vp = stage_b.create_vp(0).unwrap();
    vp.set_cpuid(&[deadline]).unwrap();
    assert_eq!(fake.cpuid(stage_b.id().0, 0), [deadline]);
    let stage_a = hv.create_partition().unwrap();
    let error = stage_a
        .create_vp(0)
        .unwrap()
        .set_cpuid(&[deadline])
        .unwrap_err();
    let refused = Some(Status::CPUID_FEATURE_VALIDATION_ERROR);
    assert_eq!(
        (error.kind(), error.status()),
        (io::ErrorKind::InvalidInput, refused)
    );
}

#[test]
fn replaces_the_msr_policy() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let id = partition.id().0;
    // A new child's policy holds every MSR that hv can handle but the fast paths', v0's.
    let policy = fake.msr_policy(id).into_iter().map(|range| range.first);
    let taken = |msr: &u32| FAST_PATHS.iter().any(|path| path.msrs.contains(msr));
    let plain = HANDLEABLE_MSRS.into_iter().filter(|msr| !taken(msr));
    assert!(policy.eq(plain));
    assert_eq!(fake.msr_policy(id).len(), 17);
    let ranges = [
        MsrRange {
            first: 0x174,
            last: 0x176,
        },
        MsrRange {
            first: 0xc000_0080,
            last: 0xc000_0084,
        },
    ];
    partition.set_msr_policy(&ranges).unwrap();
    assert_eq!(fake.msr_policy(id), ranges);
    // A reversed range, the TSC, and a range one MSR past the SYSENTER MSRs.
    let refused = [(2, 1), (0x10, 0x10), (0x174, 0x177)];
    for (first, last) in refused {
        let error = partition
            .set_msr_policy(&[MsrRange { first, last }])
            .unwrap_err();
        assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    }
    assert_eq!(fake.msr_policy(id), ranges);
    let error = partition.set_msr_policy(&[ranges[0]; 511]).unwrap_err();
    assert_eq!(
        (error.kind(), error.status()),
        (io::ErrorKind::InvalidInput, None)
    );
}

/// One MSR's range.
fn msr(msr: u32) -> MsrRange {
    MsrRange {
        first: msr,
        last: msr,
    }
}

#[test]
fn sets_a_hypercall_policy_of_whole_fast_paths_only() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let id = partition.id().0;
    let flush = FAST_PATHS[1].hypercalls;
    // An hv without fast paths doesn't know the call.
    let error = partition.set_hypercall_policy(flush).unwrap_err();
    assert_eq!(
        (error.kind(), error.status()),
        (
            io::ErrorKind::Unsupported,
            Some(Status::INVALID_HYPERCALL_CODE)
        )
    );
    fake.set_fast_paths(FastPaths(
        FastPaths::HYPERCALL_PAGE.0 | FastPaths::REMOTE_FLUSH.0,
    ));
    partition.set_hypercall_policy(flush).unwrap();
    assert_eq!(fake.hypercall_policy(id), flush);
    // Part of the remote flush; the IPIs, which hv doesn't have; and a code of no fast path.
    let refused: [&[TlfsCallCode]; 3] = [&flush[1..], FAST_PATHS[2].hypercalls, &[TlfsCallCode(1)]];
    for codes in refused {
        let error = partition.set_hypercall_policy(codes).unwrap_err();
        assert_eq!(error.status(), Some(Status::INVALID_PARAMETER), "{codes:?}");
    }
    // The IPIs need hv's own local APICs, which the partition doesn't have.
    fake.set_fast_paths(FastPaths(0b111));
    let error = partition
        .set_hypercall_policy(FAST_PATHS[2].hypercalls)
        .unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    assert_eq!(fake.hypercall_policy(id), flush);
    let error = (partition.set_hypercall_policy(&[flush[0]; 2041])).unwrap_err();
    assert_eq!(
        (error.kind(), error.status()),
        (io::ErrorKind::InvalidInput, None)
    );
    // The policy needs the hypercall page's MSRs, all of them, for the partition to finalize.
    let error = partition.finalize().unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    let error = partition.set_msr_policy(&[msr(MSR_HYPERCALL)]).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    // Every MSR that an hv with every fast path can handle.
    fake.set_fast_paths(FastPaths(0b11_1111));
    let ranges: Vec<_> = HANDLEABLE_MSRS.into_iter().map(msr).collect();
    partition.set_msr_policy(&ranges).unwrap();
    partition.finalize().unwrap();
    let error = partition.set_hypercall_policy(&[]).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARTITION_STATE));
}

#[test]
fn takes_the_hypercall_page_msrs_only_from_an_hv_with_the_fast_path() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let page = [msr(MSR_GUEST_OS_ID), msr(MSR_HYPERCALL)];
    let error = partition.set_msr_policy(&page).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    fake.set_fast_paths(FastPaths::HYPERCALL_PAGE);
    partition.set_msr_policy(&page).unwrap();
    assert_eq!(fake.msr_policy(partition.id().0), page);
    // An empty hypercall policy needs neither.
    partition.set_msr_policy(&[]).unwrap();
    partition.finalize().unwrap();
}

#[test]
fn takes_the_vp_index_and_reference_time_msrs_whole_from_an_hv_with_them() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let index = [msr(MSR_VP_INDEX), msr(MSR_TSC_FREQUENCY)];
    let time = [msr(MSR_TIME_REF_COUNT), msr(MSR_REFERENCE_TSC)];
    // Reference time from an hv without it, as where the TSC runs at 10 MHz or slower, and part
    // of either fast path.
    fake.set_fast_paths(FastPaths(
        FastPaths::HYPERCALL_PAGE.0 | FastPaths::VP_INDEX.0,
    ));
    for ranges in [&time[..], &index[..1], &time[1..]] {
        let error = partition.set_msr_policy(ranges).unwrap_err();
        assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    }
    partition.set_msr_policy(&index).unwrap();
    fake.set_fast_paths(FastPaths(
        FastPaths::VP_INDEX.0 | FastPaths::REFERENCE_TIME.0,
    ));
    let both = [index, time].concat();
    partition.set_msr_policy(&both).unwrap();
    assert_eq!(fake.msr_policy(partition.id().0), both);
}

#[test]
fn takes_the_mtrrs_whole_from_an_hv_with_fast_path_5() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let mtrrs: Vec<_> = MTRR_MSRS.into_iter().map(msr).collect();
    // The MTRRs from an hv without the fast path, and part of them from one with it.
    let error = partition.set_msr_policy(&mtrrs).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    fake.set_fast_paths(FastPaths::MTRRS);
    let error = partition.set_msr_policy(&mtrrs[1..]).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    partition.set_msr_policy(&mtrrs).unwrap();
    assert_eq!(fake.msr_policy(partition.id().0), mtrrs);
}

#[test]
fn asserts_interrupts() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let _vp = partition.create_vp(1).unwrap();
    partition
        .assert_interrupt(1, Interrupt::Fixed(0x30))
        .unwrap();
    partition.assert_interrupt(1, Interrupt::Nmi).unwrap();
    let asserted = [(InterruptType::FIXED, 0x30), (InterruptType::NMI, 0)];
    assert_eq!(fake.interrupts(partition.id().0, 1), asserted);
    let error = partition
        .assert_interrupt(1, Interrupt::Fixed(2))
        .unwrap_err();
    assert_eq!(error.request(), "ASSERT_INTERRUPT");
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
}

#[test]
fn asserts_destination_based_interrupts_in_stage_b() {
    let fake = FakeHv::new();
    fake.set_info(uapi::Info {
        features: Features::APIC.0,
        ..Default::default()
    });
    let hv = Hv::with_device(fake.clone());
    let partition = hv
        .create_partition_with(CreatePartitionInput::FLAG_APIC)
        .unwrap();
    let id = partition.id().0;
    // hv answers with the halted VPs that the interrupt woke: 0 and 9.
    let mut halted = WakeSet::default();
    (halted.0[0], halted.0[1]) = (1, 2);
    fake.set_wake_set(id, halted);
    let msi = VirtualInterrupt {
        kind: InterruptType::LOWEST_PRIORITY,
        level_triggered: true,
        logical_destination: true,
        destination: 0x3,
        vector: 0x41,
    };
    assert_eq!(partition.assert_virtual_interrupt(msi).unwrap(), halted);
    let lint0 = VirtualInterrupt {
        kind: InterruptType::LOCAL_INT0,
        level_triggered: false,
        logical_destination: false,
        destination: 2,
        vector: 0,
    };
    partition.assert_virtual_interrupt(lint0).unwrap();
    let taken = [
        VirtualInterruptCall {
            control: InterruptControl(1 | 3 << 32),
            destination: 0x3,
            vector: 0x41,
        },
        VirtualInterruptCall {
            control: InterruptControl(8),
            destination: 2,
            vector: 0,
        },
    ];
    assert_eq!(fake.virtual_interrupts(id), taken);
    fake.set_wake_set(id, WakeSet::default());
    assert_eq!(
        partition.assert_virtual_interrupt(msi).unwrap(),
        WakeSet::default()
    );
    assert_eq!(partition.stats().unwrap().empty_destinations, 0);
    fake.set_wake_set(id, None);
    assert_eq!(
        partition.assert_virtual_interrupt(msi).unwrap(),
        WakeSet::default()
    );
    assert_eq!(partition.stats().unwrap().empty_destinations, 1);
    // A vector below 16, and a logical LINT0, which hv refuses.
    let refused = [
        VirtualInterrupt { vector: 2, ..msi },
        VirtualInterrupt {
            logical_destination: true,
            ..lint0
        },
    ];
    for interrupt in refused {
        let error = partition.assert_virtual_interrupt(interrupt).unwrap_err();
        assert_eq!(error.request(), "ASSERT_VIRTUAL_INTERRUPT");
        assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    }
    // A stage A partition has no APICs of hv's to deliver it.
    let stage_a = hv.create_partition().unwrap();
    let error = stage_a.assert_virtual_interrupt(msi).unwrap_err();
    assert_eq!(error.status(), Some(Status::FEATURE_UNAVAILABLE));
    // hv checks the request before the stage: a malformed one is an invalid parameter there too.
    let error = stage_a.assert_virtual_interrupt(refused[0]).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    assert_eq!(partition.stats().unwrap().empty_destinations, 1);
    assert_eq!(stage_a.stats().unwrap().empty_destinations, 0);
}

#[test]
fn reads_zeros_past_a_short_input_as_hvdrv_pads_it() {
    let fake = FakeHv::new();
    fake.set_info(uapi::Info {
        features: Features::APIC.0,
        max_vps: 256,
        ..Default::default()
    });
    let hv = Hv::with_device(fake.clone());
    let partition = hv
        .create_partition_with(CreatePartitionInput::FLAG_APIC)
        .unwrap();
    let id = partition.id().0;
    // A fixed interrupt for APIC ID 3, without the VTL and reserved bytes, which hvdrv's zeroed
    // input page supplies.
    let mut input = [0u8; 28];
    input[..8].copy_from_slice(&id.to_le_bytes());
    input[16..24].copy_from_slice(&3u64.to_le_bytes());
    input[24..].copy_from_slice(&0x41u32.to_le_bytes());
    let mut wake = [0u8; 32];
    let mut arg = uapi::Hvcall {
        code: CallCode::ASSERT_VIRTUAL_INTERRUPT.0,
        input_size: input.len() as u32,
        input: input.as_ptr().expose_provenance() as u64,
        output: wake.as_mut_ptr().expose_provenance() as u64,
        output_size: wake.len() as u32,
        ..Default::default()
    };
    // SAFETY: The input and output buffers are valid for their sizes, and their provenance is
    // exposed, as the fake's `with_exposed_provenance` needs.
    unsafe { fake.ioctl(Ioctl::Hvcall(&mut arg)) }.unwrap();
    let taken = VirtualInterruptCall {
        control: InterruptControl(0),
        destination: 3,
        vector: 0x41,
    };
    assert_eq!(fake.virtual_interrupts(id), [taken]);
}

#[test]
fn translates_a_guest_virtual_address() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    let translation = vp
        .translate_gva(0x1234_5678, TranslateFlags::VALIDATE_READ)
        .unwrap();
    let expected = Translation {
        result: TranslateResult::SUCCESS,
        gpa: 0x1234_5678,
    };
    assert_eq!(translation, expected);
    let error = vp.translate_gva(0, TranslateFlags(1 << 4)).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
}

#[test]
fn needs_an_idle_vp_to_translate_and_set_its_cpuid() {
    let fake = FakeHv::new();
    let partition = Arc::new(Hv::with_device(fake.clone()).create_partition().unwrap());
    let vp = Arc::new(partition.create_vp(0).unwrap());
    partition.finalize().unwrap();
    let (running, owner) = (vp.clone(), partition.clone());
    fake.on_run(partition.id().0, 0, move |_| {
        // hvdrv claims the VP, as for a run, before it makes either call.
        let busy = (io::ErrorKind::ResourceBusy, None);
        let flags = TranslateFlags::VALIDATE_READ;
        let error = running.translate_gva(0, flags).unwrap_err();
        assert_eq!((error.kind(), error.status()), busy);
        let entry = CpuidEntry {
            leaf: 0,
            subleaf: 0,
            flags: 0,
            result: CpuidResult::default(),
            reserved: 0,
        };
        let error = running.set_cpuid(&[entry]).unwrap_err();
        assert_eq!((error.kind(), error.status()), busy);
        owner.assert_interrupt(0, Interrupt::Nmi).unwrap();
    });
    vp.dispatch().unwrap();
    assert_eq!(
        fake.interrupts(partition.id().0, 0),
        [(InterruptType::NMI, 0)]
    );
}
