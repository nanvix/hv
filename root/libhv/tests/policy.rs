// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUID and MSR policy, and events: interrupts and translations.

use std::io;
use std::sync::Arc;

use libhv::hv_abi::event::{InterruptType, TranslateFlags, TranslateResult};
use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::policy::{CpuidEntry, CpuidQuery, CpuidResult, HANDLEABLE_MSRS, MsrRange};
use libhv::{Hv, Interrupt, Translation};
use libhv_fake::FakeHv;

#[test]
fn queries_the_supported_cpuid_in_pages() {
    let fake = FakeHv::new();
    fake.set_supported_cpuid(7, 0, [1, 2, 3, 4]);
    let queries: Vec<_> = (0..300)
        .map(|leaf| CpuidQuery { leaf, subleaf: 0 })
        .collect();
    let results = Hv::with_device(fake).supported_cpuid(&queries).unwrap();
    assert_eq!(results.len(), 300);
    let expected = CpuidResult {
        eax: 1,
        ebx: 2,
        ecx: 3,
        edx: 4,
    };
    assert_eq!(results[7], expected);
    assert!(
        results
            .iter()
            .enumerate()
            .all(|(i, r)| i == 7 || *r == CpuidResult::default())
    );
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
    let entries: Vec<_> = (0..130).map(entry).collect();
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
fn replaces_the_msr_policy() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let id = partition.id().0;
    // A new child's policy holds every MSR that hv can handle.
    let policy = fake.msr_policy(id).into_iter().map(|range| range.first);
    assert!(policy.eq(HANDLEABLE_MSRS));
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
