// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Opening hv: the device's information, and the errors of failed requests.

use std::io;
use std::path::Path;

use libhv::hv_abi::discovery::Features;
use libhv::hv_abi::hypercall::Status;
use libhv::{Hv, Info, uapi};
use libhv_fake::FakeHv;

#[test]
fn reads_the_information_of_the_device() {
    let fake = FakeHv::new();
    fake.set_info(uapi::Info {
        version: 1,
        abi_version: 2,
        features: Features::APIC.0,
        max_vps: 64,
        gpa_width: 46,
        max_partitions: 16,
        tsc_frequency: 2_500_000_000,
    });
    let hv = Hv::with_device(fake);
    let expected = Info {
        version: 1,
        abi_version: 2,
        features: Features::APIC,
        max_vps: 64,
        gpa_width: 46,
        max_partitions: 16,
        tsc_frequency: 2_500_000_000,
    };
    assert_eq!(hv.info().unwrap(), expected);
}

#[test]
fn reports_hvdrvs_errno() {
    let fake = FakeHv::new();
    let hv = Hv::with_device(fake.clone());
    fake.fail_next(io::ErrorKind::PermissionDenied, Status::SUCCESS);
    let error = hv.info().unwrap_err();
    assert_eq!(error.request(), "GET_INFO");
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(error.status(), None);
    let message = error.to_string();
    assert!(message.starts_with("GET_INFO failed: "), "{message}");
}

#[test]
fn fails_to_open_without_hv() {
    if Path::new(uapi::DEVICE).exists() {
        return;
    }
    let error = Hv::open().err().unwrap();
    assert_eq!(error.request(), "open /dev/hv");
}
