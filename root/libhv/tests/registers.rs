// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's registers and state, and a partition's properties.

use std::io;

use libhv::Hv;
use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::partition::Property;
use libhv::hv_abi::register::RegisterName;
use libhv::hv_abi::vp::{GET_REGISTERS_MAX, SET_REGISTERS_MAX, StateType};
use libhv_fake::FakeHv;

#[test]
fn sets_and_gets_registers() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = partition.create_vp(1).unwrap();
    let names = [RegisterName::RIP, RegisterName::XMM0, RegisterName::CR0];
    vp.set_registers(&names, &[0xfff0, 1 << 100, 0x6000_0010])
        .unwrap();
    let id = partition.id().0;
    assert_eq!(fake.register(id, 1, RegisterName::XMM0.0), 1 << 100);
    let mut values = [0; 4];
    let names = [names[2], RegisterName::RBX, names[0], names[1]];
    vp.get_registers(&names, &mut values).unwrap();
    assert_eq!(values, [0x6000_0010, 0, 0xfff0, 1 << 100]);
}

#[test]
fn refuses_more_registers_than_a_call_takes() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    let names = vec![RegisterName::RAX; SET_REGISTERS_MAX as usize + 1];
    let error = vp.set_registers(&names, &vec![0; names.len()]).unwrap_err();
    assert_eq!(error.request(), "SET_VP_REGISTERS");
    assert_eq!(
        (error.kind(), error.status()),
        (io::ErrorKind::InvalidInput, None)
    );
    let names = vec![RegisterName::RAX; GET_REGISTERS_MAX as usize + 1];
    let mut values = vec![0; names.len()];
    let error = vp.get_registers(&names, &mut values).unwrap_err();
    assert_eq!(error.request(), "GET_VP_REGISTERS");
    let error = vp.get_registers(&names[..2], &mut values[..1]).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
}

#[test]
fn sets_and_gets_state() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    assert_eq!(vp.state_size(StateType::XSAVE).unwrap(), 0);
    let xsave: Vec<u8> = (0..5000).map(|i| i as u8).collect();
    vp.set_state(StateType::XSAVE, &xsave).unwrap();
    assert_eq!(vp.state_size(StateType::XSAVE).unwrap(), xsave.len());
    let mut buffer = vec![0; 2 * 4096];
    let size = vp.get_state(StateType::XSAVE, &mut buffer).unwrap();
    assert_eq!(buffer[..size], xsave);
    // hvdrv lends hv whole pages: hv refuses a buffer a page short, and takes one a byte short.
    for short in [4096, 4999] {
        let error = vp
            .get_state(StateType::XSAVE, &mut buffer[..short])
            .unwrap_err();
        assert_eq!(error.request(), "GET_VP_STATE");
        assert_eq!(error.status(), Some(Status::INSUFFICIENT_BUFFER));
    }
}

#[test]
fn reports_why_the_states_size_is_unknown() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    fake.fail_next(io::ErrorKind::Unsupported, Status::FEATURE_UNAVAILABLE);
    let error = vp.state_size(StateType::APIC).unwrap_err();
    assert_eq!(error.request(), "GET_VP_STATE");
    assert_eq!(error.status(), Some(Status::FEATURE_UNAVAILABLE));
}

#[test]
fn sets_and_gets_properties() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    assert_eq!(partition.property(Property::TSC_OFFSET).unwrap(), 0);
    partition
        .set_property(Property::TSC_OFFSET, 1 << 40)
        .unwrap();
    assert_eq!(partition.property(Property::TSC_OFFSET).unwrap(), 1 << 40);
    let error = partition.property(Property(7)).unwrap_err();
    assert_eq!(error.request(), "GET_PARTITION_PROPERTY");
    assert_eq!(error.status(), Some(Status::UNKNOWN_PROPERTY));
    partition.finalize().unwrap();
    let error = partition.set_property(Property::TSC_OFFSET, 0).unwrap_err();
    assert_eq!(error.request(), "SET_PARTITION_PROPERTY");
    assert_eq!(error.status(), Some(Status::INVALID_PARTITION_STATE));
}
