// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's registers and state, and a partition's properties.

use std::io;
use std::sync::Arc;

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
    // A new VP's XSAVE state already has its size, which its CPUID gives it.
    let size = vp.state_size(StateType::XSAVE).unwrap();
    assert!(size > 4096);
    let mut buffer = vec![0xa5; size];
    assert_eq!(vp.get_state(StateType::XSAVE, &mut buffer).unwrap(), size);
    assert!(buffer.iter().all(|&byte| byte == 0));
    let xsave: Vec<u8> = (0..size).map(|i| i as u8).collect();
    vp.set_state(StateType::XSAVE, &xsave).unwrap();
    assert_eq!(vp.get_state(StateType::XSAVE, &mut buffer).unwrap(), size);
    assert_eq!(buffer, xsave);
    // A restore can't change the state's size.
    let error = vp.set_state(StateType::XSAVE, &xsave[1..]).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    assert_eq!(vp.state_size(StateType::XSAVE).unwrap(), size);
    // A buffer of a page, and one a byte short, which whole pages would hold: neither gets any
    // of the state.
    buffer.fill(0xa5);
    for short in [4096, size - 1] {
        let error = vp
            .get_state(StateType::XSAVE, &mut buffer[..short])
            .unwrap_err();
        assert_eq!(error.request(), "GET_VP_STATE");
        assert_eq!(error.status(), Some(Status::INSUFFICIENT_BUFFER));
        assert!(buffer.iter().all(|&byte| byte == 0xa5));
    }
}

#[test]
fn needs_an_idle_vp_for_its_registers_and_state() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = Arc::new(partition.create_vp(0).unwrap());
    partition.finalize().unwrap();
    let running = vp.clone();
    fake.on_run(partition.id().0, 0, move |_| {
        let rip = [RegisterName::RIP];
        let errors = [
            running.get_registers(&rip, &mut [0]).unwrap_err(),
            running.set_registers(&rip, &[0]).unwrap_err(),
            running.state_size(StateType::XSAVE).unwrap_err(),
            running.set_state(StateType::XSAVE, &[0]).unwrap_err(),
        ];
        // hvdrv claims the VP, as for a run, before it makes any call.
        let busy = (io::ErrorKind::ResourceBusy, None);
        for error in errors {
            assert_eq!((error.kind(), error.status()), busy);
        }
    });
    vp.dispatch().unwrap();
    vp.set_registers(&[RegisterName::RIP], &[0]).unwrap();
}

#[test]
fn reports_why_the_states_size_is_unknown() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    // v0's APIC state needs hv's APIC.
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
