// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's registers and state, and a partition's properties.

use std::io;
use std::sync::Arc;

use libhv::hv_abi::discovery::Features;
use libhv::hv_abi::event::TranslateFlags;
use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::partition::{CreatePartitionInput, Property};
use libhv::hv_abi::register::{
    HeldEvents, InterruptState, LatchedInitSipi, PendingInterruption, RegisterName,
};
use libhv::hv_abi::run_page::RegisterPage;
use libhv::hv_abi::vp::{GET_REGISTERS_MAX, SET_REGISTERS_MAX, StateType};
use libhv::{Hv, Interrupt, Vp, uapi};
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
fn sees_and_takes_the_register_pages_dirty_fields() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let id = partition.id().0;
    let mut vp = partition.create_vp(0).unwrap();
    let rip = [RegisterName::RIP];
    vp.set_registers(&rip, &[1]).unwrap();
    assert_eq!(vp.run_page().registers.rip, 1);
    let registers = &mut vp.run_page().registers;
    registers.rip = 2;
    registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
    // A read sees the dirty field, and leaves it dirty.
    let mut value = [0];
    vp.get_registers(&rip, &mut value).unwrap();
    assert_eq!(value, [2]);
    let dirty = RegisterPage::DIRTY_INSTRUCTION_POINTER;
    assert_eq!(vp.run_page().registers.dirty, dirty);
    assert_eq!(fake.register(id, 0, RegisterName::RIP.0), 1);
    // A set takes it, below its own values.
    vp.set_registers(&[RegisterName::RAX], &[3]).unwrap();
    assert_eq!(fake.register(id, 0, RegisterName::RIP.0), 2);
    assert_eq!(vp.run_page().registers.dirty, 0);
    assert_eq!(vp.run_page().registers.gp[0], 3);
}

#[test]
fn keeps_xmm0_to_xmm5_in_the_xsave_state_and_the_page() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let mut vp = partition.create_vp(0).unwrap();
    let mut xsave = vec![0; vp.state_size(StateType::XSAVE).unwrap()];
    // The legacy region holds XMM0 from byte 160, and bit 1 of XSTATE_BV, at byte 512, says
    // whether the state holds the XMM registers, or leaves them in their initial zeros.
    let xmm0 = |xsave: &[u8]| u128::from_le_bytes(xsave[160..176].try_into().unwrap());
    let sse = |xsave: &[u8]| xsave[512] & 1 << 1 != 0;
    // A read of the state sees a dirty XMM0, and a restore goes over it.
    let registers = &mut vp.run_page().registers;
    registers.xmm[0] = 2;
    registers.dirty |= RegisterPage::DIRTY_XMM;
    vp.get_state(StateType::XSAVE, &mut xsave).unwrap();
    assert_eq!((xmm0(&xsave), sse(&xsave)), (2, true));
    xsave[160..176].copy_from_slice(&3u128.to_le_bytes());
    vp.set_state(StateType::XSAVE, &xsave).unwrap();
    let mut value = [0];
    vp.get_registers(&[RegisterName::XMM0], &mut value).unwrap();
    assert_eq!(value, [3]);
    let registers = &vp.run_page().registers;
    assert_eq!((registers.xmm[0], registers.dirty), (3, 0));
    // A state without the XMM registers zeroes them, and a register write puts them back in it.
    xsave[512] &= !(1 << 1);
    vp.set_state(StateType::XSAVE, &xsave).unwrap();
    vp.get_registers(&[RegisterName::XMM0], &mut value).unwrap();
    assert_eq!((value[0], vp.run_page().registers.xmm[0]), (0, 0));
    let xmm1 = RegisterName(RegisterName::XMM0.0 + 1);
    vp.set_registers(&[xmm1], &[1]).unwrap();
    vp.get_state(StateType::XSAVE, &mut xsave).unwrap();
    assert_eq!((xmm0(&xsave), sse(&xsave)), (0, true));
}

#[test]
fn refuses_a_reserved_dirty_bit_before_it_takes_anything() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let id = partition.id().0;
    let mut vp = partition.create_vp(0).unwrap();
    partition.finalize().unwrap();
    let mut xsave = vec![0; vp.state_size(StateType::XSAVE).unwrap()];
    let dirty = RegisterPage::DIRTY_INSTRUCTION_POINTER | 1 << 31;
    let registers = &mut vp.run_page().registers;
    registers.rip = 1;
    registers.dirty = dirty;
    let rax = [RegisterName::RAX];
    let errors = [
        vp.get_registers(&rax, &mut [0]).unwrap_err(),
        vp.set_registers(&rax, &[1]).unwrap_err(),
        vp.get_state(StateType::XSAVE, &mut xsave).unwrap_err(),
        vp.set_state(StateType::XSAVE, &xsave).unwrap_err(),
        vp.translate_gva(0, TranslateFlags::VALIDATE_READ)
            .unwrap_err(),
        vp.dispatch().unwrap_err(),
    ];
    for error in errors {
        assert_eq!(error.status(), Some(Status::INVALID_PARAMETER));
    }
    assert_eq!(vp.run_page().registers.dirty, dirty);
    let register = |name: RegisterName| fake.register(id, 0, name.0);
    assert_eq!(
        (register(RegisterName::RIP), register(RegisterName::RAX)),
        (0, 0)
    );
}

#[test]
fn ends_the_interrupt_shadow_when_it_takes_a_dirty_rip() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let mut vp = partition.create_vp(0).unwrap();
    let state = [RegisterName::INTERRUPT_STATE];
    let masked = InterruptState::NMI_MASKED;
    let both = u128::from(InterruptState::INTERRUPT_SHADOW | masked);
    vp.set_registers(&state, &[both]).unwrap();
    vp.run_page().registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
    vp.set_registers(&[RegisterName::RAX], &[0]).unwrap();
    let mut value = [0];
    vp.get_registers(&state, &mut value).unwrap();
    assert_eq!(value, [u128::from(masked)]);
    assert_eq!(vp.run_page().registers.interrupt_state.0, masked);
    // A call that names the interrupt state sets it over the dirty RIP's.
    vp.run_page().registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
    vp.set_registers(&state, &[both]).unwrap();
    vp.get_registers(&state, &mut value).unwrap();
    assert_eq!(value, [both]);
}

#[test]
fn keeps_the_read_only_fields_of_the_page_with_hvs_copy() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let id = partition.id().0;
    let mut vp = partition.create_vp(0).unwrap();
    let names = [RegisterName::CR0, RegisterName::EFER];
    vp.set_registers(&names, &[0x8000_0031, 0x500]).unwrap();
    let registers = &vp.run_page().registers;
    assert_eq!((registers.cr0, registers.efer), (0x8000_0031, 0x500));
    partition.finalize().unwrap();
    // An exit leaves the VP's registers in the page, the read-only ones included.
    fake.on_run(id, 0, |run| run.registers.cr4 = 0x20);
    vp.dispatch().unwrap();
    let mut value = [0];
    vp.get_registers(&[RegisterName::CR4], &mut value).unwrap();
    assert_eq!(value, [0x20]);
    assert_eq!(fake.register(id, 0, RegisterName::CR4.0), 0x20);
}

#[test]
fn restores_a_stage_b_vps_pic_origin_after_its_pending_interruption() {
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
    let vp = partition.create_vp(0).unwrap();
    let names = [
        RegisterName::PENDING_INTERRUPTION,
        RegisterName::PENDING_INTERRUPTION_ORIGIN,
    ];
    let [pending, origin] = names;
    let external = PendingInterruption::EXTERNAL_INTERRUPT;
    let pic = u128::from(PendingInterruption::new(external, 0x30).0);
    let nmi = u128::from(PendingInterruption::new(PendingInterruption::NMI, 2).0);
    let mut values = [0; 2];
    // The origin before the pending interruption that it marks fails the call whole, as do 1
    // over an NMI, and 2.
    for (order, set) in [
        (names, [pic, 2]),
        (names, [nmi, 1]),
        ([origin, pending], [1, pic]),
    ] {
        let error = vp.set_registers(&order, &set).unwrap_err();
        assert_eq!(error.status(), Some(Status::INVALID_REGISTER_VALUE));
        vp.get_registers(&names, &mut values).unwrap();
        assert_eq!(values, [0, 0]);
    }
    // A save of the PIC's delivery, restored in its order, reads back as saved, and a later
    // pending interruption is the vLAPIC's.
    vp.set_registers(&names, &[pic, 1]).unwrap();
    vp.get_registers(&names, &mut values).unwrap();
    assert_eq!(values, [pic, 1]);
    vp.set_registers(&[origin, pending], &[1, pic]).unwrap();
    assert_eq!(fake.register(id, 0, origin.0), 0);
    // A run that leaves the delivery pending keeps its origin, and one that leaves none doesn't.
    vp.set_registers(&names, &[pic, 1]).unwrap();
    partition.finalize().unwrap();
    fake.on_run(id, 0, |_| {});
    fake.on_run(id, 0, |run| run.registers.pending_interruption.0 = 0);
    vp.dispatch().unwrap();
    assert_eq!(fake.register(id, 0, origin.0), 1);
    vp.dispatch().unwrap();
    assert_eq!(fake.register(id, 0, origin.0), 0);
    // A stage A VP has no PIC origin.
    let stage_a = hv.create_partition().unwrap();
    let vp = stage_a.create_vp(0).unwrap();
    let error = vp.get_registers(&[origin], &mut values[..1]).unwrap_err();
    assert_eq!(error.status(), Some(Status::UNKNOWN_REGISTER_NAME));
    let error = vp.set_registers(&names, &[pic, 0]).unwrap_err();
    assert_eq!(error.status(), Some(Status::UNKNOWN_REGISTER_NAME));
    assert_eq!(fake.register(stage_a.id().0, 0, pending.0), 0);
}

#[test]
fn reads_and_writes_the_events_that_hv_holds_for_a_stage_a_vp() {
    let fake = FakeHv::new();
    let info = |features| uapi::Info {
        features,
        max_vps: 256,
        ..Default::default()
    };
    fake.set_info(info(Features::APIC.0 | Features::HELD_EVENTS.0));
    let hv = Hv::with_device(fake.clone());
    let partition = hv.create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    for interrupt in [
        Interrupt::Nmi,
        Interrupt::Fixed(0x41),
        Interrupt::Fixed(0x90),
    ] {
        partition.assert_interrupt(0, interrupt).unwrap();
    }
    let names = [RegisterName::HELD_EVENTS0, RegisterName::HELD_EVENTS1];
    let events = [HeldEvents::NMI | 1 << 0x41, 1 << 0x10];
    let mut held = [0; 2];
    vp.get_registers(&names, &mut held).unwrap();
    assert_eq!(held, events);
    // A reserved bit fails the call whole, and a write replaces its own register's events alone.
    let error = vp.set_registers(&names, &[1, 0]).unwrap_err();
    assert_eq!(error.status(), Some(Status::INVALID_REGISTER_VALUE));
    vp.set_registers(&names[..1], &[1 << 0x30]).unwrap();
    vp.get_registers(&names, &mut held).unwrap();
    assert_eq!(held, [1 << 0x30, events[1]]);
    // Neither a stage B VP nor an hv that doesn't report the registers has them.
    let stage_b = hv
        .create_partition_with(CreatePartitionInput::FLAG_APIC)
        .unwrap();
    let other = stage_b.create_vp(0).unwrap();
    let error = other.get_registers(&names, &mut held).unwrap_err();
    assert_eq!(error.status(), Some(Status::UNKNOWN_REGISTER_NAME));
    fake.set_info(info(Features::APIC.0));
    let error = vp.set_registers(&names, &[0, 0]).unwrap_err();
    assert_eq!(error.status(), Some(Status::UNKNOWN_REGISTER_NAME));
}

#[test]
fn restores_a_stage_b_vps_latched_init_and_sipi_after_its_activity() {
    let fake = FakeHv::new();
    let info = |features| uapi::Info {
        features,
        max_vps: 256,
        ..Default::default()
    };
    fake.set_info(info(Features::APIC.0 | Features::LATCHED_INIT_SIPI.0));
    let hv = Hv::with_device(fake.clone());
    let partition = hv
        .create_partition_with(CreatePartitionInput::FLAG_APIC)
        .unwrap();
    let vp = partition.create_vp(0).unwrap();
    let names = [
        RegisterName::INTERNAL_ACTIVITY_STATE,
        RegisterName::LATCHED_INIT_SIPI,
    ];
    let [activity, latched] = names;
    let both = LatchedInitSipi::INIT | LatchedInitSipi::SIPI | 0x9a << 8;
    let mut values = [0; 2];
    vp.set_registers(&names, &[1, both]).unwrap();
    vp.get_registers(&names, &mut values).unwrap();
    assert_eq!(values, [1, both]);
    // A vector without a SIPI, and a reserved bit, fail the call whole.
    for value in [LatchedInitSipi::INIT | 0x9a << 8, both | 1 << 2] {
        let error = vp.set_registers(&names, &[0, value]).unwrap_err();
        assert_eq!(error.status(), Some(Status::INVALID_REGISTER_VALUE));
    }
    vp.get_registers(&names, &mut values).unwrap();
    assert_eq!(values, [1, both]);
    // The activity clears the latches, even if it's the same, and so does the APIC state.
    vp.set_registers(&[latched, activity], &[both, 1]).unwrap();
    vp.get_registers(&names, &mut values).unwrap();
    assert_eq!(values, [1, 0]);
    vp.set_registers(&[latched], &[both]).unwrap();
    vp.set_apic_state(&vp.apic_state().unwrap()).unwrap();
    vp.get_registers(&names, &mut values).unwrap();
    assert_eq!(values, [1, 0]);
    // Neither a stage A VP nor an hv that doesn't report the register has it.
    let stage_a = hv.create_partition().unwrap();
    let other = stage_a.create_vp(0).unwrap();
    let error = other.get_registers(&names, &mut values).unwrap_err();
    assert_eq!(error.status(), Some(Status::UNKNOWN_REGISTER_NAME));
    fake.set_info(info(Features::APIC.0));
    let error = vp.set_registers(&names, &[0, 0]).unwrap_err();
    assert_eq!(error.status(), Some(Status::UNKNOWN_REGISTER_NAME));
}

#[test]
fn shares_a_vps_tsc_write_with_the_partition() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let first = partition.create_vp(0).unwrap();
    let second = partition.create_vp(1).unwrap();
    let tsc = |vp: &Vp| {
        let mut value = [0];
        vp.get_registers(&[RegisterName::TSC], &mut value).unwrap();
        value[0] as u64
    };
    let host = tsc(&first);
    first.set_registers(&[RegisterName::TSC], &[5]).unwrap();
    assert_eq!((tsc(&first), tsc(&second)), (5, 5));
    let id = partition.id().0;
    let fakes = [0, 1].map(|vp| fake.register(id, vp, RegisterName::TSC.0));
    assert_eq!(fakes, [5, 5]);
    let offset = partition.property(Property::TSC_OFFSET).unwrap();
    assert_eq!(offset, 5u64.wrapping_sub(host));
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

#[test]
fn sets_the_apic_timers_frequency_of_a_stage_b_partition_before_its_first_vp() {
    let fake = FakeHv::new();
    let info = |features| uapi::Info {
        features,
        max_vps: 256,
        tsc_frequency: 1_000_000_000,
        ..Default::default()
    };
    fake.set_info(info(Features::APIC.0 | Features::APIC_FREQUENCY.0));
    let hv = Hv::with_device(fake.clone());
    let apic = CreatePartitionInput::FLAG_APIC;
    let (stage_a, stage_b) = (hv.create_partition(), hv.create_partition_with(apic));
    let (stage_a, stage_b) = (stage_a.unwrap(), stage_b.unwrap());
    let frequency = Property::APIC_FREQUENCY;
    let refused = |result: libhv::Result<()>, status| {
        assert_eq!(result.unwrap_err().status(), Some(status));
    };
    assert_eq!(stage_b.property(frequency).unwrap(), 0);
    stage_b.set_property(frequency, 200_000_000).unwrap();
    let range = Status::PROPERTY_VALUE_OUT_OF_RANGE;
    refused(stage_b.set_property(frequency, 1_000_000_000), range);
    let unavailable = Status::FEATURE_UNAVAILABLE;
    refused(stage_a.set_property(frequency, 1), unavailable);
    let _vp = stage_b.create_vp(0).unwrap();
    refused(stage_b.set_property(frequency, 0), Status::OBJECT_IN_USE);
    assert_eq!(stage_b.property(frequency).unwrap(), 200_000_000);
    // An hv that doesn't report the property doesn't know it.
    fake.set_info(info(Features::APIC.0));
    let error = stage_b.property(frequency).unwrap_err();
    assert_eq!(error.status(), Some(Status::UNKNOWN_PROPERTY));
}
