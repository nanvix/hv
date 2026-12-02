// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VPs: creating and deleting them with their run pages, dispatching them, and their exits.

use std::io;
use std::sync::atomic::Ordering;

use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::message::{
    AccessType, ExecutionState, InterceptHeader, IoPortIntercept, MessageType,
};
use libhv::hv_abi::register::SegmentRegister;
use libhv::hv_abi::run_page::RegisterPage;
use libhv::hv_abi::vp::VpIndex;
use libhv::{DispatchOutcome, Exit, Hv, Partition, Vp};
use libhv_fake::{FakeHv, message};

fn header(rip: u64) -> InterceptHeader {
    InterceptHeader {
        vp: VpIndex(0),
        instruction_length_and_cr8: 1,
        access_type: AccessType::WRITE,
        execution_state: ExecutionState::default(),
        cs: SegmentRegister::default(),
        rip,
        rflags: 2,
    }
}

/// A finalized partition with VP 0.
fn partition(fake: &FakeHv) -> (Partition, Vp) {
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    partition.finalize().unwrap();
    (partition, vp)
}

#[test]
fn creates_dispatches_and_deletes_a_vp() {
    let fake = FakeHv::new();
    let (partition, mut vp) = partition(&fake);
    let id = partition.id().0;
    assert_eq!(fake.vps(id), [0]);
    assert_eq!(fake.mapped_run_pages(), 1);
    let halt = message(MessageType::X64_HALT, header(0x1001));
    fake.on_run(id, 0, move |page| page.control.message = halt);
    assert_eq!(vp.dispatch().unwrap(), DispatchOutcome::Exit);
    let Exit::Halt(halt) = vp.exit() else {
        panic!("the exit isn't a halt");
    };
    assert_eq!(halt.rip, 0x1001);
    drop(vp);
    assert!(fake.vps(id).is_empty());
    assert_eq!(fake.mapped_run_pages(), 0);
}

#[test]
fn completes_an_exit_in_the_run_page() {
    let fake = FakeHv::new();
    let (partition, mut vp) = partition(&fake);
    let id = partition.id().0;
    let out = IoPortIntercept {
        header: header(0x1000),
        port: 0xe9,
        access_info: 1,
        instruction_byte_count: 0,
        reserved: 0,
        rax: u64::from(b'H'),
        instruction_bytes: [0; 16],
        ds: SegmentRegister::default(),
        es: SegmentRegister::default(),
        rcx: 0,
        rsi: 0,
        rdi: 0,
    };
    let out = message(MessageType::X64_IO_PORT_INTERCEPT, out);
    fake.on_run(id, 0, move |page| page.control.message = out);
    fake.on_run(id, 0, |page| {
        assert_eq!(page.registers.rip, 0x1001);
        assert_eq!(
            page.registers.dirty,
            RegisterPage::DIRTY_INSTRUCTION_POINTER
        );
    });
    assert_eq!(vp.dispatch().unwrap(), DispatchOutcome::Exit);
    let Exit::IoPort(out) = vp.exit() else {
        panic!("the exit isn't port I/O");
    };
    assert_eq!((out.port, out.rax), (0xe9, u64::from(b'H')));
    let next = out.header.rip + 1;
    let registers = &mut vp.run_page().registers;
    registers.rip = next;
    registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
    vp.dispatch().unwrap();
}

#[test]
fn immediate_exit_cancels_dispatches_until_cleared() {
    let fake = FakeHv::new();
    let (partition, mut vp) = partition(&fake);
    let halt = message(MessageType::X64_HALT, header(0));
    fake.on_run(partition.id().0, 0, move |page| page.control.message = halt);
    vp.immediate_exit().store(1, Ordering::Relaxed);
    assert_eq!(vp.dispatch().unwrap(), DispatchOutcome::Cancelled);
    assert_eq!(vp.dispatch().unwrap(), DispatchOutcome::Cancelled);
    vp.immediate_exit().store(0, Ordering::Relaxed);
    assert_eq!(vp.dispatch().unwrap(), DispatchOutcome::Exit);
    assert!(matches!(vp.exit(), Exit::Halt(_)));
}

#[test]
fn reports_messages_that_v0_does_not_define() {
    let fake = FakeHv::new();
    let (partition, mut vp) = partition(&fake);
    let unknown = message(MessageType(0x8000_1234), 0u64);
    fake.on_run(partition.id().0, 0, move |page| {
        page.control.message = unknown
    });
    vp.dispatch().unwrap();
    let Exit::Other(message) = vp.exit() else {
        panic!("v0 defines no message 0x8000_1234");
    };
    assert_eq!(message.header.kind, MessageType(0x8000_1234));
}

#[test]
fn a_dispatch_in_setup_fails_with_hvs_status() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let vp = partition.create_vp(0).unwrap();
    let error = vp.dispatch().unwrap_err();
    assert_eq!(error.request(), "RUN_VP");
    assert_eq!(error.status(), Some(Status::INVALID_PARTITION_STATE));
    assert_eq!(error.kind(), io::ErrorKind::ResourceBusy);
}
