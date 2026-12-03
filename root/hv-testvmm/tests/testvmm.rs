// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-testvmm on libhv's fake device: the payload's machine, and the run loop's port I/O.

use hv_testvmm::{PAYLOAD, TestVm};
use libhv::Hv;
use libhv::hv_abi::message::{
    AccessType, ExecutionState, InterceptHeader, IoPortIntercept, Message, MessageType,
};
use libhv::hv_abi::register::{RegisterName, SegmentRegister};
use libhv::hv_abi::vp::VpIndex;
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

/// `OUT` of a byte to `port`, at `rip`.
fn out(port: u16, value: u8, rip: u64) -> Message {
    let io = IoPortIntercept {
        header: header(rip),
        port,
        access_info: 1,
        instruction_byte_count: 0,
        reserved: 0,
        rax: value.into(),
        instruction_bytes: [0; 16],
        ds: SegmentRegister::default(),
        es: SegmentRegister::default(),
        rcx: 0,
        rsi: 0,
        rdi: 0,
    };
    message(MessageType::X64_IO_PORT_INTERCEPT, io)
}

/// A fake hv that supports PAE and long mode for children.
fn fake() -> FakeHv {
    let fake = FakeHv::new();
    fake.set_supported_cpuid(1, 0, [0, 0, 0, 1 << 6]);
    fake.set_supported_cpuid(0x8000_0001, 0, [0, 0, 0, 1 << 29]);
    fake
}

/// A VM of 16 MiB with a 100-byte payload, and its partition's ID.
fn vm(fake: &FakeHv) -> (TestVm, u64) {
    let vm = TestVm::new(&Hv::with_device(fake.clone()), 16, &[0xf4; 100]).unwrap();
    (vm, fake.partitions()[0])
}

fn read_u64(fake: &FakeHv, partition: u64, gpa: u64) -> u64 {
    let mut bytes = [0; 8];
    fake.read_guest(partition, gpa, &mut bytes);
    u64::from_le_bytes(bytes)
}

#[test]
fn sets_up_the_payloads_machine() {
    let fake = fake();
    let (_vm, id) = vm(&fake);
    let memory = &fake.mappings(id)[0];
    assert_eq!(
        (memory.gpa, memory.size, memory.access),
        (0, 16 << 20, 0b111)
    );
    let mut payload = [0; 100];
    fake.read_guest(id, PAYLOAD, &mut payload);
    assert_eq!(payload, [0xf4; 100]);
    // The PML4's first entry, the PDPT's, and the 2 MiB pages of the first GiB.
    assert_eq!(read_u64(&fake, id, 0x1000), 0x2003);
    assert_eq!(read_u64(&fake, id, 0x2000), 0x3003);
    assert_eq!(read_u64(&fake, id, 0x3008), 0x20_0083);
    let register = |name: RegisterName| fake.register(id, 0, name.0);
    assert_eq!(register(RegisterName::RIP), PAYLOAD.into());
    assert_eq!(register(RegisterName::RSP), 16 << 20);
    assert_eq!(register(RegisterName::CR3), 0x1000);
    assert_eq!(register(RegisterName::EFER), 0x500);
    let cpuid = fake.cpuid(id, 0).into_iter();
    let leaves: Vec<_> = cpuid
        .map(|entry| (entry.leaf, entry.result.eax, entry.result.edx))
        .collect();
    // hv's PAE and long mode, and the highest leaves, which hv-testvmm sets.
    let expected = [
        (0, 1, 0),
        (1, 0, 1 << 6),
        (0x8000_0000, 0x8000_0001, 0),
        (0x8000_0001, 0, 1 << 29),
    ];
    assert_eq!(leaves, expected);
    assert!(fake.is_finalized(id));
}

#[test]
fn prints_until_the_payload_exits() {
    let fake = fake();
    let (mut vm, id) = vm(&fake);
    let start = PAYLOAD;
    fake.on_run(id, 0, move |run| *run.message = out(0xe9, b'h', start));
    fake.on_run(id, 0, move |run| {
        assert_eq!(run.registers.rip, start + 1);
        *run.message = out(0xe9, b'i', start + 1);
    });
    fake.on_run(id, 0, move |run| {
        assert_eq!(run.registers.rip, start + 2);
        *run.message = out(0xf4, 3, start + 2);
    });
    let mut console = Vec::new();
    assert_eq!(vm.run(&mut console).unwrap(), 3);
    assert_eq!(console, b"hi");
}

#[test]
fn fails_when_the_payload_halts_or_strays() {
    let fake = fake();
    let (mut vm, id) = vm(&fake);
    let halt = message(MessageType::X64_HALT, header(PAYLOAD));
    fake.on_run(id, 0, move |run| *run.message = halt);
    let error = vm.run(&mut Vec::new()).unwrap_err().to_string();
    assert!(error.contains("halted"), "{error}");
    fake.on_run(id, 0, |run| *run.message = out(0x80, 0, PAYLOAD));
    let error = vm.run(&mut Vec::new()).unwrap_err().to_string();
    assert!(error.contains("port 0x80"), "{error}");
}

#[test]
fn refuses_a_payload_that_does_not_fit() {
    let hv = Hv::with_device(FakeHv::new());
    let error = TestVm::new(&hv, 2, &[0; 1 << 20])
        .err()
        .unwrap()
        .to_string();
    assert!(error.contains("doesn't fit"), "{error}");
}

#[test]
fn refuses_an_hv_without_long_mode() {
    let fake = FakeHv::new();
    fake.set_supported_cpuid(1, 0, [0, 0, 0, 1 << 6]);
    let error = TestVm::new(&Hv::with_device(fake.clone()), 16, &[0xf4; 100])
        .err()
        .unwrap()
        .to_string();
    assert!(error.contains("long mode"), "{error}");
    assert!(fake.partitions().is_empty());
}
