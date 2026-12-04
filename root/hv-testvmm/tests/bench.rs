// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! `hv-testvmm --bench` and `--bench-map` on libhv's fake device: the bench devices' completions,
//! the maps and unmaps, and the lines that report their round trips.

use hv_testvmm::{BENCH_MMIO, BENCH_PORT, MAP_ROUNDS, PAYLOAD, TestVm, bench_map, report};
use libhv::Hv;
use libhv::hv_abi::message::{
    AccessType, ExecutionState, InterceptHeader, IoPortIntercept, MemoryIntercept, Message,
    MessageType,
};
use libhv::hv_abi::register::SegmentRegister;
use libhv::hv_abi::vp::VpIndex;
use libhv_fake::{FakeHv, message};

/// The payload: `mov [rdi], eax` at its start, then `out dx, al`.
const PAYLOAD_BYTES: [u8; 3] = [0x89, 0x07, 0xee];

fn header(rip: u64, access_type: AccessType, length: u8) -> InterceptHeader {
    InterceptHeader {
        vp: VpIndex(0),
        instruction_length_and_cr8: length,
        access_type,
        execution_state: ExecutionState::default(),
        cs: SegmentRegister::default(),
        rip,
        rflags: 2,
    }
}

/// `OUT` of a byte to `port`, at `rip`.
fn out(port: u16, value: u8, rip: u64) -> Message {
    let io = IoPortIntercept {
        header: header(rip, AccessType::WRITE, 1),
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

/// An access to unmapped guest address `gpa` by the instruction at `rip`, reported without its
/// length or any of its bytes, which hv-testvmm reads at `rip` itself.
fn unmapped(gpa: u64, access_type: AccessType, rip: u64) -> Message {
    let memory = MemoryIntercept {
        header: header(rip, access_type, 0),
        cache_type: 0,
        instruction_byte_count: 0,
        access_info: 0,
        tpr_priority: 0,
        reserved: 0,
        gva: gpa,
        gpa,
        instruction_bytes: [0; 16],
    };
    message(MessageType::UNMAPPED_GPA, memory)
}

/// A VM of 16 MiB with the bench payload, and its partition's ID, on a fake hv that supports PAE
/// and long mode for children.
fn vm() -> (FakeHv, TestVm, u64) {
    let fake = FakeHv::new();
    fake.set_supported_cpuid(1, 0, [0, 0, 0, 1 << 6]);
    fake.set_supported_cpuid(0x8000_0001, 0, [0, 0, 0, 1 << 29]);
    let vm = TestVm::new(&Hv::with_device(fake.clone()), 16, &PAYLOAD_BYTES).unwrap();
    let id = fake.partitions()[0];
    (fake, vm, id)
}

#[test]
fn completes_the_bench_devices_writes_and_times_them() {
    let (fake, mut vm, id) = vm();
    fake.on_run(id, 0, |run| {
        *run.message = unmapped(BENCH_MMIO + 8, AccessType::WRITE, PAYLOAD)
    });
    fake.on_run(id, 0, |run| {
        assert_eq!(run.registers.rip, PAYLOAD + 2);
        *run.message = out(BENCH_PORT, 0, PAYLOAD + 2);
    });
    fake.on_run(id, 0, |run| {
        assert_eq!(run.registers.rip, PAYLOAD + 3);
        *run.message = out(0xe9, b'k', PAYLOAD + 3);
    });
    fake.on_run(id, 0, |run| *run.message = out(0xf4, 0, PAYLOAD + 4));
    let mut console = Vec::new();
    let (status, trips) = vm.run_bench(&mut console).unwrap();
    assert_eq!((status, console.as_slice()), (0, &b"k"[..]));
    assert_eq!((trips.pio.len(), trips.mmio.len()), (1, 1));
}

#[test]
fn refuses_other_accesses_to_the_bench_page() {
    let (fake, mut vm, id) = vm();
    let accesses = [
        // A read, and a write by another instruction than `mov [rdi], eax`.
        unmapped(BENCH_MMIO, AccessType::READ, PAYLOAD),
        unmapped(BENCH_MMIO, AccessType::WRITE, PAYLOAD + 1),
    ];
    for access in accesses {
        fake.on_run(id, 0, move |run| *run.message = access);
        let error = vm.run_bench(&mut Vec::new()).unwrap_err().to_string();
        assert!(error.contains("bench page"), "{error}");
        // The error names the address accessed, not only the instruction's.
        assert!(error.contains(&format!("{BENCH_MMIO:#x}")), "{error}");
    }
    // Another unmapped page isn't the bench device's.
    let elsewhere = unmapped(BENCH_MMIO - 0x1000, AccessType::WRITE, PAYLOAD);
    fake.on_run(id, 0, move |run| *run.message = elsewhere);
    let error = vm.run_bench(&mut Vec::new()).unwrap_err().to_string();
    assert!(error.contains("exited unexpectedly"), "{error}");
}

#[test]
fn reports_the_median_and_the_99th_percentile() {
    let mut out = Vec::new();
    report(&mut out, "run-vp-pio", &mut [30, 10, 20]).unwrap();
    report(&mut out, "run-vp-mmio", &mut []).unwrap();
    let out = String::from_utf8(out).unwrap();
    assert_eq!(out, "perf: run-vp-pio n=3 median=20 p99=30 unit=tsc\n");
}

#[test]
fn maps_and_unmaps_each_kind_of_memory_and_reports_the_round_trips() {
    let fake = FakeHv::new();
    let mut out = Vec::new();
    bench_map(&Hv::with_device(fake.clone()), 4, &mut out).unwrap();
    // Each kind's partition is gone.
    assert_eq!(fake.partitions(), []);
    let out = String::from_utf8(out).unwrap();
    let lines: Vec<_> = out
        .lines()
        .map(|line| line.split(' ').take(3).collect::<Vec<_>>())
        .collect();
    let (maps, unmaps) = (format!("n={}", MAP_ROUNDS - 1), format!("n={MAP_ROUNDS}"));
    let expected = [
        ["perf:", "map-size", "mib=4"],
        ["perf:", "map-large-first", "n=1"],
        ["perf:", "map-large", &maps],
        ["perf:", "unmap-large", &unmaps],
        ["perf:", "map-small-first", "n=1"],
        ["perf:", "map-small", &maps],
        ["perf:", "unmap-small", &unmaps],
    ];
    assert_eq!(lines, expected);
}

#[test]
fn refuses_to_map_odd_or_out_of_range_sizes() {
    let fake = FakeHv::new();
    for mib in [0, 3, 4098] {
        let error = bench_map(&Hv::with_device(fake.clone()), mib, &mut Vec::new()).unwrap_err();
        assert!(error.to_string().contains("even number of MiB"), "{error}");
    }
    assert_eq!(fake.partitions(), []);
}
