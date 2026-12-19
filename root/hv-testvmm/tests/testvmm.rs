// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-testvmm on libhv's fake device: the payload's machine, the run loop's port I/O, the map
//! stress, and the GPA probes.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

use hv_testvmm::{
    ANSWER, FLUSH_GPA, PAYLOAD, READY_PORT, STOP, TestVm, WINDOW, WINDOW_PAGES, probes,
};
use libhv::Hv;
use libhv::hv_abi::message::{
    AccessType, ExecutionState, InterceptHeader, IoPortIntercept, MemoryIntercept, Message,
    MessageType,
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
fn ends_with_the_reset_status_when_the_payload_resets() {
    let fake = fake();
    let (mut vm, id) = vm(&fake);
    let start = PAYLOAD;
    fake.on_run(id, 0, move |run| *run.message = out(0xe9, b'r', start));
    // A write without RST_CPU only selects the reset's kind, as Linux's `reboot=pci` first does.
    fake.on_run(id, 0, move |run| {
        assert_eq!(run.registers.rip, start + 1);
        *run.message = out(0xcf9, 0x02, start + 1);
    });
    fake.on_run(id, 0, move |run| {
        assert_eq!(run.registers.rip, start + 2);
        *run.message = out(0xcf9, 0x06, start + 2);
    });
    // hvctl's services take status 3 for a reset, as OpenVMM's (docs/hvctl.md).
    let mut console = Vec::new();
    assert_eq!(vm.run(&mut console).unwrap(), 3);
    assert_eq!(console, b"r");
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

/// A read of `gpa`, which the partition doesn't map, at `rip`.
fn unmapped(gpa: u64, rip: u64) -> Message {
    let memory = MemoryIntercept {
        header: header(rip),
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

/// A VM of 16 MiB with the map stress's window, and its partition's ID.
fn stress_vm(fake: &FakeHv) -> (TestVm, u64) {
    let vm = TestVm::with_window(&Hv::with_device(fake.clone()), 16, &[0xf4; 100]).unwrap();
    (vm, fake.partitions()[0])
}

#[test]
fn maps_the_window_page_by_page() {
    let fake = fake();
    let (_vm, id) = stress_vm(&fake);
    let mappings = fake.mappings(id);
    // The VM's memory, the window's pages, and the flush page.
    assert_eq!(mappings.len(), 2 + WINDOW_PAGES);
    for (page, mapping) in (0..).zip(&mappings[1..=WINDOW_PAGES]) {
        let expected = (WINDOW + page * 0x1000, 0x1000, 0b011);
        assert_eq!((mapping.gpa, mapping.size, mapping.access), expected);
    }
    let flush = &mappings[1 + WINDOW_PAGES];
    assert_eq!(
        (flush.gpa, flush.size, flush.access),
        (FLUSH_GPA, 0x1000, 0b011)
    );
    let error = TestVm::with_window(&Hv::with_device(fake.clone()), 64, &[0xf4; 100])
        .err()
        .unwrap()
        .to_string();
    assert!(error.contains("at most 32 MiB"), "{error}");
}

/// The VM's stop word, which the map stress sets with a release store, read with an acquire load
/// through the VMM's own mapping of the VM's memory, the partition's first.
fn stopped(fake: &FakeHv, partition: u64) -> bool {
    let memory = fake.mappings(partition)[0].user_address;
    // SAFETY: The stop word is in the VM's memory, which the VM keeps alive and aligned, and which
    // the map stress accesses only atomically.
    let word = unsafe { AtomicU64::from_ptr((memory + STOP) as *mut u64) };
    word.load(Ordering::Acquire) != 0
}

#[test]
fn runs_the_map_stress_until_the_payload_stops() {
    let fake = fake();
    let (mut vm, id) = stress_vm(&fake);
    // The first run says that the payload has touched every page, which starts the rounds.
    fake.on_run(id, 0, |run| *run.message = out(READY_PORT, 0, PAYLOAD));
    // The second reads a page of the window that the stress has unmapped, unless the rounds end
    // before it sees one; the third waits for the stop word, and exits with status 0.
    let saw = Arc::new(AtomicBool::new(false));
    let (watch, seen) = (fake.clone(), saw.clone());
    fake.on_run(id, 0, move |run| {
        *run.message = loop {
            let mapped: Vec<_> = watch.mappings(id).iter().map(|m| m.gpa).collect();
            let mut window = (0..WINDOW_PAGES as u64).map(|page| WINDOW + page * 0x1000);
            if let Some(gpa) = window.find(|gpa| !mapped.contains(gpa)) {
                seen.store(true, Ordering::Relaxed);
                break unmapped(gpa + 8, PAYLOAD + 1);
            }
            if stopped(&watch, id) {
                break out(0xf4, 0, PAYLOAD + 1);
            }
            thread::yield_now();
        };
    });
    let watch = fake.clone();
    fake.on_run(id, 0, move |run| {
        while !stopped(&watch, id) {
            thread::yield_now();
        }
        *run.message = out(0xf4, 0, PAYLOAD + 1);
    });
    let mut console = Vec::new();
    assert_eq!(vm.run_map_stress(64, &mut console).unwrap(), 0);
    let console = String::from_utf8(console).unwrap();
    let exits = usize::from(saw.load(Ordering::Relaxed));
    let summary =
        format!("hv-testvmm: map stress: 64 rounds; exits for an unmapped page: {exits}; CPUs: ");
    let cpus: usize = console
        .split_once(&summary)
        .and_then(|(_, rest)| rest.lines().next()?.parse().ok())
        .unwrap_or_else(|| panic!("{console}"));
    // The VP's thread starts on a CPU, and each exit moves it to the next one that it may run on,
    // if it has another (hv-testvmm's unit tests check the moves).
    assert!((1..=1 + exits).contains(&cpus), "{console}");
    // The stress mapped every page back.
    assert_eq!(fake.mappings(id).len(), 2 + WINDOW_PAGES);
}

#[test]
fn ends_the_map_stress_when_the_payload_exits() {
    let fake = fake();
    let (mut vm, id) = stress_vm(&fake);
    // A payload that read a sentinel exits with status 2 at once: the stress stops early.
    fake.on_run(id, 0, |run| *run.message = out(0xf4, 2, PAYLOAD));
    let mut console = Vec::new();
    assert_eq!(vm.run_map_stress(u32::MAX, &mut console).unwrap(), 2);
    assert_eq!(fake.mappings(id).len(), 2 + WINDOW_PAGES);
}

#[test]
fn fails_the_map_stress_when_the_payload_stops_before_its_rounds() {
    let early = "the payload exited with status 0 before the stress's rounds were done";
    // Before it says that it's ready.
    {
        let fake = fake();
        let (mut vm, id) = stress_vm(&fake);
        fake.on_run(id, 0, |run| *run.message = out(0xf4, 0, PAYLOAD));
        let error = vm.run_map_stress(64, &mut Vec::new()).unwrap_err();
        assert!(error.to_string().contains(early), "{error}");
    }
    // While the stress has a page unmapped: rounds that never end leave one unmapped, in turn.
    {
        let fake = fake();
        let (mut vm, id) = stress_vm(&fake);
        fake.on_run(id, 0, |run| *run.message = out(READY_PORT, 0, PAYLOAD));
        let watch = fake.clone();
        fake.on_run(id, 0, move |run| {
            let window = (0..WINDOW_PAGES as u64).map(|page| WINDOW + page * 0x1000);
            let window: Vec<_> = window.collect();
            while window
                .iter()
                .all(|gpa| watch.mappings(id).iter().any(|m| m.gpa == *gpa))
            {
                thread::yield_now();
            }
            *run.message = out(0xf4, 0, PAYLOAD + 1);
        });
        let error = vm.run_map_stress(u32::MAX, &mut Vec::new()).unwrap_err();
        assert!(error.to_string().contains(early), "{error}");
        assert_eq!(fake.mappings(id).len(), 2 + WINDOW_PAGES);
    }
}

/// probe-payload's probes: `mov rax, [rdi]` and `mov [rdi], rax`.
const READ: [u8; 3] = [0x48, 0x8b, 0x07];
const WRITE: [u8; 3] = [0x48, 0x89, 0x07];
/// RDI's index in the register page's general-purpose registers.
const RDI: usize = 7;

/// An exit for an unmapped page at `gpa`, from an access of `access_type` by the instruction
/// `bytes`, at `rip`.
fn access(access_type: AccessType, bytes: &[u8], gpa: u64, rip: u64) -> Message {
    let mut instruction_bytes = [0; 16];
    instruction_bytes[..bytes.len()].copy_from_slice(bytes);
    let memory = MemoryIntercept {
        header: InterceptHeader {
            access_type,
            ..header(rip)
        },
        cache_type: 0,
        instruction_byte_count: bytes.len() as u8,
        access_info: 0,
        tpr_priority: 0,
        reserved: 0,
        gva: gpa,
        gpa,
        instruction_bytes,
    };
    message(MessageType::UNMAPPED_GPA, memory)
}

/// A VM of `memory_mib` MiB for the probes, and its partition's ID. Its payload holds the probes as
/// probe-payload does, the read at [`PAYLOAD`] and the write after it, which the VMM reads at RIP.
fn probe_vm(fake: &FakeHv, memory_mib: u64) -> (TestVm, u64) {
    let mut payload = [0xf4; 100];
    payload[..3].copy_from_slice(&READ);
    payload[3..6].copy_from_slice(&WRITE);
    let vm = TestVm::new(&Hv::with_device(fake.clone()), memory_mib, &payload).unwrap();
    (vm, fake.partitions()[0])
}

/// Scripts the payload's runs on partition `id`: a read and then a write of each of `gpas`, in
/// turn, then its exit with status 0. Each run notes RAX and RIP as the VP starts it, after the
/// probe before it. The reads' exits carry their instruction's bytes, and the writes' carry none,
/// as hv's DispatchVp's exits do today.
fn script_probes(fake: &FakeHv, id: u64, gpas: &[u64]) -> Arc<Mutex<Vec<(u64, u64)>>> {
    let seen = Arc::new(Mutex::new(Vec::new()));
    let probes = gpas
        .iter()
        .flat_map(|&gpa| -> [(u64, AccessType, &'static [u8], u64); 2] {
            [
                (gpa, AccessType::READ, &READ, PAYLOAD),
                (gpa, AccessType::WRITE, &[], PAYLOAD + 3),
            ]
        });
    for (gpa, kind, bytes, rip) in probes {
        let saw = seen.clone();
        fake.on_run(id, 0, move |run| {
            let registers = &mut *run.registers;
            saw.lock().unwrap().push((registers.gp[0], registers.rip));
            registers.gp[RDI] = gpa;
            *run.message = access(kind, bytes, gpa, rip);
        });
    }
    let saw = seen.clone();
    fake.on_run(id, 0, move |run| {
        saw.lock()
            .unwrap()
            .push((run.registers.gp[0], run.registers.rip));
        *run.message = out(0xf4, 0, PAYLOAD);
    });
    seen
}

#[test]
fn answers_the_payloads_probes() {
    let fake = fake();
    let (mut vm, id) = probe_vm(&fake, 16);
    // probe-payload's: every page of 16 MiB's first MiB, then every MiB up to 1 GiB.
    let gpas: Vec<_> = probes().collect();
    assert_eq!(gpas.len(), 256 + 1007);
    let seen = script_probes(&fake, id, &gpas);
    let mut console = Vec::new();
    assert_eq!(vm.run_probes(&mut console).unwrap(), 0);
    // After each probe, the VP runs past it, with the last read's answer in RAX.
    let seen = seen.lock().unwrap();
    let answers = (1..seen.len()).map(|run| {
        let rip = if run % 2 == 1 {
            PAYLOAD + 3
        } else {
            PAYLOAD + 6
        };
        (ANSWER ^ gpas[(run - 1) / 2], rip)
    });
    assert!(seen[1..].iter().copied().eq(answers));
    let console = String::from_utf8(console).unwrap();
    let summary = "hv-testvmm: probes: 1263 reads and 1263 writes of unmapped GPAs exited";
    assert!(console.contains(summary), "{console}");
}

#[test]
fn fails_the_probes_on_an_exit_that_isnt_one() {
    let gpas: Vec<_> = probes().take(3).collect();
    let gpa = gpas[0];
    // Each case: the VM's memory, RDI, the first exit, and what the error says.
    let cases = [
        (32, gpa, out(0xf4, 0, PAYLOAD), "need at most 16 MiB"),
        (
            16,
            gpa,
            out(0xf4, 0, PAYLOAD),
            "status 0 after 0 reads and 0 writes of its 1263 probes",
        ),
        (
            16,
            gpa - 0x1000,
            access(AccessType::READ, &READ, gpa - 0x1000, PAYLOAD),
            "where the payload's next probe is of 0x1000000",
        ),
        (
            16,
            gpa,
            access(AccessType::READ, &WRITE, gpa, PAYLOAD),
            "isn't its probe",
        ),
        (
            16,
            gpa,
            access(AccessType::WRITE, &WRITE, gpa, PAYLOAD),
            "isn't its probe",
        ),
        (
            16,
            gpa,
            access(AccessType::READ, &READ[..2], gpa, PAYLOAD + 3),
            "isn't its probe",
        ),
        (
            16,
            gpa,
            access(AccessType::READ, &[], gpa, 64 << 20),
            "isn't its probe",
        ),
        (
            16,
            gpa + 8,
            access(AccessType::READ, &READ, gpa, PAYLOAD),
            "for the payload's probe of",
        ),
    ];
    for (memory_mib, rdi, exit, expected) in cases {
        let fake = fake();
        let (mut vm, id) = probe_vm(&fake, memory_mib);
        fake.on_run(id, 0, move |run| {
            run.registers.gp[RDI] = rdi;
            *run.message = exit;
        });
        let error = vm.run_probes(&mut Vec::new()).unwrap_err().to_string();
        assert!(error.contains(expected), "{error}");
    }
    // A probe that doesn't exit, as one of memory that hv mapped by mistake, whose word happens to
    // be the answer: the next exit isn't the probe that the VMM waits for. And an exit with status
    // 0 before all the probes.
    let next = format!("where the payload's next probe is of {:#x}", gpas[1]);
    let skipped = [gpas[0], gpas[2]];
    let cases: [(&[u64], &str); 2] = [
        (&skipped, &next),
        (
            &gpas[..1],
            "status 0 after 1 reads and 1 writes of its 1263 probes",
        ),
    ];
    for (scripted, expected) in cases {
        let fake = fake();
        let (mut vm, id) = probe_vm(&fake, 16);
        script_probes(&fake, id, scripted);
        let error = vm.run_probes(&mut Vec::new()).unwrap_err().to_string();
        assert!(error.contains(expected), "{error}");
    }
}
