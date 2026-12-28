// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::svm::exit::VMEXIT_HLT;

use super::*;
use crate::caps::discover;
use crate::fixtures::NPT;

/// The nested root and VP tag of the block that the tests run.
const ROOT: u64 = 0x1000;
const VP: u64 = 1;

/// Every mitigation, with hv's IA32_SPEC_CTRL `spec_ctrl`, and hv's data selector.
fn all(spec_ctrl: Option<u64>) -> Mitigations {
    Mitigations {
        spec_ctrl,
        clear_divider: true,
        verw: true,
        fill_rsb: true,
        ibpb: true,
        verw_selector: 0x10,
    }
}

impl Cpu {
    /// Processor `index`, as `enable` leaves it, with no mitigations, for the crate's unit tests.
    pub(crate) fn enabled(index: u32) -> Cpu {
        let c = cpu(Mitigations {
            spec_ctrl: None,
            clear_divider: false,
            verw: false,
            fill_rsb: false,
            ibpb: false,
            verw_selector: 0,
        });
        let asids = Pool::new(index, c.caps.svm().nasid - 1);
        Cpu { asids, ..c }
    }
}

/// A processor with mitigations `m`, as `Cpu::set_mitigations` leaves it, whose flush requests
/// come in `request`.
fn with_request(m: Mitigations, request: &'static AtomicBool) -> Cpu {
    let caps = discover(&NPT).unwrap();
    let asids = Pool::new(0, caps.svm().nasid - 1);
    // SAFETY: only ghost values come out of it, which the tests don't use, and its code touches no
    // hardware.
    let (core, _, _) = unsafe { hv_intrinsics::hardware::machine::start(0, 0) };
    Cpu {
        core,
        caps,
        hsave: 0x1000,
        hsave_receipt: Tracked::assume_new(),
        host: 0x2000,
        host_claim: Tracked::assume_new(),
        mitigations: m,
        times_set: Ghost::assume_new(),
        written: Tracked::assume_new(),
        debugctl: Tracked::assume_new(),
        asids,
        flush_request: request,
        r_init: true,
        runs: Ghost::assume_new(),
    }
}

/// A processor with mitigations `m`, as `Cpu::set_mitigations` leaves it.
fn cpu(m: Mitigations) -> Cpu {
    static NONE: AtomicBool = AtomicBool::new(false);
    with_request(m, &NONE)
}

/// Runs the block once on `cpu`, as the entry path does: takes the flush request, assigns the
/// block's ASID, and reports the VMRUN. Returns whether there was a request, and the VMRUN's
/// ASID and TLB_CONTROL.
fn run(cpu: &mut Cpu, tag: &mut Tag) -> (bool, u32, u8) {
    let requested = cpu.take_flush_request(Tracked::assume_new());
    let r = cpu.assign(tag, ROOT, VP, Tracked::assume_new());
    cpu.exited(r, VMEXIT_HLT, Tracked::assume_new());
    (requested, r.asid, r.tlb_control)
}

#[test]
fn a_flush_request_makes_the_next_vmrun_flush_every_asid_once() {
    static REQUEST: AtomicBool = AtomicBool::new(false);
    let mut cpu = with_request(all(None), &REQUEST);
    let mut tag = Tag::stale();
    // The first VMRUN flushes every ASID, and the block then keeps its ASID.
    assert_eq!(run(&mut cpu, &mut tag), (false, 1, 1));
    assert_eq!(run(&mut cpu, &mut tag), (false, 1, 0));
    // hv's NMI handler asks for a flush: the next VMRUN flushes every ASID, in a new generation,
    // and takes the request, so the one after flushes nothing.
    REQUEST.store(true, Ordering::Release);
    assert_eq!(run(&mut cpu, &mut tag), (true, 1, 1));
    assert!(!REQUEST.load(Ordering::Acquire));
    assert_eq!(run(&mut cpu, &mut tag), (false, 1, 0));
}

#[test]
fn without_a_flush_request_the_asids_stay() {
    static REQUEST: AtomicBool = AtomicBool::new(false);
    let mut cpu = with_request(all(None), &REQUEST);
    let mut tag = Tag::stale();
    assert_eq!(run(&mut cpu, &mut tag), (false, 1, 1));
    let mut other = Tag::stale();
    let r = cpu.assign(&mut other, ROOT + 0x1000, VP, Tracked::assume_new());
    cpu.exited(r, VMEXIT_HLT, Tracked::assume_new());
    // Neither block loses its ASID, and nothing is flushed.
    assert_eq!(run(&mut cpu, &mut tag), (false, 1, 0));
    let again = cpu.assign(&mut other, ROOT + 0x1000, VP, Tracked::assume_new());
    assert_eq!(again.asid, 2);
}

#[test]
fn a_childs_run_gets_every_mitigation_and_the_roots_only_the_spec_ctrl_switch() {
    let cpu = cpu(all(Some(0x1)));
    let child = cpu.switch(true, 0x4);
    assert_eq!(
        (child.guest_spec_ctrl, child.host_spec_ctrl, child.spec_ctrl),
        (0x4, 0x1, true)
    );
    assert!(child.clear_divider && child.verw && child.fill_rsb && child.ibpb);
    assert_eq!(child.verw_selector, 0x10);
    let root = cpu.switch(false, 0x4);
    assert_eq!(
        (root.guest_spec_ctrl, root.host_spec_ctrl, root.spec_ctrl),
        (0x4, 0x1, true)
    );
    assert!(!(root.clear_divider || root.verw || root.fill_rsb || root.ibpb));
}

#[test]
fn without_hvs_spec_ctrl_no_run_switches_it() {
    let s = cpu(all(None)).switch(true, 0x4);
    assert_eq!((s.host_spec_ctrl, s.spec_ctrl), (0, false));
    assert!(s.clear_divider && s.verw && s.fill_rsb && s.ibpb);
}

#[test]
fn where_the_cpu_moves_spec_ctrl_the_trampoline_still_rewrites_hvs_value() {
    // GuestSpecCtrl (Fn8000_000A_EDX[20]).
    let raw = Raw {
        cpuid_8000000a_edx: NPT.cpuid_8000000a_edx | (1 << 20),
        ..NPT
    };
    let mut cpu = cpu(all(Some(0x1)));
    cpu.caps = discover(&raw).unwrap();
    let s = cpu.switch(true, 0x4);
    assert_eq!(
        (s.guest_spec_ctrl, s.host_spec_ctrl, s.spec_ctrl),
        (0x1, 0x1, true)
    );
}

#[test]
fn needs_r_init_to_stick_unless_a_hypervisor_runs_the_processor() {
    // VM_CR with LOCK (bit 3) set, as firmware may leave it, and R_INIT as it read back.
    for (vm_cr, cpuid_1_ecx, r) in [
        (0x8 | R_INIT, 0, Ok(true)),
        (0x8 | R_INIT, HYPERVISOR, Ok(true)),
        (0x8, 0, Err(Unusable::RInit)),
        // QEMU's TCG ignores writes to VM_CR, and sets the hypervisor bit.
        (0x8, HYPERVISOR, Ok(false)),
    ] {
        assert_eq!(check_r_init(vm_cr, cpuid_1_ecx), r);
    }
}
