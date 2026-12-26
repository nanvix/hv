// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{CrOp, Disposition, Exit, Linear, route};
use crate::nested::Rights;

const READ: Rights = Rights {
    read: true,
    write: false,
    execute: false,
};

const PORT: Exit = Exit::PortIo {
    port: 0x3f8,
    size: 1,
    write: true,
    string: false,
    rep: false,
};

const MMIO: Exit = Exit::NestedFault {
    gpa: 0xfee0_0000,
    access: READ,
    linear: Some(Linear {
        addr: 0xffff_8000_fee0_0000,
        translated: true,
    }),
    final_translation: true,
    reserved: false,
};

fn child(exit: Exit) -> Disposition {
    route(exit, false, false, false, false, false)
}

fn root(exit: Exit) -> Disposition {
    route(exit, true, false, false, false, false)
}

#[test]
fn a_window_that_the_vmm_asked_for_goes_to_the_vmm() {
    for exit in [Exit::InterruptWindow, Exit::NmiWindow] {
        assert_eq!(
            route(exit, false, false, true, false, false),
            Disposition::ToRoot
        );
        assert_eq!(child(exit), Disposition::Deliver);
        assert_eq!(
            route(exit, true, false, true, false, false),
            Disposition::Deliver
        );
    }
    assert_eq!(
        route(Exit::TimerExpired, false, false, true, false, false),
        Disposition::Deliver
    );
}

#[test]
fn a_child_forwards_device_exits_that_the_root_takes_itself() {
    for exit in [Exit::Hlt, PORT, MMIO] {
        assert_eq!(child(exit), Disposition::ToRoot);
        assert_eq!(root(exit), Disposition::Handle);
    }
    assert_eq!(child(Exit::Hypercall), Disposition::ToRoot);
    assert_eq!(root(Exit::Hypercall), Disposition::Hypercall);
}

#[test]
fn hv_refuses_a_childs_vmcall_that_the_tlfs_refuses_while_it_keeps_the_page() {
    assert_eq!(
        route(Exit::Hypercall, false, true, false, true, false),
        Disposition::Handle
    );
    // The root's VMCALL is the dispatcher's, whatever `refused` says.
    assert_eq!(
        route(Exit::Hypercall, true, true, false, true, false),
        Disposition::Hypercall
    );
}

#[test]
fn a_stage_b_child_halts_in_hv_and_routes_the_rest_as_in_stage_a() {
    let stage_b = |exit| route(exit, false, false, false, false, true);
    assert_eq!(stage_b(Exit::Hlt), Disposition::Handle);
    assert_eq!(
        route(Exit::Hlt, true, false, false, false, true),
        Disposition::Handle
    );
    let msr = Exit::Msr {
        msr: 0x4000_0080,
        write: true,
    };
    for exit in [PORT, MMIO, msr, Exit::ExternalInterrupt, Exit::Gated] {
        assert_eq!(stage_b(exit), child(exit));
    }
    assert_eq!(
        route(Exit::InterruptWindow, false, false, true, false, true),
        Disposition::ToRoot
    );
}

#[test]
fn msr_exits_follow_the_policy() {
    let msr = Exit::Msr {
        msr: 0x4000_0000,
        write: true,
    };
    assert_eq!(child(msr), Disposition::ToRoot);
    assert_eq!(
        route(msr, false, true, false, false, false),
        Disposition::Handle
    );
    assert_eq!(root(msr), Disposition::Handle);
}

#[test]
fn interrupts_end_a_child_run_and_nmis_are_mailbox_work() {
    assert_eq!(child(Exit::ExternalInterrupt), Disposition::ToRoot);
    assert_eq!(child(Exit::Nmi), Disposition::Nmi);
    assert_eq!(root(Exit::Nmi), Disposition::Nmi);
    // An entry that the gate held back is a kick that came before the entry.
    assert_eq!(child(Exit::Gated), Disposition::ToRoot);
    assert_eq!(root(Exit::Gated), Disposition::Nmi);
}

#[test]
fn failures_stop_a_child_and_reset_the_platform_otherwise() {
    for exit in [Exit::TripleFault, Exit::Unsupported { reason: 37 }] {
        assert_eq!(child(exit), Disposition::ToRoot);
        assert_eq!(root(exit), Disposition::Reset);
    }
    assert_eq!(child(Exit::NestedMisconfig { gpa: 0 }), Disposition::Reset);
}

#[test]
fn hv_handles_the_rest_itself() {
    let cr4 = Exit::CrAccess {
        cr: 4,
        op: CrOp::Write { gpr: 0 },
    };
    for exit in [
        Exit::Cpuid,
        Exit::Xsetbv,
        cr4,
        Exit::Mwait,
        Exit::Rdpmc,
        Exit::VirtInstruction,
    ] {
        assert_eq!(child(exit), Disposition::Handle);
        assert_eq!(root(exit), Disposition::Handle);
    }
    for exit in [Exit::InterruptWindow, Exit::NmiWindow, Exit::TimerExpired] {
        assert_eq!(child(exit), Disposition::Deliver);
    }
    assert_eq!(root(Exit::Init), Disposition::Drop);
}

#[test]
fn a_childs_machine_check_resets_and_the_root_takes_its_own() {
    for entry in [false, true] {
        assert_eq!(child(Exit::MachineCheck { entry }), Disposition::Reset);
        assert_eq!(root(Exit::MachineCheck { entry }), Disposition::Handle);
    }
}
