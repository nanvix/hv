// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! One VP on two CPUs: DispatchVp runs a VP on whichever CPU the VMM calls it from, so the VP's
//! state moves between CPUs with it, and under SVM its VMCB takes an ASID on each
//! (docs/architecture/svm-backend.md). The BSP dispatches the VP, then has an AP that halts with
//! interrupts on dispatch it (`smp::call`), then dispatches it again, while the VP counts its runs
//! in AX and BX: each run goes on where the last one, on the other CPU, stopped.

use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::hypercall::{CallCode, CallResult, Status};
use hv_abi::run_page::RegisterPage;
use hv_abi::vp::DispatchOutcome;

use super::{dispatch, fast, real_mode, registers, written};
use crate::harness::Harness;
use crate::{hypercall, smp};

/// The code at F000:F700: `inc ax; inc bx; out E9h, al; jmp F700h`. Each run counts in AX and BX,
/// and writes the count; the VMM then moves RIP past the OUT, to the jump.
const COUNT_IP: u64 = 0xf700;
pub(super) const COUNT_CODE: (usize, [u8; 6]) = (0x700, [0x40, 0x43, 0xe6, 0xe9, 0xeb, 0xfa]);
/// The VP's runs: on the BSP, on the AP, and on the BSP again.
const RUNS: usize = 3;
/// How long the AP may take to dispatch the VP, in microseconds, before the BSP withdraws a call
/// that the AP hasn't taken: long enough for a nested host that deschedules the AP's vCPU a while.
const AWAY_US: u64 = 5_000_000;

/// What the BSP hands the AP that dispatches the VP (`away`): the child, then what DispatchVp left
/// in RAX and RDX.
static AWAY: [AtomicU64; 3] = [const { AtomicU64::new(0) }; 3];

pub(super) fn run(h: &mut Harness, child: u64) {
    let what = "one VP runs on two CPUs in turn, each run going on where the last one stopped";
    let Some((index, id)) = smp::listener() else {
        h.skip(what, "no AP halts with interrupts on");
        return;
    };
    let reset = real_mode(child, COUNT_IP);
    let registers = registers();
    // SAFETY: as in `db_loop`. The counts start at 0.
    unsafe {
        let mut gp = (&raw const (*registers).gp).read_volatile();
        gp[0] = 0;
        gp[3] = 0;
        (&raw mut (*registers).gp).write_volatile(gp);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty).write_volatile(dirty | RegisterPage::DIRTY_GENERAL_PURPOSE);
    }
    let mut counts = [None; RUNS];
    let mut outcomes = [None; RUNS];
    for (k, count) in counts.iter_mut().enumerate() {
        let outcome = if k == 1 {
            away(index, id, child)
        } else {
            Some(dispatch(child))
        };
        // An AP that didn't take the call in time never dispatches the VP: `call` withdrew it.
        let Some(outcome) = outcome else {
            break;
        };
        outcomes[k] = Some(outcome);
        // SAFETY: as in `db_loop`. RBX is the register page's fourth general register.
        let bx = unsafe { (&raw const (*registers).gp).read_volatile()[3] };
        *count = written(outcome).map(|ax| (ax & 0xffff, bx & 0xffff));
    }
    if reset && counts == [Some((1, 1)), Some((2, 2)), Some((3, 3))] {
        h.check(what, true);
    } else {
        h.check(
            format_args!(
                "{what} (set {reset}, cpu {id} second, outcomes {outcomes:?}, counts {counts:x?})"
            ),
            false,
        );
    }
}

/// DispatchVp of VP 0 of `child` on the AP with mailbox `index` and the x2APIC ID `id`: the
/// outcome, or the status that it failed with, or nothing if the AP didn't take the call in time,
/// which `smp::call` then withdrew.
fn away(index: usize, id: u32, child: u64) -> Option<Result<DispatchOutcome, Status>> {
    AWAY[0].store(child, Ordering::Release);
    if !smp::call(index, id, dispatch_away, AWAY_US) {
        return None;
    }
    let status = CallResult(AWAY[1].load(Ordering::Acquire)).status();
    Some(if status == Status::SUCCESS {
        Ok(DispatchOutcome(AWAY[2].load(Ordering::Acquire)))
    } else {
        Err(status)
    })
}

/// The AP's half of `away`.
fn dispatch_away() {
    let regs = fast(CallCode::DISPATCH_VP, AWAY[0].load(Ordering::Acquire), 0);
    let (rax, rdx) = regs.map_or((u64::from(hypercall::RAISED.0), 0), |regs| {
        (regs.result.0, regs.rdx)
    });
    AWAY[1].store(rax, Ordering::Release);
    AWAY[2].store(rdx, Ordering::Release);
}
