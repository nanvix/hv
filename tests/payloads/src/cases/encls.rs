// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! ENCLS (docs/architecture/root-partition.md, "Intercepts"). The root's CPUID hides SGX, and
//! where the processor allows "enable ENCLS exiting", hv's VMCS for the root sets it with an
//! all-ones ENCLS-exiting bitmap: every leaf exits, and hv raises #UD. A processor without SGX1
//! raises #UD itself, before the exit, so the case counts hv's exits for ENCLS too (basic exit
//! reason 60, in Stats' exits scope): two ENCLS, at leaves that take bits 62 and 63 of the bitmap,
//! must each exit once and raise #UD. Where neither exits, the processor doesn't let hv intercept
//! ENCLS, or raises #UD first, and the case says so and skips, as under KVM's nested VMX, which
//! reflects no ENCLS exit to a guest without SGX. AMD's processors have no SGX.

use hv_abi::diag::StatsScope;
use hv_abi::hypercall::{CallCode, Control, Status};

use crate::catch::{self, UD};
use crate::harness::Harness;
use crate::{hypercall, x86};

/// ENCLS's basic exit reason (Intel SDM Vol. 3D, Appendix C): its index in Stats' exits scope.
const ENCLS_EXIT: usize = 60;
/// Leaves that SGX doesn't define, whose exits take bits 62 and 63 of the ENCLS-exiting bitmap:
/// bit 63 holds every leaf from 63 on (SDM Vol. 3C §27.6.16).
const LEAVES: [u32; 2] = [62, 0xffff_ffff];

pub fn run(h: &mut Harness) {
    let what = "ENCLS exits to hv at every leaf, and hv raises #UD";
    if x86::vmmcall() {
        h.skip(what, "AMD's and Hygon's processors have no SGX");
        return;
    }
    if !hypercall::ready(h, what) {
        return;
    }
    let before = root_encls_exits();
    let raised = LEAVES.map(catch::encls);
    let after = root_encls_exits();
    match (before, after) {
        (Ok(before), Ok(after)) if after == before => h.skip(
            what,
            "no ENCLS exit: the processor doesn't let hv intercept ENCLS, or raises #UD first, \
             without SGX1",
        ),
        (Ok(before), Ok(after)) => h.check(
            what,
            after.checked_sub(before) == Some(LEAVES.len() as u64)
                && raised
                    .iter()
                    .all(|raised| matches!(raised, Err(exception) if exception.vector == UD)),
        ),
        _ => h.check(what, false),
    }
}

/// hv's count of the root's ENCLS exits: the first of its exit reason's two words in Stats' exits
/// scope.
fn root_encls_exits() -> Result<u64, Status> {
    let input = [0, u64::from(StatsScope::EXITS.0) << 32];
    // SAFETY: Stats writes only the output page.
    let regs = unsafe { hypercall::paged(Control::simple(CallCode::STATS), input) };
    match hypercall::outcome(regs) {
        (Status::SUCCESS, 0) => Ok(hypercall::output(2 * ENCLS_EXIT)),
        (status, _) => Err(status),
    }
}
