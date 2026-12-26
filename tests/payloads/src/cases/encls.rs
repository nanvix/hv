// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! ENCLS (docs/architecture/root-partition.md, "Intercepts"). The root's CPUID hides SGX, and
//! where the processor allows "enable ENCLS exiting", hv's VMCS for the root sets it with an
//! all-ones ENCLS-exiting bitmap: an ENCLS at any leaf that gets past its own checks exits, and hv
//! raises #UD. A processor without SGX1 raises #UD itself, among those checks, so the case counts
//! hv's exits for ENCLS too (basic exit reason 60, in Stats' exits scope): two ENCLS, at leaves
//! that take bits 62 and 63 of the bitmap, must each exit once and raise #UD. Where neither exits,
//! the case skips, and its reason says whether ENCLS raised #UD, as without SGX1 (under KVM's
//! nested VMX too, which reflects no ENCLS exit to a guest without SGX), or ran past its #UD
//! checks, on a processor that has SGX1 but doesn't let hv intercept ENCLS. AMD's processors have
//! no SGX.

use hv_abi::diag::StatsScope;
use hv_abi::hypercall::{CallCode, Control, Status};

use crate::catch::{self, UD, UndefinedEnclsLeaf};
use crate::harness::Harness;
use crate::{hypercall, x86};

/// ENCLS's basic exit reason (Intel SDM Vol. 3D, Appendix C): its index in Stats' exits scope.
const ENCLS_EXIT: usize = 60;
/// Leaves that SGX doesn't define, whose exits take bits 62 and 63 of the ENCLS-exiting bitmap:
/// bit 63 holds every leaf from 63 on (SDM Vol. 3C §28.1.3; Vol. 3D, Appendix C, reason 60).
const LEAVES: [UndefinedEnclsLeaf; 2] =
    [UndefinedEnclsLeaf::SIXTY_TWO, UndefinedEnclsLeaf::ALL_ONES];

pub fn run(h: &mut Harness) {
    let what = "ENCLS at leaves 62 and FFFF_FFFFh exits to hv, and hv raises #UD";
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
    let all_ud = raised
        .iter()
        .all(|raised| matches!(raised, Err(exception) if exception.vector == UD));
    match (before, after) {
        (Ok(before), Ok(after)) if after == before => h.skip(
            what,
            if all_ud {
                "no ENCLS exit, and ENCLS raised #UD: the processor raises it first, without SGX1"
            } else {
                "no ENCLS exit, and ENCLS didn't raise #UD: the processor has SGX1 but doesn't \
                 let hv intercept ENCLS, a regression where hv's boot line says that hv \
                 intercepts ENCLS"
            },
        ),
        (Ok(before), Ok(after)) => h.check(
            what,
            after.checked_sub(before) == Some(LEAVES.len() as u64) && all_ud,
        ),
        _ => h.check(what, false),
    }
}

/// Whether the root's ENCLS exits to hv, by hv's count around one at leaf 62. Whatever the
/// instruction raises, only an exit adds to the count.
pub(super) fn exits() -> bool {
    let before = root_encls_exits();
    let _ = catch::encls(UndefinedEnclsLeaf::SIXTY_TWO);
    before.is_ok_and(|before| root_encls_exits() == Ok(before + 1))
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
