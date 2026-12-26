// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A machine check while a child runs with its own CR4.MCE clear, as hv creates each VP
//! (docs/architecture/crash-diagnostics.md, "Machine checks"). hv must stop with a report, so the
//! case never ends, and it runs in place of the root's, with `machine-check` on the command line.
//!
//! The child's VP spins on the BSP, as the case says right before it dispatches the VP. A second
//! later, xtask has QEMU raise a machine check on that CPU (tests/scenarios/child-machine-check.toml).

use hv_abi::hypercall::{CallCode, Status};
use hv_abi::memory::Access;
use hv_abi::register::RegisterName;
use hv_abi::vp::DispatchOutcome;

use crate::child::{Pages, RunPage, dispatch, fast, register, status};
use crate::console::println;
use crate::harness::Harness;
use crate::hypercall::{self, Frames};

/// The pages that the case deposits in hv's pool, for the child's metadata.
static POOL: Frames<POOL_PAGES> = Frames::new();
const POOL_PAGES: usize = 32;
/// The child's reset page, and its VP's run page.
static RESET: Pages<1> = Pages::new();
static RUN: RunPage = RunPage::new();

/// The guest page of the reset page, and the VP's code at the reset vector, F000:FFF0: `jmp $`.
const RESET_PAGE: u64 = 0xf_ffff;
const CODE: (usize, [u8; 2]) = (0xff0, [0xeb, 0xfe]);

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "a machine check in a child") {
        return;
    }
    let child = setup();
    let cr4 = child.and_then(|child| register(child, RegisterName::CR4));
    h.check(
        format_args!("a child's VP starts with its CR4.MCE clear ({cr4:x?})"),
        cr4 == Ok(0),
    );
    let Ok(child) = child else {
        return;
    };
    println!("payloads: the child's VP spins");
    // An interrupt of the root's ends a dispatch, and the VP goes on in the next one.
    let outcome = loop {
        match dispatch(child, 0) {
            Ok(DispatchOutcome::INTERRUPTED) => {}
            outcome => break outcome,
        }
    };
    h.check(
        format_args!("a machine check stops hv while the VP runs ({outcome:x?})"),
        false,
    );
}

/// Builds the child, whose VP 0 is in its reset state.
fn setup() -> Result<u64, Status> {
    let done = |status| match status {
        Status::SUCCESS => Ok(()),
        status => Err(status),
    };
    let frames: [u64; POOL_PAGES] = core::array::from_fn(|i| POOL.frame(i));
    // SAFETY: the payload never touches POOL's pages.
    done(unsafe { hypercall::deposit(0, &frames) }.0)?;
    let child = hypercall::create(0)?;
    RESET.write(0, CODE);
    done(RUN.create_vp(child, 0))?;
    let rights = Access::READ.0 | Access::EXECUTE.0;
    done(RESET.map(child, RESET_PAGE, 0, rights))?;
    done(status(fast(CallCode::FINALIZE_PARTITION, child, 0)))?;
    Ok(child)
}
