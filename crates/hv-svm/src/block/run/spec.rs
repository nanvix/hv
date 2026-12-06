// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a run of a block's guest may leave in its VMCB (`Block::run`), as hv-hwspec's model of
//! SVM's world switches states it (`svm::state`), and what the run path puts back of a block
//! (`Block::snapshot`, `Block::put_back`).

use hv_hwspec::svm::exit::VMEXIT_SHUTDOWN;
use hv_hwspec::svm::state::{shutdown_frame, switch_frame};
use hv_hwspec::svm::vmcb as model;
use vstd::prelude::*;

use super::Snapshot;
use crate::block::Block;
use crate::vmcb::Vmcb;

verus! {

/// Where EXITINTDATA (170h) starts in the control area's bytes from 0E0h (`reserved_0e0`), which
/// EVENTINJDATA (178h) follows.
pub spec const INT_DATA: int = 0x90;

/// VMCB `after`, with the state that VMSAVE writes (§15.5.2) as VMCB `before` holds it: FS, GS, TR,
/// LDTR, KernelGsBase, STAR, LSTAR, CSTAR, SFMASK, and the SYSENTER MSRs.
pub open spec fn unsaved(before: model::Vmcb, after: model::Vmcb) -> model::Vmcb {
    let b = before.save;
    model::Vmcb {
        save: model::Save {
            fs: b.fs,
            gs: b.gs,
            tr: b.tr,
            ldtr: b.ldtr,
            kernel_gs_base: b.kernel_gs_base,
            star: b.star,
            lstar: b.lstar,
            cstar: b.cstar,
            sfmask: b.sfmask,
            sysenter_cs: b.sysenter_cs,
            sysenter_esp: b.sysenter_esp,
            sysenter_eip: b.sysenter_eip,
            ..after.save
        },
        ..after
    }
}

/// The bytes of VMCB `after` that it doesn't name are VMCB `before`'s, but EXITINTDATA and
/// EVENTINJDATA (170h to 17Fh, `INT_DATA`), which the APM names (rev. 3.46, Table B-1) without
/// saying what writes them: the run path clears them again after each exit.
pub open spec fn unnamed_kept(before: Vmcb, after: Vmcb) -> bool {
    &&& control_unnamed_kept(before, after)
    &&& after.save.reserved_0a0 == before.save.reserved_0a0
    &&& after.save.reserved_0cc == before.save.reserved_0cc
    &&& after.save.reserved_0d8 == before.save.reserved_0d8
    &&& after.save.reserved_180 == before.save.reserved_180
    &&& after.save.reserved_248 == before.save.reserved_248
    &&& after.save.reserved_298 == before.save.reserved_298
}

/// `unnamed_kept`'s bytes outside the state-save area: the control area's, but EXITINTDATA and
/// EVENTINJDATA, and those after the state-save area.
pub open spec fn control_unnamed_kept(before: Vmcb, after: Vmcb) -> bool {
    &&& after.control.reserved_018 == before.control.reserved_018
    &&& after.control.reserved_05d == before.control.reserved_05d
    &&& after.control.reserved_0c4 == before.control.reserved_0c4
    &&& forall|i: int|
        0 <= i < 0x320 && !(INT_DATA <= i < INT_DATA + 16) ==> after.control.reserved_0e0@[i]
            == before.control.reserved_0e0@[i]
    &&& after.reserved_6e8 == before.reserved_6e8
}

/// Whether VMCB `after` is what a run of the guest of VMCB `before` may leave in it (§15.5.1,
/// §15.5.2, §15.6): what #VMEXIT, or a VMRUN that its checks refuse, may write (hv-hwspec's
/// `switch_frame`), then what the trampoline's VMSAVE writes, the state that VMLOAD and VMSAVE move
/// (`unsaved`), and none of the bytes that the VMCB doesn't name. After a shutdown, the state-save
/// area is undefined, its unnamed bytes included, and so are the interrupt words (§15.14.3,
/// `shutdown_frame`): only the rest of the control area, and the bytes after the state-save area,
/// are kept. The values written are unspecified: the run path checks them after the exit, and puts
/// the block back where they fail, and always after a shutdown.
pub open spec fn run_frame(before: Vmcb, after: Vmcb) -> bool {
    if after.control.exit_code == VMEXIT_SHUTDOWN {
        &&& shutdown_frame(before@, after@)
        &&& control_unnamed_kept(before, after)
    } else {
        &&& switch_frame(before@, unsaved(before@, after@))
        &&& unnamed_kept(before, after)
    }
}

/// Whether snapshot `s` holds what block `b` holds but its VMCB's address and the bytes after the
/// VMCB's state-save area, none of which an entry or a run changes.
pub open(super) spec fn holds(s: Snapshot, b: Block) -> bool {
    &&& s.control == b.page().control
    &&& s.save == b.page().save
    &&& s.gprs == b.gprs
    &&& s.dr == b.dr
    &&& s.debugctl == b.debugctl
    &&& s.pending_debug == b.pending_debug
    &&& s.sysenter_cs_high == b.sysenter_cs_high
    &&& s.sysenter_esp_high == b.sysenter_esp_high
    &&& s.sysenter_eip_high == b.sysenter_eip_high
    &&& s.reserved == b.reserved
    &&& s.svme == b.svme
    &&& s.controls == b.controls
}

/// Blocks `a` and `b` hold the same state: the same VMCB, at the same address, and the same values
/// beside it. Only the permissions that reach their VMCBs may differ (`proofs::lemma_same`).
pub open(super) spec fn same(a: Block, b: Block) -> bool {
    &&& a.page() == b.page()
    &&& a.pa == b.pa
    &&& a.gprs == b.gprs
    &&& a.dr == b.dr
    &&& a.debugctl == b.debugctl
    &&& a.pending_debug == b.pending_debug
    &&& a.sysenter_cs_high == b.sysenter_cs_high
    &&& a.sysenter_esp_high == b.sysenter_esp_high
    &&& a.sysenter_eip_high == b.sysenter_eip_high
    &&& a.reserved == b.reserved
    &&& a.svme == b.svme
    &&& a.controls == b.controls
}

} // verus!
