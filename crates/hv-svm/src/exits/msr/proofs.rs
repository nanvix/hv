// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The completed accesses to IA32_EFER and writes to IA32_DEBUGCTL change the guest only as a run
//! of it may (hv-virt's `ran`), as the exit layer's hooks promise (`exits::spec::handled`).

use hv_virt::guest::Reg;
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;

use super::spec::{debugctl_written, edx_eax, read, written};
use crate::block::complete::{completed, lemma_completed_runs};

verus! {

/// A completed RDMSR of IA32_EFER changes guest `g` only as a run of it may.
pub proof fn lemma_read_runs(g: Guest, len: u8)
    requires
        g.injection is None,
    ensures
        ran(g, read(g, len)),
{
    let efer = g.reg(Reg::Efer);
    let h = g.with_reg(Reg::Gpr(0), efer & 0xffff_ffff).with_reg(Reg::Gpr(2), efer >> 32);
    assert(h.reg(Reg::Cr0) == g.reg(Reg::Cr0) && h.reg(Reg::Cr4) == g.reg(Reg::Cr4));
    lemma_completed_runs(h, len);
}

/// A completed WRMSR to IA32_EFER changes guest `g` only as a run of it may.
pub proof fn lemma_written_runs(g: Guest, len: u8)
    requires
        g.injection is None,
    ensures
        ran(g, written(g, len)),
{
    let h = g.with_reg(Reg::Efer, hv_hwspec::svm::efer::efer_after_write(super::spec::edx_eax(g)));
    assert(h.reg(Reg::Cr0) == g.reg(Reg::Cr0) && h.reg(Reg::Cr4) == g.reg(Reg::Cr4));
    lemma_completed_runs(h, len);
}

/// A completed WRMSR to IA32_DEBUGCTL changes guest `g` only as a run of it may.
pub proof fn lemma_debugctl_written_runs(g: Guest, len: u8)
    requires
        g.injection is None,
    ensures
        ran(g, debugctl_written(g, len)),
{
    let c = completed(g, len);
    let h = c.with_reg(Reg::DebugCtl, edx_eax(g));
    assert(h.reg(Reg::Cr0) == c.reg(Reg::Cr0) && h.reg(Reg::Cr4) == c.reg(Reg::Cr4));
    lemma_completed_runs(g, len);
}

} // verus!
