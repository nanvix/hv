// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT is idempotent and overwrites what a SIPI sets, and a second SIPI is lost; so a latch
//! that keeps only an INIT and the first SIPI after it applies exactly what the signals would.
//! INIT and SIPI also set what hv-hwspec's model of them says, register by register.

use vstd::prelude::*;

use hv_hwspec::init::{self, Value};
use hv_hwspec::regs::Reg as HwReg;
use hv_partition::root::cr::proofs::lemma_cr4;
use hv_partition::root::cr::{CR0_NE, CR4_OWNED, CR4_VMXE};
use hv_virt::guest::Reg;
use hv_virt::guest::spec::{Guest, real_mode};
use hv_virt::signal::ApSignal;

use super::spec::*;
use super::*;

verus! {

/// INIT twice leaves what INIT once leaves.
pub proof fn lemma_init_idempotent(g: Guest, signature: u32)
    ensures
        after_init(after_init(g, signature), signature) == after_init(g, signature),
{
    let once = after_init(g, signature);
    let cr0 = g.reg(Reg::Cr0);
    assert(CR0_NE == 0x20) by (compute);
    assert((0x10 | (((0x10 | (cr0 & 0x6000_0000)) | 0x20) & 0x6000_0000)) | 0x20 == (0x10 | (cr0
        & 0x6000_0000)) | 0x20) by (bit_vector);
    assert(once.reg(Reg::Cr0) == (0x10 | (cr0 & CR0_CACHE)) | CR0_NE);
    assert(after_init(once, signature).regs =~= once.regs);
}

/// INIT overwrites everything that a SIPI sets: a SIPI followed by INIT leaves what INIT alone
/// leaves.
pub proof fn lemma_init_overwrites_sipi(g: Guest, vector: u8, signature: u32)
    ensures
        after_init(after_sipi(g, vector), signature) == after_init(g, signature),
{
    let s = after_sipi(g, vector);
    assert(s.reg(Reg::Cr0) == g.reg(Reg::Cr0));
    assert(after_init(s, signature).regs =~= after_init(g, signature).regs);
}

/// A SIPI after a SIPI is lost: the first one started the vCPU or found it not waiting.
pub proof fn lemma_second_sipi_lost(g: Guest, first: u8, second: u8)
    ensures
        after_sipi(after_sipi(g, first), second) == after_sipi(g, first),
{
}

/// A signal moves a vCPU's activity as `ApSignal::next` says, which hv-virt relates to hv-spec's
/// INIT and SIPI steps.
pub proof fn lemma_step_activity(g: Guest, s: ApSignal, signature: u32)
    ensures
        step(g, s, signature).activity == s.next(g.activity),
{
}

/// `after_init` gives every register that a control block holds a value that hv-hwspec's INIT
/// model allows (SDM Table 12-1), except that CR0 also has NE, which VMX operation fixes to 1 and
/// the root sees, and leaves an AP's vCPU waiting for a SIPI.
pub proof fn lemma_after_init_is_init(g: Guest, signature: u32, r: HwReg)
    requires
        value(g, r) is Some,
    ensures
        value(after_init(g, signature), r) is Some,
        r != HwReg::Cr0 ==> init::allows(
            init::after_init(r, signature),
            value(g, r)->0,
            value(after_init(g, signature), r)->0,
        ),
        init::after_init(HwReg::Cr0, signature) == (init::Effect::Bits { keep: 0, set: 0x10 }),
        value(after_init(g, signature), HwReg::Cr0) == Some(Value::Bits(0x10 | CR0_NE)),
        (after_init(g, signature).activity is WaitForSipi) == init::waits_for_sipi(false),
{
    let cr0 = g.reg(Reg::Cr0);
    assert(CR0_NE == 0x20) by (compute);
    assert(LDTR_ATTRIBUTES as u32 == 0x82u32 && TR_ATTRIBUTES as u32 == 0x8bu32);
    assert(0x82u32 & 0x80 != 0 && 0x8bu32 & 0x80 != 0) by (bit_vector);
    assert(((0x10 | (cr0 & 0x6000_0000)) | 0x20) & !0x6000_0000u64 == 0x10 | 0x20) by (bit_vector);
    assert(((0x10 | (cr0 & 0x6000_0000)) | 0x20) & 0x6000_0000 == cr0 & 0x6000_0000)
        by (bit_vector);
    lemma_cr4(0, CR4_VMXE);
    let owned = CR4_OWNED;
    assert(0u64 & !owned == 0) by (bit_vector);
    if let Some(Value::Bits(v)) = value(g, r) {
        if let init::Effect::Bits { keep, set } = init::after_init(r, signature) {
            assert((v & keep) | set == if keep == 0 {
                set
            } else {
                v & keep
            }) by (bit_vector)
                requires
                    keep == 0 || set == 0,
            ;
        }
    }
}

/// A SIPI at a vCPU that waits for one sets what hv-hwspec's SIPI model says (CS and RIP), keeps
/// every other register that a control block holds, and makes the vCPU active.
pub proof fn lemma_after_sipi_is_sipi(g: Guest, vector: u8, r: HwReg)
    requires
        value(g, r) is Some,
        g.activity is WaitForSipi,
    ensures
        value(after_sipi(g, vector), r) is Some,
        init::allows(
            init::after_sipi(r, vector),
            value(g, r)->0,
            value(after_sipi(g, vector), r)->0,
        ),
        after_sipi(g, vector).activity is Active,
{
    let x = vector as u64;
    let y = vector as u16;
    assert((x << 8u64) as u16 == ((y << 8u16) as u16)) by (bit_vector)
        requires
            x == y as u64,
            y <= 0xff,
    ;
    if let Some(Value::Bits(v)) = value(g, r) {
        assert((v & 0) | 0 == 0) by (bit_vector);
    }
}

/// Applying a latch's summary of `signals` leaves a root AP's vCPU as the signals themselves do,
/// in order, with no instruction in between: the latch loses nothing that matters.
pub proof fn lemma_summary(g: Guest, signals: Seq<ApSignal>, signature: u32)
    ensures
        applied(g, summary(signals), signature) == run(g, signals, signature),
    decreases signals.len(),
{
    if signals.len() > 0 {
        let prefix = signals.drop_last();
        let p = summary(prefix);
        lemma_summary(g, prefix, signature);
        let reset = if p.init {
            after_init(g, signature)
        } else {
            g
        };
        lemma_init_idempotent(g, signature);
        match p.sipi {
            Some(first) => {
                lemma_init_overwrites_sipi(reset, first, signature);
                if let ApSignal::Sipi { vector } = signals.last() {
                    lemma_second_sipi_lost(reset, first, vector);
                }
            },
            None => {},
        }
    }
}

/// INIT leaves a root vCPU waiting for its SIPI in real mode (SDM Vol. 3A Table 12-1), with the
/// bits that VMX keeps set in CR0 and CR4.
pub proof fn lemma_init_waits(g: Guest, signature: u32)
    ensures
        waiting(after_init(g, signature)),
{
    let cr0 = g.reg(Reg::Cr0);
    assert(CR0_NE == 0x20) by (compute);
    assert(((0x10 | (cr0 & 0x6000_0000)) | 0x20) & !0x6000_0000u64 == 0x10 | 0x20) by (bit_vector);
    let owned = CR4_OWNED;
    let vmxe = CR4_VMXE;
    assert((0u64 & !owned) | vmxe == vmxe) by (bit_vector);
    assert(SEGMENT_ATTRIBUTES == 0x93 && LDTR_ATTRIBUTES == 0x82 && TR_ATTRIBUTES == 0x8b);
}

/// A SIPI starts a root vCPU that INIT left waiting, in real mode at its vector's page.
pub proof fn lemma_sipi_starts(g: Guest, vector: u8)
    requires
        waiting(g),
    ensures
        real_mode(after_sipi(g, vector), root_fixed()),
{
    let page = vector as u64;
    assert(page << 12u64 < 0x1_0000_0000) by (bit_vector)
        requires
            page <= 0xff,
    ;
    assert(SEGMENT_ATTRIBUTES == 0x93);
}

/// A CPU parks its root vCPU only in a state that INIT left, so a waiting vCPU keeps that state
/// from one application of its latch's signals to the next.
pub proof fn lemma_parked(g: Guest, p: Pending, signature: u32)
    requires
        g.activity is WaitForSipi ==> waiting(g),
    ensures
        applied(g, p, signature).activity is WaitForSipi ==> waiting(applied(g, p, signature)),
{
    if p.init {
        lemma_init_waits(g, signature);
    }
}

/// Every state in which a CPU enters its root vCPU after applying its latch's signals is the
/// vCPU's state from before, or real mode as INIT and a SIPI leave it. This gives only the
/// view-level premise of hv-vmx's bridge to the VM-entry checks: the bridge also needs IA32_PAT,
/// the SYSENTER MSRs and IA32_DEBUGCTL valid (INIT keeps them, and `real_mode` leaves them open),
/// the hidden state that INIT clears, the capabilities, and the entry controls. A vCPU that waits
/// for its SIPI must be as INIT left it, which `lemma_parked` keeps.
pub proof fn lemma_entered(g: Guest, bsp: bool, p: Pending, signature: u32)
    requires
        g.activity is WaitForSipi ==> waiting(g),
        next(g, bsp, p, signature) is Enter,
    ensures
        applied(g, p, signature) == g || real_mode(applied(g, p, signature), root_fixed()),
{
    if p.init {
        lemma_init_waits(g, signature);
        if let Some(vector) = p.sipi {
            lemma_sipi_starts(after_init(g, signature), vector);
        }
    } else if let Some(vector) = p.sipi {
        if g.activity is WaitForSipi {
            lemma_sipi_starts(g, vector);
        }
    }
}

} // verus!
