// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the model: steps that it must admit, and state that its steps must keep.

use vstd::prelude::*;

use super::*;
use hv_hwspec::bits::bit;

verus! {

/// `exit_fields` admits a VM exit after the guest switched into or out of IA-32e mode, an external
/// interrupt's (exit reason 1), say, which flips "IA-32e mode guest" and clears the valid bit of
/// the VM-entry interruption-information field, and a VM entry's failure on the guest state (exit
/// reason 33, with bit 31), which leaves that field as it was.
pub proof fn lemma_exit_fields(f: spec_fn(u32) -> u64)
    ensures
        exit_fields(
            f,
            |e: u32|
                if e == FIELD_ENTRY {
                    f(e) ^ 0x200
                } else if e == FIELD_ENTRY_INTERRUPTION {
                    f(e) & 0x7fff_ffff
                } else if e == FIELD_EXIT_REASON {
                    1
                } else {
                    f(e)
                },
        ),
        exit_fields(
            f,
            |e: u32|
                if e == FIELD_EXIT_REASON {
                    0x8000_0021
                } else {
                    f(e)
                },
        ),
{
    let entry = f(FIELD_ENTRY);
    assert((entry ^ 0x200) & !0x200u64 == entry & !0x200u64) by (bit_vector);
    assert(!bit(1, 31) && bit(0x8000_0021, 31)) by (compute_only);
    assert(field_type(FIELD_EXIT_REASON) == 1) by (compute_only);
}

/// `write_dr6` and `write_dr7` admit what DR6 and DR7 read after a write of 0, as when hv-vmx puts
/// a new VMCS's soft DR6, 0, in the processor before an entry (`write_soft`): DR6 reads as
/// 0xffff_0ff0 on a processor with neither OS bus-lock detection nor RTM, and as 0xfffe_07f0 on one
/// with both, and DR7 as 0x400, its value at reset.
pub proof fn lemma_write_dr_zero(s: State, c: CpuId)
    requires
        s.hosts(c),
    ensures
        s.write_dr6(s.with_cpu(c, Processor { dr6: 0xffff_0ff0, ..s.cpus[c] }), c, 0),
        s.write_dr6(s.with_cpu(c, Processor { dr6: 0xfffe_07f0, ..s.cpus[c] }), c, 0),
        s.write_dr7(s.with_cpu(c, Processor { dr7: 0x400, ..s.cpus[c] }), c, 0),
{
    assert(0xffff_0ff0u64 & 0xe00f == 0u64 & 0xe00f) by (bit_vector);
    assert(0xfffe_07f0u64 & 0xe00f == 0u64 & 0xe00f) by (bit_vector);
    assert(0x400u64 & 0xffff_23ff == 0u64 & 0xffff_23ff) by (bit_vector);
}

/// An SVM guest's WRMSR to IA32_PAT under nested paging, which writes its own copy, G_PAT, leaves
/// the host's PAT in effect after the #VMEXIT that follows.
pub proof fn lemma_svm_guest_pat(s: State, mid: State, post: State, c: CpuId, value: u64)
    requires
        s.cpus[c].svm_nested(),
        s.guest_msr_write(mid, c, MSR_PAT, value),
        mid.svm_exit(post, c),
    ensures
        post.cpus[c].pat == s.cpus[c].pat,
{
}

/// The host VMCB of the SVM guest that a processor runs, from which its #VMEXIT is to load hv's
/// state, is in use (`State::in_use`) if the hardware owns it as a VMCB, so that hv may neither
/// take it back (`State::reclaimable`) nor store to it (`State::hv_may_store`) while the guest
/// runs.
pub proof fn lemma_host_vmcb_in_use(s: State, c: CpuId, base: PhysAddr)
    requires
        s.cpus.contains_key(c),
        s.cpus[c].svm_host() == Some(base),
        s.owns(base, Purpose::Vmcb, PAGE),
    ensures
        s.in_use(base),
        !s.reclaimable(base),
        forall|a: PhysAddr| base <= a < base + PAGE ==> !#[trigger] s.hv_may_store(a),
{
}

/// Each transition that models a wrapper that doesn't take the token (its "Modeled by") is a step
/// that changes only the processors, as hv's steps without the token may (`State::hv_reg_step`),
/// which keeps `State::safe`, and so `State::inv` (`isolation::proofs::lemma_hv_reg_step`). So a
/// wrapper that does what its transition says keeps the isolation theorems, and a review of one
/// checks only its transition.
pub proof fn lemma_register_steps(
    s: State,
    t: State,
    c: CpuId,
    value: u64,
    n: u8,
    base: u64,
    limit: u16,
    selector: u16,
    msr: u32,
    ok: bool,
)
    ensures
        s.unchanged(t, c) ==> s.hv_reg_step(t),
        s.write_cr0(t, c, value) ==> s.hv_reg_step(t),
        s.write_cr2(t, c, value) ==> s.hv_reg_step(t),
        s.write_cr3(t, c, value) ==> s.hv_reg_step(t),
        s.write_cr4(t, c, value) ==> s.hv_reg_step(t),
        s.write_dr(t, c, n, value) ==> s.hv_reg_step(t),
        s.write_dr6(t, c, value) ==> s.hv_reg_step(t),
        s.write_dr7(t, c, value) ==> s.hv_reg_step(t),
        s.general_detect(t, c) ==> s.hv_reg_step(t),
        s.xsetbv(t, c, value) ==> s.hv_reg_step(t),
        s.load_gdt(t, c, base, limit) ==> s.hv_reg_step(t),
        s.load_idt(t, c, base, limit) ==> s.hv_reg_step(t),
        s.load_tr(t, c, selector) ==> s.hv_reg_step(t),
        s.sends(t, c, value) ==> s.hv_reg_step(t),
        s.write_msr(t, c, msr, value) ==> s.hv_reg_step(t),
        s.try_write_msr(t, c, msr, value, ok) ==> s.hv_reg_step(t),
{
    let (p, q) = (s.cpus[c], t.cpus[c]);
    if s.hosts(c) && t == s.with_cpu(c, q) && q.vmx == p.vmx && q.activity == p.activity && q.tlb
        == p.tlb && q.svm_tlb == p.svm_tlb {
        lemma_sets_reg_step(s, t, c);
    }
    if s.sends(t, c, value) {
        lemma_sends_reg_step(s, t, c, value);
    }
    if msr == MSR_X2APIC_ICR && s.sends(t, c, value) {
        lemma_sends_reg_step(s, t, c, value);
    }
}

/// hv's step on processor `c` that leaves it in the same VMX operation, running the same thing,
/// with the same guest mappings, and changes nothing else, is one of `State::hv_reg_step`'s.
proof fn lemma_sets_reg_step(s: State, t: State, c: CpuId)
    requires
        s.hosts(c),
        t == s.with_cpu(c, t.cpus[c]),
        t.cpus[c].vmx == s.cpus[c].vmx,
        t.cpus[c].activity == s.cpus[c].activity,
        t.cpus[c].tlb == s.cpus[c].tlb,
        t.cpus[c].svm_tlb == s.cpus[c].svm_tlb,
    ensures
        s.hv_reg_step(t),
{
    assert(t.cpus.dom() =~= s.cpus.dom());
}

/// An IPI that hv sends is one of `State::hv_reg_step`'s steps: each processor that it reaches
/// changes as `receives` says, and no other.
proof fn lemma_sends_reg_step(s: State, t: State, c: CpuId, icr: u64)
    requires
        s.sends(t, c, icr),
    ensures
        s.hv_reg_step(t),
{
    assert forall|d: CpuId| #[trigger] s.cpus.contains_key(d) implies State::hv_keeps(
        s.cpus[d],
        t.cpus[d],
    ) by {
        if ipi_addresses(c, icr, d) {
            assert(receives(s.cpus[d], t.cpus[d], icr));
        }
    }
}

/// The state that hv starts in has the invariant on what the hardware owns
/// (`Hardware::ownership_inv`): there are no VMCSs, the bootstrap processor runs hv outside VMX
/// operation, and the others run the firmware.
pub proof fn lemma_booted_ownership(s: State, bsp: CpuId, tables: PhysAddr, size: nat)
    requires
        s.booted(bsp, tables, size),
    ensures
        s.owns_vmcss(),
        s.owns_vmx_structures(),
        s.owns_svm_structures(),
        s.owns_trampolines(),
{
}

} // verus!
