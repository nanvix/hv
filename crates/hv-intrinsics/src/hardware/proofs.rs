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
