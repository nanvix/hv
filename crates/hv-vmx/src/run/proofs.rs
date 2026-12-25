// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VM entry by `run` finds in the current VMCS: the shadow's fields, whatever the VMCS held
//! before (T8), and, with ENCLS exiting, hv's ENCLS-exiting bitmap, under which every leaf of ENCLS
//! exits (`lemma_encls_exits`).
//!
//! Each group of `run`'s writes changes only its own fields: those of its kind, which bits 11:10
//! of an encoding give (SDM Vol. 3D B.1.2: 0 for control fields, 2 for guest state, and 3 for host
//! state), or the four fields of one segment register. So a field keeps the value that its group
//! wrote through the groups after it.
//!
//! What `run` reads back after an exit is what VMREAD gave, but for the bits that it puts back or
//! drops (`lemma_read_back`).

use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::{VmcsControls, controls_modeled, controls_ok};
use hv_hwspec::vmx::entry::vm_entry_checks_pass;
use hv_hwspec::vmx::exits::proofs::lemma_encls_all_exit;
use hv_hwspec::vmx::exits::{Instruction, instruction_exits};
use hv_hwspec::vmx::guest::{Segment, VmcsGuest, guest_state_ok};
use hv_hwspec::vmx::host::host_state_ok;
use hv_intrinsics::vmx;
use hv_spec::theorems::t8_vm_entry_validity;
use vstd::prelude::*;

use super::spec::{
    Entry, control_writes, entered, fields_written, guest_read, guest_writes, holds, host_writes,
    made, passes, read_back, read_guest, segment_writes, unchecked_held, writes,
};
use super::{Exit, Prepared, nmi_cut_short};
use crate::vmcs::spec::ept_pointer;
use crate::vmcs::{Checked, ENCLS_EXITING, Vmcs, field};

verus! {

/// The kind of the VMCS field with encoding `k`: bits 11:10 (SDM Vol. 3D B.1.2).
spec fn kind(k: u32) -> int {
    (k as int / 1024) % 4
}

/// `control_writes` writes control fields only, the shadow's.
proof fn lemma_control_writes(w: Map<u32, u64>, v: Vmcs)
    ensures
        forall|k: u32| kind(k) != 0 ==> #[trigger] control_writes(w, v)[k] == w[k],
        control_writes(w, v)[field::PIN_CONTROLS] == v.checked.controls.pin as u64,
        control_writes(w, v)[field::PROC_CONTROLS] == v.checked.controls.proc1 as u64,
        control_writes(w, v)[field::PROC_CONTROLS2] == v.checked.controls.proc2 as u64,
        control_writes(w, v)[field::EXIT_CONTROLS] == v.checked.controls.exit as u64,
        control_writes(w, v)[field::ENTRY_CONTROLS] == v.checked.controls.entry as u64,
        control_writes(w, v)[field::CR3_TARGET_COUNT] == v.checked.controls.cr3_target_count as u64,
        control_writes(w, v)[field::IO_BITMAP_A] == v.checked.controls.io_bitmap_a,
        control_writes(w, v)[field::IO_BITMAP_B] == v.checked.controls.io_bitmap_b,
        control_writes(w, v)[field::MSR_BITMAP] == v.checked.controls.msr_bitmap,
        control_writes(w, v)[field::VPID] == v.checked.controls.vpid as u64,
        control_writes(w, v)[field::TSC_OFFSET] == v.unchecked.tsc_offset,
        control_writes(w, v)[field::EXCEPTION_BITMAP] == v.unchecked.exception_bitmap as u64,
        control_writes(w, v)[field::PF_ERROR_CODE_MASK] == v.unchecked.pf_error_code_mask as u64,
        control_writes(w, v)[field::PF_ERROR_CODE_MATCH] == v.unchecked.pf_error_code_match as u64,
        control_writes(w, v)[field::CR0_GUEST_HOST_MASK] == v.unchecked.cr0_mask,
        control_writes(w, v)[field::CR0_READ_SHADOW] == v.unchecked.cr0_read_shadow,
        control_writes(w, v)[field::CR4_GUEST_HOST_MASK] == v.unchecked.cr4_mask,
        control_writes(w, v)[field::CR4_READ_SHADOW] == v.unchecked.cr4_read_shadow,
        control_writes(w, v)[field::EPT_POINTER] == v.checked.controls.eptp,
        control_writes(w, v)[field::EXIT_MSR_STORE_COUNT]
            == v.checked.controls.exit_msr_store_count as u64,
        control_writes(w, v)[field::EXIT_MSR_LOAD_COUNT]
            == v.checked.controls.exit_msr_load_count as u64,
        control_writes(w, v)[field::ENTRY_MSR_LOAD_COUNT]
            == v.checked.controls.entry_msr_load_count as u64,
        control_writes(w, v)[field::ENTRY_INTERRUPTION_INFO] == v.checked.controls.event as u64,
        control_writes(w, v)[field::ENTRY_EXCEPTION_ERROR_CODE]
            == v.checked.controls.event_error_code as u64,
        control_writes(w, v)[field::ENTRY_INSTRUCTION_LENGTH]
            == v.checked.controls.entry_instruction_length as u64,
        v.checked.controls.proc2 & 0x200_0000 != 0 ==> control_writes(w, v)[field::TSC_MULTIPLIER]
            == v.checked.controls.tsc_multiplier,
        v.checked.controls.proc2 & 0x8000 != 0 ==> control_writes(w, v)[field::ENCLS_EXIT_BITMAP]
            == ENCLS_EXITING,
{
    reveal(control_writes);
}

/// `host_writes` writes host-state fields only, the shadow's.
proof fn lemma_host_writes(w: Map<u32, u64>, v: Vmcs)
    ensures
        forall|k: u32| kind(k) != 3 ==> #[trigger] host_writes(w, v)[k] == w[k],
        host_writes(w, v)[field::HOST_CR0] == v.checked.host.cr0,
        host_writes(w, v)[field::HOST_CR3] == v.checked.host.cr3,
        host_writes(w, v)[field::HOST_CR4] == v.checked.host.cr4,
        host_writes(w, v)[field::HOST_RIP] == v.checked.host.rip,
        host_writes(w, v)[field::HOST_CS_SELECTOR] == v.checked.host.cs as u64,
        host_writes(w, v)[field::HOST_SS_SELECTOR] == v.checked.host.ss as u64,
        host_writes(w, v)[field::HOST_DS_SELECTOR] == v.checked.host.ds as u64,
        host_writes(w, v)[field::HOST_ES_SELECTOR] == v.checked.host.es as u64,
        host_writes(w, v)[field::HOST_FS_SELECTOR] == v.checked.host.fs as u64,
        host_writes(w, v)[field::HOST_GS_SELECTOR] == v.checked.host.gs as u64,
        host_writes(w, v)[field::HOST_TR_SELECTOR] == v.checked.host.tr as u64,
        host_writes(w, v)[field::HOST_FS_BASE] == v.checked.host.fs_base,
        host_writes(w, v)[field::HOST_GS_BASE] == v.checked.host.gs_base,
        host_writes(w, v)[field::HOST_TR_BASE] == v.checked.host.tr_base,
        host_writes(w, v)[field::HOST_GDTR_BASE] == v.checked.host.gdtr_base,
        host_writes(w, v)[field::HOST_IDTR_BASE] == v.checked.host.idtr_base,
        host_writes(w, v)[field::HOST_SYSENTER_CS] == v.unchecked.host_sysenter_cs as u64,
        host_writes(w, v)[field::HOST_SYSENTER_ESP] == v.checked.host.sysenter_esp,
        host_writes(w, v)[field::HOST_SYSENTER_EIP] == v.checked.host.sysenter_eip,
        host_writes(w, v)[field::HOST_PAT] == v.checked.host.pat,
        host_writes(w, v)[field::HOST_EFER] == v.checked.host.efer,
{
    reveal(host_writes);
}

/// `guest_writes` writes guest-state fields only, the shadow's.
proof fn lemma_guest_writes(w: Map<u32, u64>, v: Vmcs)
    ensures
        forall|k: u32| kind(k) != 2 ==> #[trigger] guest_writes(w, v)[k] == w[k],
        guest_writes(w, v)[field::GUEST_CR0] == v.checked.guest.cr0,
        guest_writes(w, v)[field::GUEST_CR3] == v.checked.guest.cr3,
        guest_writes(w, v)[field::GUEST_CR4] == v.checked.guest.cr4,
        guest_writes(w, v)[field::GUEST_DR7] == v.checked.guest.dr7,
        guest_writes(w, v)[field::GUEST_RSP] == v.unchecked.rsp,
        guest_writes(w, v)[field::GUEST_SYSENTER_CS] == v.unchecked.guest_sysenter_cs as u64,
        guest_writes(w, v)[field::GUEST_RIP] == v.checked.guest.rip,
        guest_writes(w, v)[field::GUEST_RFLAGS] == v.checked.guest.rflags,
        guest_writes(w, v)[field::GUEST_GDTR_BASE] == v.checked.guest.gdtr_base,
        guest_writes(w, v)[field::GUEST_GDTR_LIMIT] == v.checked.guest.gdtr_limit as u64,
        guest_writes(w, v)[field::GUEST_IDTR_BASE] == v.checked.guest.idtr_base,
        guest_writes(w, v)[field::GUEST_IDTR_LIMIT] == v.checked.guest.idtr_limit as u64,
        guest_writes(w, v)[field::GUEST_DEBUGCTL] == v.checked.guest.debugctl,
        guest_writes(w, v)[field::GUEST_SYSENTER_ESP] == v.checked.guest.sysenter_esp,
        guest_writes(w, v)[field::GUEST_SYSENTER_EIP] == v.checked.guest.sysenter_eip,
        guest_writes(w, v)[field::GUEST_PAT] == v.checked.guest.pat,
        guest_writes(w, v)[field::GUEST_EFER] == v.checked.guest.efer,
        guest_writes(w, v)[field::GUEST_ACTIVITY] == v.checked.guest.activity as u64,
        guest_writes(w, v)[field::GUEST_INTERRUPTIBILITY]
            == v.checked.guest.interruptibility as u64,
        guest_writes(w, v)[field::GUEST_PENDING_DEBUG] == v.checked.guest.pending_debug,
        guest_writes(w, v)[field::LINK_POINTER] == v.checked.guest.link_pointer,
        guest_writes(w, v)[field::GUEST_PDPTE0] == v.checked.guest.pdpte0,
        guest_writes(w, v)[field::GUEST_PDPTE1] == v.checked.guest.pdpte1,
        guest_writes(w, v)[field::GUEST_PDPTE2] == v.checked.guest.pdpte2,
        guest_writes(w, v)[field::GUEST_PDPTE3] == v.checked.guest.pdpte3,
{
    reveal(guest_writes);
}

/// `segment_writes` writes the four fields of segment register `index` only, `s`.
proof fn lemma_segment_writes(w: Map<u32, u64>, index: u32, s: Segment)
    requires
        index < 8,
    ensures
        forall|k: u32|
            k != (field::GUEST_ES_SELECTOR + 2 * index) as u32 && k != (field::GUEST_ES_BASE + 2
                * index) as u32 && k != (field::GUEST_ES_LIMIT + 2 * index) as u32 && k != (
            field::GUEST_ES_ACCESS_RIGHTS + 2 * index) as u32 ==> #[trigger] segment_writes(
                w,
                index,
                s,
            )[k] == w[k],
        segment_writes(w, index, s)[(field::GUEST_ES_SELECTOR + 2 * index) as u32]
            == s.selector as u64,
        segment_writes(w, index, s)[(field::GUEST_ES_BASE + 2 * index) as u32] == s.base,
        segment_writes(w, index, s)[(field::GUEST_ES_LIMIT + 2 * index) as u32] == s.limit as u64,
        segment_writes(w, index, s)[(field::GUEST_ES_ACCESS_RIGHTS + 2 * index) as u32]
            == s.access_rights as u64,
{
    reveal(segment_writes);
}

/// The guest-state fields, as a VM entry by `run` finds them, are the shadow's, and every other field
/// but the XSS-exiting bitmap holds what the writes before the guest state's left there. The bitmap is
/// the shadow's while secondary bit 20 is set, and `run` doesn't write it otherwise.
proof fn lemma_entered_guest(prior: Map<u32, u64>, v: Vmcs)
    ensures
        entered(prior, v).guest == v.checked.guest,
        ({
            let (w, u) = (writes(prior, v), v.unchecked);
            &&& w[field::GUEST_RSP] == u.rsp
            &&& w[field::GUEST_SYSENTER_CS] == u.guest_sysenter_cs as u64
            &&& v.checked.controls.proc2 & 0x10_0000 != 0 ==> w[field::XSS_EXIT_BITMAP]
                == u.xss_exiting
            &&& forall|k: u32|
                kind(k) != 2 && k != field::XSS_EXIT_BITMAP ==> #[trigger] w[k] == host_writes(
                    control_writes(prior, v),
                    v,
                )[k]
        }),
{
    let g = v.checked.guest;
    let w = host_writes(control_writes(prior, v), v);
    lemma_guest_writes(w, v);
    let w = guest_writes(w, v);
    lemma_segment_writes(w, 0, g.es);
    let w = segment_writes(w, 0, g.es);
    lemma_segment_writes(w, 1, g.cs);
    let w = segment_writes(w, 1, g.cs);
    lemma_segment_writes(w, 2, g.ss);
    let w = segment_writes(w, 2, g.ss);
    lemma_segment_writes(w, 3, g.ds);
    let w = segment_writes(w, 3, g.ds);
    lemma_segment_writes(w, 4, g.fs);
    let w = segment_writes(w, 4, g.fs);
    lemma_segment_writes(w, 5, g.gs);
    let w = segment_writes(w, 5, g.gs);
    lemma_segment_writes(w, 6, g.ldtr);
    let w = segment_writes(w, 6, g.ldtr);
    lemma_segment_writes(w, 7, g.tr);
    let w = segment_writes(w, 7, g.tr);
    assert(writes(prior, v) == if v.checked.controls.proc2 & 0x10_0000 != 0 {
        w.insert(field::XSS_EXIT_BITMAP, v.unchecked.xss_exiting)
    } else {
        w
    });
}

/// The fields that VM-entry checks read, as a VM entry by `run` finds them, are the shadow's, but
/// the TSC multiplier while secondary bit 25 is clear: `run` writes it only while that bit is set,
/// since the field exists only where "use TSC scaling" can be 1. While secondary bit 15 is set, the
/// entry also finds hv's ENCLS-exiting bitmap, which the checks don't read (`ENCLS_EXITING`), and it
/// finds the shadow's values in the others that they don't read (`unchecked_held`).
proof fn lemma_entered(prior: Map<u32, u64>, v: Vmcs)
    ensures
        entered(prior, v) == (Checked {
            controls: VmcsControls {
                tsc_multiplier: entered(prior, v).controls.tsc_multiplier,
                ..v.checked.controls
            },
            ..v.checked
        }),
        v.checked.controls.proc2 & 0x200_0000 != 0 ==> entered(prior, v).controls.tsc_multiplier
            == v.checked.controls.tsc_multiplier,
        v.checked.controls.proc2 & 0x8000 != 0 ==> writes(prior, v)[field::ENCLS_EXIT_BITMAP]
            == ENCLS_EXITING,
        unchecked_held(writes(prior, v), v),
{
    lemma_control_writes(prior, v);
    lemma_host_writes(control_writes(prior, v), v);
    lemma_entered_guest(prior, v);
}

/// The VM-entry checks read the TSC multiplier only while "use TSC scaling" is in effect.
proof fn lemma_multiplier_unread(caps: VmxCaps, v: Checked, x: u64, launched: bool, resume: bool)
    requires
        !v.controls.tsc_scaling(),
    ensures
        vm_entry_checks_pass(
            caps,
            Checked { controls: VmcsControls { tsc_multiplier: x, ..v.controls }, ..v },
            launched,
            resume,
        ) == vm_entry_checks_pass(caps, v, launched, resume),
{
    let c = v.controls;
    let d = VmcsControls { tsc_multiplier: x, ..c };
    assert(controls_modeled(d) == controls_modeled(c));
    assert(controls_ok(caps, d, v.guest.cr0) == controls_ok(caps, c, v.guest.cr0));
    assert(host_state_ok(caps, d, v.host) == host_state_ok(caps, c, v.host));
    assert(guest_state_ok(caps, d, v.guest) == guest_state_ok(caps, c, v.guest));
}

/// A VM entry by `run` with shadow `v` passes the VM-entry checks whenever the shadow does,
/// whatever the current VMCS held before in the fields that `run` doesn't write.
pub proof fn lemma_entered_passes(
    caps: VmxCaps,
    prior: Map<u32, u64>,
    v: Vmcs,
    launched: bool,
    resume: bool,
)
    requires
        vm_entry_checks_pass(caps, v.checked, launched, resume),
    ensures
        vm_entry_checks_pass(caps, entered(prior, v), launched, resume),
{
    lemma_entered(prior, v);
    let x = entered(prior, v).controls.tsc_multiplier;
    let p = v.checked.controls.proc2;
    if p & 0x200_0000 == 0 {
        assert((p as u64) & (1u64 << 25u64) == 0) by (bit_vector)
            requires
                p & 0x200_0000u32 == 0,
        ;
        assert(0u64 & (1u64 << 25u64) == 0) by (bit_vector);
        lemma_multiplier_unread(caps, v.checked, x, launched, resume);
    } else {
        assert(entered(prior, v) == v.checked);
    }
}

/// Every leaf of ENCLS exits under a VMCS that `run` wrote from shadow `v` with "enable ENCLS
/// exiting" in effect, whatever the VMCS held before: `run` writes the all-ones ENCLS-exiting
/// bitmap with it (`ENCLS_EXITING`, hv-hwspec's `lemma_encls_all_exit`). Every entry of hv's sets
/// the control wherever the processor allows it (`vmcs::proofs::lemma_encls`).
pub proof fn lemma_encls_exits(prior: Map<u32, u64>, v: Vmcs, xss_exiting: u64, eax: u32)
    requires
        v.checked.controls.encls_exiting(),
    ensures
        instruction_exits(
            entered(prior, v).controls,
            xss_exiting,
            writes(prior, v)[field::ENCLS_EXIT_BITMAP],
            Instruction::Encls { eax },
        ),
{
    lemma_entered(prior, v);
    let p = v.checked.controls.proc2;
    assert(0u64 & (1u64 << 15u64) == 0) by (bit_vector);
    assert((p as u64) & (1u64 << 15u64) != 0 ==> p & 0x8000u32 != 0) by (bit_vector);
    lemma_encls_all_exit(entered(prior, v).controls, xss_exiting, eax);
}

/// An entry is prepared (`Prepared::ok`) once the current VMCS holds its shadow (`write_fields`), if
/// the shadow's controls use only the fields that hv writes, the shadow passes the VM-entry checks,
/// and the CPU checked the root that its EPT pointer names.
pub proof fn lemma_prepared(p: Prepared<'_>)
    requires
        holds(p.writes.fields(), p.vmcs),
        fields_written(p.vmcs.checked.controls),
        vm_entry_checks_pass(p.caps, p.vmcs.checked, p.vmcs.launched, p.vmcs.launched),
        p.vmcs.checked.controls.eptp == ept_pointer(p.writes.check().root()),
    ensures
        p.ok(p.vmcs.launched),
{
    reveal(Prepared::ok);
}

/// A prepared entry (`Prepared::ok`) passes the VM-entry checks, and finds in the current VMCS what
/// its shadow holds in every field: those that the checks read, but for a TSC multiplier that the
/// controls don't use, and those that hv writes and they don't read (`unchecked_held`). So the
/// processor runs the guest on the tables that the CPU checked (T4).
pub proof fn lemma_prepared_passes(p: Prepared<'_>, launched: bool)
    requires
        p.ok(launched),
    ensures
        passes(p.entry(launched)),
        p.entry(launched).vmcs == (Checked {
            controls: VmcsControls {
                tsc_multiplier: p.entry(launched).vmcs.controls.tsc_multiplier,
                ..p.vmcs.checked.controls
            },
            ..p.vmcs.checked
        }),
        unchecked_held(p.writes.fields(), p.vmcs),
        p.entry(launched).vmcs.controls.eptp == ept_pointer(p.writes.check().root()),
{
    reveal(Prepared::ok);
    let prior = choose|prior: Map<u32, u64>| p.writes.fields() == #[trigger] writes(prior, p.vmcs);
    lemma_entered(prior, p.vmcs);
    lemma_entered_passes(p.caps, prior, p.vmcs, launched, launched);
}

/// T8, VM-entry validity, for hv (`hv_spec::theorems::t8_vm_entry_validity`): every VM entry that
/// hv makes passes hv-hwspec's VM-entry checks, with those checks as `passes` (`spec::passes`), and
/// as `entered` the entries with what the step that enters requires (`spec::made`).
///
/// hv executes VMLAUNCH and VMRESUME only in that step, `CpuRegFile`'s `enter_checked`, and VMWRITE
/// only in `record::put`, which alone adds to the record that the step requires, but for the
/// trampoline's write of the host RSP, which no check reads. The trust report checks which files use
/// hv-intrinsics' wrappers for them, and for VMPTRLD, which none of `run`'s files names, so `run`
/// makes no other VMCS current between its writes and the entry (docs/TRUSTED.md, "Restricted
/// names"). Review checks that `field`'s encodings are SDM Vol. 3D Appendix B's.
/// The checks' capabilities are those of the `Caps` that the step is given: a `Cpu`'s own, which
/// `cpu::enter` read on that processor. Every VMCS reaches the processor through `run`, so this
/// covers the root's VMCSs, the children's, and the APs' after INIT and SIPI alike, whoever builds
/// them. The rest of T8 rests on hv-hwspec's model of the checks being sound in one direction
/// (owner-approved) and on the trusted wrappers and trampolines in docs/TRUSTED.md. hv-spec's own
/// part of T8 is that DispatchVp enters a VP only when hv can enter its state
/// (`hv_spec::hypercall::vp::state_valid`).
pub proof fn lemma_t8()
    ensures
        t8_vm_entry_validity(|e: Entry| made(e), |e: Entry| passes(e)),
{
    assert forall|e: Entry| made(e) implies passes(e) by {
        let (p, launched) = choose|p: Prepared, launched: bool| #[trigger]
            p.ok(launched) && e == p.entry(launched);
        lemma_prepared_passes(p, launched);
    }
}

/// What `run` reads back after exit `e` (`spec::read_back`): `read_guest`'s reads
/// (`spec::read_guest`), in `read`, with the bits of CR0 and CR4 that hv owns put back, and blocking
/// by NMI dropped where the exit cut an NMI's delivery short, in `v`.
pub proof fn lemma_read_back(read: Vmcs, v: Vmcs, e: Exit)
    requires
        read_guest(read),
        v == (Vmcs {
            checked: Checked {
                guest: VmcsGuest {
                    cr0: v.checked.guest.cr0,
                    cr4: v.checked.guest.cr4,
                    interruptibility: v.checked.guest.interruptibility,
                    ..read.checked.guest
                },
                ..read.checked
            },
            ..read
        }),
        v.checked.guest.cr0 & !v.unchecked.cr0_mask == read.checked.guest.cr0
            & !v.unchecked.cr0_mask,
        v.checked.guest.cr4 & !v.unchecked.cr4_mask == read.checked.guest.cr4
            & !v.unchecked.cr4_mask,
        v.checked.guest.interruptibility == if nmi_cut_short(e.idt_vectoring_info) {
            read.checked.guest.interruptibility & !8u32
        } else {
            read.checked.guest.interruptibility
        },
    ensures
        read_back(v, e),
{
    reveal(guest_read);
    reveal(read_back);
    let x = choose|x: u64| #[trigger]
        vmx::gave(field::GUEST_INTERRUPTIBILITY, x) && x as u32
            == read.checked.guest.interruptibility;
    assert(vmx::gave(field::GUEST_INTERRUPTIBILITY, x));
}

} // verus!
