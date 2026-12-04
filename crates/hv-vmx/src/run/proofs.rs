// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VM entry by `run` finds in the current VMCS: the shadow's fields, whatever the VMCS held
//! before (T8).
//!
//! Each group of `run`'s writes changes only its own fields: those of its kind, which bits 11:10
//! of an encoding give (SDM Vol. 3D B.1.2: 0 for control fields, 2 for guest state, and 3 for host
//! state), or the four fields of one segment register. So a field keeps the value that its group
//! wrote through the groups after it.

use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::{VmcsControls, controls_modeled, controls_ok};
use hv_hwspec::vmx::entry::vm_entry_checks_pass;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest, guest_state_ok};
use hv_hwspec::vmx::host::host_state_ok;
use hv_intrinsics::vmx;
use hv_spec::theorems::t8_vm_entry_validity;
use vstd::prelude::*;

use super::known::{GuestRegs, GuestSegments, HostKey, Known, Recent, Stable};
use super::spec::{
    Entry, control_writes, entered, entry, entry_writes, guest_writes, has, host_key, host_known,
    host_of, host_writes, made, passes, ran, recent_apart, recent_known, regs_key, regs_known,
    regs_known_b, regs_known_c, regs_known_d, regs_writes_a, regs_writes_b, regs_writes_c,
    regs_writes_d, segment_writes, segments_key, segments_known, segments_of, segments_writes,
    stable_key, stable_known, stable_of, writes,
};
use super::{Exit, NotRun};
use crate::vmcs::{Checked, Unchecked, Vmcs, field};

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

/// The fields that VM-entry checks read, as a VM entry by `run` finds them, are the shadow's, but
/// the TSC multiplier while secondary bit 25 is clear: `run` writes it only while that bit is set,
/// since the field exists only where "use TSC scaling" can be 1.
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
{
    let g = v.checked.guest;
    lemma_control_writes(prior, v);
    let w = control_writes(prior, v);
    lemma_host_writes(w, v);
    let w = host_writes(w, v);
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

/// T8, VM-entry validity, for hv (`hv_spec::theorems::t8_vm_entry_validity`): every VM entry
/// that hv executes passes hv-hwspec's VM-entry checks, with those checks as `passes`
/// (`spec::passes`) and `run`'s entries as `entered` (`spec::made`), as its postcondition
/// describes them (`spec::ran`).
///
/// hv executes VMLAUNCH and VMRESUME only in `run`: hv-intrinsics' wrappers for them are unsafe,
/// and `run` alone calls them, which review checks, as it checks that `put` makes `write_fields`'
/// only VMWRITEs and that `field`'s encodings are SDM Vol. 3D Appendix B's. Every VMCS reaches the
/// processor through `run`, so this covers the root's VMCSs, the children's, and the APs' after
/// INIT and SIPI alike, whoever builds them. The rest of T8 rests on hv-hwspec's model of the
/// checks being sound in one direction (owner-approved) and on the trusted wrappers and
/// trampolines in docs/TRUSTED.md. hv-spec's own part of T8 is that DispatchVp enters a VP only
/// when hv can enter its state (`hv_spec::hypercall::vp::state_valid`).
pub proof fn lemma_t8()
    ensures
        t8_vm_entry_validity(|e: Entry| made(e), |e: Entry| passes(e)),
{
    assert forall|e: Entry| made(e) implies passes(e) by {
        let (caps, v, r, prior) = choose|
            caps: VmxCaps,
            v: Vmcs,
            r: Result<Exit, NotRun>,
            prior: Map<u32, u64>,
        |
            #![trigger ran(caps, v, r), entry(caps, v, prior)]
            {
                &&& ran(caps, v, r)
                &&& !(r matches Err(NotRun::Invalid))
                &&& e == entry(caps, v, prior)
            };
        assert(passes(entry(caps, v, prior)));
    }
}

/// A VMCS that holds shadow `v`'s host-state fields gets nothing from `v`'s host writes.
/// `write_host` skips them on this.
pub proof fn lemma_host_known(w: Map<u32, u64>, v: Vmcs)
    requires
        host_known(w, host_of(v)),
    ensures
        host_writes(w, v) == w,
{
    reveal(host_writes);
    assert(host_writes(w, v) =~= w);
}

/// After `v`'s host writes, the VMCS holds `v`'s host-state fields.
pub proof fn lemma_host_written(w: Map<u32, u64>, v: Vmcs)
    ensures
        host_known(host_writes(w, v), host_of(v)),
{
    reveal(host_writes);
}

/// `run`'s host writes read only the shadow's fields, not what hv knows the VMCS to hold
/// (`held`), which the control writes before them change.
pub proof fn lemma_host_writes_ignore_held(w: Map<u32, u64>, v: Vmcs, k: Known)
    ensures
        host_writes(w, Vmcs { held: k, ..v }) == host_writes(w, v),
{
    reveal(host_writes);
}

/// Every host-state field that `run` writes survives an entry (`vmx::survives`), so the copy of
/// them holds across one.
pub proof fn lemma_host_kept(m: Map<u32, u64>)
    ensures
        forall|k: HostKey| #[trigger] host_known(m, k) ==> host_known(vmx::kept(m), k),
{
}

/// A write to a field other than a host-state one keeps the copy of them.
pub proof fn lemma_host_insert(m: Map<u32, u64>, e: u32, x: u64)
    ensures
        forall|k: HostKey| #[trigger]
            host_known(m, k) && !host_key(e) ==> host_known(m.insert(e, x), k),
{
}

/// A VMCS that holds shadow `v`'s stable control fields gets `v`'s control writes from
/// `entry_writes` alone: the others change nothing. `write_controls` skips them on this.
pub proof fn lemma_controls_known(w: Map<u32, u64>, v: Vmcs)
    requires
        stable_known(w, stable_of(v)),
    ensures
        control_writes(w, v) == entry_writes(w, v),
{
    reveal(control_writes);
    assert(control_writes(w, v) =~= entry_writes(w, v));
}

/// After `v`'s control writes, the VMCS holds `v`'s stable control fields, and the fields of
/// `entry_writes` that `Known::recent` keeps.
pub proof fn lemma_controls_written(w: Map<u32, u64>, v: Vmcs)
    ensures
        stable_known(control_writes(w, v), stable_of(v)),
        has(control_writes(w, v), field::PROC_CONTROLS, v.checked.controls.proc1 as u64),
        has(
            control_writes(w, v),
            field::ENTRY_EXCEPTION_ERROR_CODE,
            v.checked.controls.event_error_code as u64,
        ),
        has(
            control_writes(w, v),
            field::ENTRY_INSTRUCTION_LENGTH,
            v.checked.controls.entry_instruction_length as u64,
        ),
{
    reveal(control_writes);
}

/// Every stable control field survives an entry (`vmx::survives`), so the copy of them holds
/// across one.
pub proof fn lemma_stable_kept(m: Map<u32, u64>)
    ensures
        forall|s: Stable| #[trigger] stable_known(m, s) ==> stable_known(vmx::kept(m), s),
{
}

/// A write to a field other than a stable control one keeps the copy of them.
pub proof fn lemma_stable_insert(m: Map<u32, u64>, e: u32, x: u64)
    ensures
        forall|s: Stable| #[trigger]
            stable_known(m, s) && !stable_key(e) ==> stable_known(m.insert(e, x), s),
{
}

/// Each field that `recent` knows survives an entry (`vmx::survives`).
pub proof fn lemma_recent_kept(m: Map<u32, u64>)
    ensures
        forall|r: Recent| #[trigger] recent_known(m, r) ==> recent_known(vmx::kept(m), r),
{
}

/// A write to a field that `recent` doesn't know keeps what it knows.
pub proof fn lemma_recent_insert(m: Map<u32, u64>, e: u32, x: u64)
    ensures
        forall|r: Recent| #[trigger]
            recent_known(m, r) && recent_apart(r, e) ==> recent_known(m.insert(e, x), r),
{
}

/// A read that the model records returns the model's value for a field that the model has, so it
/// keeps every copy.
pub proof fn lemma_read_keeps(m: Map<u32, u64>, e: u32, v: u64)
    requires
        m.contains_key(e) ==> v == m[e],
    ensures
        forall|s: Stable| #[trigger] stable_known(m, s) ==> stable_known(m.insert(e, v), s),
        forall|r: Recent| #[trigger] recent_known(m, r) ==> recent_known(m.insert(e, v), r),
        forall|k: HostKey| #[trigger] host_known(m, k) ==> host_known(m.insert(e, v), k),
        forall|r: GuestRegs| #[trigger] regs_known(m, r) ==> regs_known(m.insert(e, v), r),
        forall|s: GuestSegments| #[trigger]
            segments_known(m, s) ==> segments_known(m.insert(e, v), s),
{
    if m.contains_key(e) {
        assert(m.insert(e, v) =~= m);
    }
}

/// `run`'s guest writes read only the shadow's fields, not what hv knows the VMCS to hold
/// (`held`), which the control and host-state writes before them change.
pub proof fn lemma_guest_writes_ignore_held(w: Map<u32, u64>, v: Vmcs, k: Known)
    ensures
        guest_writes(w, Vmcs { held: k, ..v }) == guest_writes(w, v),
{
    reveal(guest_writes);
}

/// `guest_writes` is its four parts in turn, as `write_regs` writes them.
pub proof fn lemma_guest_writes_parts(w: Map<u32, u64>, v: Vmcs)
    ensures
        guest_writes(w, v) == regs_writes_d(
            regs_writes_c(
                regs_writes_b(
                    regs_writes_a(w, v.checked.guest, v.unchecked),
                    v.checked.guest,
                    v.unchecked,
                ),
                v.checked.guest,
            ),
            v.checked.guest,
        ),
{
    reveal(guest_writes);
    reveal(regs_writes_a);
    reveal(regs_writes_b);
    reveal(regs_writes_c);
    reveal(regs_writes_d);
}

/// The first part of `write_regs`' writes keeps what the VMCS holds of the other three.
pub proof fn lemma_regs_a_keeps(m: Map<u32, u64>, g: VmcsGuest, u: Unchecked, r: GuestRegs)
    ensures
        regs_known_b(m, r) ==> regs_known_b(regs_writes_a(m, g, u), r),
        regs_known_c(m, r) ==> regs_known_c(regs_writes_a(m, g, u), r),
        regs_known_d(m, r) ==> regs_known_d(regs_writes_a(m, g, u), r),
{
    reveal(regs_writes_a);
}

/// The second part of `write_regs`' writes keeps what the VMCS holds of the last two.
pub proof fn lemma_regs_b_keeps(m: Map<u32, u64>, g: VmcsGuest, u: Unchecked, r: GuestRegs)
    ensures
        regs_known_c(m, r) ==> regs_known_c(regs_writes_b(m, g, u), r),
        regs_known_d(m, r) ==> regs_known_d(regs_writes_b(m, g, u), r),
{
    reveal(regs_writes_b);
}

/// The third part of `write_regs`' writes keeps what the VMCS holds of the last one.
pub proof fn lemma_regs_c_keeps(m: Map<u32, u64>, g: VmcsGuest, r: GuestRegs)
    ensures
        regs_known_d(m, r) ==> regs_known_d(regs_writes_c(m, g), r),
{
    reveal(regs_writes_c);
}

/// A VMCS that holds shadow `v`'s guest segment registers gets nothing from `v`'s segment writes.
/// `write_segments` skips them on this.
pub proof fn lemma_segments_known(w: Map<u32, u64>, v: Vmcs)
    requires
        segments_known(w, segments_of(v)),
    ensures
        segments_writes(w, v) == w,
{
    reveal(segment_writes);
    assert(segments_writes(w, v) =~= w);
}

/// A write to a field other than one that `GuestRegs` holds keeps the copy of them.
pub proof fn lemma_regs_insert(m: Map<u32, u64>, e: u32, x: u64)
    ensures
        forall|r: GuestRegs| #[trigger]
            regs_known(m, r) && !regs_key(e) ==> regs_known(m.insert(e, x), r),
{
}

/// A write to a field other than a guest segment register's keeps the copy of them.
pub proof fn lemma_segments_insert(m: Map<u32, u64>, e: u32, x: u64)
    ensures
        forall|s: GuestSegments| #[trigger]
            segments_known(m, s) && !segments_key(e) ==> segments_known(m.insert(e, x), s),
{
}

} // verus!
