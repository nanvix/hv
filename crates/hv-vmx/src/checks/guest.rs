// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The checks on the guest-state area (`hv_hwspec::vmx::guest`, SDM Vol. 3C §29.3.1).

use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use vstd::prelude::*;

use crate::bits::{bit, bits, mask};
use crate::caps::Caps;
use crate::checks::caps::{canonical, cr0_fixed_ok, cr3_ok, cr4_fixed_ok, efer_ok, pat_ok};
use crate::checks::controls::proc2_in_effect;
use crate::checks::host::CR0_NW_CD;

verus! {

/// A segment register's fields as `hv_hwspec::vmx::guest::Segment`'s accessors decode them.
struct Attrs {
    kind: u64,
    s: bool,
    dpl: u64,
    present: bool,
    l: bool,
    db: bool,
    usable: bool,
    rpl: u64,
    ti: bool,
    granularity_ok: bool,
    reserved_clear: bool,
}

/// Decodes segment register `s`.
fn attrs(s: &Segment) -> (a: Attrs)
    ensures
        a.kind == s.kind() && a.s == s.s() && a.dpl == s.dpl() && a.present == s.present(),
        a.l == s.l() && a.db == s.db() && a.usable == s.usable(),
        a.rpl == s.rpl() && a.ti == s.ti(),
        a.granularity_ok == s.granularity_ok() && a.reserved_clear == s.reserved_clear(),
{
    let ar = s.access_rights as u64;
    let g = bit(ar, 15);
    Attrs {
        kind: bits(ar, 3, 0),
        s: bit(ar, 4),
        dpl: bits(ar, 6, 5),
        present: bit(ar, 7),
        l: bit(ar, 13),
        db: bit(ar, 14),
        usable: !bit(ar, 16),
        rpl: (s.selector & 3) as u64,
        ti: s.selector & 4 != 0,
        granularity_ok: (s.limit & 0xfff == 0xfff || !g) && (s.limit >> 20 == 0 || g),
        reserved_clear: ar & (mask(11, 8) | mask(31, 17)) == 0,
    }
}

/// `VmcsControls::unrestricted_guest`.
fn unrestricted_guest(c: &VmcsControls) -> (r: bool)
    ensures
        r == c.unrestricted_guest(),
{
    bit(proc2_in_effect(c), 7)
}

/// `hv_hwspec::vmx::guest::guest_modeled`: whether the guest state is within the model.
pub fn guest_modeled(g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::guest_modeled(*g),
{
    !bit(g.cr4, 32) && g.link_pointer == u64::MAX
}

/// `hv_hwspec::vmx::guest::guest_control_registers_ok`: the checks on the guest control
/// registers, debug registers, and MSRs.
pub fn guest_control_registers_ok(caps: &Caps, c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::guest_control_registers_ok(caps@, *c, *g),
{
    proof {
        use_type_invariant(caps);
    }
    let entry = c.entry as u64;
    let ia32e = bit(entry, 9);
    let unchecked = CR0_NW_CD | if unrestricted_guest(c) {
        0x8000_0001u64
    } else {
        0
    };
    let cr0_ok = cr0_fixed_ok(caps, g.cr0, unchecked) && (!bit(g.cr0, 31) || bit(g.cr0, 0));
    let cr4_ok = cr4_fixed_ok(caps, g.cr4) && (!bit(g.cr4, 23) || bit(g.cr0, 16));
    let debug_ok = !bit(entry, 2) || (g.debugctl & !caps.vmx.debugctl_supported == 0 && g.dr7 >> 32
        == 0);
    let mode_ok = (!ia32e || (bit(g.cr0, 31) && bit(g.cr4, 5))) && (ia32e || !bit(g.cr4, 17));
    let cr3_ok = cr3_ok(caps, g.cr3, caps.vmx.maxphyaddr);
    let sysenter_ok = canonical(caps, g.sysenter_esp) && canonical(caps, g.sysenter_eip);
    let pat_ok = !bit(entry, 14) || pat_ok(g.pat);
    let efer_ok = !bit(entry, 15) || (efer_ok(caps, g.efer) && bit(g.efer, 10) == ia32e && (!bit(
        g.cr0,
        31,
    ) || bit(g.efer, 10) == bit(g.efer, 8)));
    cr0_ok && cr4_ok && debug_ok && mode_ok && cr3_ok && sysenter_ok && pat_ok && efer_ok
}

/// `hv_hwspec::vmx::guest::guest_rip_rflags_ok`: the checks on the guest RIP and RFLAGS.
pub fn guest_rip_rflags_ok(caps: &Caps, c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::guest_rip_rflags_ok(caps@, *c, *g),
{
    proof {
        use_type_invariant(caps);
    }
    let ia32e = bit(c.entry as u64, 9);
    let e = c.event as u64;
    let high = g.rip >> caps.vmx.linear_width;
    let rip_ok = if ia32e && attrs(&g.cs).l {
        high == 0 || high == u64::MAX >> caps.vmx.linear_width
    } else {
        g.rip >> 32 == 0
    };
    let reserved_ok = g.rflags & (mask(63, 22) | 0x8028) == 0 && bit(g.rflags, 1);
    let vm_ok = !(ia32e || !bit(g.cr0, 0)) || !bit(g.rflags, 17);
    let interrupt_ok = !(bit(e, 31) && bits(e, 10, 8) == 0) || bit(g.rflags, 9);
    rip_ok && reserved_ok && vm_ok && interrupt_ok
}

/// `hv_hwspec::vmx::guest::v86_segment_ok`: what virtual-8086 mode requires of a segment.
pub fn v86_segment_ok(s: &Segment) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::v86_segment_ok(*s),
{
    s.base == (s.selector as u64) << 4 && s.limit == 0xffff && s.access_rights == 0xf3
}

/// `hv_hwspec::vmx::guest::cs_ok`: the access-rights checks on CS outside virtual-8086 mode.
pub fn cs_ok(c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::cs_ok(*c, *g),
{
    let (cs, ss) = (attrs(&g.cs), attrs(&g.ss));
    let t = cs.kind;
    let kind_ok = t == 9 || t == 11 || t == 13 || t == 15 || (t == 3 && unrestricted_guest(c));
    let flags_ok = cs.s && cs.present && cs.reserved_clear && cs.granularity_ok;
    let dpl_ok = (t != 3 || cs.dpl == 0) && (!(t == 9 || t == 11) || cs.dpl == ss.dpl) && (!(t == 13
        || t == 15) || cs.dpl <= ss.dpl);
    let long_ok = !(bit(c.entry as u64, 9) && cs.l) || !cs.db;
    kind_ok && flags_ok && dpl_ok && long_ok
}

/// `hv_hwspec::vmx::guest::ss_ok`: the access-rights checks on SS outside virtual-8086 mode.
pub fn ss_ok(c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::ss_ok(*c, *g),
{
    let (cs, ss) = (attrs(&g.cs), attrs(&g.ss));
    let rpl_ok = unrestricted_guest(c) || ss.dpl == ss.rpl;
    let dpl_ok = !(cs.kind == 3 || !bit(g.cr0, 0)) || ss.dpl == 0;
    let usable_ok = !ss.usable || ((ss.kind == 3 || ss.kind == 7) && ss.s && ss.present
        && ss.reserved_clear && ss.granularity_ok);
    rpl_ok && dpl_ok && usable_ok
}

/// `hv_hwspec::vmx::guest::data_segment_ok`: the access-rights checks on DS, ES, FS, or GS
/// outside virtual-8086 mode.
pub fn data_segment_ok(c: &VmcsControls, s: &Segment) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::data_segment_ok(*c, *s),
{
    let a = attrs(s);
    let kind_ok = bit(a.kind, 0) && (!bit(a.kind, 3) || bit(a.kind, 1));
    let flags_ok = a.s && a.present && a.reserved_clear && a.granularity_ok;
    let dpl_ok = !(!unrestricted_guest(c) && a.kind <= 11) || a.dpl >= a.rpl;
    !a.usable || (kind_ok && flags_ok && dpl_ok)
}

/// `hv_hwspec::vmx::guest::tr_ok`: the access-rights checks on TR.
pub fn tr_ok(c: &VmcsControls, tr: &Segment) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::tr_ok(*c, *tr),
{
    let a = attrs(tr);
    let kind_ok = if bit(c.entry as u64, 9) {
        a.kind == 11
    } else {
        a.kind == 3 || a.kind == 11
    };
    kind_ok && !a.s && a.present && a.usable && a.reserved_clear && a.granularity_ok
}

/// `hv_hwspec::vmx::guest::ldtr_ok`: the access-rights checks on LDTR.
pub fn ldtr_ok(ldtr: &Segment) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::ldtr_ok(*ldtr),
{
    let a = attrs(ldtr);
    !a.usable || (a.kind == 2 && !a.s && a.present && a.reserved_clear && a.granularity_ok)
}

/// `hv_hwspec::vmx::guest::guest_segments_ok`: the checks on the guest segment and
/// descriptor-table registers.
pub fn guest_segments_ok(caps: &Caps, c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::guest_segments_ok(caps@, *c, *g),
{
    let (cs, ss, ds, es, ldtr, tr) = (
        attrs(&g.cs),
        attrs(&g.ss),
        attrs(&g.ds),
        attrs(&g.es),
        attrs(&g.ldtr),
        attrs(&g.tr),
    );
    let v86 = bit(g.rflags, 17);
    let selectors_ok = !tr.ti && (!ldtr.usable || !ldtr.ti) && (!(!v86 && !unrestricted_guest(c))
        || ss.rpl == cs.rpl);
    let bases_ok = canonical(caps, g.tr.base) && canonical(caps, g.fs.base) && canonical(
        caps,
        g.gs.base,
    ) && (!ldtr.usable || canonical(caps, g.ldtr.base)) && g.cs.base >> 32 == 0 && (!ss.usable
        || g.ss.base >> 32 == 0) && (!ds.usable || g.ds.base >> 32 == 0) && (!es.usable || g.es.base
        >> 32 == 0);
    let rights_ok = if v86 {
        v86_segment_ok(&g.cs) && v86_segment_ok(&g.ss) && v86_segment_ok(&g.ds) && v86_segment_ok(
            &g.es,
        ) && v86_segment_ok(&g.fs) && v86_segment_ok(&g.gs)
    } else {
        cs_ok(c, g) && ss_ok(c, g) && data_segment_ok(c, &g.ds) && data_segment_ok(c, &g.es)
            && data_segment_ok(c, &g.fs) && data_segment_ok(c, &g.gs)
    };
    let tables_ok = canonical(caps, g.gdtr_base) && canonical(caps, g.idtr_base) && g.gdtr_limit
        >> 16 == 0 && g.idtr_limit >> 16 == 0;
    selectors_ok && bases_ok && rights_ok && tr_ok(c, &g.tr) && ldtr_ok(&g.ldtr) && tables_ok
}

/// `hv_hwspec::vmx::guest::injection_allowed`: whether activity state `activity` allows injecting
/// an event of type `kind` with `vector`.
pub fn injection_allowed(activity: u32, kind: u64, vector: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::injection_allowed(activity, kind, vector),
{
    let halted_ok = kind == 0 || kind == 2 || (kind == 3 && (vector == 1 || vector == 18)) || (kind
        == 7 && vector == 0);
    let shutdown_ok = kind == 2 || (kind == 3 && vector == 18);
    activity == 0 || (activity == 1 && halted_ok) || (activity == 2 && shutdown_ok)
}

/// `hv_hwspec::vmx::guest::guest_non_register_state_ok`: the checks on the activity state, the
/// interruptibility state, and the pending debug exceptions.
pub fn guest_non_register_state_ok(caps: &Caps, c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::guest_non_register_state_ok(caps@, *c, *g),
{
    let e = c.event as u64;
    let injecting = bit(e, 31);
    let kind = bits(e, 10, 8);
    let intr = g.interruptibility as u64;
    let (sti, mov_ss) = (bit(intr, 0), bit(intr, 1));
    let pending = g.pending_debug;
    let activity_ok = (g.activity == 0 || (g.activity <= 3 && bit(
        caps.vmx.misc,
        5 + g.activity as u64,
    ))) && (g.activity != 1 || attrs(&g.ss).dpl == 0) && (!(sti || mov_ss) || g.activity == 0) && (
    !injecting || injection_allowed(g.activity, kind, bits(e, 7, 0)));
    let blocking_ok = intr >> 5 == 0 && !(sti && mov_ss) && (!sti || bit(g.rflags, 9)) && (!(
    injecting && (kind == 0 || kind == 2)) || (!sti && !mov_ss)) && !bit(intr, 2) && (!(bit(
        c.pin as u64,
        5,
    ) && injecting && kind == 2) || !bit(intr, 3)) && (!bit(intr, 4) || (!mov_ss && caps.vmx.sgx));
    let pending_ok = pending & (mask(11, 4) | 0xa000 | mask(63, 17)) == 0 && (!(sti || mov_ss
        || g.activity == 1) || bit(pending, 14) == (bit(g.rflags, 8) && !bit(g.debugctl, 1))) && (
    !bit(pending, 16) || (pending & (mask(11, 0) | mask(15, 13) | mask(63, 17)) == 0 && bit(
        pending,
        12,
    ) && caps.vmx.rtm && !mov_ss));
    activity_ok && blocking_ok && pending_ok
}

/// `hv_hwspec::vmx::guest::pdpte_ok`: whether a present PAE PDPTE sets no reserved bit. It holds a
/// guest-physical address, which TME doesn't narrow.
pub fn pdpte_ok(caps: &Caps, pdpte: u64) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::pdpte_ok(caps@, pdpte),
{
    proof {
        use_type_invariant(caps);
    }
    !bit(pdpte, 0) || (pdpte & (mask(2, 1) | mask(8, 5)) == 0 && pdpte >> caps.vmx.maxphyaddr == 0)
}

/// `hv_hwspec::vmx::guest::guest_pdptes_ok`: the checks on the PDPTE fields, for a guest that
/// uses PAE paging.
pub fn guest_pdptes_ok(caps: &Caps, c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::guest_pdptes_ok(caps@, *c, *g),
{
    let pae = bit(g.cr0, 31) && bit(g.cr4, 5) && !bit(c.entry as u64, 9);
    !pae || (pdpte_ok(caps, g.pdpte0) && pdpte_ok(caps, g.pdpte1) && pdpte_ok(caps, g.pdpte2)
        && pdpte_ok(caps, g.pdpte3))
}

/// `hv_hwspec::vmx::guest::guest_state_ok`: the checks on the guest-state area.
pub fn guest_state_ok(caps: &Caps, c: &VmcsControls, g: &VmcsGuest) -> (r: bool)
    ensures
        r == hv_hwspec::vmx::guest::guest_state_ok(caps@, *c, *g),
{
    guest_control_registers_ok(caps, c, g) && guest_segments_ok(caps, c, g) && guest_rip_rflags_ok(
        caps,
        c,
        g,
    ) && guest_non_register_state_ok(caps, c, g) && guest_pdptes_ok(caps, c, g)
}

} // verus!
