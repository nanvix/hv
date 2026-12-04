// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `run` knows a VMCS to hold, so that it can skip writes that wouldn't change it (VMCS
//! options B and A): the VMCS's model (`hv_intrinsics::vmx::Held`), with copies of groups of fields
//! as `run` last wrote or read them.
//! - The stable controls: the control fields that `run` writes but those of `spec::entry_writes`,
//!   which change from entry to entry or across an exit (`Stable`).
//! - Field by field, the controls of `spec::entry_writes` that keep their value across an exit,
//!   and the XSS-exiting bitmap, as `run` last wrote each (`Recent`). The VM-entry controls, the
//!   EPT pointer, and the VM-entry interruption information don't (`hv_intrinsics::vmx::volatile`).
//! - The host state, with host IA32_SYSENTER_CS (`HostKey`).
//! - The guest state that `run` reads back after an exit: its segment registers
//!   (`GuestSegments`), and the rest but the VMCS link pointer, which an exit doesn't save
//!   (`GuestRegs`).
//!
//! A copy holds only while the model has every field of its group with the copy's value
//! (`Known::inv`), so a group that equals its copy is in the VMCS already. Every control and
//! host-state field that the copies hold survives an entry (`hv_intrinsics::vmx::survives`), so
//! those copies do too. A guest-state field doesn't, so an entry drops the guest copies, and the
//! reads after its exit make them again.

use hv_hwspec::vmx::guest::Segment;
use hv_intrinsics::vmx::Held;
use vstd::prelude::*;

use crate::vmcs::Vmcs;

verus! {

/// The stable control fields of a shadow (`known`), as `run` writes them.
#[derive(Clone, Copy)]
pub struct Stable {
    pub pin: u32,
    pub proc2: u32,
    pub exit: u32,
    pub cr3_target_count: u32,
    pub io_bitmap_a: u64,
    pub io_bitmap_b: u64,
    pub msr_bitmap: u64,
    pub tsc_offset: u64,
    pub vpid: u16,
    pub exit_msr_store_count: u32,
    pub exit_msr_load_count: u32,
    pub entry_msr_load_count: u32,
    pub exception_bitmap: u32,
    pub pf_error_code_mask: u32,
    pub pf_error_code_match: u32,
    pub cr0_mask: u64,
    pub cr0_read_shadow: u64,
    pub cr4_mask: u64,
    pub cr4_read_shadow: u64,
    /// Written only with "use TSC scaling" (secondary bit 25).
    pub tsc_multiplier: u64,
}

/// The control fields that `run` writes at every entry, but skips where the VMCS holds them
/// already, as `run` last wrote them, each while it's known: the primary processor-based controls,
/// which the interrupt and NMI windows change, the error code and instruction length of the event
/// that the entry injects, and the XSS-exiting bitmap.
#[derive(Clone, Copy)]
pub struct Recent {
    pub proc1: Option<u32>,
    pub error_code: Option<u32>,
    pub length: Option<u32>,
    pub xss: Option<u64>,
}

impl Recent {
    /// None of the fields known.
    pub fn none() -> (r: Recent)
        ensures
            r.proc1 is None && r.error_code is None && r.length is None && r.xss is None,
    {
        Recent { proc1: None, error_code: None, length: None, xss: None }
    }
}

/// Whether `copy` is `value`.
pub(super) fn same_u32(copy: Option<u32>, value: u32) -> (r: bool)
    ensures
        r ==> copy == Some(value),
{
    match copy {
        Some(c) => c == value,
        None => false,
    }
}

/// Whether `copy` is `value`.
pub(super) fn same_u64(copy: Option<u64>, value: u64) -> (r: bool)
    ensures
        r ==> copy == Some(value),
{
    match copy {
        Some(c) => c == value,
        None => false,
    }
}

/// The host-state fields of a shadow, with host IA32_SYSENTER_CS, as `run` writes them.
#[derive(Clone, Copy)]
pub struct HostKey {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub rip: u64,
    pub cs: u16,
    pub ss: u16,
    pub ds: u16,
    pub es: u16,
    pub fs: u16,
    pub gs: u16,
    pub tr: u16,
    pub fs_base: u64,
    pub gs_base: u64,
    pub tr_base: u64,
    pub gdtr_base: u64,
    pub idtr_base: u64,
    pub sysenter_cs: u32,
    pub sysenter_esp: u64,
    pub sysenter_eip: u64,
    pub pat: u64,
    pub efer: u64,
}

/// The guest-state fields of a shadow that `run` reads back after an exit but its segment
/// registers and the VMCS link pointer, as the VMCS holds them.
#[derive(Clone, Copy)]
pub struct GuestRegs {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub dr7: u64,
    pub rsp: u64,
    pub rip: u64,
    pub rflags: u64,
    pub gdtr_base: u64,
    pub gdtr_limit: u32,
    pub idtr_base: u64,
    pub idtr_limit: u32,
    pub debugctl: u64,
    pub sysenter_cs: u32,
    pub sysenter_esp: u64,
    pub sysenter_eip: u64,
    pub pat: u64,
    pub efer: u64,
    pub activity: u32,
    pub interruptibility: u32,
    pub pending_debug: u64,
    pub pdpte0: u64,
    pub pdpte1: u64,
    pub pdpte2: u64,
    pub pdpte3: u64,
}

/// A guest segment register, as the VMCS holds it.
#[derive(Clone, Copy)]
pub struct SegKey {
    pub selector: u16,
    pub base: u64,
    pub limit: u32,
    pub access_rights: u32,
}

/// A shadow's guest segment registers, in `field`'s order.
#[derive(Clone, Copy)]
pub struct GuestSegments {
    pub es: SegKey,
    pub cs: SegKey,
    pub ss: SegKey,
    pub ds: SegKey,
    pub fs: SegKey,
    pub gs: SegKey,
    pub ldtr: SegKey,
    pub tr: SegKey,
}

/// What `run` knows its VMCS to hold: the model, and the copies of the groups, which the VMCS holds
/// while they're kept (`inv`).
pub struct Known {
    pub(super) model: Held,
    pub(super) stable: Option<Stable>,
    pub(super) recent: Recent,
    pub(super) host: Option<HostKey>,
    pub(super) regs: Option<GuestRegs>,
    pub(super) segments: Option<GuestSegments>,
}

/// Shadow `v`'s guest-state fields that `GuestRegs` holds.
pub fn regs(v: &Vmcs) -> (r: GuestRegs)
    ensures
        r == super::spec::regs_of(*v),
{
    let (g, u) = (&v.checked.guest, &v.unchecked);
    GuestRegs {
        cr0: g.cr0,
        cr3: g.cr3,
        cr4: g.cr4,
        dr7: g.dr7,
        rsp: u.rsp,
        rip: g.rip,
        rflags: g.rflags,
        gdtr_base: g.gdtr_base,
        gdtr_limit: g.gdtr_limit,
        idtr_base: g.idtr_base,
        idtr_limit: g.idtr_limit,
        debugctl: g.debugctl,
        sysenter_cs: u.guest_sysenter_cs,
        sysenter_esp: g.sysenter_esp,
        sysenter_eip: g.sysenter_eip,
        pat: g.pat,
        efer: g.efer,
        activity: g.activity,
        interruptibility: g.interruptibility,
        pending_debug: g.pending_debug,
        pdpte0: g.pdpte0,
        pdpte1: g.pdpte1,
        pdpte2: g.pdpte2,
        pdpte3: g.pdpte3,
    }
}

/// Segment register `s`.
fn seg(s: &Segment) -> (k: SegKey)
    ensures
        k == super::spec::seg_of(*s),
{
    SegKey { selector: s.selector, base: s.base, limit: s.limit, access_rights: s.access_rights }
}

/// Shadow `v`'s guest segment registers.
pub fn segments(v: &Vmcs) -> (s: GuestSegments)
    ensures
        s == super::spec::segments_of(*v),
{
    let g = &v.checked.guest;
    GuestSegments {
        es: seg(&g.es),
        cs: seg(&g.cs),
        ss: seg(&g.ss),
        ds: seg(&g.ds),
        fs: seg(&g.fs),
        gs: seg(&g.gs),
        ldtr: seg(&g.ldtr),
        tr: seg(&g.tr),
    }
}

/// Shadow `v`'s stable control fields.
pub fn stable(v: &Vmcs) -> (s: Stable)
    ensures
        s == super::spec::stable_of(*v),
{
    let (c, u) = (&v.checked.controls, &v.unchecked);
    Stable {
        pin: c.pin,
        proc2: c.proc2,
        exit: c.exit,
        cr3_target_count: c.cr3_target_count,
        io_bitmap_a: c.io_bitmap_a,
        io_bitmap_b: c.io_bitmap_b,
        msr_bitmap: c.msr_bitmap,
        tsc_offset: u.tsc_offset,
        vpid: c.vpid,
        exit_msr_store_count: c.exit_msr_store_count,
        exit_msr_load_count: c.exit_msr_load_count,
        entry_msr_load_count: c.entry_msr_load_count,
        exception_bitmap: u.exception_bitmap,
        pf_error_code_mask: u.pf_error_code_mask,
        pf_error_code_match: u.pf_error_code_match,
        cr0_mask: u.cr0_mask,
        cr0_read_shadow: u.cr0_read_shadow,
        cr4_mask: u.cr4_mask,
        cr4_read_shadow: u.cr4_read_shadow,
        tsc_multiplier: c.tsc_multiplier,
    }
}

/// Whether `a` and `b` are the same stable fields.
fn same_stable(a: &Stable, b: &Stable) -> (r: bool)
    ensures
        r == (*a == *b),
{
    a.pin == b.pin && a.proc2 == b.proc2 && a.exit == b.exit && a.cr3_target_count
        == b.cr3_target_count && a.io_bitmap_a == b.io_bitmap_a && a.io_bitmap_b == b.io_bitmap_b
        && a.msr_bitmap == b.msr_bitmap && a.tsc_offset == b.tsc_offset && a.vpid == b.vpid
        && a.exit_msr_store_count == b.exit_msr_store_count && a.exit_msr_load_count
        == b.exit_msr_load_count && a.entry_msr_load_count == b.entry_msr_load_count
        && a.exception_bitmap == b.exception_bitmap && a.pf_error_code_mask == b.pf_error_code_mask
        && a.pf_error_code_match == b.pf_error_code_match && a.cr0_mask == b.cr0_mask
        && a.cr0_read_shadow == b.cr0_read_shadow && a.cr4_mask == b.cr4_mask && a.cr4_read_shadow
        == b.cr4_read_shadow && a.tsc_multiplier == b.tsc_multiplier
}

/// Shadow `v`'s host-state fields.
pub fn host(v: &Vmcs) -> (k: HostKey)
    ensures
        k == super::spec::host_of(*v),
{
    let h = &v.checked.host;
    HostKey {
        cr0: h.cr0,
        cr3: h.cr3,
        cr4: h.cr4,
        rip: h.rip,
        cs: h.cs,
        ss: h.ss,
        ds: h.ds,
        es: h.es,
        fs: h.fs,
        gs: h.gs,
        tr: h.tr,
        fs_base: h.fs_base,
        gs_base: h.gs_base,
        tr_base: h.tr_base,
        gdtr_base: h.gdtr_base,
        idtr_base: h.idtr_base,
        sysenter_cs: v.unchecked.host_sysenter_cs,
        sysenter_esp: h.sysenter_esp,
        sysenter_eip: h.sysenter_eip,
        pat: h.pat,
        efer: h.efer,
    }
}

/// Whether `a` and `b` are the same host-state fields.
fn same_host(a: &HostKey, b: &HostKey) -> (r: bool)
    ensures
        r == (*a == *b),
{
    a.cr0 == b.cr0 && a.cr3 == b.cr3 && a.cr4 == b.cr4 && a.rip == b.rip && a.cs == b.cs && a.ss
        == b.ss && a.ds == b.ds && a.es == b.es && a.fs == b.fs && a.gs == b.gs && a.tr == b.tr
        && a.fs_base == b.fs_base && a.gs_base == b.gs_base && a.tr_base == b.tr_base && a.gdtr_base
        == b.gdtr_base && a.idtr_base == b.idtr_base && a.sysenter_cs == b.sysenter_cs
        && a.sysenter_esp == b.sysenter_esp && a.sysenter_eip == b.sysenter_eip && a.pat == b.pat
        && a.efer == b.efer
}

impl Known {
    /// What hv knows the VMCS to hold, by field encoding (`Held::fields`).
    pub open(super) spec fn fields(&self) -> Map<u32, u64> {
        self.model.fields()
    }

    /// The knowledge of a VMCS that hv knows nothing of yet.
    pub fn unknown() -> (k: Known)
        ensures
            k.fields() == Map::<u32, u64>::empty(),
    {
        Known {
            model: Held::unknown(),
            stable: None,
            recent: Recent::none(),
            host: None,
            regs: None,
            segments: None,
        }
    }

    /// Whether the VMCS holds host-state fields `k` (`spec::host_known`).
    pub(super) fn knows_host(&self, k: &HostKey) -> (r: bool)
        ensures
            r ==> super::spec::host_known(self.fields(), *k),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.host {
            Some(copy) => same_host(copy, k),
            None => false,
        }
    }

    /// Whether the VMCS holds stable fields `s` (`spec::stable_known`).
    pub(super) fn knows_stable(&self, s: &Stable) -> (r: bool)
        ensures
            r ==> super::spec::stable_known(self.fields(), *s),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.stable {
            Some(copy) => same_stable(copy, s),
            None => false,
        }
    }

    /// Drops the copy of the stable fields, before `run` writes them.
    pub(super) fn forget_stable(&mut self)
        ensures
            final(self).fields() == old(self).fields(),
            final(self).stable is None,
            final(self).recent == old(self).recent,
            final(self).host == old(self).host,
    {
        proof {
            use_type_invariant(&*self);
        }
        self.stable = None;
    }

    /// Keeps `s` as the stable fields, which the VMCS holds.
    pub(super) fn remember_stable(&mut self, s: Stable)
        requires
            super::spec::stable_known(old(self).fields(), s),
        ensures
            final(self).fields() == old(self).fields(),
            final(self).stable == Some(s),
            final(self).host == old(self).host,
    {
        proof {
            use_type_invariant(&*self);
        }
        self.stable = Some(s);
    }

    /// Drops the copy of the host-state fields, before `run` writes them.
    pub(super) fn forget_host(&mut self)
        ensures
            final(self).fields() == old(self).fields(),
            final(self).stable == old(self).stable,
            final(self).host is None,
    {
        proof {
            use_type_invariant(&*self);
        }
        self.host = None;
    }

    /// Keeps `k` as the host-state fields, which the VMCS holds.
    pub(super) fn remember_host(&mut self, k: HostKey)
        requires
            super::spec::host_known(old(self).fields(), k),
        ensures
            final(self).fields() == old(self).fields(),
            final(self).stable == old(self).stable,
            final(self).host == Some(k),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.host = Some(k);
    }

    /// Keeps `r` as the guest-state fields that `GuestRegs` holds, which the VMCS holds.
    pub(super) fn remember_regs(&mut self, r: GuestRegs)
        requires
            super::spec::regs_known(old(self).fields(), r),
        ensures
            final(self).fields() == old(self).fields(),
            final(self).regs == Some(r),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.regs = Some(r);
    }

    /// Keeps `s` as the guest segment registers, which the VMCS holds.
    pub(super) fn remember_segments(&mut self, s: GuestSegments)
        requires
            super::spec::segments_known(old(self).fields(), s),
        ensures
            final(self).fields() == old(self).fields(),
            final(self).segments == Some(s),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.segments = Some(s);
    }

    /// Takes the copy of the guest-state fields that `GuestRegs` holds out, before `run` writes
    /// them: the VMCS holds the copy, if there's one.
    pub(super) fn take_regs(&mut self) -> (r: Option<GuestRegs>)
        ensures
            final(self).fields() == old(self).fields(),
            final(self).regs is None,
            r == old(self).regs,
            r matches Some(g) ==> super::spec::regs_known(old(self).fields(), g),
    {
        proof {
            use_type_invariant(&*self);
        }
        let r = self.regs;
        self.regs = None;
        r
    }

    /// Whether the VMCS holds guest segment registers `s` (`spec::segments_known`).
    pub(super) fn knows_segments(&self, s: &GuestSegments) -> (r: bool)
        ensures
            r ==> super::spec::segments_known(self.fields(), *s),
    {
        proof {
            use_type_invariant(self);
        }
        match &self.segments {
            Some(copy) => same_segments(copy, s),
            None => false,
        }
    }

    /// Drops the copy of the guest segment registers, before `run` writes them.
    pub(super) fn forget_segments(&mut self)
        ensures
            final(self).fields() == old(self).fields(),
            final(self).segments is None,
    {
        proof {
            use_type_invariant(&*self);
        }
        self.segments = None;
    }

    /// Takes the primary processor-based controls, and the injection's error code and instruction
    /// length, out of `recent`, before `run` writes them: the VMCS holds each that's known.
    pub(super) fn take_entry_recent(&mut self) -> (r: Recent)
        ensures
            final(self).fields() == old(self).fields(),
            r == old(self).recent,
            final(self).recent == (Recent {
                proc1: None,
                error_code: None,
                length: None,
                ..old(self).recent
            }),
            super::spec::recent_known(old(self).fields(), r),
    {
        proof {
            use_type_invariant(&*self);
        }
        let r = self.recent;
        self.recent = Recent { proc1: None, error_code: None, length: None, ..r };
        r
    }

    /// Keeps `proc1`, `error_code`, and `length` as the primary processor-based controls and the
    /// injection's error code and instruction length, which the VMCS holds.
    pub(super) fn remember_entry_recent(&mut self, proc1: u32, error_code: u32, length: u32)
        requires
            super::spec::has(old(self).fields(), crate::vmcs::field::PROC_CONTROLS, proc1 as u64),
            super::spec::has(
                old(self).fields(),
                crate::vmcs::field::ENTRY_EXCEPTION_ERROR_CODE,
                error_code as u64,
            ),
            super::spec::has(
                old(self).fields(),
                crate::vmcs::field::ENTRY_INSTRUCTION_LENGTH,
                length as u64,
            ),
        ensures
            final(self).fields() == old(self).fields(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let r = self.recent;
        self.recent = Recent {
            proc1: Some(proc1),
            error_code: Some(error_code),
            length: Some(length),
            ..r
        };
    }

    /// Takes the XSS-exiting bitmap out of `recent`, before `run` writes it: the VMCS holds it, if
    /// it's known.
    pub(super) fn take_xss(&mut self) -> (r: Option<u64>)
        ensures
            final(self).fields() == old(self).fields(),
            final(self).recent == (Recent { xss: None, ..old(self).recent }),
            r == old(self).recent.xss,
            r matches Some(x) ==> super::spec::has(
                old(self).fields(),
                crate::vmcs::field::XSS_EXIT_BITMAP,
                x,
            ),
    {
        proof {
            use_type_invariant(&*self);
        }
        let r = self.recent.xss;
        self.recent = Recent { xss: None, ..self.recent };
        r
    }

    /// Keeps `x` as the XSS-exiting bitmap, which the VMCS holds.
    pub(super) fn remember_xss(&mut self, x: u64)
        requires
            super::spec::has(old(self).fields(), crate::vmcs::field::XSS_EXIT_BITMAP, x),
        ensures
            final(self).fields() == old(self).fields(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.recent = Recent { xss: Some(x), ..self.recent };
    }
}

/// Whether `a` and `b` are the same segment register.
fn same_seg(a: &SegKey, b: &SegKey) -> (r: bool)
    ensures
        r == (*a == *b),
{
    a.selector == b.selector && a.base == b.base && a.limit == b.limit && a.access_rights
        == b.access_rights
}

/// Whether `a` and `b` are the same segment registers.
fn same_segments(a: &GuestSegments, b: &GuestSegments) -> (r: bool)
    ensures
        r == (*a == *b),
{
    same_seg(&a.es, &b.es) && same_seg(&a.cs, &b.cs) && same_seg(&a.ss, &b.ss) && same_seg(
        &a.ds,
        &b.ds,
    ) && same_seg(&a.fs, &b.fs) && same_seg(&a.gs, &b.gs) && same_seg(&a.ldtr, &b.ldtr) && same_seg(
        &a.tr,
        &b.tr,
    )
}

} // verus!
