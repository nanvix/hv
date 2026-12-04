// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `run` knows a VMCS to hold, so that it can skip writes that wouldn't change it (VMCS option
//! B): the VMCS's model (`hv_intrinsics::vmx::Held`), with copies of two groups of fields as `run`
//! last wrote them.
//! - The stable controls: the control fields that `run` writes but those of `spec::entry_writes`,
//!   which change from entry to entry or across an exit (`Stable`).
//! - The host state, with host IA32_SYSENTER_CS (`HostKey`).
//!
//! A copy holds only while the model has every field of its group with the copy's value
//! (`Known::inv`), so a group that equals its copy is in the VMCS already. Every field of both
//! groups survives an entry (`hv_intrinsics::vmx::survives`), so the copies do too.

use hv_intrinsics::vmx::Held;
use vstd::prelude::*;

use crate::vmcs::Vmcs;

verus! {

/// The stable control fields of a shadow (`known`), as `run` writes them.
#[derive(Clone, Copy)]
pub struct Stable {
    pub pin: u32,
    pub proc1: u32,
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

/// What `run` knows its VMCS to hold: the model, and the copies of the groups, which the VMCS holds
/// while they're kept (`inv`).
pub struct Known {
    pub(super) model: Held,
    pub(super) stable: Option<Stable>,
    pub(super) host: Option<HostKey>,
}

/// Shadow `v`'s stable control fields.
pub fn stable(v: &Vmcs) -> (s: Stable)
    ensures
        s == super::spec::stable_of(*v),
{
    let (c, u) = (&v.checked.controls, &v.unchecked);
    Stable {
        pin: c.pin,
        proc1: c.proc1,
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
    a.pin == b.pin && a.proc1 == b.proc1 && a.proc2 == b.proc2 && a.exit == b.exit
        && a.cr3_target_count == b.cr3_target_count && a.io_bitmap_a == b.io_bitmap_a
        && a.io_bitmap_b == b.io_bitmap_b && a.msr_bitmap == b.msr_bitmap && a.tsc_offset
        == b.tsc_offset && a.vpid == b.vpid && a.exit_msr_store_count == b.exit_msr_store_count
        && a.exit_msr_load_count == b.exit_msr_load_count && a.entry_msr_load_count
        == b.entry_msr_load_count && a.exception_bitmap == b.exception_bitmap
        && a.pf_error_code_mask == b.pf_error_code_mask && a.pf_error_code_match
        == b.pf_error_code_match && a.cr0_mask == b.cr0_mask && a.cr0_read_shadow
        == b.cr0_read_shadow && a.cr4_mask == b.cr4_mask && a.cr4_read_shadow == b.cr4_read_shadow
        && a.tsc_multiplier == b.tsc_multiplier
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
        Known { model: Held::unknown(), stable: None, host: None }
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
}

} // verus!
