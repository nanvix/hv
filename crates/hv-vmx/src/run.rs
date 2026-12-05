// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Running a guest from a VMCS shadow on the processor that runs this code (SDM Vol. 3C Chapters
//! 27 to 30), through hv-intrinsics' trusted wrappers: making the VMCS current, writing the
//! shadow to it, entering the guest, and reading the exit and the guest state back.
//!
//! T8 holds at the hardware: `run` enters only with a shadow that passes
//! `vm_entry_checks_pass`, and first writes every field that the check reads to the current VMCS,
//! but those that the VMCS holds already. `write_fields` makes its writes through what hv knows the
//! VMCS to hold (`known::Known`): the trusted model `hv_intrinsics::vmx::Held`, with copies of the
//! stable controls and the host state, which `write_controls` and `write_host` skip while the
//! VMCS holds them (VMCS option B), and of the guest state that `run` read back after the last
//! exit, of which `write_regs` and `write_segments` skip what the VMCS still holds (option A). And
//! `spec::entered` gives the fields that VM-entry checks read as the current VMCS then holds
//! them, whatever it held before in the fields that `run` doesn't write. `run` ensures that they
//! pass the checks too (`proofs`).
//! After the exit it reads the guest state back, through `Known` too (`get`), so the shadow's
//! guest state stays the one that the processor holds, and the next entry checks it again, but for
//! the CR0 and CR4 bits that hv owns, which it puts back (`keep_owned`). The shadow's controls stay
//! the caller's: they say how the next entry goes (`run`).
//!
//! No VM transition switches CR2, DR0 to DR3, or DR6 (`vmcs::Soft`), so `run` does, in software,
//! through the processor's `SoftSwitch`. The root's stay in the processor while it runs, and a
//! child's go in before each of its entries and come out after it ran: the root's are saved at the
//! first child entry after the root ran, and come back at the root's next entry. Only the
//! registers that differ from what the processor holds are written, since a write to CR2 or a
//! debug register serializes, and a root's entries and exits touch none while no child runs.

use core::sync::atomic::AtomicU32;

use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use hv_intrinsics::vmx::{self, Entry, Gprs, Switch, VmFail};
use hv_intrinsics::{cr, dr};
use vstd::prelude::*;

use self::known::{GuestRegs, Known, Recent};
use crate::caps::Caps;
use crate::vmcs::{
    SOFT_ALL, SOFT_CR2, SOFT_DR0, SOFT_DR1, SOFT_DR2, SOFT_DR3, SOFT_DR6, Soft, Unchecked, Vmcs,
    field,
};

pub mod known;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Whose soft registers (`Soft`) a processor holds, so that `run` switches them only between the
/// root and a child, or between children.
pub struct SoftSwitch {
    /// The root's, saved while a child's are in the processor; `None` while the root's are.
    pub root: Option<Soft>,
    /// What the processor holds, while hv knows it: what `run` last loaded or saved. A root's run
    /// may change them, so `run` forgets them then.
    pub live: Option<Soft>,
}

impl SoftSwitch {
    /// A processor that holds the root's soft registers, whatever they are.
    pub const fn new() -> Self {
        SoftSwitch { root: None, live: None }
    }
}

impl Default for SoftSwitch {
    fn default() -> Self {
        Self::new()
    }
}

/// The processor's soft registers.
fn read_soft() -> (s: Soft)
    ensures
        s.dr6 >> 32 == 0,
{
    Soft {
        cr2: cr::read_cr2(),
        dr: [dr::read_dr(0), dr::read_dr(1), dr::read_dr(2), dr::read_dr(3)],
        dr6: dr::read_dr6(),
    }
}

/// `from` where `mask` has `bit`, and `keep` otherwise.
fn pick(mask: u8, bit: u8, keep: u64, from: u64) -> u64 {
    if mask & bit != 0 {
        from
    } else {
        keep
    }
}

/// `s` with the soft registers in `mask` (`vmcs::SOFT_*` bits) taken from `from`.
fn merge(s: Soft, from: &Soft, mask: u8) -> Soft {
    Soft {
        cr2: pick(mask, SOFT_CR2, s.cr2, from.cr2),
        dr: [
            pick(mask, SOFT_DR0, s.dr[0], from.dr[0]),
            pick(mask, SOFT_DR1, s.dr[1], from.dr[1]),
            pick(mask, SOFT_DR2, s.dr[2], from.dr[2]),
            pick(mask, SOFT_DR3, s.dr[3], from.dr[3]),
        ],
        dr6: pick(mask, SOFT_DR6, s.dr6, from.dr6),
    }
}

/// Whether to write a soft register whose bit is `bit` to `want`: `mask` has the bit, and the
/// processor holds something else (`now`), or hv doesn't know what it holds (`!known`).
fn stale(mask: u8, bit: u8, known: bool, now: u64, want: u64) -> bool {
    mask & bit != 0 && (!known || now != want)
}

/// Writes the soft registers in `mask` from `s` to the processor, where they differ from `live`'s
/// or `live` is unknown. DR6's bits 63:32 are reserved, so it writes its low 32.
fn write_soft(s: &Soft, live: Option<Soft>, mask: u8) {
    let known = live.is_some();
    let l = match live {
        Some(l) => l,
        None => *s,
    };
    if stale(mask, SOFT_CR2, known, l.cr2, s.cr2) {
        cr::write_cr2(s.cr2);
    }
    if stale(mask, SOFT_DR0, known, l.dr[0], s.dr[0]) {
        dr::write_dr(0, s.dr[0]);
    }
    if stale(mask, SOFT_DR1, known, l.dr[1], s.dr[1]) {
        dr::write_dr(1, s.dr[1]);
    }
    if stale(mask, SOFT_DR2, known, l.dr[2], s.dr[2]) {
        dr::write_dr(2, s.dr[2]);
    }
    if stale(mask, SOFT_DR3, known, l.dr[3], s.dr[3]) {
        dr::write_dr(3, s.dr[3]);
    }
    if stale(mask, SOFT_DR6, known, l.dr6, s.dr6) {
        let v = s.dr6;
        proof {
            assert((v & 0xffff_ffffu64) >> 32u64 == 0) by (bit_vector);
        }
        dr::write_dr6(v & 0xffff_ffff);
    }
}

/// Puts the guest's soft registers in the processor before an entry: all of a child's, and of the
/// root's, the ones that hv set since it last ran (`Vmcs::soft_set`), after the root's own come
/// back from a child's.
fn load_soft(vmcs: &mut Vmcs, switch: &mut SoftSwitch, child: bool)
    ensures
        *final(vmcs) == (Vmcs { soft_set: 0, ..*old(vmcs) }),
{
    if child {
        if switch.root.is_none() {
            let root = read_soft();
            switch.root = Some(root);
            switch.live = Some(root);
        }
        write_soft(&vmcs.soft, switch.live, SOFT_ALL);
        switch.live = Some(vmcs.soft);
    } else {
        match switch.root {
            Some(root) => {
                let back = merge(root, &vmcs.soft, vmcs.soft_set);
                write_soft(&back, switch.live, SOFT_ALL);
                switch.root = None;
                switch.live = Some(back);
            },
            None => {
                write_soft(&vmcs.soft, switch.live, vmcs.soft_set);
                switch.live = match switch.live {
                    Some(l) => Some(merge(l, &vmcs.soft, vmcs.soft_set)),
                    None => None,
                };
            },
        }
    }
    vmcs.soft_set = 0;
}

/// Takes the guest's soft registers back after it ran: a child's all; the root's stay in the
/// processor, and hv no longer knows what they are.
fn save_soft(vmcs: &mut Vmcs, switch: &mut SoftSwitch, child: bool)
    ensures
        *final(vmcs) == (Vmcs { soft: final(vmcs).soft, ..*old(vmcs) }),
{
    if child {
        vmcs.soft = read_soft();
        switch.live = Some(vmcs.soft);
    } else {
        switch.live = None;
    }
}

/// Why `run` didn't run the guest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NotRun {
    /// The shadow fails the VM-entry checks (T8), or its controls use a VMCS field that `run`
    /// doesn't write (`fields_written`).
    Invalid,
    /// A VMX instruction failed.
    Failed(VmFail),
    /// The CPU's gate kept hv from entering the guest: hv has work for the CPU first.
    Gated,
}

/// What a VM exit reports (§30.2).
#[derive(Clone, Copy, Debug)]
pub struct Exit {
    /// The basic exit reason in bits 15:0, and bit 31 for a failed VM entry.
    pub reason: u32,
    pub qualification: u64,
    pub instruction_length: u32,
    pub interruption_info: u32,
    pub interruption_error_code: u32,
    pub idt_vectoring_info: u32,
    pub idt_vectoring_error_code: u32,
    pub guest_physical: u64,
    /// The guest-linear address, where the exit qualification says that it's valid (§30.2.1).
    pub guest_linear: u64,
}

/// Whether IDT-vectoring information `info` reports that the exit interrupted an NMI's delivery:
/// it's valid (bit 31), with interruption type NMI (2, bits 10:8) (§30.2.4).
pub open spec fn nmi_cut_short(info: u32) -> bool {
    info & 0x8000_0000 != 0 && (info >> 8) & 7 == 2
}

/// Makes `vmcs` this processor's current VMCS, clear: VMCLEAR, then VMPTRLD (§27.11.3).
///
/// # Safety
///
/// The processor is in VMX root operation, and `vmcs.region` is a 4-KByte frame of hv's that
/// starts with the VMCS revision identifier and isn't active on another processor.
pub unsafe fn load(vmcs: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        !final(vmcs).launched,
        final(vmcs).region == old(vmcs).region && final(vmcs).checked == old(vmcs).checked,
{
    vmcs.launched = false;
    // SAFETY: the caller guarantees that the region is a VMCS region of hv's, inactive elsewhere;
    // VMPTRLD then makes the clear VMCS current.
    unsafe {
        vmx::vmclear(vmcs.region)?;
        vmx::vmptrld(vmcs.region)
    }
}

/// The VM-instruction error number of the current VMCS, `vmcs`, after a VMfailValid (§33.4).
///
/// # Safety
///
/// `vmcs` is this processor's current VMCS (`load`), if it has one, and only `run` with this
/// shadow has written it since the shadow was made (`run`).
pub unsafe fn instruction_error(vmcs: &mut Vmcs) -> Result<u64, VmFail> {
    // SAFETY: as the caller guarantees.
    unsafe { get(&mut vmcs.held, field::INSTRUCTION_ERROR) }
}

/// Reads the field of the current VMCS whose encoding is `encoding`, which `held` is of: what the
/// field holds, which `held` then has, if the read is one that the model records
/// (`vmx::recorded`). A read changes no field, so `held`'s copies stay, unless the read fails,
/// after which `held` claims nothing.
///
/// # Safety
///
/// `held` is what hv knows the current VMCS to hold, if there's one: only `run` with its shadow
/// has written the VMCS since the shadow was made (`run`).
unsafe fn get(held: &mut Known, encoding: u32) -> (r: Result<u64, VmFail>)
    ensures
        r matches Ok(v) ==> (vmx::recorded(encoding) ==> {
            &&& vmx::writable(encoding, v)
            &&& old(held).fields().contains_key(encoding) ==> v == old(held).fields()[encoding]
            &&& final(held).fields() == old(held).fields().insert(encoding, v)
        }),
        r is Ok && !vmx::recorded(encoding) ==> final(held).fields() == old(held).fields(),
        r is Ok ==> final(held).stable == old(held).stable && final(held).host == old(held).host,
        r is Ok ==> final(held).regs == old(held).regs && final(held).segments == old(
            held,
        ).segments,
        r is Ok ==> final(held).recent == old(held).recent,
{
    proof {
        use_type_invariant(&*held);
    }
    let ghost before = held.fields();
    let (stable, host, regs, segments) = (held.stable, held.host, held.regs, held.segments);
    let recent = held.recent;
    // The copies come back once the read has left the model with them.
    held.stable = None;
    held.host = None;
    held.regs = None;
    held.segments = None;
    held.recent = Recent::none();
    // SAFETY: the caller guarantees that `held` is the current VMCS's.
    let r = unsafe { vmx::vmread(encoding, &mut held.model) };
    if r.is_ok() {
        proof {
            if vmx::recorded(encoding) {
                proofs::lemma_read_keeps(before, encoding, r->Ok_0);
            }
        }
        held.stable = stable;
        held.host = host;
        held.regs = regs;
        held.segments = segments;
        held.recent = recent;
    }
    r
}

/// Writes `value` to the field of the current VMCS whose encoding is `encoding`, which `held`, what
/// hv knows the VMCS to hold, then has. The field is outside each group that `held` keeps a copy
/// of. hv writes only whole fields, with values that fit them: `put` refuses any other
/// write, which VMWRITE would apply to half a field or truncate, so that the model stays exact
/// (`vmx::writable`).
///
/// # Safety
///
/// As for `run`.
unsafe fn put(held: &mut Known, encoding: u32, value: u64) -> (r: Result<(), VmFail>)
    requires
        old(held).stable is Some ==> !spec::stable_key(encoding),
        spec::recent_apart(old(held).recent, encoding),
        old(held).host is Some ==> !spec::host_key(encoding),
        old(held).regs is Some ==> !spec::regs_key(encoding),
        old(held).segments is Some ==> !spec::segments_key(encoding),
    ensures
        r is Ok ==> final(held).fields() == old(held).fields().insert(encoding, value),
        r is Ok ==> final(held).stable == old(held).stable,
        r is Ok ==> final(held).recent == old(held).recent,
        r is Ok ==> final(held).host == old(held).host,
        r is Ok ==> final(held).regs == old(held).regs,
        r is Ok ==> final(held).segments == old(held).segments,
{
    proof {
        use_type_invariant(&*held);
        proofs::lemma_stable_insert(held.fields(), encoding, value);
        proofs::lemma_recent_insert(held.fields(), encoding, value);
        proofs::lemma_host_insert(held.fields(), encoding, value);
        proofs::lemma_regs_insert(held.fields(), encoding, value);
        proofs::lemma_segments_insert(held.fields(), encoding, value);
    }
    if !vmx::is_writable(encoding, value) {
        return Err(VmFail::Valid);
    }
    let (stable, host, regs, segments) = (held.stable, held.host, held.regs, held.segments);
    let recent = held.recent;
    // The copies come back once the model has the write.
    held.stable = None;
    held.host = None;
    held.regs = None;
    held.segments = None;
    held.recent = Recent::none();
    // SAFETY: the caller guarantees that the value is sound, and that `held` is the VMCS's.
    let r = unsafe { vmx::vmwrite(encoding, value, &mut held.model) };
    if r.is_ok() {
        held.stable = stable;
        held.host = host;
        held.regs = regs;
        held.segments = segments;
        held.recent = recent;
    }
    r
}

/// Writes `value` to the field of the current VMCS whose encoding is `encoding`, as `put` does,
/// unless `same`: then the VMCS holds `value` there already, as far as `held` knows, so that the
/// write would change nothing.
///
/// # Safety
///
/// As for `run`.
unsafe fn update(held: &mut Known, encoding: u32, value: u64, same: bool) -> (r: Result<(), VmFail>)
    requires
        same ==> old(held).fields().contains_key(encoding) && old(held).fields()[encoding] == value,
        old(held).stable is Some ==> !spec::stable_key(encoding),
        spec::recent_apart(old(held).recent, encoding),
        old(held).host is Some ==> !spec::host_key(encoding),
        old(held).regs is Some ==> !spec::regs_key(encoding),
        old(held).segments is Some ==> !spec::segments_key(encoding),
    ensures
        r is Ok ==> final(held).fields() == old(held).fields().insert(encoding, value),
        r is Ok ==> final(held).recent == old(held).recent,
        r is Ok ==> final(held).regs == old(held).regs,
{
    if same {
        proof {
            assert(held.fields().insert(encoding, value) =~= held.fields());
        }
        Ok(())
    } else {
        // SAFETY: as the caller guarantees.
        unsafe { put(held, encoding, value) }
    }
}

/// Enters the guest of the current VMCS, which `held` is of, with VMRESUME if `resume`, and
/// VMLAUNCH if not (`vmx::vmlaunch`). `held` then has the fields that the entry keeps, and so do
/// its copies of the controls and the host state (`vmx::kept`). No guest-state field survives an
/// entry, so it drops its copies of the guest state.
///
/// # Safety
///
/// As for `vmx::vmlaunch`.
unsafe fn enter(
    held: &mut Known,
    gprs: &mut Gprs,
    gate: Option<&AtomicU32>,
    switch: &mut Switch,
    resume: bool,
) -> (r: Result<Entry, VmFail>)
    ensures
        final(held).fields() == vmx::kept(old(held).fields()),
{
    proof {
        use_type_invariant(&*held);
        proofs::lemma_stable_kept(held.fields());
        proofs::lemma_recent_kept(held.fields());
        proofs::lemma_host_kept(held.fields());
    }
    let (stable, host, recent) = (held.stable, held.host, held.recent);
    held.stable = None;
    held.host = None;
    held.recent = Recent::none();
    held.regs = None;
    held.segments = None;
    let r = if resume {
        // SAFETY: as the caller guarantees.
        unsafe { vmx::vmresume(gprs, gate, switch, &mut held.model) }
    } else {
        // SAFETY: as the caller guarantees.
        unsafe { vmx::vmlaunch(gprs, gate, switch, &mut held.model) }
    };
    held.stable = stable;
    held.host = host;
    held.recent = recent;
    r
}

/// Writes guest segment register `s`, at index `index` in `field`'s order, to the current VMCS,
/// which `held` is of, and which keeps no copy of the guest segment registers meanwhile.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_segment(held: &mut Known, index: u32, s: &Segment) -> (r: Result<(), VmFail>)
    requires
        index < 8,
        old(held).segments is None,
    ensures
        r is Ok ==> final(held).fields() == spec::segment_writes(old(held).fields(), index, *s),
        r is Ok ==> final(held).segments is None,
{
    proof {
        reveal(spec::segment_writes);
    }
    // SAFETY: the caller guarantees that the values are sound.
    unsafe {
        put(held, field::GUEST_ES_SELECTOR + 2 * index, s.selector as u64)?;
        put(held, field::GUEST_ES_BASE + 2 * index, s.base)?;
        put(held, field::GUEST_ES_LIMIT + 2 * index, s.limit as u64)?;
        put(held, field::GUEST_ES_ACCESS_RIGHTS + 2 * index, s.access_rights as u64)
    }
}

/// Whether controls `c` use only VMCS fields that `write_fields` writes. It doesn't write the
/// VMX-preemption timer value (pin-based bit 6), the CR3-target values, or the PAUSE-loop exiting
/// gap and window (secondary bit 10), which no VMCS of hv's uses.
fn fields_written(c: &VmcsControls) -> bool {
    c.pin & 0x40 == 0 && c.cr3_target_count == 0 && c.proc2 & 0x400 == 0
}

/// Writes `v`'s control fields to the current VMCS, which `v.held` is of, as `control_writes`
/// gives them. If the VMCS holds `v`'s stable control fields already, only those of
/// `entry_writes` (`Known::knows_stable`); otherwise all, and then `v.held` keeps a copy of the
/// stable ones. Nothing else of `v` changes.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_controls(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        *final(v) == (Vmcs { held: final(v).held, ..*old(v) }),
        r is Ok ==> final(v).held.fields() == spec::control_writes(old(v).held.fields(), *old(v)),
{
    let s = known::stable(v);
    let recent = v.held.take_entry_recent();
    let (c, u) = (&v.checked.controls, &v.unchecked);
    let proc1 = known::same_u32(recent.proc1, c.proc1);
    let error_code = known::same_u32(recent.error_code, c.event_error_code);
    let length = known::same_u32(recent.length, c.entry_instruction_length);
    if v.held.knows_stable(&s) {
        proof {
            proofs::lemma_controls_known(v.held.fields(), *old(v));
        }
        let held = &mut v.held;
        // SAFETY: the caller guarantees that the fields are sound.
        unsafe {
            update(held, field::PROC_CONTROLS, c.proc1 as u64, proc1)?;
            put(held, field::ENTRY_CONTROLS, c.entry as u64)?;
            put(held, field::EPT_POINTER, c.eptp)?;
            put(held, field::ENTRY_INTERRUPTION_INFO, c.event as u64)?;
            let code = c.event_error_code as u64;
            update(held, field::ENTRY_EXCEPTION_ERROR_CODE, code, error_code)?;
            let instruction = c.entry_instruction_length as u64;
            update(held, field::ENTRY_INSTRUCTION_LENGTH, instruction, length)?;
        }
        held.remember_entry_recent(c.proc1, c.event_error_code, c.entry_instruction_length);
        return Ok(());
    }
    proof {
        reveal(spec::control_writes);
        proofs::lemma_controls_written(v.held.fields(), *v);
    }
    v.held.forget_stable();
    let held = &mut v.held;
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        put(held, field::PIN_CONTROLS, c.pin as u64)?;
        put(held, field::PROC_CONTROLS, c.proc1 as u64)?;
        put(held, field::PROC_CONTROLS2, c.proc2 as u64)?;
        put(held, field::EXIT_CONTROLS, c.exit as u64)?;
        put(held, field::ENTRY_CONTROLS, c.entry as u64)?;
        put(held, field::CR3_TARGET_COUNT, c.cr3_target_count as u64)?;
        put(held, field::IO_BITMAP_A, c.io_bitmap_a)?;
        put(held, field::IO_BITMAP_B, c.io_bitmap_b)?;
        put(held, field::MSR_BITMAP, c.msr_bitmap)?;
        put(held, field::TSC_OFFSET, u.tsc_offset)?;
        put(held, field::VPID, c.vpid as u64)?;
        put(held, field::EPT_POINTER, c.eptp)?;
        put(held, field::EXIT_MSR_STORE_COUNT, c.exit_msr_store_count as u64)?;
        put(held, field::EXIT_MSR_LOAD_COUNT, c.exit_msr_load_count as u64)?;
        put(held, field::ENTRY_MSR_LOAD_COUNT, c.entry_msr_load_count as u64)?;
        put(held, field::ENTRY_INTERRUPTION_INFO, c.event as u64)?;
        put(held, field::ENTRY_EXCEPTION_ERROR_CODE, c.event_error_code as u64)?;
        put(held, field::ENTRY_INSTRUCTION_LENGTH, c.entry_instruction_length as u64)?;
        put(held, field::EXCEPTION_BITMAP, u.exception_bitmap as u64)?;
        put(held, field::PF_ERROR_CODE_MASK, u.pf_error_code_mask as u64)?;
        put(held, field::PF_ERROR_CODE_MATCH, u.pf_error_code_match as u64)?;
        put(held, field::CR0_GUEST_HOST_MASK, u.cr0_mask)?;
        put(held, field::CR0_READ_SHADOW, u.cr0_read_shadow)?;
        put(held, field::CR4_GUEST_HOST_MASK, u.cr4_mask)?;
        put(held, field::CR4_READ_SHADOW, u.cr4_read_shadow)?;
        // With "use TSC scaling", the guest's TSC reads scale by the multiplier, which the check
        // reads (§27.6.5). The field exists only where that control can be 1.
        if c.proc2 & 0x200_0000 != 0 {
            put(held, field::TSC_MULTIPLIER, c.tsc_multiplier)?;
        }
    }
    held.remember_stable(s);
    held.remember_entry_recent(c.proc1, c.event_error_code, c.entry_instruction_length);
    Ok(())
}

/// Writes `v`'s host-state fields to the current VMCS, which `v.held` is of, as `host_writes`
/// gives them: none if the VMCS holds them already (`Known::knows_host`), and otherwise all, and
/// then `v.held` keeps a copy of them. Nothing else of `v` changes.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_host(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        *final(v) == (Vmcs { held: final(v).held, ..*old(v) }),
        r is Ok ==> final(v).held.fields() == spec::host_writes(old(v).held.fields(), *old(v)),
{
    let key = known::host(v);
    if v.held.knows_host(&key) {
        proof {
            proofs::lemma_host_known(v.held.fields(), *v);
        }
        return Ok(());
    }
    proof {
        reveal(spec::host_writes);
        proofs::lemma_host_written(v.held.fields(), *v);
    }
    v.held.forget_host();
    let (h, u) = (&v.checked.host, &v.unchecked);
    let held = &mut v.held;
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        put(held, field::HOST_CR0, h.cr0)?;
        put(held, field::HOST_CR3, h.cr3)?;
        put(held, field::HOST_CR4, h.cr4)?;
        put(held, field::HOST_RIP, h.rip)?;
        put(held, field::HOST_CS_SELECTOR, h.cs as u64)?;
        put(held, field::HOST_SS_SELECTOR, h.ss as u64)?;
        put(held, field::HOST_DS_SELECTOR, h.ds as u64)?;
        put(held, field::HOST_ES_SELECTOR, h.es as u64)?;
        put(held, field::HOST_FS_SELECTOR, h.fs as u64)?;
        put(held, field::HOST_GS_SELECTOR, h.gs as u64)?;
        put(held, field::HOST_TR_SELECTOR, h.tr as u64)?;
        put(held, field::HOST_FS_BASE, h.fs_base)?;
        put(held, field::HOST_GS_BASE, h.gs_base)?;
        put(held, field::HOST_TR_BASE, h.tr_base)?;
        put(held, field::HOST_GDTR_BASE, h.gdtr_base)?;
        put(held, field::HOST_IDTR_BASE, h.idtr_base)?;
        put(held, field::HOST_SYSENTER_CS, u.host_sysenter_cs as u64)?;
        put(held, field::HOST_SYSENTER_ESP, h.sysenter_esp)?;
        put(held, field::HOST_SYSENTER_EIP, h.sysenter_eip)?;
        put(held, field::HOST_PAT, h.pat)?;
        put(held, field::HOST_EFER, h.efer)?;
    }
    held.remember_host(key);
    Ok(())
}

/// Writes `v`'s guest-state fields but its segment registers to the current VMCS, which `v.held`
/// is of, as `guest_writes` gives them, in four parts (`write_regs_a` to `write_regs_d`): each
/// that `v.held`'s copy says the VMCS holds already is skipped (`update`), and the VMCS link
/// pointer, which an exit doesn't save, is always written. The copy is gone afterwards. Nothing
/// else of `v` changes.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_regs(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        *final(v) == (Vmcs { held: final(v).held, ..*old(v) }),
        r is Ok ==> final(v).held.fields() == spec::guest_writes(old(v).held.fields(), *old(v)),
{
    proof {
        proofs::lemma_guest_writes_parts(v.held.fields(), *v);
    }
    // Without a copy, `c` is a stand-in, which `copied` keeps from deciding anything.
    let (copied, c) = match v.held.take_regs() {
        Some(c) => (true, c),
        None => (false, known::regs(v)),
    };
    let (g, u) = (&v.checked.guest, &v.unchecked);
    let held = &mut v.held;
    let ghost m0 = held.fields();
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_regs_a(held, g, u, copied, &c)?;
    }
    proof {
        proofs::lemma_regs_a_keeps(m0, *g, *u, c);
    }
    let ghost m1 = held.fields();
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_regs_b(held, g, u, copied, &c)?;
    }
    proof {
        proofs::lemma_regs_b_keeps(m1, *g, *u, c);
        proofs::lemma_regs_c_keeps(held.fields(), *g, c);
    }
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_regs_c(held, g, copied, &c)?;
        write_regs_d(held, g, copied, &c)
    }
}

/// Writes the first part of `write_regs`' fields, as `regs_writes_a` gives them: the control
/// registers, RSP, RIP, and RFLAGS, each unless `copied` and copy `c` has its value.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_regs_a(
    held: &mut Known,
    g: &VmcsGuest,
    u: &Unchecked,
    copied: bool,
    c: &GuestRegs,
) -> (r: Result<(), VmFail>)
    requires
        old(held).regs is None,
        copied ==> spec::regs_known_a(old(held).fields(), *c),
    ensures
        r is Ok ==> final(held).fields() == spec::regs_writes_a(old(held).fields(), *g, *u),
        r is Ok ==> final(held).regs is None,
{
    proof {
        reveal(spec::regs_writes_a);
    }
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        update(held, field::GUEST_CR0, g.cr0, copied && c.cr0 == g.cr0)?;
        update(held, field::GUEST_CR3, g.cr3, copied && c.cr3 == g.cr3)?;
        update(held, field::GUEST_CR4, g.cr4, copied && c.cr4 == g.cr4)?;
        update(held, field::GUEST_DR7, g.dr7, copied && c.dr7 == g.dr7)?;
        update(held, field::GUEST_RSP, u.rsp, copied && c.rsp == u.rsp)?;
        update(held, field::GUEST_RIP, g.rip, copied && c.rip == g.rip)?;
        update(held, field::GUEST_RFLAGS, g.rflags, copied && c.rflags == g.rflags)
    }
}

/// Writes the second part of `write_regs`' fields, as `regs_writes_b` gives them: the descriptor
/// tables, IA32_DEBUGCTL, and IA32_SYSENTER_CS, each unless `copied` and copy `c` has its value.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_regs_b(
    held: &mut Known,
    g: &VmcsGuest,
    u: &Unchecked,
    copied: bool,
    c: &GuestRegs,
) -> (r: Result<(), VmFail>)
    requires
        old(held).regs is None,
        copied ==> spec::regs_known_b(old(held).fields(), *c),
    ensures
        r is Ok ==> final(held).fields() == spec::regs_writes_b(old(held).fields(), *g, *u),
        r is Ok ==> final(held).regs is None,
{
    proof {
        reveal(spec::regs_writes_b);
    }
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        update(held, field::GUEST_GDTR_BASE, g.gdtr_base, copied && c.gdtr_base == g.gdtr_base)?;
        let same = copied && c.gdtr_limit == g.gdtr_limit;
        update(held, field::GUEST_GDTR_LIMIT, g.gdtr_limit as u64, same)?;
        update(held, field::GUEST_IDTR_BASE, g.idtr_base, copied && c.idtr_base == g.idtr_base)?;
        let same = copied && c.idtr_limit == g.idtr_limit;
        update(held, field::GUEST_IDTR_LIMIT, g.idtr_limit as u64, same)?;
        update(held, field::GUEST_DEBUGCTL, g.debugctl, copied && c.debugctl == g.debugctl)?;
        let same = copied && c.sysenter_cs == u.guest_sysenter_cs;
        update(held, field::GUEST_SYSENTER_CS, u.guest_sysenter_cs as u64, same)
    }
}

/// Writes the third part of `write_regs`' fields, as `regs_writes_c` gives them: the rest of the
/// MSRs, the activity state, and the interruptibility state, each unless `copied` and copy `c` has
/// its value.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_regs_c(held: &mut Known, g: &VmcsGuest, copied: bool, c: &GuestRegs) -> (r: Result<
    (),
    VmFail,
>)
    requires
        old(held).regs is None,
        copied ==> spec::regs_known_c(old(held).fields(), *c),
    ensures
        r is Ok ==> final(held).fields() == spec::regs_writes_c(old(held).fields(), *g),
        r is Ok ==> final(held).regs is None,
{
    proof {
        reveal(spec::regs_writes_c);
    }
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        let same = copied && c.sysenter_esp == g.sysenter_esp;
        update(held, field::GUEST_SYSENTER_ESP, g.sysenter_esp, same)?;
        let same = copied && c.sysenter_eip == g.sysenter_eip;
        update(held, field::GUEST_SYSENTER_EIP, g.sysenter_eip, same)?;
        update(held, field::GUEST_PAT, g.pat, copied && c.pat == g.pat)?;
        update(held, field::GUEST_EFER, g.efer, copied && c.efer == g.efer)?;
        let same = copied && c.activity == g.activity;
        update(held, field::GUEST_ACTIVITY, g.activity as u64, same)?;
        let same = copied && c.interruptibility == g.interruptibility;
        update(held, field::GUEST_INTERRUPTIBILITY, g.interruptibility as u64, same)
    }
}

/// Writes the last part of `write_regs`' fields, as `regs_writes_d` gives them: the pending debug
/// exceptions and the PDPTEs, each unless `copied` and copy `c` has its value, and the VMCS link
/// pointer, always.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_regs_d(held: &mut Known, g: &VmcsGuest, copied: bool, c: &GuestRegs) -> (r: Result<
    (),
    VmFail,
>)
    requires
        old(held).regs is None,
        copied ==> spec::regs_known_d(old(held).fields(), *c),
    ensures
        r is Ok ==> final(held).fields() == spec::regs_writes_d(old(held).fields(), *g),
{
    proof {
        reveal(spec::regs_writes_d);
    }
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        let same = copied && c.pending_debug == g.pending_debug;
        update(held, field::GUEST_PENDING_DEBUG, g.pending_debug, same)?;
        put(held, field::LINK_POINTER, g.link_pointer)?;
        update(held, field::GUEST_PDPTE0, g.pdpte0, copied && c.pdpte0 == g.pdpte0)?;
        update(held, field::GUEST_PDPTE1, g.pdpte1, copied && c.pdpte1 == g.pdpte1)?;
        update(held, field::GUEST_PDPTE2, g.pdpte2, copied && c.pdpte2 == g.pdpte2)?;
        update(held, field::GUEST_PDPTE3, g.pdpte3, copied && c.pdpte3 == g.pdpte3)
    }
}

/// Writes `v`'s guest segment registers to the current VMCS, which `v.held` is of, as
/// `segments_writes` gives them: none if the VMCS holds them already (`Known::knows_segments`),
/// and otherwise all, after which `v.held` keeps no copy of them. Nothing else of `v` changes.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_segments(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        *final(v) == (Vmcs { held: final(v).held, ..*old(v) }),
        r is Ok ==> final(v).held.fields() == spec::segments_writes(old(v).held.fields(), *old(v)),
{
    let s = known::segments(v);
    if v.held.knows_segments(&s) {
        proof {
            proofs::lemma_segments_known(v.held.fields(), *v);
        }
        return Ok(());
    }
    v.held.forget_segments();
    let g = &v.checked.guest;
    let held = &mut v.held;
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_segment(held, 0, &g.es)?;
        write_segment(held, 1, &g.cs)?;
        write_segment(held, 2, &g.ss)?;
        write_segment(held, 3, &g.ds)?;
        write_segment(held, 4, &g.fs)?;
        write_segment(held, 5, &g.gs)?;
        write_segment(held, 6, &g.ldtr)?;
        write_segment(held, 7, &g.tr)
    }
}

/// Writes every field of `v` to the current VMCS, which `v.held` is of, and which then has the
/// writes over what it had before (`spec::writes`): the control and host-state fields that it
/// doesn't hold already (`write_controls`, `write_host`), the guest's (`write_regs`,
/// `write_segments`), and the XSS-exiting bitmap. Nothing else of `v` changes.
///
/// # Safety
///
/// As for `run`.
unsafe fn write_fields(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        *final(v) == (Vmcs { held: final(v).held, ..*old(v) }),
        r is Ok ==> final(v).held.fields() == spec::writes(old(v).held.fields(), *old(v)),
{
    let ghost v0 = *v;
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_controls(v)?;
    }
    let ghost v1 = *v;
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_host(v)?;
    }
    let ghost v2 = *v;
    // SAFETY: the caller guarantees that the fields are sound.
    unsafe {
        write_regs(v)?;
        write_segments(v)?;
    }
    proof {
        proofs::lemma_host_writes_ignore_held(v1.held.fields(), v0, v1.held);
        proofs::lemma_guest_writes_ignore_held(v2.held.fields(), v0, v2.held);
    }
    // With "enable XSAVES/XRSTORS", XSAVES and XRSTORS exit only for the components that both
    // IA32_XSS and the XSS-exiting bitmap enable (§27.6.20). The field exists only where that
    // control can be 1.
    if v.checked.controls.proc2 & 0x10_0000 != 0 {
        let xss = v.held.take_xss();
        let bitmap = v.unchecked.xss_exiting;
        let same = known::same_u64(xss, bitmap);
        let held = &mut v.held;
        // SAFETY: the caller guarantees that the field is sound.
        unsafe {
            update(held, field::XSS_EXIT_BITMAP, bitmap, same)?;
        }
        held.remember_xss(bitmap);
    }
    Ok(())
}

/// Reads guest segment register `index`, in `field`'s order, from the current VMCS, which `held`
/// is of, which then holds it as far as `held` knows. The other segment registers that `held` knew
/// the VMCS to hold, it still does.
///
/// # Safety
///
/// As for `get`.
unsafe fn read_segment(held: &mut Known, index: u32) -> (r: Result<Segment, VmFail>)
    requires
        index < 8,
    ensures
        r matches Ok(s) ==> spec::segment_known(final(held).fields(), index, spec::seg_of(s)),
        r is Ok ==> forall|j: u32, k: known::SegKey|
            j < 8 && j != index && #[trigger] spec::segment_known(old(held).fields(), j, k)
                ==> spec::segment_known(final(held).fields(), j, k),
{
    // SAFETY: as the caller guarantees.
    unsafe {
        Ok(
            Segment {
                selector: get(held, field::GUEST_ES_SELECTOR + 2 * index)? as u16,
                base: get(held, field::GUEST_ES_BASE + 2 * index)?,
                limit: get(held, field::GUEST_ES_LIMIT + 2 * index)? as u32,
                access_rights: get(held, field::GUEST_ES_ACCESS_RIGHTS + 2 * index)? as u32,
            },
        )
    }
}

/// Reads the guest state that a VM exit saved (§30.3) from the current VMCS, which `v.held` is
/// of, into `v`, and keeps copies of it in `v.held` (`read_regs`, `read_segments`).
///
/// # Safety
///
/// As for `get`, for `v.held`.
unsafe fn read_guest(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        spec::kept(*old(v), *final(v)),
        final(v).gprs == old(v).gprs && final(v).launched == old(v).launched,
{
    // SAFETY: as the caller guarantees.
    unsafe {
        read_regs(v)?;
        read_segments(v)
    }
}

/// Reads the guest-state fields that `known::GuestRegs` holds from the current VMCS, which
/// `v.held` is of, into `v`, and keeps a copy of them in `v.held`.
///
/// # Safety
///
/// As for `get`, for `v.held`.
unsafe fn read_regs(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        spec::kept(*old(v), *final(v)),
        final(v).gprs == old(v).gprs && final(v).launched == old(v).launched,
{
    // SAFETY: as the caller guarantees.
    unsafe {
        v.checked.guest.cr0 = get(&mut v.held, field::GUEST_CR0)?;
        v.checked.guest.cr3 = get(&mut v.held, field::GUEST_CR3)?;
        v.checked.guest.cr4 = get(&mut v.held, field::GUEST_CR4)?;
        v.checked.guest.dr7 = get(&mut v.held, field::GUEST_DR7)?;
        v.unchecked.rsp = get(&mut v.held, field::GUEST_RSP)?;
        v.checked.guest.rip = get(&mut v.held, field::GUEST_RIP)?;
        v.checked.guest.rflags = get(&mut v.held, field::GUEST_RFLAGS)?;
        v.checked.guest.gdtr_base = get(&mut v.held, field::GUEST_GDTR_BASE)?;
        v.checked.guest.gdtr_limit = get(&mut v.held, field::GUEST_GDTR_LIMIT)? as u32;
        v.checked.guest.idtr_base = get(&mut v.held, field::GUEST_IDTR_BASE)?;
        v.checked.guest.idtr_limit = get(&mut v.held, field::GUEST_IDTR_LIMIT)? as u32;
        v.checked.guest.debugctl = get(&mut v.held, field::GUEST_DEBUGCTL)?;
        v.unchecked.guest_sysenter_cs = get(&mut v.held, field::GUEST_SYSENTER_CS)? as u32;
        v.checked.guest.sysenter_esp = get(&mut v.held, field::GUEST_SYSENTER_ESP)?;
        v.checked.guest.sysenter_eip = get(&mut v.held, field::GUEST_SYSENTER_EIP)?;
        v.checked.guest.pat = get(&mut v.held, field::GUEST_PAT)?;
        v.checked.guest.efer = get(&mut v.held, field::GUEST_EFER)?;
        v.checked.guest.activity = get(&mut v.held, field::GUEST_ACTIVITY)? as u32;
        v.checked.guest.interruptibility = get(&mut v.held, field::GUEST_INTERRUPTIBILITY)? as u32;
        v.checked.guest.pending_debug = get(&mut v.held, field::GUEST_PENDING_DEBUG)?;
        v.checked.guest.pdpte0 = get(&mut v.held, field::GUEST_PDPTE0)?;
        v.checked.guest.pdpte1 = get(&mut v.held, field::GUEST_PDPTE1)?;
        v.checked.guest.pdpte2 = get(&mut v.held, field::GUEST_PDPTE2)?;
        v.checked.guest.pdpte3 = get(&mut v.held, field::GUEST_PDPTE3)?;
    }
    let r = known::regs(v);
    v.held.remember_regs(r);
    Ok(())
}

/// Reads the guest segment registers from the current VMCS, which `v.held` is of, into `v`, and
/// keeps a copy of them in `v.held`.
///
/// # Safety
///
/// As for `get`, for `v.held`.
unsafe fn read_segments(v: &mut Vmcs) -> (r: Result<(), VmFail>)
    ensures
        spec::kept(*old(v), *final(v)),
        final(v).gprs == old(v).gprs && final(v).launched == old(v).launched,
{
    // SAFETY: as the caller guarantees.
    unsafe {
        v.checked.guest.es = read_segment(&mut v.held, 0)?;
        v.checked.guest.cs = read_segment(&mut v.held, 1)?;
        v.checked.guest.ss = read_segment(&mut v.held, 2)?;
        v.checked.guest.ds = read_segment(&mut v.held, 3)?;
        v.checked.guest.fs = read_segment(&mut v.held, 4)?;
        v.checked.guest.gs = read_segment(&mut v.held, 5)?;
        v.checked.guest.ldtr = read_segment(&mut v.held, 6)?;
        v.checked.guest.tr = read_segment(&mut v.held, 7)?;
    }
    let s = known::segments(v);
    v.held.remember_segments(s);
    Ok(())
}

/// Reads what the last VM exit reported from the current VMCS, which `held` is of.
///
/// # Safety
///
/// As for `get`.
unsafe fn read_exit(held: &mut Known) -> Result<Exit, VmFail> {
    // SAFETY: as the caller guarantees.
    unsafe {
        Ok(
            Exit {
                reason: get(held, field::EXIT_REASON)? as u32,
                qualification: get(held, field::EXIT_QUALIFICATION)?,
                instruction_length: get(held, field::EXIT_INSTRUCTION_LENGTH)? as u32,
                interruption_info: get(held, field::EXIT_INTERRUPTION_INFO)? as u32,
                interruption_error_code: get(held, field::EXIT_INTERRUPTION_ERROR_CODE)? as u32,
                idt_vectoring_info: get(held, field::IDT_VECTORING_INFO)? as u32,
                idt_vectoring_error_code: get(held, field::IDT_VECTORING_ERROR_CODE)? as u32,
                guest_physical: get(held, field::GUEST_PHYSICAL_ADDRESS)?,
                guest_linear: get(held, field::GUEST_LINEAR_ADDRESS)?,
            },
        )
    }
}

/// Puts back the bits of CR0 and CR4 that hv owns (`cr0_mask`, `cr4_mask`) as they were before
/// the entry, `cr0` and `cr4`, in the guest state that an exit saved. The guest can't change them:
/// a MOV to CR0 or CR4, CLTS, or LMSW that would change what the guest reads for one exits, and one
/// that doesn't leaves it. VM entry doesn't load CR0's ET, NW, CD, and reserved bits from the field,
/// though (SDM Vol. 3C §28.3.2.1), so the CR0 that the exit saved can differ from the field in those.
fn keep_owned(vmcs: &mut Vmcs, cr0: u64, cr4: u64)
    ensures
        *final(vmcs) == (Vmcs {
            checked: crate::vmcs::Checked {
                guest: hv_hwspec::vmx::guest::VmcsGuest {
                    cr0: final(vmcs).checked.guest.cr0,
                    cr4: final(vmcs).checked.guest.cr4,
                    ..old(vmcs).checked.guest
                },
                ..old(vmcs).checked
            },
            ..*old(vmcs)
        }),
        final(vmcs).checked.guest.cr0 & old(vmcs).unchecked.cr0_mask == cr0 & old(
            vmcs,
        ).unchecked.cr0_mask,
        final(vmcs).checked.guest.cr4 & old(vmcs).unchecked.cr4_mask == cr4 & old(
            vmcs,
        ).unchecked.cr4_mask,
{
    let (m0, m4) = (vmcs.unchecked.cr0_mask, vmcs.unchecked.cr4_mask);
    let (saved0, saved4) = (vmcs.checked.guest.cr0, vmcs.checked.guest.cr4);
    vmcs.checked.guest.cr0 = (saved0 & !m0) | (cr0 & m0);
    vmcs.checked.guest.cr4 = (saved4 & !m4) | (cr4 & m4);
    proof {
        assert(((saved0 & !m0) | (cr0 & m0)) & m0 == cr0 & m0) by (bit_vector);
        assert(((saved4 & !m4) | (cr4 & m4)) & m4 == cr4 & m4) by (bit_vector);
    }
}

/// Writes `vmcs` to the current VMCS and enters its guest, with VMLAUNCH while it's clear and
/// VMRESUME while it's launched, if it passes the VM-entry checks, its controls use only the
/// fields that `run` writes, and `gate` holds 0 at the entry (`None` for no gate,
/// `vmx::vmlaunch`), and with the mitigations that `switch` turns on; then returns the guest's
/// next exit, with the guest's state read back into `vmcs` and, with `switch.spec_ctrl`, its
/// IA32_SPEC_CTRL in `switch.guest_spec_ctrl`. A VM entry that fails after the checks leaves the
/// launch state as it was (§29.8).
///
/// The shadow's controls stay as the caller set them, since `run` writes again before the next
/// entry each one that the VMCS doesn't hold already. A VM exit also updates two VM-entry controls
/// in the VMCS (§30.2): it clears the valid bit of the VM-entry interruption information, and it
/// stores IA32_EFER.LMA in "IA-32e mode guest" (IA32_VMX_MISC[5], which discovery requires); `run`
/// writes both at every entry (`spec::entry_writes`). So before the next `run`, the caller clears
/// an event that it injected, or the entry injects it again, and sets "IA-32e mode guest" from
/// the guest's IA32_EFER.LMA, which the check holds to it with "load IA32_EFER" (§29.3.1.1).
///
/// An exit that interrupts an NMI's delivery (`nmi_cut_short`) leaves the blocking by NMI that the
/// delivery set, though no handler runs: `run` drops it from the state that it reads back, so that
/// the NMI can be injected again, which VM entry refuses under blocking by NMI (§29.3.1.5).
///
/// `run` also switches the guest's soft registers through `soft`, the processor's: it loads a
/// child's (`child`) before the entry and saves them after the guest ran, and for the root, it
/// loads the ones that hv set since the root last ran, after the root's own come back from a
/// child's (module docs). A gated entry leaves the soft registers in `vmcs` as they were.
///
/// # Safety
///
/// `vmcs` is this processor's current VMCS (`load`), its host state is this processor's
/// (`cpu::host_state`), so that the exit resumes hv, and its EPT and bitmaps give the guest only
/// what it may use. Since the shadow was made (`Vmcs::new`), only `run` with this shadow has written
/// the VMCS in its region, so that `vmcs.held` models it. The processor supports what `switch`
/// turns on (`vmx::vmlaunch`). `soft` is this processor's.
pub unsafe fn run(
    caps: &Caps,
    vmcs: &mut Vmcs,
    gate: Option<&AtomicU32>,
    switch: &mut Switch,
    soft: &mut SoftSwitch,
    child: bool,
) -> (r: Result<Exit, NotRun>)
    ensures
        spec::kept(*old(vmcs), *final(vmcs)),
        r is Ok ==> hv_hwspec::vmx::entry::vm_entry_checks_pass(
            caps@,
            old(vmcs).checked,
            old(vmcs).launched,
            old(vmcs).launched,
        ),
        r matches Err(NotRun::Gated) ==> *final(vmcs) == (Vmcs {
            soft_set: 0,
            held: final(vmcs).held,
            ..*old(vmcs)
        }),
        // T8 at the hardware: unless `run` refused the shadow, and so executed no VMLAUNCH or
        // VMRESUME, the VMCS that its entry finds, the shadow written over whatever the VMCS held
        // before, passes the VM-entry checks (`spec::ran`, and `proofs::lemma_t8` for hv-spec's T8).
        spec::ran(caps@, *old(vmcs), r),
        // The guest leaves the CR0 and CR4 bits that hv owns.
        r is Ok ==> final(vmcs).checked.guest.cr0 & old(vmcs).unchecked.cr0_mask == old(
            vmcs,
        ).checked.guest.cr0 & old(vmcs).unchecked.cr0_mask,
        r is Ok ==> final(vmcs).checked.guest.cr4 & old(vmcs).unchecked.cr4_mask == old(
            vmcs,
        ).checked.guest.cr4 & old(vmcs).unchecked.cr4_mask,
        r matches Ok(exit) && nmi_cut_short(exit.idt_vectoring_info)
            ==> final(vmcs).checked.guest.interruptibility & 8 == 0,
{
    if !vmcs.check(caps) || !fields_written(&vmcs.checked.controls) {
        return Err(NotRun::Invalid);
    }
    proof {
        assert forall|prior: Map<u32, u64>| #[trigger]
            spec::passes(spec::entry(caps@, *vmcs, prior)) by {
            proofs::lemma_entered_passes(caps@, prior, *vmcs, vmcs.launched, vmcs.launched);
        }
    }
    load_soft(vmcs, soft, child);
    let launched = vmcs.launched;
    let (cr0, cr4) = (vmcs.checked.guest.cr0, vmcs.checked.guest.cr4);
    let mut gprs = Gprs { regs: vmcs.gprs };
    // SAFETY: the caller guarantees that the VMCS is current, returns its exits to hv, and confines
    // the guest; the check above guarantees that the entry passes the modeled checks.
    let entered = unsafe {
        match write_fields(vmcs) {
            Ok(_) => {},
            Err(failed) => return Err(NotRun::Failed(failed)),
        }
        enter(&mut vmcs.held, &mut gprs, gate, switch, launched)
    };
    match entered {
        Ok(Entry::Exited) => {},
        Ok(Entry::Gated) => return Err(NotRun::Gated),
        Err(failed) => return Err(NotRun::Failed(failed)),
    }
    vmcs.gprs = gprs.regs;
    save_soft(vmcs, soft, child);
    // SAFETY: the VMCS is still the current one, which `vmcs.held` is of, as the caller guarantees.
    let exit = match unsafe { read_exit(&mut vmcs.held) } {
        Ok(exit) => exit,
        Err(failed) => return Err(NotRun::Failed(failed)),
    };
    vmcs.launched = vmcs.launched || exit.reason & 0x8000_0000 == 0;
    // SAFETY: as for `read_exit`.
    let read = unsafe { read_guest(vmcs) };
    if let Err(failed) = read {
        return Err(NotRun::Failed(failed));
    }
    keep_owned(vmcs, cr0, cr4);
    if exit.idt_vectoring_info & 0x8000_0000 != 0 && (exit.idt_vectoring_info >> 8) & 7 == 2 {
        let intr = vmcs.checked.guest.interruptibility;
        vmcs.checked.guest.interruptibility = intr & !8;
        proof {
            assert(intr & !8u32 & 8 == 0) by (bit_vector);
        }
    }
    Ok(exit)
}

} // verus!
