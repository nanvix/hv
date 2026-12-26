// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's control registers (docs/architecture/root-partition.md).
//!
//! hv owns the CR4 bits of features that it hides: VMXE, SMXE, user interrupts (UINTR), and FRED,
//! and CET's where the root's CPUID view hides CET (`cr4_mask`), as it does under SVM in v0. Their
//! read shadow is 0, so the root reads them clear, and a write that sets one exits and raises #GP,
//! as on a CPU without the feature; writes that leave them clear don't exit. So no write that runs
//! natively, or that a backend completes for the root, enables a feature that the root's view
//! hides. The root runs with the CR4 bits that its backend fixes (`actual_cr4`): VMXE under VMX,
//! which VMX operation fixes to 1, and none under SVM, where bit 13 is reserved.
//!
//! VMX operation fixes CR0.NE to 1, even for an unrestricted guest; SVM fixes no CR0 bit. hv owns
//! NE on both backends, with a read shadow that keeps it set, and the root runs with it set: the
//! root reads it set, and a write that clears it exits and raises #GP (`cr0_write`), as VMX's
//! fixed bit does, rather than running natively or being completed by the backend: one policy,
//! with one proof. Under SVM that's a v0 deviation from the processor, which Linux never meets,
//! since it never clears NE (virt-arch, 2026-12-05).
//!
//! hv also owns CR0.PE and CR0.PG, which switch the root between real mode, protected mode, and
//! paging, IA-32e mode included. Their read shadow is the root's own value (`cr0_shadow`), so the
//! root reads them back unchanged, and only a MOV to CR0 or an LMSW that toggles one exits. hv
//! then applies the write as the processor would (`cr0_write`, `cr0_lmsw`), so the root's mode
//! switches never run inside a nested hypervisor's guest, whose IA-32e activation fails under
//! nested VMX, and bare metal runs the same path.
//!
//! hv owns CR0.NW as well, and keeps it clear on the CPU: with CD set, NW stops the caches'
//! coherency (SDM Vol. 3A, table 12-5), on which hv's state that the CPUs share relies. Its read
//! shadow is the root's own NW, which only a MOV to CR0 that changes it sets (`cr0_shadow`), so
//! the root reads back the NW that it wrote, and INIT keeps it, as it keeps CD and NW.

use vstd::prelude::*;

use hv_hwspec::cr::CrState;
use hv_virt::guest::Owned;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// CR0.PE, CR0.NE, CR0.NW, and CR0.PG.
pub const CR0_PE: u64 = 1;

pub const CR0_NE: u64 = 1 << 5;

pub const CR0_NW: u64 = 1 << 29;

pub const CR0_PG: u64 = 1 << 31;

/// The CR0 bits that hv owns (the guest/host mask), whose read shadow is the root's own value, NE's
/// always set (`cr0_shadow`).
pub const CR0_OWNED: u64 = CR0_PE | CR0_NE | CR0_NW | CR0_PG;

/// CR4.VMXE, CR4.SMXE, CR4.CET, CR4.UINTR, and CR4.FRED.
pub const CR4_VMXE: u64 = 1 << 13;

pub const CR4_SMXE: u64 = 1 << 14;

pub const CR4_CET: u64 = 1 << 23;

pub const CR4_UINTR: u64 = 1 << 25;

pub const CR4_FRED: u64 = 1 << 32;

/// The CR4 bits that hv always owns (part of the guest/host mask, `cr4_mask`): those of the
/// features that the root's CPUID view hides on every backend, and no others, as a test in
/// tests/root_cr.rs checks against the view. The root reads them as the read shadow has them.
pub const CR4_OWNED: u64 = CR4_VMXE | CR4_SMXE | CR4_UINTR | CR4_FRED;

pub const CR4_SHADOW: u64 = 0;

/// The CR4 bits that hv owns in the root (the guest/host mask): `CR4_OWNED`, and CET's where the
/// root's CPUID view hides CET (`hide_cet`, as `cpuid::Config::hide_cet`).
pub fn cr4_mask(hide_cet: bool) -> (m: u64)
    ensures
        m == spec::cr4_mask(hide_cet),
{
    if hide_cet {
        CR4_OWNED | CR4_CET
    } else {
        CR4_OWNED
    }
}

/// hv's CR0 bits in the root, PE, NE, NW, and PG, with read shadow `shadow`, the root's own
/// (`cr0_shadow`), so that only its writes that change one exit (`proofs::lemma_cr0_write_exits`).
pub fn cr0_owned(shadow: u64) -> (o: Owned)
    ensures
        o == (Owned { mask: CR0_OWNED, shadow }),
{
    Owned { mask: CR0_OWNED, shadow }
}

/// hv's CR4 bits in the root (`cr4_mask`), which it reads as clear, so that only its writes that
/// set one exit (`super::exits::proofs::lemma_cr4_exits`).
pub fn cr4_owned(hide_cet: bool) -> (o: Owned)
    ensures
        o == (Owned { mask: spec::cr4_mask(hide_cet), shadow: CR4_SHADOW }),
{
    Owned { mask: cr4_mask(hide_cet), shadow: CR4_SHADOW }
}

/// What the root's MOV to CR0 that exits does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cr0Write {
    /// The write raises #GP, as on the processor in VMX operation.
    Gp,
    /// The root would run in PAE paging after the write, which needs the PDPTEs loaded, and hv
    /// doesn't run the root in that mode: hv resets the platform.
    Unsupported,
    /// The root runs with this CR0 and IA32_EFER after the write.
    Write { cr0: u64, efer: u64 },
}

/// The CR0 that the root runs with, for the CR0 that it would have on bare metal: NE set.
pub fn actual_cr0(visible: u64) -> (r: u64)
    ensures
        r == spec::actual_cr0(visible),
{
    visible | CR0_NE
}

/// The CR4 that the root runs with, for the CR4 that it sees: the bits that its backend fixes,
/// `fixed`, set (VMXE under VMX, none under SVM), and the other bits in `CR4_OWNED` clear.
pub fn actual_cr4(visible: u64, fixed: u64) -> (r: u64)
    ensures
        r == spec::actual_cr4(visible, fixed),
{
    (visible & !CR4_OWNED) | fixed
}

/// The CR4 that the root sees, for the CR4 that it runs with: its owned bits from the shadow.
pub fn visible_cr4(actual: u64) -> (r: u64)
    ensures
        r == spec::visible_cr4(actual),
{
    (actual & !CR4_OWNED) | (CR4_SHADOW & CR4_OWNED)
}

/// The CR0 read shadow of the root that runs with CR0 `actual` and whose read shadow is `shadow`:
/// its own PE and PG, and NE, which it runs with, and its own NW, which only the shadow keeps.
pub fn cr0_shadow(actual: u64, shadow: u64) -> (r: u64)
    ensures
        r == spec::cr0_shadow(actual, shadow),
{
    (actual & (CR0_PE | CR0_NE | CR0_PG)) | (shadow & CR0_NW)
}

/// The CR0 that the root runs with when its own is `cr0`: NW clear, which its read shadow keeps
/// instead (`cr0_shadow`).
pub fn cr0_runs(cr0: u64) -> (r: u64)
    ensures
        r == spec::cr0_runs(cr0),
{
    cr0 & !CR0_NW
}

/// What the root's MOV to CR0 of `value` does in state `s`: the CR0 and CR4 that it runs with,
/// IA32_EFER, CS.L, and TR. Outside 64-bit mode, `value` is the 32-bit operand, zero-extended.
/// The write faults where hv-hwspec's model of MOV to CR0 says, and where it would clear NE,
/// which VMX operation fixes (SDM Vol. 3C §28.3). A write that leaves PG set, with CR4.PAE set
/// and IA32_EFER.LME clear, would run the root in PAE paging: one that switches to that mode, and
/// one that keeps it, which the root reaches by a MOV to CR4 that sets PAE under 32-bit paging and
/// runs natively. Otherwise CR0 takes the written bits, with ET set, and IA32_EFER.LMA becomes LME
/// ANDed with the new PG.
pub fn cr0_write(s: CrState, value: u64) -> (r: Cr0Write)
    ensures
        r == spec::cr0_write(s, value),
{
    let activates = bit(s.efer, 8) && !bit(s.cr0, 31) && bit(value, 31);
    let reserved = value >> 32 != 0;
    let pg_without_pe = bit(value, 31) && !bit(value, 0);
    let nw_without_cd = bit(value, 29) && !bit(value, 30);
    let bad_activation = activates && (!bit(s.cr4, 5) || s.cs_l || s.tr_16bit);
    let bad_deactivation = !bit(value, 31) && (bit(s.efer, 10) && s.cs_l || bit(s.cr4, 17));
    let wp_under_cet = !bit(value, 16) && bit(s.cr4, 23);
    let faults = reserved || pg_without_pe || nw_without_cd || bad_activation || bad_deactivation
        || wp_under_cet;
    if faults || !bit(value, 5) {
        Cr0Write::Gp
    } else if bit(value, 31) && bit(s.cr4, 5) && !bit(s.efer, 8) {
        Cr0Write::Unsupported
    } else {
        let efer = if bit(s.efer, 8) && bit(value, 31) {
            s.efer | 0x400
        } else {
            s.efer & !0x400u64
        };
        Cr0Write::Write { cr0: (value & 0xe005_003f) | 0x10, efer }
    }
}

/// Whether bit `i` of `v` is set.
fn bit(v: u64, i: u64) -> (b: bool)
    requires
        i < 64,
    ensures
        b == hv_hwspec::bits::bit(v, i),
{
    v & (1u64 << i) != 0
}

/// The CR0 that the root runs with after its LMSW of `source` exits, from CR0 `cr0`: PE, MP, EM,
/// and TS from bits 3:0 of `source`, except that LMSW never clears PE (SDM Vol. 2A, LMSW). LMSW
/// writes no other bit and never faults at CPL 0.
pub fn cr0_lmsw(cr0: u64, source: u16) -> (r: u64)
    ensures
        r == spec::cr0_lmsw(cr0, source),
{
    (cr0 & !0xfu64) | (source as u64 & 0xf) | (cr0 & CR0_PE)
}

} // verus!
