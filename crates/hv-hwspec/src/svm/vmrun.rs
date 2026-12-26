// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VMRUN (APM Vol. 2 §15.5; Vol. 3, VMRUN): when it raises an exception, and the consistency checks
//! on the VMCB that make it exit with VMEXIT_INVALID instead of running the guest (§15.5.1,
//! "Canonicalization and Consistency Checks"; §15.10.1; §15.11; §15.20; §15.25.3; §15.25.4), which
//! T8's SVM side is stated against.
//!
//! The model covers a VMRUN that hv executes in 64-bit mode at CPL 0, and so with paging on, with
//! nested paging, for a guest without SEV, and with the VMCB's other optional features off
//! (`vmcb_modeled`). It assumes that the VMCB's bytes that `vmcb::Control` and `vmcb::Save` leave
//! out are zero. Where the APM leaves the extent of a check open, the model asks for at least what
//! the processor may check, so that a VMCB that passes the model's checks passes the processor's
//! as far as the APM lists them; each such reading is marked as conservative. §15.20 names the
//! events that are impossible in the guest's mode only by example (`event::injection_ok`).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::regs::Mode;
#[cfg(verus_only)]
use crate::svm::caps::*;
#[cfg(verus_only)]
use crate::svm::enable::*;
#[cfg(verus_only)]
use crate::svm::event::*;
#[cfg(verus_only)]
use crate::svm::vmcb::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The size of the I/O permissions map: 12 KBytes (§15.10.1).
pub open spec const IOPM_SIZE: u64 = 0x3000;

/// The size of the MSR permissions map: 8 KBytes (§15.11).
pub open spec const MSRPM_SIZE: u64 = 0x2000;

/// Whether a VMRUN that hv executes in 64-bit mode at CPL 0, with EFER `efer`, the VMCB's physical
/// address `vmcb_pa` in rAX, and VM_HSAVE_PA `hsave_pa`, raises no exception (Vol. 3, VMRUN):
/// EFER.SVME is set, and the VMCB's address is 4-KByte aligned and below the maximum supported
/// physical address. Conservatively, the host save area's address is also one that VM_HSAVE_PA
/// accepts (§15.30.4), and not 0, with which VMRUN raises #GP(0) under SEV-SNP (§15.36.12).
pub open spec fn vmrun_ok(caps: SvmCaps, efer: u64, vmcb_pa: u64, hsave_pa: u64) -> bool {
    &&& efer & EFER_SVME != 0
    &&& vmcb_pa & 0xfff == 0
    &&& phys_addr_ok(caps, vmcb_pa)
    &&& hsave_pa != 0
    &&& hsave_pa_ok(caps, hsave_pa)
}

/// Whether guest state `save` is in long mode: EFER.LMA, bit 10, which the processor sets while
/// EFER.LME and CR0.PG are both set (§3.1.7, §14.6.1).
pub open spec fn long_mode(save: Save) -> bool {
    bit(save.efer, 10)
}

/// Whether guest state `save` is in 64-bit mode: long mode with CS.L set, rather than
/// compatibility mode (Table 14-4).
pub open spec fn mode64(save: Save) -> bool {
    long_mode(save) && attr_l(save.cs.attributes)
}

/// The mode of guest state `save`.
pub open spec fn mode(save: Save) -> Mode {
    if mode64(save) {
        Mode::Long64
    } else if long_mode(save) {
        Mode::Compatibility
    } else {
        Mode::Legacy
    }
}

/// Whether guest state `save`'s CR3 sets none of the bits that VMRUN requires to be zero
/// (§15.5.1): in long mode, bits 63:52, which must be zero, and the base address's bits at or
/// above the physical address width, which software must clear (§5.3.2). Conservatively, outside
/// long mode, where CR3 holds 32 bits (§5.2.1), bits 63:32: there, Hyper-V's nested SVM refuses a
/// CR3 with bit 32 set, which QEMU's TCG and KVM's nested SVM accept (the nested-SVM probe's runs,
/// #2563), and the processor's own check is unverified.
pub open spec fn cr3_ok(caps: SvmCaps, save: Save) -> bool {
    if long_mode(save) {
        save.cr3 & mask(63, 52) == 0 && phys_addr_ok(caps, save.cr3)
    } else {
        save.cr3 >> 32 == 0
    }
}

/// Whether guest state `save` passes VMRUN's consistency checks (§15.5.1):
/// - EFER.SVME (bit 12) is set, EFER sets no bit that must be zero (`caps::efer_ok`), and
///   EFER.LME (8) and EFER.LMA (10) are clear if the processor doesn't support long mode;
/// - conservatively, EFER.LMA is set exactly if EFER.LME and CR0.PG (31) are both set;
/// - CR0's bits 63:32 are zero, and CR0.NW (29) is set only with CR0.CD (30);
/// - CR3 (`cr3_ok`) and CR4 (`caps::cr4_ok`) set no bit that must be zero;
/// - DR6's and DR7's bits 63:32 are zero;
/// - with EFER.LME and CR0.PG set, CR4.PAE (5) and CR0.PE (0) are set, and CS.L and CS.D aren't
///   both set;
/// - S_CET's bits 63:2 are zero (§18.12), and CR4.CET (23) is set only with CR0.WP (16);
/// - conservatively, CR4.CET is set only with RFLAGS.VM (17) clear, since VMRUN refuses CR4.CET
///   with RFLAGS.VM and U_CET.SS, an MSR that the VMCB doesn't hold.
///
/// VMRUN accepts CR0.PG set with CR0.PE clear, which is paged real mode (§15.19).
pub open spec fn save_ok(caps: SvmCaps, save: Save) -> bool {
    let efer = save.efer;
    let cr0 = save.cr0;
    let cr4 = save.cr4;
    let lme_pg = bit(efer, 8) && bit(cr0, 31);
    let cs = save.cs.attributes;
    &&& bit(efer, 12)
    &&& efer_ok(caps, efer)
    &&& !caps.long_mode ==> !bit(efer, 8) && !bit(efer, 10)
    &&& bit(efer, 10) == lme_pg
    &&& cr0 >> 32 == 0
    &&& bit(cr0, 29) ==> bit(cr0, 30)
    &&& cr3_ok(caps, save)
    &&& cr4_ok(caps, cr4)
    &&& save.dr6 >> 32 == 0
    &&& save.dr7 >> 32 == 0
    &&& lme_pg ==> bit(cr4, 5) && bit(cr0, 0) && !(attr_l(cs) && attr_db(cs))
    &&& save.s_cet & mask(63, 2) == 0
    &&& bit(cr4, 23) ==> bit(cr0, 16) && !bit(save.rflags, 17)
}

/// Whether a permission map at `base`, of `size` bytes, ends below the maximum supported physical
/// address: VMRUN ignores the low 12 bits of `base`, and exits with VMEXIT_INVALID if the address
/// of the map's last byte is at or above it (§15.10.1, §15.11). Conservatively, the model reads
/// that maximum as the highest supported address, 2^N - 1 for the physical width N, as VMRUN's
/// #GP for an address "above" it does, so the map's last byte must lie below 2^N - 1.
pub open spec fn map_ok(caps: SvmCaps, base: u64, size: u64) -> bool {
    let last = (base & !0xfffu64) + size - 1;
    last + 1 <= u64::MAX && phys_addr_ok(caps, (last + 1) as u64)
}

/// Whether the VMCB's controls `c` pass VMRUN's checks (§15.5.1), for guest state `save`: VMRUN is
/// intercepted (bit 0 of intercept vector 4, at 010h); the I/O and MSR permission maps end below
/// the maximum supported physical address; VMRUN accepts the injected event (§15.20); and the
/// ASID isn't 0. Conservatively, the ASID is also below the number of ASIDs that the processor
/// supports (Fn8000_000A_EBX).
pub open spec fn control_ok(caps: SvmCaps, c: Control, save: Save) -> bool {
    &&& bit(c.intercept_misc2 as u64, 0)
    &&& map_ok(caps, c.iopm_base_pa, IOPM_SIZE)
    &&& map_ok(caps, c.msrpm_base_pa, MSRPM_SIZE)
    &&& injection_ok(c.event_injection, bit(save.cr0, 0), mode64(save))
    &&& 0 < c.guest_asid < caps.nasid
}

/// Entry `i` of the PAT value `pat`: bits 8i+7:8i, a PA field in bits 2:0 above five reserved
/// bits (§7.8.1, Figure 7-13).
pub open spec fn pat_entry(pat: u64, i: u64) -> u64
    recommends
        i < 8,
{
    (pat >> ((8 * i) as u64)) & 0xff
}

/// Whether `pat` is a PAT value that a WRMSR to PAT accepts (§7.8.1): each PA field holds a type
/// encoding of Table 7-9, UC (0), WC (1), WT (4), WP (5), WB (6), or UC- (7), and the reserved bits
/// are zero.
pub open spec fn pat_ok(pat: u64) -> bool {
    forall|i: u64|
        i < 8 ==> {
            let e = #[trigger] pat_entry(pat, i);
            e <= 7 && e != 2 && e != 3
        }
}

/// Whether nested paging passes VMRUN's checks (§15.25.3, §15.25.4), for the VMCB's controls `c`
/// and guest state `save`: the processor supports nested paging; N_CR3 sets none of the bits that
/// must be zero, read conservatively as bits 63:52, bits at or above the physical address width,
/// and bits 11:0; and G_PAT is a valid PAT value. VMRUN also requires the host's CR0.PG to be set,
/// as it is in 64-bit mode.
pub open spec fn nested_ok(caps: SvmCaps, c: Control, save: Save) -> bool {
    &&& np(caps)
    &&& c.nested_cr3 & (mask(63, 52) | mask(11, 0)) == 0
    &&& phys_addr_ok(caps, c.nested_cr3)
    &&& pat_ok(save.g_pat)
}

/// The bits of the virtual-interrupt word (Table B-1, 060h) that the models cover: V_TPR's bits
/// 3:0, V_IRQ (8), V_INTR_PRIO (19:16), V_IGN_TPR (20), V_INTR_MASKING (24), and V_INTR_VECTOR
/// (39:32). The others are V_TPR's bits 7:4, which should be zero, VGIF (9), V_NMI (11),
/// V_NMI_MASK (12), VGIF_EN (25), V_NMI_ENABLE (26), the x2AVIC and AVIC enables (30, 31), and
/// reserved bits.
pub open spec fn vintr_modeled() -> u64 {
    mask(3, 0) | mask(8, 8) | mask(20, 16) | mask(24, 24) | mask(39, 32)
}

/// Whether VMCB `v` is within the model: NP_ENABLE is the only bit set of the nested-paging and
/// SEV enables (090h); none of LBR, VMSAVE and VMLOAD, IBS, or PMC virtualization is enabled
/// (0B8h); the virtual-interrupt word sets only the bits that the models cover; the interrupt-state
/// word sets at most INTERRUPT_SHADOW (bit 0); no VMCB clean bit is set (§15.15.1); and
/// TLB_CONTROL is 00h or 01h, the encodings that don't need flush by ASID (§15.16.1, Table 15-9).
/// On a processor without SPEC_CTRL virtualization (`caps`), SPEC_CTRL's field (2E0h) is zero:
/// the processor doesn't define it, the APM treats undefined VMCB fields as SBZ (§15.15.1), and
/// setting an SBZ bit "results in undefined behavior".
pub open spec fn vmcb_modeled(caps: SvmCaps, v: Vmcb) -> bool {
    &&& v.control.nested_control == 1
    &&& v.control.virtualization_extensions == 0
    &&& v.control.virtual_interrupt & !vintr_modeled() == 0
    &&& v.control.interrupt_state & !1u64 == 0
    &&& v.control.vmcb_clean == 0
    &&& v.control.tlb_control <= 1
    &&& !spec_ctrl_virt(caps) ==> v.save.spec_ctrl == 0
}

/// Whether VMRUN with VMCB `v`, within the model, passes its consistency checks, and so enters the
/// guest rather than exiting with VMEXIT_INVALID (§15.5.1, §15.20, §15.25.3, §15.25.4). The
/// checks include each of the APM's for the modeled features, some read conservatively.
pub open spec fn vmrun_checks_pass(caps: SvmCaps, v: Vmcb) -> bool {
    &&& vmcb_modeled(caps, v)
    &&& save_ok(caps, v.save)
    &&& control_ok(caps, v.control, v.save)
    &&& nested_ok(caps, v.control, v.save)
}

} // verus!
