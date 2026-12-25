// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers that VMX's transitions switch by themselves (T6): a VM entry loads each from the
//! VMCS's guest-state fields, and a VM exit saves it there (hv-hwspec's `regs`). What a processor
//! holds in each, by those fields (`held`), and what one run of a guest did with them (`ran`): the
//! guest found what hv's shadow holds for it, and the shadow that `run` reads back holds what the
//! guest left, but for the bits of CR0 and CR4 that hv owns, which stay hv's.

use hv_hwspec::regs::{
    IA32_DEBUGCTL, IA32_EFER, IA32_FS_BASE, IA32_GS_BASE, IA32_PAT, IA32_SYSENTER_CS,
    IA32_SYSENTER_EIP, IA32_SYSENTER_ESP, Mode, Reg, SegmentReg, entry_loads, exit_saves,
};
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use vstd::prelude::*;

use super::proofs::lemma_prepared_passes;
use super::spec::decode;
use super::{Prepared, Run};
use crate::view::spec::attributes;
use crate::vmcs::{Checked, Unchecked, Vmcs, field};

verus! {

/// The guest-state fields that hold a guest's registers: the ones that VM-entry checks read, and
/// RSP's and IA32_SYSENTER_CS's, which they don't.
pub ghost struct Fields {
    pub guest: VmcsGuest,
    pub rsp: u64,
    pub sysenter_cs: u32,
}

/// The fields that shadow `v` has.
pub open spec fn of(v: Vmcs) -> Fields {
    Fields {
        guest: v.checked.guest,
        rsp: v.unchecked.rsp,
        sysenter_cs: v.unchecked.guest_sysenter_cs,
    }
}

/// The fields of a VMCS that holds `m`, by encoding (`spec::decode`).
pub open spec fn within(m: Map<u32, u64>) -> Fields {
    Fields {
        guest: decode(m).guest,
        rsp: m[field::GUEST_RSP],
        sysenter_cs: m[field::GUEST_SYSENTER_CS] as u32,
    }
}

/// The bits of CR0 that a VM entry loads (SDM Vol. 3C §29.3.2.1): all but ET, which is always 1,
/// the reserved ones, which are always 0, and NW and CD, which no VM transition changes, and which
/// hv-hwspec's register file names apart (`Reg::Cr0CacheControl`).
pub spec const CR0_LOADED: u64 = 0x8005_002f;

/// Segment register `s` as one number: its base `base`, limit `limit`, selector `selector`, and
/// attributes `attributes`, as hv-virt's view has them. Of one that isn't usable, whose P (bit 7) is
/// clear in the view, it has only what the transitions keep (§29.3.2.2, §30.3.2): its selector, that
/// it isn't usable, and SS's DPL (bits 6:5), the CPL. They leave the rest undefined, which no
/// instruction observes, but for FS's and GS's bases, which are MSRs too, with numbers of their own.
pub open spec fn segment_number(
    s: SegmentReg,
    selector: u16,
    attributes: u16,
    limit: u32,
    base: u64,
) -> int {
    if attributes & 0x80 != 0 {
        base + 0x1_0000_0000_0000_0000 * limit + 0x1_0000_0000_0000_0000_0000_0000 * selector
            + 0x1_0000_0000_0000_0000_0000_0000_0000 * attributes
    } else {
        0x1_0000_0000_0000_0000_0000_0000 * selector + 0x1_0000_0000_0000_0000_0000_0000_0000 * (
        if s is Ss {
            attributes & 0x60
        } else {
            0
        })
    }
}

/// Segment register `s` as `segment_number`, where its fields give it as `d`: with P clear in an
/// unusable one, as hv-virt's view has it (`view::spec::attributes`).
pub open spec fn segment_held(s: SegmentReg, d: Segment) -> int {
    segment_number(s, d.selector, attributes(d.access_rights) as u16, d.limit, d.base)
}

/// GDTR or IDTR as one number: its base `base` and limit `limit`.
pub open spec fn table_held(limit: u32, base: u64) -> int {
    base + 0x1_0000_0000_0000_0000 * limit
}

/// A guest whose guest-state fields are `g` runs in 64-bit mode: IA32_EFER.LMA (bit 10) and CS.L (bit
/// 13) are set. The first field has the MSR's value where the entry loads it and the exit saves it,
/// as `moved` asks. The transitions always move CS.L, even where CS isn't usable (§29.3.2.2,
/// §30.3.2), and the entry checks tell a 64-bit guest by it, too (§29.3.1.4).
pub open spec fn long64(g: VmcsGuest) -> bool {
    g.efer & 0x400 != 0 && attributes(g.cs.access_rights) & 0x2000 != 0
}

/// The mode of a guest whose guest-state fields are `g`, for what it has of its general registers
/// (hv-hwspec's `regs::gpr_held`). IA32_EFER's field says it only where the VM entry loads the MSR
/// and the VM exit saves it with controls `c`, as with all of hv's (`moved`). Otherwise this is the
/// mode in which a guest has least of them, so that nothing is said that another mode wouldn't
/// have.
pub open spec fn mode(c: VmcsControls, g: VmcsGuest) -> Mode {
    if !c.entry_load_efer() || !c.save_efer() || g.efer & 0x400 == 0 {
        Mode::Legacy
    } else if long64(g) {
        Mode::Long64
    } else {
        Mode::Compatibility
    }
}

/// Segment register `s` of guest state `g`.
pub open spec fn segment_in(g: VmcsGuest, s: SegmentReg) -> Segment {
    match s {
        SegmentReg::Es => g.es,
        SegmentReg::Cs => g.cs,
        SegmentReg::Ss => g.ss,
        SegmentReg::Ds => g.ds,
        SegmentReg::Fs => g.fs,
        SegmentReg::Gs => g.gs,
        SegmentReg::Ldtr => g.ldtr,
        SegmentReg::Tr => g.tr,
    }
}

/// What a processor holds in register `r`, one that the transitions switch (`moved`), once a VM
/// entry has loaded it from fields `f`, or as a VM exit saved it there, as a number: the field's
/// value, on the bits that the transitions move (§29.3.2, §30.3). DR7 has some of its bits fixed,
/// bits 63:32 of RSP are undefined outside 64-bit mode (`long64`, §29.3.2.3), and IA32_SYSENTER_CS
/// has only 32 bits: the others read as 0 (SDM Vol. 4, Table 2-2).
pub open spec fn held(f: Fields, r: Reg) -> int {
    let g = f.guest;
    match r {
        Reg::Gpr(_) => if long64(g) {
            f.rsp as int
        } else {
            (f.rsp & 0xffff_ffff) as int
        },
        Reg::Rip => g.rip as int,
        Reg::Rflags => g.rflags as int,
        Reg::Cr0 => (g.cr0 & CR0_LOADED) as int,
        Reg::Cr3 => g.cr3 as int,
        Reg::Cr4 => g.cr4 as int,
        Reg::Dr7 => ((g.dr7 & !0xd000) | 0x400) as int,
        Reg::Segment(s) => segment_held(s, segment_in(g, s)),
        Reg::Gdtr => table_held(g.gdtr_limit, g.gdtr_base),
        Reg::Idtr => table_held(g.idtr_limit, g.idtr_base),
        Reg::Msr(index) => if index == IA32_SYSENTER_CS {
            f.sysenter_cs as int
        } else if index == IA32_SYSENTER_ESP {
            g.sysenter_esp as int
        } else if index == IA32_SYSENTER_EIP {
            g.sysenter_eip as int
        } else if index == IA32_FS_BASE {
            g.fs.base as int
        } else if index == IA32_GS_BASE {
            g.gs.base as int
        } else if index == IA32_DEBUGCTL {
            g.debugctl as int
        } else if index == IA32_PAT {
            g.pat as int
        } else if index == IA32_EFER {
            g.efer as int
        } else {
            0
        },
        _ => 0,
    }
}

/// VMX's transitions switch register `r` with controls `c`: the VM entry loads it from its
/// guest-state field, and the VM exit saves it there, by hv-hwspec's model. RSP counts only where they
/// do the same with IA32_EFER, whose field then says how much of RSP the guest has (`long64`). hv's
/// controls always have them do so (`vmcs::spec::transitions_switch`).
pub open spec fn moved(c: VmcsControls, r: Reg) -> bool {
    &&& entry_loads(c, r) && exit_saves(c, r)
    &&& r is Gpr ==> c.entry_load_efer() && c.save_efer()
}

/// Run `run` was of shadow `v`'s guest, and left the current VMCS holding `m`: the guest exited in
/// the mode that `m` gives (`mode`), and in each register that the transitions switch with the
/// shadow's controls, it found what the shadow holds, and the VMCS holds what it left.
#[verifier::opaque]
pub open spec fn passed(run: Run, v: Vmcs, m: Map<u32, u64>) -> bool {
    &&& run.exited_in == mode(v.checked.controls, within(m).guest)
    &&& forall|r: Reg| moved(v.checked.controls, r) ==> #[trigger] (run.found)(r) == held(of(v), r)
    &&& forall|r: Reg|
        moved(v.checked.controls, r) ==> #[trigger] (run.left)(r) == held(within(m), r)
}

/// hv keeps `y` of register `r`, in which a guest left `x`: the same, but for the bits of CR0 and
/// CR4 that hv owns, by the masks of `u` (§27.6.6), of which it keeps its own.
pub open spec fn kept(u: Unchecked, r: Reg, x: int, y: int) -> bool {
    match r {
        Reg::Cr0 => y as u64 & !u.cr0_mask == x as u64 & !u.cr0_mask,
        Reg::Cr4 => y as u64 & !u.cr4_mask == x as u64 & !u.cr4_mask,
        _ => y == x,
    }
}

/// Run `run` was of shadow `v`'s guest, and hv read back what it left into shadow `w` (`run::run`):
/// the guest exited in the mode that `w` gives (`mode`), and in each register that the transitions
/// switch with `v`'s controls, it found what `v` holds, and `w` holds what it left (`kept`).
#[verifier::opaque]
pub open spec fn ran(run: Run, v: Vmcs, w: Vmcs) -> bool {
    &&& run.exited_in == mode(v.checked.controls, w.checked.guest)
    &&& forall|r: Reg| moved(v.checked.controls, r) ==> #[trigger] (run.found)(r) == held(of(v), r)
    &&& forall|r: Reg|
        moved(v.checked.controls, r) ==> kept(
            v.unchecked,
            r,
            #[trigger] (run.left)(r),
            held(of(w), r),
        )
}

/// Shadow `v`'s guest state is what the VMCS holds, `m`, but for the VMCS link pointer, which hv
/// doesn't read back.
pub open spec fn read_from(m: Map<u32, u64>, v: Vmcs) -> bool {
    &&& v.checked.guest == (VmcsGuest {
        link_pointer: v.checked.guest.link_pointer,
        ..decode(m).guest
    })
    &&& v.unchecked.rsp == m[field::GUEST_RSP]
    &&& v.unchecked.guest_sysenter_cs == m[field::GUEST_SYSENTER_CS] as u32
}

/// What hv prepared for an entry has in the VMCS's guest-state fields what its shadow has, so a
/// guest that finds what the VMCS holds finds what the shadow does.
pub proof fn lemma_written(p: Prepared<'_>, launched: bool)
    requires
        p.ok(launched),
    ensures
        within(p.writes.fields()) == of(p.vmcs),
{
    lemma_prepared_passes(p, launched);
    assert(decode(p.writes.fields()) == p.entry(launched).vmcs);
}

/// What `run` hands back of a run (`ran`): what it read of the VMCS as the exit left it, `m`, in
/// `read`, with the bits of CR0 and CR4 that hv owns put back, and perhaps blocking by NMI dropped, in
/// `w`.
pub proof fn lemma_ran(run: Run, v: Vmcs, m: Map<u32, u64>, read: Vmcs, w: Vmcs)
    requires
        passed(run, v, m),
        read_from(m, read),
        w == (Vmcs {
            checked: Checked {
                guest: VmcsGuest {
                    cr0: w.checked.guest.cr0,
                    cr4: w.checked.guest.cr4,
                    interruptibility: w.checked.guest.interruptibility,
                    ..read.checked.guest
                },
                ..read.checked
            },
            ..read
        }),
        w.checked.guest.cr0 & !v.unchecked.cr0_mask == read.checked.guest.cr0
            & !v.unchecked.cr0_mask,
        w.checked.guest.cr4 & !v.unchecked.cr4_mask == read.checked.guest.cr4
            & !v.unchecked.cr4_mask,
    ensures
        ran(run, v, w),
{
    reveal(passed);
    reveal(ran);
    let (x, y, k) = (w.checked.guest.cr0, read.checked.guest.cr0, v.unchecked.cr0_mask);
    assert((x & 0x8005_002f) & !k == (y & 0x8005_002f) & !k) by (bit_vector)
        requires
            x & !k == y & !k,
    ;
    assert forall|r: Reg| moved(v.checked.controls, r) implies kept(
        v.unchecked,
        r,
        #[trigger] (run.left)(r),
        held(of(w), r),
    ) by {
        assert((run.left)(r) == held(within(m), r));
        match r {
            Reg::Cr0 | Reg::Cr4 => {},
            _ => assert(held(of(w), r) == held(within(m), r)),
        }
    }
}

} // verus!
