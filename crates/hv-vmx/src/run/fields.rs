// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers that VMX's transitions switch by themselves (T6): a VM entry loads each from the
//! VMCS's guest-state fields, and a VM exit saves it there (hv-hwspec's `regs`). What a processor
//! holds in each, by those fields (`held`), and what one run of a guest did with them (`ran`): the
//! guest found what hv's shadow holds for it, and the shadow that `run` reads back holds what the
//! guest left, but for the bits of CR0 and CR4 that hv owns, which stay hv's. And the same by
//! hv-virt's view of the block that has the shadow (`due`, `lemma_view`).

use hv_hwspec::regs::{
    IA32_DEBUGCTL, IA32_EFER, IA32_FS_BASE, IA32_GS_BASE, IA32_PAT, IA32_SYSENTER_CS,
    IA32_SYSENTER_EIP, IA32_SYSENTER_ESP, Mode, Reg, SegmentReg, entry_loads, exit_saves, gpr_held,
};
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::{Segment, VmcsGuest};
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::IA32_SPEC_CTRL;
use hv_virt::guest::proofs::lemma_regs;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg as View, Segment as Name};
use vstd::prelude::*;

use super::proofs::lemma_prepared_passes;
use super::spec::{decode, exit_in};
use super::{Prepared, Run, nmi_cut_short};
use crate::block::Block;
use crate::block::spec::{canonical_guest, descriptor, without_segments};
use crate::view::spec::attributes;
use crate::vmcs::spec::{code_switches, transitions_switch};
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
/// clear in the view, it has only its selector, that it isn't usable, and SS's DPL (bits 6:5), the
/// CPL. The transitions leave the rest undefined (§29.3.2.2, §30.3.2), which no instruction
/// observes, but for FS's and GS's bases, which are MSRs too, with numbers of their own, and for
/// CS's base, limit, L, D, and G. But hv enters no guest with an unusable CS, since the entry checks
/// want its P set (§29.3.1.2).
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
/// controls always have them do so (`vmcs::proofs::lemma_entered`).
pub open spec fn moved(c: VmcsControls, r: Reg) -> bool {
    &&& entry_loads(c, r) && exit_saves(c, r)
    &&& r is Gpr ==> c.entry_load_efer() && c.save_efer()
}

/// Run `run` was of shadow `v`'s guest, and left the current VMCS holding `m`, as its record says
/// (`Run::saved`): the guest exited in the mode that `m` gives (`mode`), and in each register that
/// the transitions switch with the shadow's controls, it found what the shadow holds, and the VMCS
/// holds what it left.
#[verifier::opaque]
pub open spec fn passed(run: Run, v: Vmcs, m: Map<u32, u64>) -> bool {
    &&& run.saved == m
    &&& run.exited_in == mode(v.checked.controls, within(m).guest)
    &&& forall|r: Reg| moved(v.checked.controls, r) ==> #[trigger] (run.found)(r) == held(of(v), r)
    &&& forall|r: Reg|
        moved(v.checked.controls, r) ==> #[trigger] (run.left)(r) == held(within(m), r)
}

/// The bits of CR0 and of CR4 that hv owns in shadow `v`.
pub open spec fn owned(v: Vmcs) -> (u64, u64) {
    (v.unchecked.cr0_mask, v.unchecked.cr4_mask)
}

/// hv keeps `y` of register `r`, in which a guest left `x`: the same, but for the bits of CR0 and
/// CR4 that hv owns, `m` (§27.6.6), of which it keeps its own.
pub open spec fn kept(m: (u64, u64), r: Reg, x: int, y: int) -> bool {
    match r {
        Reg::Cr0 => y as u64 & !m.0 == x as u64 & !m.0,
        Reg::Cr4 => y as u64 & !m.1 == x as u64 & !m.1,
        _ => y == x,
    }
}

/// Shadow `w` holds the guest state that a VMCS held as an exit left it, `m`, each field as a whole:
/// so all 64 bits of RSP, whatever the guest's mode has of them, and the activity state, the pending
/// debug exceptions, and what blocks events, which are no registers. But CR0 and CR4 have it only in
/// the bits that hv doesn't own, hv drops blocking by NMI where the exit cut an NMI's delivery short
/// (`nmi_cut_short`), and it doesn't read back the VMCS link pointer.
pub open spec fn holds_left(m: Map<u32, u64>, w: Vmcs) -> bool {
    let (g, s) = (w.checked.guest, decode(m).guest);
    &&& g == (VmcsGuest {
        cr0: g.cr0,
        cr4: g.cr4,
        interruptibility: g.interruptibility,
        link_pointer: g.link_pointer,
        ..s
    })
    &&& g.cr0 & !owned(w).0 == s.cr0 & !owned(w).0
    &&& g.cr4 & !owned(w).1 == s.cr4 & !owned(w).1
    &&& g.interruptibility == if nmi_cut_short(exit_in(m).idt_vectoring_info) {
        s.interruptibility & !8u32
    } else {
        s.interruptibility
    }
    &&& w.unchecked.rsp == m[field::GUEST_RSP]
    &&& w.unchecked.guest_sysenter_cs == m[field::GUEST_SYSENTER_CS] as u32
}

/// Run `run` was of shadow `v`'s guest, and hv read back what it left into shadow `w` (`run::run`):
/// the guest exited in the mode that `w` gives (`mode`), and in each register that the transitions
/// switch with `v`'s controls, it found what `v` holds, and `w` holds what it left (`kept`). And `w`
/// holds each guest-state field as the run's exit left it (`holds_left`).
#[verifier::opaque]
pub open spec fn ran(run: Run, v: Vmcs, w: Vmcs) -> bool {
    &&& holds_left(run.saved, w)
    &&& run.exited_in == mode(v.checked.controls, w.checked.guest)
    &&& forall|r: Reg| moved(v.checked.controls, r) ==> #[trigger] (run.found)(r) == held(of(v), r)
    &&& forall|r: Reg|
        moved(v.checked.controls, r) ==> kept(owned(v), r, #[trigger] (run.left)(r), held(of(w), r))
}

/// Shadows `v` and `w` hold the same for their guest in every register that the transitions switch,
/// and as a whole of RSP, have it in the same mode and activity state, and hold the same pending
/// debug exceptions.
#[verifier::opaque]
pub open spec fn same(v: Vmcs, w: Vmcs) -> bool {
    &&& forall|r: Reg| #[trigger] held(of(w), r) == held(of(v), r)
    &&& w.unchecked.rsp == v.unchecked.rsp
    &&& w.checked.guest.activity == v.checked.guest.activity
    &&& w.checked.guest.pending_debug == v.checked.guest.pending_debug
    &&& long64(w.checked.guest) == long64(v.checked.guest)
}

/// hv-virt's name for hv-hwspec's segment register `s`.
pub open spec fn name_of(s: SegmentReg) -> Name {
    match s {
        SegmentReg::Es => Name::Es,
        SegmentReg::Cs => Name::Cs,
        SegmentReg::Ss => Name::Ss,
        SegmentReg::Ds => Name::Ds,
        SegmentReg::Fs => Name::Fs,
        SegmentReg::Gs => Name::Gs,
        SegmentReg::Ldtr => Name::Ldtr,
        SegmentReg::Tr => Name::Tr,
    }
}

/// What a guest whose block hv-virt sees as `g` must find in register `r`, one that the transitions
/// switch, at its next entry, unless hv sets the register before then (T6): its own value, as
/// `held` gives it from the block's fields (`lemma_view`).
pub open spec fn due(g: Guest, r: Reg) -> int {
    match r {
        Reg::Gpr(n) => gpr_held(g.mode(), n, g.reg(View::Gpr(n))) as int,
        Reg::Rip => g.reg(View::Rip) as int,
        Reg::Rflags => g.reg(View::Rflags) as int,
        Reg::Cr0 => (g.reg(View::Cr0) & CR0_LOADED) as int,
        Reg::Cr3 => g.reg(View::Cr3) as int,
        Reg::Cr4 => g.reg(View::Cr4) as int,
        Reg::Dr7 => ((g.reg(View::Dr7) & !0xd000) | 0x400) as int,
        Reg::Segment(s) => {
            let n = name_of(s);
            segment_number(
                s,
                g.reg(View::Selector(n)) as u16,
                g.reg(View::Attributes(n)) as u16,
                g.reg(View::Limit(n)) as u32,
                g.reg(View::Base(n)),
            )
        },
        Reg::Gdtr => table_held(g.reg(View::GdtrLimit) as u32, g.reg(View::GdtrBase)),
        Reg::Idtr => table_held(g.reg(View::IdtrLimit) as u32, g.reg(View::IdtrBase)),
        Reg::Msr(index) => if index == IA32_SYSENTER_CS {
            g.reg(View::SysenterCs) as int
        } else if index == IA32_SYSENTER_ESP {
            g.reg(View::SysenterEsp) as int
        } else if index == IA32_SYSENTER_EIP {
            g.reg(View::SysenterEip) as int
        } else if index == IA32_FS_BASE {
            g.reg(View::Base(Name::Fs)) as int
        } else if index == IA32_GS_BASE {
            g.reg(View::Base(Name::Gs)) as int
        } else if index == IA32_DEBUGCTL {
            g.reg(View::DebugCtl) as int
        } else if index == IA32_PAT {
            g.reg(View::Pat) as int
        } else if index == IA32_EFER {
            g.reg(View::Efer) as int
        } else {
            0
        },
        _ => 0,
    }
}

/// What a child whose block hv-virt sees as `g` must find in register `r`, one that the transitions
/// or hv-vmx's own code switch, at its next entry, in the same way as `due`: its block holds its
/// CR2, its debug registers, and its IA32_SPEC_CTRL, too. Of DR6, the processor fixes some bits,
/// which this doesn't know (`soft_spec::due`).
pub open spec fn child_due(g: Guest, r: Reg) -> int {
    match r {
        Reg::Msr(index) if index == IA32_SPEC_CTRL => g.spec_ctrl as int,
        Reg::Cr2 => g.reg(View::Cr2) as int,
        Reg::Dr(n) => g.reg(
            if n == 6 {
                View::Dr6
            } else {
                View::Dr(n)
            },
        ) as int,
        _ => due(g, r),
    }
}

/// hv-virt's interface speaks of register `r` in full (`Processor::exact`), where `on` says whether
/// hv switches IA32_SPEC_CTRL: the transitions or hv-vmx's own code switch it, and it isn't DR6, of
/// which the processor fixes some bits.
pub open spec fn exact(on: bool, r: Reg) -> bool {
    transitions_switch(r) || code_switches(r, on) && r != Reg::Dr(6)
}

/// hv took what the guest of run `e` left into view `g`, but for the bits of CR0 and CR4 that hv owns
/// (`kept`), in every register that the interface speaks of (`exact`).
pub open spec fn takes(on: bool, e: Run, g: Guest) -> bool {
    forall|r: Reg|
        exact(on, r) ==> kept(
            (g.cr0_owned.mask, g.cr4_owned.mask),
            r,
            #[trigger] (e.left)(r),
            child_due(g, r),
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

/// Shadows that hold the same guest state, but for what blocks its events, and agree on RSP and
/// IA32_SYSENTER_CS, hold the same registers, as where hv puts a guest back.
pub proof fn lemma_same(v: Vmcs, w: Vmcs)
    requires
        w.checked.guest == (VmcsGuest {
            interruptibility: w.checked.guest.interruptibility,
            ..v.checked.guest
        }),
        w.unchecked.rsp == v.unchecked.rsp,
        w.unchecked.guest_sysenter_cs == v.unchecked.guest_sysenter_cs,
    ensures
        same(v, w),
{
    reveal(same);
}

/// `same` adds up.
pub proof fn lemma_same_trans(u: Vmcs, v: Vmcs, w: Vmcs)
    requires
        same(u, v),
        same(v, w),
    ensures
        same(u, w),
{
    reveal(same);
    assert forall|r: Reg| #[trigger] held(of(w), r) == held(of(u), r) by {
        assert(held(of(v), r) == held(of(u), r));
    }
}

/// The form that hv-virt's view reads of the guest state that an exit saved
/// (`block::canonicalize`), in `w`, holds the same registers as that state, in `v`: it only clears
/// an unusable segment's P, which the view reads as clear anyway.
pub proof fn lemma_canonicalized(v: Vmcs, w: Vmcs)
    requires
        without_segments(w.checked.guest) == without_segments(v.checked.guest),
        forall|s: Name|
            #![trigger descriptor(w.checked.guest, s)]
            {
                let (n, o) = (descriptor(w.checked.guest, s), descriptor(v.checked.guest, s));
                &&& n.selector == o.selector && n.base == o.base && n.limit == o.limit
                &&& attributes(n.access_rights) == attributes(o.access_rights)
            },
        w.unchecked == v.unchecked,
    ensures
        same(v, w),
{
    reveal(same);
    let (g, h) = (v.checked.guest, w.checked.guest);
    assert(without_segments(h).cr0 == without_segments(g).cr0);
    assert(without_segments(h).activity == without_segments(g).activity);
    assert(without_segments(h).pending_debug == without_segments(g).pending_debug);
    assert(descriptor(h, Name::Cs) == h.cs && descriptor(g, Name::Cs) == g.cs);
    assert forall|r: Reg| #[trigger] held(of(w), r) == held(of(v), r) by {
        match r {
            Reg::Segment(s) => {
                assert(segment_in(h, s) == descriptor(h, name_of(s)));
                assert(segment_in(g, s) == descriptor(g, name_of(s)));
            },
            Reg::Msr(_) => {
                assert(descriptor(h, Name::Fs) == h.fs && descriptor(h, Name::Gs) == h.gs);
            },
            _ => {},
        }
    }
}

/// The view of a canonical block gives each register that the transitions switch as its fields hold
/// it: what's due to the guest (`due`) is what the VM entry loads (`held`).
pub(crate) proof fn lemma_view(b: Block, c: VmcsControls, r: Reg)
    requires
        canonical_guest(b.vmcs.checked.guest),
        moved(c, r),
    ensures
        due(b.guest(), r) == held(of(b.vmcs), r),
{
    let g = b.vmcs.checked.guest;
    lemma_view_mode(b);
    assert(g.gdtr_limit <= 0xffff && g.idtr_limit <= 0xffff) by {
        reveal(canonical_guest);
    }
    match r {
        Reg::Gpr(_) => lemma_regs(View::Gpr(4)),
        Reg::Rip => lemma_regs(View::Rip),
        Reg::Rflags => lemma_regs(View::Rflags),
        Reg::Cr0 => lemma_regs(View::Cr0),
        Reg::Cr3 => lemma_regs(View::Cr3),
        Reg::Cr4 => lemma_regs(View::Cr4),
        Reg::Dr7 => lemma_regs(View::Dr7),
        Reg::Segment(s) => {
            let n = name_of(s);
            assert(segment_in(g, s) == descriptor(g, n));
            lemma_regs(View::Selector(n));
            lemma_regs(View::Attributes(n));
            lemma_regs(View::Limit(n));
            lemma_regs(View::Base(n));
        },
        Reg::Gdtr => {
            lemma_regs(View::GdtrLimit);
            lemma_regs(View::GdtrBase);
            let l = g.gdtr_limit;
            assert(l <= 0xffff ==> l & 0xffff == l) by (bit_vector);
        },
        Reg::Idtr => {
            lemma_regs(View::IdtrLimit);
            lemma_regs(View::IdtrBase);
            let l = g.idtr_limit;
            assert(l <= 0xffff ==> l & 0xffff == l) by (bit_vector);
        },
        Reg::Msr(_) => {
            lemma_regs(View::SysenterCs);
            lemma_regs(View::SysenterEsp);
            lemma_regs(View::SysenterEip);
            lemma_regs(View::Base(Name::Fs));
            lemma_regs(View::Base(Name::Gs));
            lemma_regs(View::DebugCtl);
            lemma_regs(View::Pat);
            lemma_regs(View::Efer);
        },
        _ => {},
    }
}

/// And it gives the guest's mode (`mode`), where the transitions switch IA32_EFER.
pub(crate) proof fn lemma_view_mode(b: Block)
    ensures
        forall|c: VmcsControls|
            c.entry_load_efer() && c.save_efer() ==> b.guest().mode() == #[trigger] mode(
                c,
                b.vmcs.checked.guest,
            ),
        b.guest().mode64() == long64(b.vmcs.checked.guest),
{
    lemma_regs(View::Efer);
    lemma_regs(View::Attributes(Name::Cs));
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
        owned(read) == owned(v),
        w.checked.guest.interruptibility == if nmi_cut_short(exit_in(m).idt_vectoring_info) {
            read.checked.guest.interruptibility & !8u32
        } else {
            read.checked.guest.interruptibility
        },
    ensures
        ran(run, v, w),
        run.saved == m,
{
    reveal(passed);
    reveal(ran);
    let (x, y, k) = (w.checked.guest.cr0, read.checked.guest.cr0, v.unchecked.cr0_mask);
    assert((x & 0x8005_002f) & !k == (y & 0x8005_002f) & !k) by (bit_vector)
        requires
            x & !k == y & !k,
    ;
    assert forall|r: Reg| moved(v.checked.controls, r) implies kept(
        owned(v),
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
