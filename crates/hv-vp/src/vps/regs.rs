// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where a VP's record holds each register that v0 knows, by its TLFS name, and the TLFS format of
//! its value (`spec::loc`): the control block's registers, the record's own fields, and the XSAVE
//! area's XMM registers. A new VP's record starts in the reset state (`build`).

use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_ref, ptr_mut_write, ptr_ref};

use hv_abi_verus::register::pending_interruption as pending;
use hv_abi_verus::register::{interrupt_state, register_name as name};
use hv_hypercall::page::{read_u64, write_u64};
use hv_partition::partition::vp::page::read_u128;
use hv_partition::ports::NestedRoot;
#[cfg(verus_only)]
use hv_partition::ports::spec::{marked, set_regs, stage_b};
use hv_partition::ports::vps::CpuidEntry;
#[cfg(verus_only)]
use hv_partition::ports::vps::TSC;
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::abi::host_cpuid;
#[cfg(verus_only)]
use hv_spec::abi::xsave::area_size;
#[cfg(verus_only)]
use hv_spec::prim::VpRef;
use hv_spec::state::Vp;
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
#[cfg(verus_only)]
use hv_virt::guest::spec::{Guest, child_fixed, real_mode};
use hv_virt::guest::{Activity, CHILD_CR0, Owned, Reg, Segment};

#[cfg(verus_only)]
use super::blocks::filtered;
use super::blocks::{Blocks, child_block};
#[cfg(verus_only)]
use super::policy::{RESET_LIMITS, value_valid};
#[cfg(verus_only)]
use super::xsave::proofs::{
    lemma_features_within, lemma_mxcsr_high, lemma_reset_valid, lemma_valid_kept, lemma_xcr0_ok,
};
#[cfg(verus_only)]
use super::xsave::spec::{
    features_hosted, features_ok, lemma_features_ok, lemma_table_empty, lemma_table_kept,
    mxcsr_loaded, table_ok, xcr0_ok, xstate_ok,
};
use super::xsave::{RESET_FEATURES, reset_area};
use crate::apic::Local;
#[cfg(verus_keep_ghost)]
use crate::child::proofs::lemma_kept;
#[cfg(verus_only)]
use crate::directory::MAX_VPS;
use crate::directory::Records;
#[cfg(verus_keep_ghost)]
use crate::exits::HIDDEN_CR4;
use crate::exits::{OWNED_CR0, OWNED_CR4, cr4_run};
#[cfg(verus_only)]
use crate::inputs::lemma_kept_idle;
use crate::record::{CPUID_ENTRIES, CpuidTable, Record, XsaveArea};
#[cfg(verus_only)]
use crate::switch::alike::redo_wf;
use crate::tags::child_vp_tag;
#[cfg(verus_only)]
use crate::tags::proofs::lemma_child_apart;
#[cfg(verus_only)]
use crate::tags::{spec_child_vp_tag, spec_own_vp_tag};
#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::*;

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Where a VP's record holds a register of v0's (`spec::loc`).
#[derive(Clone, Copy)]
pub enum Loc {
    /// CR0, which the child reads with the bits that hv owns from their shadow.
    Cr0,
    /// CR4, likewise.
    Cr4,
    /// A register of the control block's (`spec::plain`).
    Block(Reg),
    /// A segment register: its base, limit, selector, and attributes in the control block.
    Segment(Segment),
    /// GDTR if `true`, else IDTR: its base and limit in the control block.
    Table(bool),
    /// The interrupt state: the control block's interrupt shadow and NMI blocking.
    Interrupt,
    /// One of the MSRs that hv switches in software, by its index in the record's `msrs`.
    Msr(usize),
    /// An MTRR, by its index in the record's `mtrrs`.
    Mtrr(usize),
    /// An XMM register, by number, in the XSAVE area.
    Xmm(usize),
    /// The task priority.
    Cr8,
    /// XCR0.
    Xcr0,
    /// The pending interruption: the delivery that the VP's next entry makes first.
    Pending,
    /// Pending event 0.
    Event,
    /// Nowhere: a register that v0 holds at zero.
    Zero,
}

/// The segment register `k` places after ES in the TLFS order (`spec::segment_at`).
fn segment_at(k: u32) -> (s: Segment)
    ensures
        s == spec::segment_at(k as int),
{
    if k == 0 {
        Segment::Es
    } else if k == 1 {
        Segment::Cs
    } else if k == 2 {
        Segment::Ss
    } else if k == 3 {
        Segment::Ds
    } else if k == 4 {
        Segment::Fs
    } else if k == 5 {
        Segment::Gs
    } else if k == 6 {
        Segment::Ldtr
    } else {
        Segment::Tr
    }
}

/// Where a VP's record holds register `n`, by its TLFS name.
fn locate(n: u32) -> (l: Loc)
    ensures
        l == loc(n as nat),
        placed(l),
{
    if n == name::CR0.0 {
        Loc::Cr0
    } else if n == name::CR4.0 {
        Loc::Cr4
    } else if (name::RAX.0..=name::R15.0).contains(&n) {
        Loc::Block(Reg::Gpr((n - name::RAX.0) as u8))
    } else if n == name::RIP.0 {
        Loc::Block(Reg::Rip)
    } else if n == name::RFLAGS.0 {
        Loc::Block(Reg::Rflags)
    } else if n == name::CR2.0 {
        Loc::Block(Reg::Cr2)
    } else if n == name::CR3.0 {
        Loc::Block(Reg::Cr3)
    } else if (name::DR0.0..=name::DR3.0).contains(&n) {
        Loc::Block(Reg::Dr((n - name::DR0.0) as u8))
    } else if n == name::DR6.0 {
        Loc::Block(Reg::Dr6)
    } else if n == name::DR7.0 {
        Loc::Block(Reg::Dr7)
    } else if n == name::EFER.0 {
        Loc::Block(Reg::Efer)
    } else if n == name::PAT.0 {
        Loc::Block(Reg::Pat)
    } else if n == name::SYSENTER_CS.0 {
        Loc::Block(Reg::SysenterCs)
    } else if n == name::SYSENTER_EIP.0 {
        Loc::Block(Reg::SysenterEip)
    } else if n == name::SYSENTER_ESP.0 {
        Loc::Block(Reg::SysenterEsp)
    } else if n == name::PENDING_DEBUG_EXCEPTION.0 {
        Loc::Block(Reg::PendingDebug)
    } else if (name::ES.0..=name::TR.0).contains(&n) {
        Loc::Segment(segment_at(n - name::ES.0))
    } else if n == name::IDTR.0 {
        Loc::Table(false)
    } else if n == name::GDTR.0 {
        Loc::Table(true)
    } else if n == name::INTERRUPT_STATE.0 {
        Loc::Interrupt
    } else if n == name::STAR.0 {
        Loc::Msr(0)
    } else if n == name::LSTAR.0 {
        Loc::Msr(1)
    } else if n == name::CSTAR.0 {
        Loc::Msr(2)
    } else if n == name::SFMASK.0 {
        Loc::Msr(3)
    } else if n == name::KERNEL_GS_BASE.0 {
        Loc::Msr(4)
    } else if n == name::TSC_AUX.0 {
        Loc::Msr(5)
    } else if n == name::XSS.0 {
        Loc::Msr(6)
    } else if n == name::MTRR_DEF_TYPE.0 {
        Loc::Mtrr(0)
    } else if (name::MTRR_PHYS_BASE0.0..=name::MTRR_PHYS_BASE0.0 + 7).contains(&n) {
        Loc::Mtrr(1 + (n - name::MTRR_PHYS_BASE0.0) as usize)
    } else if (name::MTRR_PHYS_MASK0.0..=name::MTRR_PHYS_MASK0.0 + 7).contains(&n) {
        Loc::Mtrr(9 + (n - name::MTRR_PHYS_MASK0.0) as usize)
    } else if (name::MTRR_FIX64K_00000.0..=name::MTRR_FIX64K_00000.0 + 10).contains(&n) {
        Loc::Mtrr(17 + (n - name::MTRR_FIX64K_00000.0) as usize)
    } else if (name::XMM0.0..=name::XMM0.0 + 15).contains(&n) {
        Loc::Xmm((n - name::XMM0.0) as usize)
    } else if n == name::CR8.0 {
        Loc::Cr8
    } else if n == name::XFEM.0 {
        Loc::Xcr0
    } else if n == name::PENDING_INTERRUPTION.0 {
        Loc::Pending
    } else if n == name::PENDING_EVENT0.0 {
        Loc::Event
    } else {
        Loc::Zero
    }
}

/// The TLFS pending interruption of type `kind`, with `vector`, error code `error_code`, and
/// instruction length `insn_len` (`spec::pending_bits`).
fn pending_bits(kind: u64, vector: u8, error_code: Option<u32>, insn_len: u8) -> (v: u64)
    ensures
        v == spec::pending_bits(kind, vector, error_code, insn_len),
{
    let event = 1u64 | (kind << 1u64) | (((insn_len & 0xf) as u64) << 5u64) | ((vector as u64)
        << 16u64);
    match error_code {
        Some(code) => event | 0x10u64 | ((code as u64) << 32u64),
        None => event,
    }
}

/// The TLFS pending-interruption value of the delivery `redo` that the VP's next entry makes
/// first (`spec::interruption`).
fn pending_value(redo: Option<Injection>) -> (v: u64)
    ensures
        v == interruption(redo),
{
    match redo {
        None => 0,
        Some(Injection::Interrupt { vector }) => pending_bits(
            pending::EXTERNAL_INTERRUPT as u64,
            vector,
            None,
            0,
        ),
        Some(Injection::Nmi) => pending_bits(pending::NMI as u64, 2, None, 0),
        Some(Injection::Exception { vector, error_code }) => pending_bits(
            pending::EXCEPTION as u64,
            vector,
            error_code,
            0,
        ),
        Some(Injection::Software { vector, insn_len, exception }) => {
            let kind = if !exception {
                pending::SOFTWARE_INTERRUPT
            } else if vector == 1 {
                pending::PRIVILEGED_SOFTWARE_EXCEPTION
            } else {
                pending::SOFTWARE_EXCEPTION
            };
            pending_bits(kind as u64, vector, None, insn_len)
        },
    }
}

/// The delivery that TLFS pending-interruption value `v` asks for (`spec::delivery`), which reads
/// back from it (`switch::alike::redo_wf`): its 4 bits hold a software event's length.
fn pending_of(v: u64) -> (r: Option<Injection>)
    ensures
        r == delivery(v),
        redo_wf(r),
{
    proof {
        assert(((v >> 5u64) & 0xf) < 16) by (bit_vector);
    }
    let kind = (v >> 1u64) & 7;
    let vector = (v >> 16u64) as u8;
    if v & 1 == 0 {
        None
    } else if kind == pending::EXTERNAL_INTERRUPT as u64 {
        Some(Injection::Interrupt { vector })
    } else if kind == pending::NMI as u64 {
        Some(Injection::Nmi)
    } else if kind == pending::EXCEPTION as u64 {
        let error_code = if v & 0x10 != 0 {
            Some((v >> 32u64) as u32)
        } else {
            None
        };
        Some(Injection::Exception { vector, error_code })
    } else {
        Some(
            Injection::Software {
                vector,
                insn_len: ((v >> 5u64) & 0xf) as u8,
                exception: kind != pending::SOFTWARE_INTERRUPT as u64,
            },
        )
    }
}

/// The TLFS interrupt state for the interrupt shadow `shadow` and NMI blocking `nmi`
/// (`spec::interrupt_bits`).
fn interrupt_value(shadow: bool, nmi: bool) -> (v: u64)
    ensures
        v == interrupt_bits(shadow, nmi),
{
    (if shadow {
        interrupt_state::INTERRUPT_SHADOW
    } else {
        0u64
    }) | (if nmi {
        interrupt_state::NMI_MASKED
    } else {
        0u64
    })
}

/// The value of TLFS register `n` of the VP whose record is `rec`, in the TLFS format: zero for a
/// name that v0 doesn't know or holds at zero. CR0 and CR4 read as the child reads them: the bits
/// that hv owns from their shadows (`exits::OWNED_CR0`, `exits::OWNED_CR4`).
pub fn read<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>, n: u32) -> (v: u128)
    requires
        rec.areas::<M>(),
    ensures
        v as int == value(*rec, n as nat),
{
    match locate(n) {
        Loc::Cr0 => {
            let (cr0, _) = rec.block.cr_ownership();
            cr0.visible(rec.block.reg(Reg::Cr0)) as u128
        },
        Loc::Cr4 => {
            let (_, cr4) = rec.block.cr_ownership();
            cr4.visible(rec.block.reg(Reg::Cr4)) as u128
        },
        Loc::Block(r) => rec.block.reg(r) as u128,
        Loc::Segment(s) => {
            let base = rec.block.reg(Reg::Base(s));
            let limit = rec.block.reg(Reg::Limit(s));
            let selector = rec.block.reg(Reg::Selector(s));
            let attributes = rec.block.reg(Reg::Attributes(s));
            (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
            attributes as u128) << 112u128)
        },
        Loc::Table(gdtr) => {
            let (base, limit) = if gdtr {
                (Reg::GdtrBase, Reg::GdtrLimit)
            } else {
                (Reg::IdtrBase, Reg::IdtrLimit)
            };
            ((rec.block.reg(limit) as u128) << 48u128) | ((rec.block.reg(base) as u128) << 64u128)
        },
        Loc::Interrupt => {
            let i = rec.block.interruptibility();
            interrupt_value(i.shadow, i.nmi_blocked) as u128
        },
        Loc::Msr(k) => rec.msrs[k] as u128,
        Loc::Mtrr(k) => rec.mtrrs[k] as u128,
        Loc::Xmm(k) => {
            let area: &XsaveArea = ptr_ref(
                M::exec_page::<XsaveArea>(rec.xsave),
                Tracked(rec.xsave_perm.borrow()),
            );
            if read_u64(area, 512) & 2 == 0 {
                0
            } else {
                read_u128(area, 160 + 16 * k)
            }
        },
        Loc::Cr8 => rec.cr8 as u128,
        Loc::Xcr0 => rec.xcr0 as u128,
        Loc::Pending => pending_value(rec.redo) as u128,
        Loc::Event => rec.event0,
        Loc::Zero => 0,
    }
}

/// Makes XSTATE_BV of XSAVE area `area` hold SSE's state: if it doesn't, the XMM registers and MXCSR
/// are in their initial configuration, zeros and 1F80h, and this writes them so (`spec::sse_held`).
fn hold_sse(area: &mut XsaveArea)
    ensures
        sse_held(old(area)@, final(area)@),
{
    let ghost before = area@;
    if read_u64(area, 512) & 2 == 0 {
        let mut j: usize = 160;
        while j < 416
            invariant
                160 <= j <= 416,
                area@.len() == 4096,
                forall|i: int| 160 <= i < j ==> #[trigger] area@[i] == 0,
                forall|i: int|
                    0 <= i < 4096 && !(160 <= i < j) ==> #[trigger] area@[i] == before[i],
            decreases 416 - j,
        {
            area[j] = 0;
            j += 1;
        }
        area[24] = 0x80;
        area[25] = 0x1f;
        area[26] = 0;
        area[27] = 0;
        let bv = area[512];
        area[512] = bv | 2;
        proof {
            let b = before[512];
            assert((b | 2) & 2 != 0 && (b | 2) & 0xfd == b & 0xfd) by (bit_vector);
            lemma_sse_bit(area@, 512);
        }
    }
}

/// Sets XMM register `k` in the XSAVE area of the VP whose record is `rec` to `value`, with SSE's
/// state in XSTATE_BV (`hold_sse`). It has a solver of its own: in the module's, its cost moved
/// with changes elsewhere in the crate, to about half of rlimit 10 under some seeds (#2611).
#[verifier::spinoff_prover]
fn write_xmm<B: ControlBlock, M: Records<Record<B>>>(rec: &mut Record<B>, k: usize, value: u128)
    requires
        old(rec).areas::<M>(),
        k < 16,
    ensures
        moved(*old(rec), *final(rec), Loc::Xmm(k), value as int),
        final(rec).redo_pic == old(rec).redo_pic,
        xstate_ok(*old(rec)) ==> xstate_ok(*final(rec)),
{
    let ghost old_rec = *rec;
    let ghost before = area(*rec);
    let area: &mut XsaveArea = ptr_mut_ref(
        M::exec_page::<XsaveArea>(rec.xsave),
        Tracked(rec.xsave_perm.borrow_mut()),
    );
    hold_sse(area);
    let ghost cleared = area@;
    let off = 160 + 16 * k;
    write_u64(area, off, value as u64);
    let ghost mid = area@;
    write_u64(area, off + 8, (value >> 64u128) as u64);
    proof {
        lemma_xmm_written(before, cleared, mid, area@, k as int, value);
        lemma_xmm_moved(old_rec, *rec, k, value);
        if xstate_ok(old_rec) {
            // MXCSR keeps its bytes, or takes its initial value's as SSE's state comes in.
            let after = area@;
            lemma_mxcsr_high(before);
            assert(mxcsr_loaded(after, 26) == mxcsr_loaded(before, 26));
            assert(mxcsr_loaded(after, 27) == mxcsr_loaded(before, 27));
            lemma_valid_kept(old_rec.limits.features, before, after);
        }
    }
}

/// Sets CR0 of the VP whose record is `rec` to `v`: the bits that hv owns go to their shadow, as a
/// child's own MOV to CR0 does (`exits::mov_to_cr0`), and the child runs with CD and NW clear and
/// the bits that the backend keeps set (`ControlBlock::fixed`) set.
fn write_cr0<B: ControlBlock>(rec: &mut Record<B>, v: u64)
    ensures
        moved(*old(rec), *final(rec), Loc::Cr0, v as int),
        final(rec).xsave_perm == old(rec).xsave_perm && final(rec).xcr0 == old(rec).xcr0,
        final(rec).redo_pic == old(rec).redo_pic,
{
    let (_, cr4) = rec.block.cr_ownership();
    let fixed = B::fixed();
    rec.block.set_reg(Reg::Cr0, (v & !CHILD_CR0) | fixed.cr0);
    rec.block.set_cr_ownership(Owned { mask: OWNED_CR0, shadow: v & OWNED_CR0 }, cr4);
    proof {
        B::lemma_fixed();
        lemma_cr0_written(v, fixed.cr0);
    }
}

/// Sets CR4 of the VP whose record is `rec` to `v`, which sets none of the bits that hv refuses a
/// child: the bits that hv owns go to their shadow, as a child's own MOV to CR4 does
/// (`exits::mov_to_cr4`), and the child runs with MCE and the bits that the backend keeps set
/// (VMX: VMXE; SVM: none).
fn write_cr4<B: ControlBlock>(rec: &mut Record<B>, v: u64)
    requires
        v & HIDDEN_CR4 == 0,
    ensures
        moved(*old(rec), *final(rec), Loc::Cr4, v as int),
        final(rec).xsave_perm == old(rec).xsave_perm && final(rec).xcr0 == old(rec).xcr0,
        final(rec).redo_pic == old(rec).redo_pic,
{
    let (cr0, _) = rec.block.cr_ownership();
    let fixed = B::fixed();
    rec.block.set_reg(Reg::Cr4, cr4_run(v, fixed.cr4));
    rec.block.set_cr_ownership(cr0, Owned { mask: OWNED_CR4, shadow: v & OWNED_CR4 });
    proof {
        B::lemma_fixed();
        lemma_cr4_written(v, fixed.cr4);
    }
}

/// Sets the control block's register `r`, one of `Loc::Block`'s, of the VP whose record is `rec`
/// to `v`, which it fits.
fn write_block<B: ControlBlock>(rec: &mut Record<B>, r: Reg, v: u64)
    requires
        plain(r),
        r.fits(v),
    ensures
        moved(*old(rec), *final(rec), Loc::Block(r), v as int),
        final(rec).xsave_perm == old(rec).xsave_perm && final(rec).xcr0 == old(rec).xcr0,
        final(rec).redo_pic == old(rec).redo_pic,
{
    rec.block.set_reg(r, v);
}

/// Sets segment register `s` of the VP whose record is `rec` to `value`, in the TLFS format.
fn write_segment<B: ControlBlock>(rec: &mut Record<B>, s: Segment, value: u128)
    ensures
        moved(*old(rec), *final(rec), Loc::Segment(s), value as int),
        final(rec).xsave_perm == old(rec).xsave_perm && final(rec).xcr0 == old(rec).xcr0,
        final(rec).redo_pic == old(rec).redo_pic,
{
    proof {
        lemma_segment_written(value);
    }
    rec.block.set_reg(Reg::Base(s), value as u64);
    rec.block.set_reg(Reg::Limit(s), (value >> 64u128) as u32 as u64);
    rec.block.set_reg(Reg::Selector(s), (value >> 96u128) as u16 as u64);
    rec.block.set_reg(Reg::Attributes(s), (value >> 112u128) as u16 as u64);
}

/// Sets GDTR if `gdtr`, else IDTR, of the VP whose record is `rec` to `value`, in the TLFS format,
/// whose padding is zero.
fn write_table<B: ControlBlock>(rec: &mut Record<B>, gdtr: bool, value: u128)
    requires
        value % 0x1_0000_0000_0000 == 0,
    ensures
        moved(*old(rec), *final(rec), Loc::Table(gdtr), value as int),
        final(rec).xsave_perm == old(rec).xsave_perm && final(rec).xcr0 == old(rec).xcr0,
        final(rec).redo_pic == old(rec).redo_pic,
{
    let (base, limit) = if gdtr {
        (Reg::GdtrBase, Reg::GdtrLimit)
    } else {
        (Reg::IdtrBase, Reg::IdtrLimit)
    };
    proof {
        lemma_table_written(value);
    }
    rec.block.set_reg(limit, (value >> 48u128) as u16 as u64);
    rec.block.set_reg(base, (value >> 64u128) as u64);
}

/// Sets the interrupt state of the VP whose record is `rec` to `v`, below 4: its interrupt shadow
/// and NMI blocking.
fn write_interrupt<B: ControlBlock>(rec: &mut Record<B>, v: u64)
    requires
        v < 4,
    ensures
        moved(*old(rec), *final(rec), Loc::Interrupt, v as int),
        final(rec).xsave_perm == old(rec).xsave_perm && final(rec).xcr0 == old(rec).xcr0,
        final(rec).redo_pic == old(rec).redo_pic,
{
    rec.block.set_blocking(
        v & interrupt_state::INTERRUPT_SHADOW != 0,
        v & interrupt_state::NMI_MASKED != 0,
    );
    proof {
        lemma_interrupt_written(v);
    }
}

/// Sets TLFS register `n` of the VP whose record is `rec` to `value`, in the TLFS format, which
/// its place fits (`spec::fits`): nothing for a name that v0 doesn't know or holds at zero. The
/// bits of CR0 and CR4 that hv owns go to their shadows (`write_cr0`, `write_cr4`). A record whose
/// XSAVE state a CPU loads keeps such a state (`xsave::spec::xstate_ok`) where an XCR0 written is
/// one that XSETBV loads.
pub fn write<B: ControlBlock, M: Records<Record<B>>>(rec: &mut Record<B>, n: u32, value: u128)
    requires
        old(rec).areas::<M>(),
        fits(loc(n as nat), value as int),
    ensures
        final(rec).areas::<M>(),
        written(*old(rec), *final(rec), n as nat, value as int),
        final(rec).redo_pic == (old(rec).redo_pic && loc(n as nat) != Loc::Pending),
        xstate_ok(*old(rec)) && (loc(n as nat) == Loc::Xcr0 ==> xcr0_ok(
            value as u64,
            old(rec).limits.features,
        )) ==> xstate_ok(*final(rec)),
{
    match locate(n) {
        Loc::Cr0 => write_cr0(rec, value as u64),
        Loc::Cr4 => write_cr4(rec, value as u64),
        Loc::Block(r) => write_block(rec, r, value as u64),
        Loc::Segment(s) => write_segment(rec, s, value),
        Loc::Table(gdtr) => write_table(rec, gdtr, value),
        Loc::Interrupt => write_interrupt(rec, value as u64),
        Loc::Msr(k) => rec.msrs[k] = value as u64,
        Loc::Mtrr(k) => rec.mtrrs[k] = value as u64,
        Loc::Xmm(k) => write_xmm::<B, M>(rec, k, value),
        Loc::Cr8 => rec.cr8 = value as u8,
        Loc::Xcr0 => rec.xcr0 = value as u64,
        Loc::Pending => {
            rec.redo = pending_of(value as u64);
            rec.redo_pic = false;
            proof {
                lemma_pending_round_trip(value as u64);
            }
        },
        Loc::Event => rec.event0 = value,
        Loc::Zero => {},
    }
}

/// Sets segment register `s` of control block `b` to its reset state (`spec::reset_reg`).
fn reset_segment<B: ControlBlock>(b: &mut B, s: Segment)
    ensures
        final(b).placement() == old(b).placement(),
        old(b).canonical() ==> final(b).canonical(),
        forall|c: Caps| #[trigger] final(b).filter_ok(c) == old(b).filter_ok(c),
        final(b).guest() == (Guest { regs: final(b).guest().regs, ..old(b).guest() }),
        segment_reset(final(b).guest(), s),
        forall|r: Reg|
            !(r == Reg::Base(s) || r == Reg::Limit(s) || r == Reg::Selector(s) || r
                == Reg::Attributes(s)) ==> #[trigger] final(b).guest().reg(r) == old(b).guest().reg(
                r,
            ),
{
    let (base, selector, attributes) = match s {
        Segment::Cs => (0xffff_0000, 0xf000, 0x9b),
        Segment::Ldtr => (0, 0, 0x82),
        Segment::Tr => (0, 0, 0x8b),
        _ => (0, 0, 0x93),
    };
    b.set_reg(Reg::Base(s), base);
    b.set_reg(Reg::Limit(s), 0xffff);
    b.set_reg(Reg::Selector(s), selector);
    b.set_reg(Reg::Attributes(s), attributes);
}

/// Sets the reset state of the registers of control block `b` that no loop of `reset` sets
/// (`spec::misc`), and makes it active with no interrupt shadow or NMI blocking.
fn reset_misc<B: ControlBlock>(b: &mut B)
    ensures
        final(b).placement() == old(b).placement(),
        old(b).canonical() ==> final(b).canonical(),
        forall|c: Caps| #[trigger] final(b).filter_ok(c) == old(b).filter_ok(c),
        final(b).guest() == (Guest {
            regs: final(b).guest().regs,
            activity: Activity::Active,
            shadow: false,
            nmi_blocked: false,
            ..old(b).guest()
        }),
        forall|r: Reg| #[trigger]
            final(b).guest().reg(r) == if misc(r) {
                reset_reg(r)
            } else {
                old(b).guest().reg(r)
            },
{
    b.set_reg(Reg::Rip, 0xfff0);
    b.set_reg(Reg::Rflags, 2);
    b.set_reg(Reg::Cr2, 0);
    b.set_reg(Reg::Cr3, 0);
    b.set_reg(Reg::Dr6, 0xffff_0ff0);
    b.set_reg(Reg::Dr7, 0x400);
    b.set_reg(Reg::PendingDebug, 0);
    b.set_reg(Reg::Efer, 0);
    b.set_reg(Reg::Pat, 0x0007_0406_0007_0406);
    b.set_reg(Reg::SysenterCs, 0);
    b.set_reg(Reg::SysenterEip, 0);
    b.set_reg(Reg::SysenterEsp, 0);
    b.set_reg(Reg::GdtrBase, 0);
    b.set_reg(Reg::GdtrLimit, 0xffff);
    b.set_reg(Reg::IdtrBase, 0);
    b.set_reg(Reg::IdtrLimit, 0xffff);
    b.set_blocking(false, false);
    b.set_activity(Activity::Active);
}

/// Sets the reset state of a new VP's control block (Intel SDM Vol. 3A, Table 10-1, as hv-abi's
/// `reset_value` gives it, `spec::reset_reg`): every register but CR0 and CR4, which `child_block`
/// sets, active, and with no interrupt shadow or NMI blocking. hv's child smoke test gives its SVM
/// blocks this state too, as their VMCBs start with zeros.
pub fn reset<B: ControlBlock>(b: &mut B)
    ensures
        final(b).placement() == old(b).placement(),
        old(b).canonical() ==> final(b).canonical(),
        forall|c: Caps| #[trigger] final(b).filter_ok(c) == old(b).filter_ok(c),
        final(b).guest() == (Guest {
            regs: final(b).guest().regs,
            activity: Activity::Active,
            shadow: false,
            nmi_blocked: false,
            ..old(b).guest()
        }),
        forall|r: Reg| #[trigger] resettable(r) ==> final(b).guest().reg(r) == reset_reg(r),
        final(b).guest().reg(Reg::Cr0) == old(b).guest().reg(Reg::Cr0),
        final(b).guest().reg(Reg::Cr4) == old(b).guest().reg(Reg::Cr4),
{
    let ghost g = b.guest();
    let mut k: u8 = 0;
    while k < 16
        invariant
            k <= 16,
            b.placement() == old(b).placement(),
            old(b).canonical() ==> b.canonical(),
            forall|c: Caps| #[trigger] b.filter_ok(c) == old(b).filter_ok(c),
            b.guest() == (Guest { regs: b.guest().regs, ..g }),
            forall|r: Reg| #[trigger]
                b.guest().reg(r) == if r is Gpr && r->Gpr_0 < k {
                    0
                } else {
                    g.reg(r)
                },
        decreases 16 - k,
    {
        let ghost before = b.guest();
        b.set_reg(Reg::Gpr(k), 0);
        proof {
            assert forall|r: Reg| #[trigger]
                b.guest().reg(r) == if r is Gpr && r->Gpr_0 < k + 1 {
                    0
                } else {
                    g.reg(r)
                } by {
                assert(before.reg(r) == if r is Gpr && r->Gpr_0 < k {
                    0
                } else {
                    g.reg(r)
                });
            }
        }
        k += 1;
    }
    let ghost g1 = b.guest();
    let mut k: u8 = 0;
    while k < 4
        invariant
            k <= 4,
            b.placement() == old(b).placement(),
            old(b).canonical() ==> b.canonical(),
            forall|c: Caps| #[trigger] b.filter_ok(c) == old(b).filter_ok(c),
            b.guest() == (Guest { regs: b.guest().regs, ..g }),
            forall|r: Reg| #[trigger]
                b.guest().reg(r) == if r is Dr && r->Dr_0 < k {
                    0
                } else {
                    g1.reg(r)
                },
        decreases 4 - k,
    {
        let ghost before = b.guest();
        b.set_reg(Reg::Dr(k), 0);
        proof {
            assert forall|r: Reg| #[trigger]
                b.guest().reg(r) == if r is Dr && r->Dr_0 < k + 1 {
                    0
                } else {
                    g1.reg(r)
                } by {
                assert(before.reg(r) == if r is Dr && r->Dr_0 < k {
                    0
                } else {
                    g1.reg(r)
                });
            }
        }
        k += 1;
    }
    let ghost g2 = b.guest();
    let mut k: u32 = 0;
    while k < 8
        invariant
            k <= 8,
            b.placement() == old(b).placement(),
            old(b).canonical() ==> b.canonical(),
            forall|c: Caps| #[trigger] b.filter_ok(c) == old(b).filter_ok(c),
            b.guest() == (Guest { regs: b.guest().regs, ..g }),
            forall|j: int| 0 <= j < k ==> #[trigger] segment_reset(b.guest(), spec::segment_at(j)),
            forall|r: Reg| !segment_field(r) ==> #[trigger] b.guest().reg(r) == g2.reg(r),
        decreases 8 - k,
    {
        let ghost before = b.guest();
        let s = segment_at(k);
        reset_segment(b, s);
        proof {
            lemma_segment_at(k as int);
            assert forall|j: int| 0 <= j < k + 1 implies #[trigger] segment_reset(
                b.guest(),
                spec::segment_at(j),
            ) by {
                if j < k {
                    let t = spec::segment_at(j);
                    assert(segment_reset(before, t));
                    assert(b.guest().reg(Reg::Base(t)) == before.reg(Reg::Base(t)));
                    assert(b.guest().reg(Reg::Limit(t)) == before.reg(Reg::Limit(t)));
                    assert(b.guest().reg(Reg::Selector(t)) == before.reg(Reg::Selector(t)));
                    assert(b.guest().reg(Reg::Attributes(t)) == before.reg(Reg::Attributes(t)));
                }
            }
            assert forall|r: Reg| !segment_field(r) implies #[trigger] b.guest().reg(r) == g2.reg(
                r,
            ) by {
                assert(b.guest().reg(r) == before.reg(r));
            }
        }
        k += 1;
    }
    let ghost g3 = b.guest();
    proof {
        lemma_segments_reset(g3);
    }
    reset_misc(b);
    proof {
        assert forall|r: Reg| #[trigger] resettable(r) implies b.guest().reg(r) == reset_reg(r) by {
            assert(b.guest().reg(r) == if misc(r) {
                reset_reg(r)
            } else {
                g3.reg(r)
            });
            if !misc(r) {
                match r {
                    Reg::Base(s) | Reg::Limit(s) | Reg::Selector(s) | Reg::Attributes(s) => {
                        assert(segment_reset(g3, s));
                    },
                    _ => {
                        assert(g3.reg(r) == g2.reg(r));
                        assert(g2.reg(r) == g1.reg(r) || r is Dr);
                        assert(g1.reg(r) == g.reg(r) || r is Gpr);
                    },
                }
            }
        }
        assert(g3.reg(Reg::Cr0) == g2.reg(Reg::Cr0) && g2.reg(Reg::Cr0) == g1.reg(Reg::Cr0));
        assert(g1.reg(Reg::Cr0) == g.reg(Reg::Cr0));
        assert(g3.reg(Reg::Cr4) == g2.reg(Reg::Cr4) && g2.reg(Reg::Cr4) == g1.reg(Reg::Cr4));
        assert(g1.reg(Reg::Cr4) == g.reg(Reg::Cr4));
        assert(b.guest().reg(Reg::Cr0) == g3.reg(Reg::Cr0));
        assert(b.guest().reg(Reg::Cr4) == g3.reg(Reg::Cr4));
    }
}

/// The record of VP `i` of partition `p`, a new VP, whose nested tables' root is at physical
/// address `nested_root`, which hv's CPUs can load, by its token, which the record keeps, with
/// the children's filter (`Blocks::filter`), and the VP tag that CreateVp gives the VP
/// (`tags::child_vp_tag`): its own if hv's processors give each child VP one (`own`), which no other
/// VP of the partition takes as its own (`tags::proofs::lemma_child_apart`), and the children's
/// shared one otherwise; its control block in the frame at physical address `region`, from
/// `child_block`, in the reset state, which DispatchVp can check (`idle`); no CPU whose
/// translations under the tag are current for it (`Record::last_cpu`), so that its first dispatch
/// on each CPU flushes the tag there; its run page `run_page`; and its XSAVE area and CPUID table
/// at physical addresses `xsave` and `cpuid`, which `xsave_perm` and `cpuid_perm` reach: the area
/// in its reset state for x87 and SSE, and the table empty; in a stage B partition if it holds an
/// APIC side, `side`.
///
/// # Safety
///
/// `region` is a frame that the caller just took from hv's pool for the block.
#[allow(clippy::too_many_arguments, reason = "each record's frame and permission, and the stage")]
pub unsafe fn build<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    region: u64,
    nested_root: (u64, Tracked<NestedRoot>),
    own: bool,
    p: u16,
    i: u32,
    run_page: [u64; 2],
    xsave: u64,
    xsave_perm: Tracked<PointsTo<XsaveArea>>,
    cpuid: u64,
    cpuid_perm: Tracked<PointsTo<CpuidTable>>,
    side: Option<Local>,
) -> (r: Record<B>)
    requires
        nested_root.0 % 4096 == 0,
        nested_root.0 >> M::caps().phys_width == 0,
        nested_root.1@.vp() == (VpRef { partition: p as nat, index: i as nat }),
        nested_root.1@.root() == nested_root.0,
        i < MAX_VPS,
        xsave_perm@.ptr() == M::page::<XsaveArea>(xsave as nat),
        xsave_perm@.is_uninit(),
        cpuid_perm@.ptr() == M::page::<CpuidTable>(cpuid as nat),
        cpuid_perm@.is_uninit(),
    ensures
        r.idle(M::caps()),
        r.areas::<M>(),
        r.block.guest().vp_tag == spec_child_vp_tag(own, p as nat, i as nat),
        filtered::<B, M>(r.block.guest().filter),
        r.rooted(VpRef { partition: p as nat, index: i as nat }),
        forall|j: nat| j != i ==> #[trigger] spec_own_vp_tag(p as nat, j) != r.block.guest().vp_tag,
        r.last_cpu is None,
        r.run_page == run_page,
        r.limits == RESET_LIMITS,
        xstate_ok(r),
        features_hosted(r),
        agrees(reset_vp(run_page), RESET_FEATURES, r),
        table_ok(Map::empty(), r),
        real_mode(r.block.guest(), child_fixed(B::spec_fixed())),
        r.apic == (side is Some),
        r.side == side,
{
    let Tracked(mut xsave_perm) = xsave_perm;
    ptr_mut_write(
        M::exec_page::<XsaveArea>(xsave),
        Tracked(&mut xsave_perm),
        reset_area(RESET_FEATURES),
    );
    let Tracked(mut cpuid_perm) = cpuid_perm;
    let none = CpuidEntry { leaf: 0, subleaf: 0, significant: false, result: [0;4] };
    ptr_mut_write(
        M::exec_page::<CpuidTable>(cpuid),
        Tracked(&mut cpuid_perm),
        [none;CPUID_ENTRIES],
    );
    // SAFETY: the caller took `region` from hv's pool for the block.
    let mut block = unsafe { child_block::<B, M>(region, nested_root.0, child_vp_tag(own, p, i)) };
    let ghost made = block;
    reset(&mut block);
    // CreateVp resets IA32_DEBUGCTL too, which INIT keeps (hv-virt's `real_mode`): a child's runs
    // start with it clear, as DispatchVp's check needs (`record::spec::determined`).
    block.set_reg(Reg::DebugCtl, 0);
    let apic = side.is_some();
    let mut r = Record::new(
        block,
        nested_root.1,
        run_page,
        xsave,
        Tracked(xsave_perm),
        cpuid,
        Tracked(cpuid_perm),
        apic,
    );
    r.side = side;
    proof {
        proofs::lemma_built_ready(made, r.block, M::caps());
        lemma_child_apart(own, p as nat, i as nat);
        lemma_reset_record(r);
        lemma_reset_real_mode(r);
        lemma_agrees(reset_vp(run_page), RESET_FEATURES, r);
        lemma_table_empty(r);
        let h = host_cpuid((0xd, 0)).0 as u32 as u64;
        assert(area_size(RESET_FEATURES) == 576) by (compute_only);
        assert(3u64 & 2 != 0 && 3u64 & 3 == 3 && 3u64 & !((h & 0x2e7u64) | 3) == 0) by (bit_vector);
        lemma_reset_valid(RESET_FEATURES, area(r));
        assert(xcr0_ok(1, 3)) by (compute);
    }
    r
}

/// The value of register `n`, which v0 knows and isn't the TSC, of VP `vp`, whose record is `rec`
/// and whose XSAVE components are `features`: its value in the view, or its reset value if the
/// view doesn't hold it. A stage B VP's IA32_TSC_DEADLINE is its APIC side's, not its record's. A
/// stage B VP's PIC origin reads as the record marks its delivery to redo (`origin_of`).
pub fn get<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &Record<B>,
    features: u64,
    n: u32,
    Ghost(vp): Ghost<Vp>,
) -> (value: u128)
    requires
        agrees(vp, features, *rec),
        rec.areas::<M>(),
        known_register(n as nat) || n == name::PENDING_INTERRUPTION_ORIGIN.0 && rec.apic,
        n != TSC,
        !(rec.apic && n == name::TSC_DEADLINE.0),
    ensures
        value as int == if vp.regs.contains_key(n as nat) {
            vp.regs[n as nat]
        } else {
            abi::reset_value(n as nat)
        },
{
    let _ = features;
    proof {
        lemma_agrees(vp, features, *rec);
    }
    if n == name::PENDING_INTERRUPTION_ORIGIN.0 {
        return origin_of(rec);
    }
    read::<B, M>(rec, n)
}

/// The PIC origin of record `rec`'s pending interruption (`spec::origin`): 1 for a stage B VP
/// whose delivery to redo is an external interrupt from vector 16 that the record marks the PIC's,
/// as the run tests it (`child::pic_of`), and 0 otherwise.
pub fn origin_of<B: ControlBlock>(rec: &Record<B>) -> (r: u128)
    ensures
        r as int == origin(*rec),
{
    proof {
        lemma_origin_pic(*rec);
    }
    match rec.redo {
        Some(Injection::Interrupt { vector }) if rec.apic && rec.redo_pic && vector >= 16 => 1,
        _ => 0,
    }
}

/// Marks the delivery to redo of record `rec` the PIC's if `value` is 1, and the vLAPIC's
/// otherwise, as a write of the PIC origin does (`Record::redo_pic`). The origin then reads 1 only
/// over an external interrupt from vector 16 (`spec::origin`).
fn write_origin<B: ControlBlock>(rec: &mut Record<B>, value: u128)
    ensures
        *final(rec) == (Record { redo_pic: value == 1, ..*old(rec) }),
{
    rec.redo_pic = value == 1;
}

/// Sets register `n`, which v0 knows and isn't the TSC, or a stage B VP's PIC origin, of VP `vp`,
/// whose record is `rec` and whose XSAVE components are `features`, to `value`, which it may hold.
/// The record stays one that any CPU may load. A write of a stage B VP's pending interruption
/// clears its PIC origin (hv-partition's `ports::spec::set_regs`), and a write of the origin
/// marks only an external interrupt from vector 16 the PIC's (`ports::spec::marked`). A write of a
/// register that v0 knows may change the VP's paging state without the invalidation that the
/// guest's own change would bring, so it leaves no CPU whose translations under the VP's tag are
/// current for it (`Record::last_cpu`), which the VP's next dispatch then flushes; the origin, hv's
/// own register, is no paging state.
pub fn set<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &mut Record<B>,
    features: u64,
    n: u32,
    value: u128,
    Ghost(vp): Ghost<Vp>,
)
    requires
        agrees(vp, features, *old(rec)),
        stage_b(vp) == old(rec).apic,
        old(rec).idle(M::caps()),
        old(rec).areas::<M>(),
        features_ok(vp.cpuid, features),
        known_register(n as nat) || n == name::PENDING_INTERRUPTION_ORIGIN.0 && old(rec).apic,
        n != TSC,
        value_valid(vp.cpuid, n as nat, value as int),
    ensures
        final(rec).idle(M::caps()),
        final(rec).areas::<M>(),
        final(rec).limits == old(rec).limits,
        final(rec).apic == old(rec).apic,
        final(rec).side == old(rec).side,
        final(rec).runs_as(*old(rec)),
        known_register(n as nat) ==> final(rec).last_cpu is None,
        agrees(
            Vp {
                regs: if known_register(n as nat) {
                    set_regs(vp, n as nat, value as int)
                } else {
                    vp.regs.insert(n as nat, marked(vp.regs, value as int))
                },
                ..vp
            },
            features,
            *final(rec),
        ),
        table_ok(vp.cpuid, *old(rec)) ==> table_ok(vp.cpuid, *final(rec)),
        final(rec).table() == old(rec).table(),
        xstate_ok(*old(rec)) && old(rec).limits.features == features ==> xstate_ok(*final(rec)),
{
    let _ = features;
    let ghost before = *rec;
    proof {
        lemma_agrees(vp, features, before);
    }
    if n == name::PENDING_INTERRUPTION_ORIGIN.0 {
        write_origin(rec, value);
        proof {
            assert(!known_register(n as nat));
            lemma_origin_set(before, *rec, features, vp.regs, value as int);
            lemma_agrees(
                Vp { regs: vp.regs.insert(n as nat, marked(vp.regs, value as int)), ..vp },
                features,
                *rec,
            );
            if table_ok(vp.cpuid, before) {
                lemma_table_kept(vp.cpuid, before, *rec);
            }
        }
        return;
    }
    proof {
        lemma_features_ok(vp.cpuid, features);
        lemma_valid_fits(vp.cpuid, n as nat, value as int);
        if loc(n as nat) == Loc::Xcr0 {
            // XFEM: the value is one that hv-spec's `registers::xcr0_valid` takes.
            lemma_loc(n as nat);
            reveal(abi::register_value_valid);
            lemma_features_within(vp.cpuid);
            lemma_xcr0_ok(value as u64, features);
        }
    }
    write::<B, M>(rec, n, value);
    let ghost mid = *rec;
    rec.last_cpu = None;
    proof {
        lemma_kept_idle(before, mid, M::caps());
        lemma_set(before, mid, *rec, features, vp.regs, n as nat, value as int);
        lemma_agrees(Vp { regs: set_regs(vp, n as nat, value as int), ..vp }, features, *rec);
        if table_ok(vp.cpuid, before) {
            lemma_table_kept(vp.cpuid, before, *rec);
        }
    }
}

/// Makes VP `vp`, whose record is `rec` and whose XSAVE components are `features`, active, as
/// writing its internal activity state does. The record stays one that any CPU may load, with no
/// CPU whose translations under the VP's tag are current for it (`Record::last_cpu`), as `set`
/// leaves it.
pub fn activate<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &mut Record<B>,
    features: u64,
    Ghost(vp): Ghost<Vp>,
)
    requires
        agrees(vp, features, *old(rec)),
        old(rec).idle(M::caps()),
        old(rec).areas::<M>(),
    ensures
        final(rec).idle(M::caps()),
        final(rec).areas::<M>(),
        final(rec).limits == old(rec).limits,
        final(rec).apic == old(rec).apic,
        final(rec).side == old(rec).side,
        final(rec).runs_as(*old(rec)),
        final(rec).last_cpu is None,
        agrees(Vp { activity: hv_spec::state::Activity::Active, ..vp }, features, *final(rec)),
        table_ok(vp.cpuid, *old(rec)) ==> table_ok(vp.cpuid, *final(rec)),
        final(rec).table() == old(rec).table(),
        xstate_ok(*old(rec)) ==> xstate_ok(*final(rec)),
{
    let _ = features;
    proof {
        lemma_agrees(vp, features, *rec);
    }
    rec.block.set_activity(Activity::Active);
    rec.last_cpu = None;
    proof {
        lemma_kept(old(rec).block, rec.block, M::caps());
        lemma_agrees(Vp { activity: hv_spec::state::Activity::Active, ..vp }, features, *rec);
        lemma_activated(*old(rec), *rec, features, vp.regs);
        if table_ok(vp.cpuid, *old(rec)) {
            lemma_table_kept(vp.cpuid, *old(rec), *rec);
        }
    }
}

} // verus!
