// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that TranslateGva's walk gives hv-spec's `translate::walk` through the words that its
//! memo read.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::linear;
use hv_partition::partition::vp::spec::regs_of;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::decode::le_u64;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::xsave::{self, le_value};
use hv_spec::abi::{cpu_support, reg, reg_value};
use hv_spec::hypercall::translate;
use hv_spec::state::Vp;

use super::super::regs::spec::{area, holds};
use super::super::xsave::proofs::{lemma_area_end_grows, lemma_le_bytes_value};
use super::super::xsave::spec::pkru_of;
use super::*;

verus! {

/// The registers that the first `k + 1` pairs of `s` give are those of the first `k`, with pair
/// `k`'s.
pub(super) proof fn lemma_regs_of_step(s: Seq<(u32, u128)>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        regs_of(s.subrange(0, k + 1)) == regs_of(s.subrange(0, k)).insert(
            s[k].0 as nat,
            s[k].1 as int,
        ),
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));
}

/// The paging features that `Paging::new` computes from the CPU's CPUID words `widths`
/// (8000_0008h EAX), `extended` (8000_0001h EDX), and `basic` (01h EDX) are hv-spec's
/// `translate::features`.
pub(super) proof fn lemma_features(widths: u32, extended: u32, basic: u32, f: Features)
    requires
        hv_spec::abi::host_cpuid((0x8000_0008, 0)).0 == widths as nat,
        hv_spec::abi::host_cpuid((0x8000_0001, 0)).3 == extended as nat,
        hv_spec::abi::host_cpuid((1, 0)).3 == basic as nat,
        f.maxphyaddr == if (widths & 0xff) as u8 > 52 {
            52u8
        } else {
            (widths & 0xff) as u8
        },
        f.page_1g == (extended & 0x0400_0000 != 0),
        f.pse36 == (basic & 0x0002_0000 != 0),
    ensures
        f@ == translate::features(),
{
    let (w, e, b) = (widths as u64, extended as u64, basic as u64);
    assert(((widths & 0xff) as u8) as u64 == w & 0xff) by (bit_vector)
        requires
            w == widths as u64,
    ;
    assert((extended & 0x0400_0000 != 0) == (e & (1u64 << 26) != 0)) by (bit_vector)
        requires
            e == extended as u64,
    ;
    assert((basic & 0x0002_0000 != 0) == (b & (1u64 << 17) != 0)) by (bit_vector)
        requires
            b == basic as u64,
    ;
}

/// The registers that `VpRegs::of` takes from the record of VP `vp`, which holds the VP's
/// registers, with the dirty fields `dirty` in place, are those that hv-spec's walk takes from the
/// VP's registers with those fields in place.
pub(super) proof fn lemma_vp_regs<B: ControlBlock>(
    vp: Vp,
    rec: Record<B>,
    features: u64,
    pkru: u32,
    dirty: Seq<(u32, u128)>,
)
    requires
        holds(rec, features, vp.regs),
        pkru as u64 == translate::pkru(vp),
    ensures
        ({
            let r = vp.regs.union_prefer_right(regs_of(dirty));
            let v = spec::vp_regs(rec, pkru, dirty);
            &&& v.linear() == translate::linear_regs(r, translate::pkru(vp))
            &&& v.ss == translate::ss_attributes(r)
            &&& v.rflags == reg_value(r, reg(name::RFLAGS)) as u64
        }),
{
    let r = vp.regs.union_prefer_right(regs_of(dirty));
    assert forall|n: nat| known_register(n) && n != TSC implies #[trigger] reg_value(r, n)
        == spec::field(rec, dirty, n) by {}
    assert(known_register(name::CR0.0 as nat) && known_register(name::CR3.0 as nat));
    assert(known_register(name::CR4.0 as nat) && known_register(name::EFER.0 as nat));
    assert(known_register(name::SS.0 as nat) && known_register(name::RFLAGS.0 as nat));
}

/// The PKRU that the record of VP `vp` holds is hv-spec's: its bytes, past the XSAVE header, and
/// XSTATE_BV's byte with PKRU's bit, are bytes of the area's rest, which the record holds as the
/// VP's registers have them.
pub(super) proof fn lemma_pkru<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>)
    requires
        features == xsave::features(vp.cpuid),
        xsave::area_size(features) <= 4096,
        area(rec).len() == 4096,
        holds(rec, features, vp.regs),
    ensures
        pkru_of(features, area(rec)) as u64 == translate::pkru(vp),
{
    let src = area(rec);
    let e = features;
    let sse = le_u64(src, 512) & 2 != 0;
    let q = Seq::new(
        xsave::area_size(e),
        |k: int|
            if xsave::xmm_byte(k) || xsave::xcomp_byte(k) {
                0
            } else if k == 512 {
                src[k] & 0xfd
            } else if xsave::mxcsr_byte(k) && !sse {
                xsave::mxcsr_init(k)
            } else {
                src[k]
            },
    );
    assert(xsave::rest(e, src) == le_value(q));
    lemma_le_bytes_value(q);
    lemma_area_end_grows(e, 2, 576);
    let model = xsave::area(e, vp.regs);
    assert forall|k: int|
        k == 513 || (xsave::HEADER_END <= k < xsave::area_size(e)) implies #[trigger] model[k]
        == src[k] by {
        assert(q[k] == src[k]);
    }
    reveal(cpu_support);
    assert(0x2e7u64 & (1u64 << 9u64) != 0) by (bit_vector);
}

} // verus!
