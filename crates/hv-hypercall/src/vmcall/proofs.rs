// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that make one execution of the root's VMCALL a step of hv-spec's system.

use vstd::arithmetic::div_mod::{
    lemma_div_denominator, lemma_div_multiples_vanish_fancy, lemma_mod_breakdown, lemma_mod_mod,
};
use vstd::arithmetic::power2::{lemma_pow2_adds, lemma_pow2_pos, lemma2_to64, pow2};
use vstd::prelude::*;

use hv_abi_verus::register::register_name;
use hv_spec::abi::{self, reg};
use hv_spec::env::pool_moves;
use hv_spec::hypercall::proofs::lemma_returned_pool_moves;
use hv_spec::hypercall::{Hypercall, Outcome, Status, cpl, effect, hypercall, returned};
use hv_spec::prim::{CpuId, ROOT, Regs, VpRef};
use hv_spec::state::State;

use super::Return;
use super::spec::{applied, encodes, ran};

verus! {

/// What the dispatcher did is hv-spec's hypercall step once hv returns to the root past the VMCALL
/// of `len` bytes, from a CPU that runs its root VP at CPL 0, followed by the pool moves of the
/// components: T7's shape (`hv_spec::theorems::t7_hypercall_correctness`).
pub proof fn lemma_hypercall(
    pre: State,
    mid: State,
    post: State,
    cpu: CpuId,
    hc: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        ran(pre, mid, hc, outcome),
        pool_moves(mid, post),
        pre.cpus.contains_key(cpu),
        pre.cpus[cpu].mode is Root,
        cpl(pre.vp(VpRef { partition: ROOT, index: cpu }).regs) == 0,
    ensures
        hypercall(pre, returned(mid, cpu, outcome, len), cpu, hc, outcome, len),
        pool_moves(returned(mid, cpu, outcome, len), returned(post, cpu, outcome, len)),
{
    if let Hypercall::Simple { call } = hc {
        if outcome.status == Some(Status::Success) {
            assert(effect(pre, 0, call, outcome.out[0], 0) == effect(
                pre,
                cpu,
                call,
                outcome.out[0],
                len,
            ));
        }
    }
    lemma_returned_pool_moves(mid, post, cpu, outcome, len);
}

/// The root's CPL, which hv-spec reads from SS's attributes in the TLFS segment format at bit 112
/// of SS's value, is 0 exactly when the attributes `ss_attributes` that the root exit loop hands
/// to `handle` have DPL 0: `handle` returns #UD exactly when `lemma_hypercall`'s CPL condition fails.
pub proof fn lemma_cpl(regs: Regs, ss_attributes: u16)
    requires
        regs.contains_key(reg(register_name::SS)),
        abi::field(regs[reg(register_name::SS)] as nat, 112, 0x1_0000) == ss_attributes as nat,
    ensures
        (cpl(regs) == 0) == ((ss_attributes >> 5u16) & 3 == 0),
{
    reveal(cpl);
    let x = regs[reg(register_name::SS)] as nat;
    lemma2_to64();
    lemma_pow2_adds(112, 5);
    lemma_pow2_pos(112);
    let y = x / pow2(112);
    lemma_div_denominator(x as int, pow2(112) as int, 32);
    let k = y / 32;
    lemma_mod_breakdown(y as int, 32, 2048);
    lemma_div_multiples_vanish_fancy(k as int % 2048, y as int % 32, 32);
    lemma_mod_mod(k as int, 4, 512);
    assert(((ss_attributes >> 5u16) & 3) as nat == ss_attributes as nat / 32 % 4) by {
        assert((ss_attributes >> 5u16) & 3 == (ss_attributes / 32) % 4) by (bit_vector);
    }
}

/// Applying `ret` to the root's registers, whose RCX is the VMCALL's control word, past the VMCALL
/// of `len` bytes, is hv-spec's return from the VMCALL.
pub proof fn lemma_return(regs: Regs, rcx: u64, ret: Return, outcome: Outcome, len: nat)
    requires
        regs.contains_key(reg(register_name::RCX)),
        regs[reg(register_name::RCX)] == rcx,
        encodes(ret, rcx, outcome),
    ensures
        applied(regs, ret, len) == abi::vmcall_return(regs, outcome, len),
{
}

} // verus!
