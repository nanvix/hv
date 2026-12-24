// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::hypercall::{PAGE_SIZE, Status, status};
use hv_abi_verus::vp::WakeSet;
use hv_hypercall::handler::spec::model as call_model;
use hv_hypercall::handler::{Hold, VpCallResult};
use hv_hypercall::vmcall::spec::simple_outcome;
use hv_spec::abi::apic::{bit, proofs::lemma_word, word};
use hv_spec::abi::decode::Inputs;
use hv_spec::abi::decode::event::virtual_interrupt;
use hv_spec::abi::encode::proofs::lemma_le_u32_bytes;
use hv_spec::abi::encode::{dwords, le_bytes, wake_set};
use hv_spec::abi::explain::vp_explains;
use hv_spec::env::proofs::lemma_pool_moves_refl;
use hv_spec::env::runs_settle;
use hv_spec::hypercall::interrupt::proofs::flags;
use hv_spec::hypercall::interrupt::scan::spec::{execution, wakes};
use hv_spec::hypercall::{
    Hypercall, InterruptRequest, Output, explains, returned, root_caller, valid,
};
use hv_spec::prim::{CpuId, PartitionId, VpIndex};
use hv_spec::state::State;
use hv_spec::system::lock::guarded_alike;
use vstd::prelude::*;

use super::spec::{asserted, asserted_ran, call_holds};
use crate::partition::vp::interrupt::spec::setup_completed;
use crate::ports::interrupt::Request;
use crate::ports::interrupt::finalized::{self, Scanned};
use crate::ports::interrupt::spec::bits;
use crate::ports::vps::MAX_VPS;

verus! {

proof fn lemma_byte_equal(a: u8, b: u8)
    requires
        forall|k: nat| k < 8 ==> #[trigger] bit(a as u32, k) == bit(b as u32, k),
    ensures
        a == b,
{
    assert(bit(a as u32, 0) == bit(b as u32, 0));
    assert(bit(a as u32, 1) == bit(b as u32, 1));
    assert(bit(a as u32, 2) == bit(b as u32, 2));
    assert(bit(a as u32, 3) == bit(b as u32, 3));
    assert(bit(a as u32, 4) == bit(b as u32, 4));
    assert(bit(a as u32, 5) == bit(b as u32, 5));
    assert(bit(a as u32, 6) == bit(b as u32, 6));
    assert(bit(a as u32, 7) == bit(b as u32, 7));
    assert(a == b) by (bit_vector)
        requires
            (a as u32 & (1u32 << 0u32) != 0) == (b as u32 & (1u32 << 0u32) != 0),
            (a as u32 & (1u32 << 1u32) != 0) == (b as u32 & (1u32 << 1u32) != 0),
            (a as u32 & (1u32 << 2u32) != 0) == (b as u32 & (1u32 << 2u32) != 0),
            (a as u32 & (1u32 << 3u32) != 0) == (b as u32 & (1u32 << 3u32) != 0),
            (a as u32 & (1u32 << 4u32) != 0) == (b as u32 & (1u32 << 4u32) != 0),
            (a as u32 & (1u32 << 5u32) != 0) == (b as u32 & (1u32 << 5u32) != 0),
            (a as u32 & (1u32 << 6u32) != 0) == (b as u32 & (1u32 << 6u32) != 0),
            (a as u32 & (1u32 << 7u32) != 0) == (b as u32 & (1u32 << 7u32) != 0),
    ;
}

/// Byte `j` of model dword `n` names the same eight VP indices as delivery byte `4*n + j`.
proof fn lemma_word_byte(w: WakeSet, n: nat, j: nat)
    requires
        n < 8,
        j < 4,
    ensures
        (word(bits(w), n, 32) >> ((8 * j) as u32)) as u8 == w.0@[(4 * n + j) as int],
{
    let d = word(bits(w), n, 32);
    let shift = (8 * j) as u32;
    let a = (d >> shift) as u8;
    let b = w.0@[(4 * n + j) as int];
    lemma_word(bits(w), n, 32);
    assert forall|k: nat| k < 8 implies #[trigger] bit(a as u32, k) == bit(b as u32, k) by {
        let i = 32 * n + 8 * j + k;
        let pos = (8 * j + k) as u32;
        let z = k as u32;
        assert(i / 8 == 4 * n + j && i % 8 == k);
        assert(bit(d, (8 * j + k) as nat) == bits(w)[i as int]);
        assert((a as u32 & (1u32 << z) != 0) == (d & (1u32 << pos) != 0)) by (bit_vector)
            requires
                a == (d >> shift) as u8,
                shift <= 24,
                z < 8,
                pos == shift + z,
        ;
        assert((b as u32 & (1u32 << z) != 0) == ((b >> (z as u64)) & 1 == 1)) by (bit_vector)
            requires
                z < 8,
        ;
    }
    lemma_byte_equal(a, b);
}

/// `dwords` appends four little-endian bytes per model word, in order.
proof fn lemma_prefix(w: WakeSet, n: nat)
    requires
        n <= 8,
    ensures
        dwords(Seq::new(8, |j: int| word(bits(w), j as nat, 32)).take(n as int)) == w.0@.take(
            (4 * n) as int,
        ),
    decreases n,
{
    let words = Seq::new(8, |j: int| word(bits(w), j as nat, 32));
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_prefix(w, k);
        lemma_word_byte(w, k, 0);
        lemma_word_byte(w, k, 1);
        lemma_word_byte(w, k, 2);
        lemma_word_byte(w, k, 3);
        let d = words[k as int];
        lemma_le_u32_bytes(d);
        assert(words.take(n as int).last() == d);
        assert(words.take(n as int).drop_last() =~= words.take(k as int));
        assert(dwords(words.take(n as int)) == dwords(words.take(k as int)) + le_bytes(
            d as nat,
            4,
        ));
        let off = (4 * k) as int;
        assert(d >> 0u32 == d) by (bit_vector);
        let last = seq![w.0@[off], w.0@[off + 1], w.0@[off + 2], w.0@[off + 3]];
        assert(last == le_bytes(d as nat, 4));
        assert(w.0@.take((4 * n) as int) =~= w.0@.take(off) + last);
    } else {
        assert(w.0@.take(0) =~= Seq::<u8>::empty());
    }
}

pub(super) proof fn lemma_written(w: WakeSet, before: Seq<u8>, after: Seq<u8>)
    requires
        before.len() == after.len(),
        32 <= after.len(),
        forall|j: int| 0 <= j < 32 ==> #[trigger] after[j] == w.0@[j],
        forall|j: int| 32 <= j < after.len() ==> #[trigger] after[j] == before[j],
    ensures
        after == w.0@ + before.skip(32),
        forall|vps: Set<VpIndex>|
            bits(w) == flags(vps, MAX_VPS as nat) ==> after.take(32) == #[trigger] wake_set(vps),
{
    let words = Seq::new(8, |j: int| word(bits(w), j as nat, 32));
    lemma_prefix(w, 8);
    assert(words.take(8) =~= words);
    assert(w.0@.take(32) =~= w.0@);
    assert(after =~= w.0@ + before.skip(32));
    assert(after.take(32) =~= w.0@);
}

/// The VP port's holds `holds`, as hv-hypercall's (`call_holds`), are hv-spec's as the port's are.
pub(super) proof fn lemma_call_holds(holds: Map<VpIndex, finalized::Hold>)
    ensures
        call_model(call_holds(holds)) == finalized::model(holds),
{
    assert(call_model(call_holds(holds)) =~= finalized::model(holds));
}

/// AssertVirtualInterrupt (0303h) from CPU `cpu`, with input page `input`, which the table refused
/// with status `st` (`Start::Refused`), as `started` has it: an input page that doesn't decode, or a
/// call that isn't valid in `pre`, for the reason that `st` gives. It ran in one hypercall step, from
/// `pre`, which it left as it was, and it wrote nothing (`asserted_ran`).
pub(super) proof fn lemma_refused(
    pre: State,
    cpu: CpuId,
    input: Seq<u8>,
    output: Seq<u8>,
    st: Status,
)
    requires
        match virtual_interrupt(input) {
            None => st == status::INVALID_PARAMETER,
            Some((p, q)) => !valid(pre, q.call(p)) && vp_explains(pre, q.call(p), st.0 as nat),
        },
    ensures
        asserted_ran(
            cpu,
            input,
            output,
            (
                st,
                0usize,
                Ghost(pre),
                Ghost(Output::None),
                Ghost(pre),
                Ghost(pre),
                Ghost(Map::<VpIndex, Hold>::empty()),
            ),
        ),
{
    reveal(asserted_ran);
    reveal(explains);
    lemma_pool_moves_refl(pre);
    let hc = asserted(input);
    assert(Map::<VpIndex, Hold>::empty().dom() =~= Set::empty());
    assert forall|i: Inputs| #[trigger]
        hv_hypercall::call::spec::simple_wrote(pre, i, hc, st, Output::None, output, 0) by {
        if hc is Malformed {
            assert(output.take(0) =~= Seq::<u8>::empty());
        }
    }
}

/// AssertVirtualInterrupt (0303h) from CPU `cpu`, with input page `input`, which decodes to request
/// `q` to child `p`, which is in setup, delivered as the single-state call (`Start::Setup`): from
/// `pre` to `post`, with output `answer`, whose wake set it wrote to the start of `output`. It ran in
/// one hypercall step, with no holds (`asserted_ran`).
pub(super) proof fn lemma_setup(
    pre: State,
    post: State,
    answer: Output,
    cpu: CpuId,
    input: Seq<u8>,
    output: Seq<u8>,
    written: usize,
    p: PartitionId,
    q: InterruptRequest,
)
    requires
        virtual_interrupt(input) == Some((p, q)),
        setup_completed(pre, p, q, post, answer),
        written == 32,
        output.len() == PAGE_SIZE,
        output.take(32) == wake_set(answer->wake),
    ensures
        asserted_ran(
            cpu,
            input,
            output,
            (
                status::SUCCESS,
                written,
                Ghost(post),
                Ghost(answer),
                Ghost(pre),
                Ghost(post),
                Ghost(Map::<VpIndex, Hold>::empty()),
            ),
        ),
{
    reveal(asserted_ran);
    lemma_pool_moves_refl(post);
    assert(Map::<VpIndex, Hold>::empty().dom() =~= Set::empty());
}

/// AssertVirtualInterrupt (0303h) from CPU `cpu`, with input page `input`, which decodes to request
/// `q` to child `p`, which is finalized, ran as the VP port's scan `s` did, with outcome `out`
/// (`Partitions::scanned_interrupt`): if `cpu` runs the root at CPL 0 in `pre`, for a VMCALL of any
/// length, hv-spec's execution of the call from `pre` with the scan's holds, to the root's return
/// from `end`, from where other CPUs' runs reach the root's return from `post`, the state that hv
/// holds after it, which is alike `pre` in what the table's lock guards (`walk::lemma_finalized`).
/// It wrote the scan's wake set to the start of `output`.
/// So it ran as hv-spec's finalized call, with the scan's holds (`asserted_ran`).
pub(super) proof fn lemma_scanned(
    pre: State,
    end: State,
    post: State,
    cpu: CpuId,
    p: PartitionId,
    q: Request,
    s: Scanned,
    input: Seq<u8>,
    output: Seq<u8>,
)
    requires
        virtual_interrupt(input) == Some((p, q@)),
        guarded_alike(pre, post),
        root_caller(pre, cpu) ==> forall|len: nat|
            #![trigger returned(end, cpu, q@.outcome(finalized::model(s.holds), s.took), len)]
            {
                let outcome = q@.outcome(finalized::model(s.holds), s.took);
                let mid = returned(end, cpu, outcome, len);
                &&& execution(
                    pre,
                    mid,
                    cpu,
                    Hypercall::Simple { call: q@.call(p) },
                    outcome,
                    len,
                    finalized::model(s.holds),
                )
                &&& runs_settle(mid, returned(post, cpu, outcome, len), cpu)
            },
        output.len() == PAGE_SIZE,
        output.take(32) == wake_set(wakes(finalized::model(s.holds), s.took)),
    ensures
        ({
            let h = finalized::model(s.holds);
            let answer = Output::Interrupts {
                took: s.took,
                wake: wakes(h, s.took),
                empty_destination: q@.empty_destination(h),
            };
            asserted_ran(
                cpu,
                input,
                output,
                (
                    status::SUCCESS,
                    32usize,
                    Ghost(post),
                    Ghost(answer),
                    Ghost(pre),
                    Ghost(end),
                    Ghost(call_holds(s.holds)),
                ),
            )
        }),
{
    reveal(asserted_ran);
    let h = finalized::model(s.holds);
    let answer = Output::Interrupts {
        took: s.took,
        wake: wakes(h, s.took),
        empty_destination: q@.empty_destination(h),
    };
    lemma_call_holds(s.holds);
    assert(simple_outcome(status::SUCCESS, answer) == q@.outcome(h, s.took));
}

} // verus!
