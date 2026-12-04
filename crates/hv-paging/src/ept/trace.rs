// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a processor caches while hv changes an EPT, change after change (T4's O1).
//!
//! A processor may fill its caches and evict from them at any time, while hv changes an EPT's
//! tables, one memory after another, and it may switch from one partition's guest to another
//! meanwhile. A trace of its caches says, for each step, which memory was current then: a fill
//! reads physical memory as it was then, which holds that memory and reads the tables that hv had
//! dropped as not present; an eviction only removes mappings (`trace`, `trace_step`). `tlb_ok`
//! holds of the trace's last cache at hv's last memory, once `dead2` takes the tables that hv's
//! changes drop (`lemma_trace`): `lemma_steps` between steps, and `lemma_fill` or `lemma_evict` for
//! each one.

use vstd::prelude::*;

use hv_hwspec::addr::PhysMem;
use hv_hwspec::ept::{EptCaps, eptrta};
use hv_hwspec::tlb::{TlbContext, TlbState, tlb_evicts, tlb_fill};

use super::Ept;
use super::cache::{
    dead_ok, dropped, eptp_ok, lemma_evict, lemma_fill, lemma_steps, lemma_walks, tlb_ok, walks_ok,
};
use crate::table::spec::{agrees, disciplined};

verus! {

/// The tables that `dead` holds, and those of `dead2` that hv's changes from memory `n` of history
/// `h` up to memory `k` drop: the tables that read as not present while memory `k` is current,
/// when `dead2` takes every table that the changes drop.
pub open spec fn dead_at(
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    k: int,
    root: u64,
    dead: Set<u64>,
    dead2: Set<u64>,
) -> Set<u64> {
    dead + dead2.filter(|t: u64| exists|j: int| n <= j < k && #[trigger] dropped(h, j, root, t))
}

/// The memory current after the first `j` steps of a trace whose `i`th step happens while memory
/// `at(i)` is current: `n` before any.
pub open spec fn trace_at(at: spec_fn(int) -> int, n: int, j: int) -> int {
    if j == 0 {
        n
    } else {
        at(j - 1)
    }
}

/// Step `j` of a trace of a processor's caches, while memory `at(j)` is current and the processor
/// runs in context `ctx(j)`: a fill that reads physical memory as it is then, `pm(j)`, or
/// evictions.
pub open spec fn trace_step(
    tlbs: spec_fn(int) -> TlbState,
    at: spec_fn(int) -> int,
    pm: spec_fn(int) -> PhysMem,
    caps: EptCaps,
    ctx: spec_fn(int) -> TlbContext,
    j: int,
) -> bool {
    tlb_fill(pm(j), caps, ctx(j), tlbs(j), tlbs(j + 1)) || tlb_evicts(tlbs(j), tlbs(j + 1))
}

/// A trace of a processor's caches, `tlbs(0)` to `tlbs(len)`, while hv changes an EPT from memory
/// `n` to memory `n2`: step `j` happens while memory `at(j)` is current, never going back, in
/// context `ctx(j)`, which changes when the processor switches partitions, and with physical
/// memory `pm(j)`, which hv's changes to other tables and hardware's writes change too
/// (`trace_step`).
pub open spec fn trace(
    tlbs: spec_fn(int) -> TlbState,
    at: spec_fn(int) -> int,
    len: int,
    n: int,
    n2: int,
    pm: spec_fn(int) -> PhysMem,
    caps: EptCaps,
    ctx: spec_fn(int) -> TlbContext,
) -> bool {
    &&& 0 <= len
    &&& n <= n2
    &&& forall|j: int| 0 <= j < len ==> n <= #[trigger] at(j) <= n2
    &&& forall|i: int, j: int| #![trigger at(i), at(j)] 0 <= i <= j < len ==> at(i) <= at(j)
    &&& forall|j: int| 0 <= j < len ==> #[trigger] trace_step(tlbs, at, pm, caps, ctx, j)
}

/// A trace splits at any of its steps, `f`: its first `f` steps are a trace up to the memory
/// current after them, and the others, from `f` on, a trace from there. A processor that flushes
/// the EPT's mappings at step `f` holds none of them after it, so what it caches later comes from
/// the second trace alone.
pub proof fn lemma_trace_split(
    tlbs: spec_fn(int) -> TlbState,
    at: spec_fn(int) -> int,
    len: int,
    n: int,
    n2: int,
    pm: spec_fn(int) -> PhysMem,
    caps: EptCaps,
    ctx: spec_fn(int) -> TlbContext,
    f: int,
)
    requires
        trace(tlbs, at, len, n, n2, pm, caps, ctx),
        0 <= f <= len,
    ensures
        n <= trace_at(at, n, f) <= n2,
        trace(tlbs, at, f, n, trace_at(at, n, f), pm, caps, ctx),
        trace(
            |j: int| tlbs(j + f),
            |j: int| at(j + f),
            len - f,
            trace_at(at, n, f),
            n2,
            |j: int| pm(j + f),
            caps,
            |j: int| ctx(j + f),
        ),
{
    let m = trace_at(at, n, f);
    if f > 0 {
        assert(n <= at(f - 1) <= n2);
    }
    assert forall|j: int| 0 <= j < f implies n <= #[trigger] at(j) <= m by {
        assert(at(j) <= at(f - 1));
    }
    let tlbs2 = |j: int| tlbs(j + f);
    let at2 = |j: int| at(j + f);
    let pm2 = |j: int| pm(j + f);
    let ctx2 = |j: int| ctx(j + f);
    assert forall|j: int| 0 <= j < len - f implies m <= #[trigger] at2(j) <= n2 by {
        assert(n <= at(j + f) <= n2);
        if f > 0 {
            assert(at(f - 1) <= at(j + f));
        }
    }
    assert forall|i: int, j: int| #![trigger at2(i), at2(j)] 0 <= i <= j < len - f implies at2(i)
        <= at2(j) by {
        assert(at(i + f) <= at(j + f));
    }
    assert forall|j: int| 0 <= j < len - f implies #[trigger] trace_step(
        tlbs2,
        at2,
        pm2,
        caps,
        ctx2,
        j,
    ) by {
        assert(trace_step(tlbs, at, pm, caps, ctx, j + f));
        assert(tlbs2(j + 1) == tlbs(j + f + 1));
    }
}

/// What a trace's caches keep, from `tlb_ok` at its first memory, `n`, to its last, `n2`: each
/// fill reads physical memory that holds the memory current then, and reads the tables that hv
/// dropped since `n` as not present. `pms(k)` is physical memory at some time while memory `k` is
/// current. hv's changes are disciplined from `s` on, and the processor's flush was at memory
/// `fi`, from `s` on. Each of the trace's contexts is this EPT's, or tags what it fills with
/// another EPTRTA.
pub proof fn lemma_trace(
    tlbs: spec_fn(int) -> TlbState,
    at: spec_fn(int) -> int,
    len: int,
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    n: int,
    n2: int,
    fi: int,
    dead: Set<u64>,
    dead2: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: spec_fn(int) -> PhysMem,
    pms: spec_fn(int) -> PhysMem,
    ctx: spec_fn(int) -> TlbContext,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        disciplined::<Ept>(h, s, eptrta(eptp), 4, max_leaf, max_phys),
        s <= fi <= n <= n2 < h.len(),
        tlb_ok(tlbs(0), h, n, fi, dead, caps, eptp),
        trace(tlbs, at, len, n, n2, pm, caps, ctx),
        forall|j: int|
            0 <= j < len ==> (#[trigger] ctx(j)).eptp == eptp || eptrta(ctx(j).eptp) != eptrta(
                eptp,
            ),
        forall|j: int|
            0 <= j < len ==> agrees(#[trigger] pm(j), h[at(j)]) && dead_ok(
                pm(j),
                dead_at(h, n, at(j), eptrta(eptp), dead, dead2),
            ),
        forall|k: int| n < k <= n2 ==> agrees(#[trigger] pms(k), h[k]),
        dead <= dead2,
        forall|k: int, t: u64|
            n <= k < n2 && #[trigger] dropped(h, k, eptrta(eptp), t) ==> dead2.contains(t),
    ensures
        tlb_ok(tlbs(len), h, n2, fi, dead2, caps, eptp),
{
    let root = eptrta(eptp);
    assert(0 <= s) by {
        reveal(disciplined);
    }
    lemma_trace_prefix(
        tlbs,
        at,
        len,
        h,
        s,
        n,
        n2,
        fi,
        dead,
        dead2,
        caps,
        eptp,
        max_leaf,
        max_phys,
        pm,
        pms,
        ctx,
        len,
    );
    let m = trace_at(at, n, len);
    let dm = dead_at(h, n, m, root, dead, dead2);
    assert(dm <= dead2);
    lemma_steps(tlbs(len), h, s, m, n2, fi, dm, dead2, caps, eptp, max_leaf, max_phys, pms);
}

/// What the first `j` steps of a trace leave: `tlb_ok` at the memory current after the last of
/// them, with the tables dropped since `n` dead.
proof fn lemma_trace_prefix(
    tlbs: spec_fn(int) -> TlbState,
    at: spec_fn(int) -> int,
    len: int,
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    n: int,
    n2: int,
    fi: int,
    dead: Set<u64>,
    dead2: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: spec_fn(int) -> PhysMem,
    pms: spec_fn(int) -> PhysMem,
    ctx: spec_fn(int) -> TlbContext,
    j: int,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        disciplined::<Ept>(h, s, eptrta(eptp), 4, max_leaf, max_phys),
        s <= fi <= n <= n2 < h.len(),
        tlb_ok(tlbs(0), h, n, fi, dead, caps, eptp),
        trace(tlbs, at, len, n, n2, pm, caps, ctx),
        forall|j: int|
            0 <= j < len ==> (#[trigger] ctx(j)).eptp == eptp || eptrta(ctx(j).eptp) != eptrta(
                eptp,
            ),
        forall|j: int|
            0 <= j < len ==> agrees(#[trigger] pm(j), h[at(j)]) && dead_ok(
                pm(j),
                dead_at(h, n, at(j), eptrta(eptp), dead, dead2),
            ),
        forall|k: int| n < k <= n2 ==> agrees(#[trigger] pms(k), h[k]),
        forall|k: int, t: u64|
            n <= k < n2 && #[trigger] dropped(h, k, eptrta(eptp), t) ==> dead2.contains(t),
        0 <= j <= len,
    ensures
        n <= trace_at(at, n, j) <= n2,
        tlb_ok(
            tlbs(j),
            h,
            trace_at(at, n, j),
            fi,
            dead_at(h, n, trace_at(at, n, j), eptrta(eptp), dead, dead2),
            caps,
            eptp,
        ),
    decreases j,
{
    let root = eptrta(eptp);
    assert(0 <= s) by {
        reveal(disciplined);
    }
    if j == 0 {
        // Nothing dropped yet: the cache's links are on a walk of memory n, or in dead.
        let d = dead_at(h, n, n, root, dead, dead2);
        assert(dead <= d);
        assert(tlb_ok(tlbs(0), h, n, fi, d, caps, eptp));
    } else {
        lemma_trace_prefix(
            tlbs,
            at,
            len,
            h,
            s,
            n,
            n2,
            fi,
            dead,
            dead2,
            caps,
            eptp,
            max_leaf,
            max_phys,
            pm,
            pms,
            ctx,
            j - 1,
        );
        let m0 = trace_at(at, n, j - 1);
        let m1 = at(j - 1);
        assert(n <= m1 <= n2);
        if j - 1 > 0 {
            assert(at(j - 2) <= at(j - 1));
        }
        assert(m0 <= m1);
        let d0 = dead_at(h, n, m0, root, dead, dead2);
        let d1 = dead_at(h, n, m1, root, dead, dead2);
        // hv's changes from memory m0 to memory m1, with the cache as the first j - 1 steps left
        // it.
        assert(d0 <= d1) by {
            assert forall|t: u64| #[trigger] d0.contains(t) implies d1.contains(t) by {
                if !dead.contains(t) {
                    let i = choose|i: int| n <= i < m0 && #[trigger] dropped(h, i, root, t);
                    assert(dropped(h, i, root, t));
                }
            }
        }
        assert forall|k: int, t: u64|
            m0 <= k < m1 && #[trigger] dropped(h, k, root, t) implies d1.contains(t) by {
            assert(dead2.contains(t));
            assert(n <= k < m1 && dropped(h, k, root, t));
        }
        lemma_steps(tlbs(j - 1), h, s, m0, m1, fi, d0, d1, caps, eptp, max_leaf, max_phys, pms);
        // Step j - 1, while memory m1 is current, in context ctx(j - 1), with physical memory
        // pm(j - 1).
        let i = j - 1;
        assert(trace_step(tlbs, at, pm, caps, ctx, i));
        assert(tlbs(i + 1) == tlbs(j));
        if tlb_fill(pm(i), caps, ctx(i), tlbs(i), tlbs(j)) {
            assert forall|k: int| fi <= k <= m1 implies #[trigger] walks_ok(
                h[k],
                eptp,
                max_leaf,
                max_phys,
            ) by {
                lemma_walks(h, s, eptp, max_leaf, max_phys, k);
            }
            lemma_fill(
                tlbs(i),
                tlbs(j),
                ctx(i),
                h,
                m1,
                fi,
                d1,
                caps,
                eptp,
                max_leaf,
                max_phys,
                pm(i),
            );
        } else {
            lemma_evict(tlbs(i), tlbs(j), h, m1, fi, d1, caps, eptp);
        }
    }
}

} // verus!
