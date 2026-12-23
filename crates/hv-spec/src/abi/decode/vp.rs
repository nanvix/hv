// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP calls' inputs (class 2), with the run-page inputs that `DISPATCH_VP` and the calls on a
//! VP's registers and state take: the register page's dirty fields, and the control page's
//! injection and window requests.
use vstd::prelude::*;

use hv_abi_verus::register::{
    RegisterName, pending_interruption as pending, register_name as name,
};
use hv_abi_verus::run_page::register_page as page;
use hv_abi_verus::vp::call_code::*;
use hv_abi_verus::vp::{GET_REGISTERS_MAX, SET_REGISTERS_MAX, VP_STATE_MAX_PAGES, state_type};

use super::*;
use crate::abi::apic;
use crate::abi::held;
use crate::abi::latched;
use crate::abi::registers::pending_external;
use crate::hypercall::vp::idle_child_vp;

verus! {

/// The form of VP call `code`, or `None` if no VP call has that code.
pub open spec fn form(code: nat) -> Option<Form> {
    if code == value(CREATE_VP) || code == value(SET_VP_REGISTERS) || code == value(SET_VP_STATE) {
        Some(Form::Simple { output: false })
    } else if code == value(GET_VP_REGISTERS) || code == value(GET_VP_STATE) {
        Some(Form::Simple { output: true })
    } else if code == value(DELETE_VP) || code == value(DISPATCH_VP) {
        Some(Form::Fast)
    } else {
        None
    }
}

/// `n` is a register name in `first..=first + extra`.
pub open spec fn in_names(n: nat, first: RegisterName, extra: nat) -> bool {
    first.0 <= n <= first.0 + extra
}

/// `n` is one of v0's register names.
pub open spec fn known_register(n: nat) -> bool {
    ||| n == name::INTERNAL_ACTIVITY_STATE.0
    ||| in_names(n, name::PENDING_INTERRUPTION, 3)
    ||| n == name::PENDING_DEBUG_EXCEPTION.0
    ||| in_names(n, name::RAX, 0x11)
    ||| in_names(n, name::XMM0, 15)
    ||| in_names(n, name::CR0, 5)
    ||| in_names(n, name::DR0, 5)
    ||| in_names(n, name::ES, 7)
    ||| in_names(n, name::IDTR, 1)
    ||| in_names(n, name::TSC, 2)
    ||| in_names(n, name::PAT, 7)
    ||| n == name::MTRR_DEF_TYPE.0
    ||| in_names(n, name::MTRR_PHYS_BASE0, 7)
    ||| in_names(n, name::MTRR_PHYS_MASK0, 7)
    ||| in_names(n, name::MTRR_FIX64K_00000, 10)
    ||| n == name::TSC_AUX.0
    ||| n == name::XSS.0
    ||| in_names(n, name::S_CET, 1)
    ||| n == name::INTERRUPT_SSP_TABLE_ADDR.0
    ||| n == name::TSC_DEADLINE.0
}

/// `n` names a register of VP `v` in state `s`: one of v0's (`known_register`); in a stage B
/// partition (`apic_partition`), IA32_APIC_BASE, `InitialApicId`, the pending interruption's PIC
/// origin, or the latched INIT and SIPI (`PENDING_INTERRUPTION_ORIGIN` and `LATCHED_INIT_SIPI`,
/// hv's own registers), and in any other, one of the two of the events that hv holds for the VP
/// (`held::names`, hv's own too); or, for a child, one of its synthetic MSRs' whose page hv keeps
/// (`vp::kept_register`), which the partition holds for all its VPs (docs/abi.md, "The hypercall
/// page's registers").
pub open spec fn vp_register(s: State, v: VpRef, n: nat) -> bool {
    ||| known_register(n)
    ||| apic_partition(s, v) && (n == name::APIC_BASE.0 || n == name::INITIAL_APIC_ID.0 || n
        == name::PENDING_INTERRUPTION_ORIGIN.0 || n == name::LATCHED_INIT_SIPI.0)
    ||| !apic_partition(s, v) && held::names().contains(n)
    ||| {
        &&& v.partition != crate::prim::ROOT
        &&& s.partitions.contains_key(v.partition)
        &&& crate::hypercall::vp::kept_register(s.partitions[v.partition], n)
    }
}

/// VP `v`'s partition is a stage B one, whose APICs hv keeps (`Partition::apic`).
pub open spec fn apic_partition(s: State, v: VpRef) -> bool {
    s.partitions.contains_key(v.partition) && s.partitions[v.partition].apic
}

/// Whether a stage B `SET_VP_REGISTERS` entry for VP `cur`'s PIC origin takes `value`, over the
/// VP as the call's earlier entries left it (`apic_entry`): 0, or 1 while the pending interruption
/// is an external interrupt from vector 16 (`registers::pending_external`). It's opaque because
/// every proof whose contract decodes hv's calls sees `apic_entry`, and the check's `reg_value`
/// and `value_valid` would otherwise unfold in each of their queries: inline, they took
/// hv-partition's `policy_call` to 29.28 of the 30 rlimit units that it had then, under Z3's seed
/// 3 (#2415). `ports::fold::lemma_folded` reveals it.
#[verifier::opaque]
pub open spec fn origin_takes(cur: Vp, value: int) -> bool {
    crate::abi::value_valid(cur, reg(name::PENDING_INTERRUPTION_ORIGIN), value) && (value == 1
        ==> pending_external(reg_value(cur.regs, reg(name::PENDING_INTERRUPTION))))
}

/// One entry of a stage B `SET_VP_REGISTERS`, of `value` to register `id`, on VP `cur`, the VP as
/// the call's earlier entries left it, after which the call writes `w` and leaves the VP's
/// activity `activity` (docs/abi.md, "Stage B"): what the call writes and the activity after the
/// entry, or `None` if the entry fails.
/// - IA32_APIC_BASE takes a value that the guest's WRMSR would take, against the same
///   MAXPHYADDR, its CPUID's capped at 63 (`exit::maxphyaddr`), and changes the APIC as that WRMSR
///   would (`apic::base_effect`).
/// - `InitialApicId` takes a 32-bit ID but FFFF_FFFFh, the x2APIC broadcast.
/// - The internal activity state takes 0 (active), bit 0 (waiting for a SIPI), or bit 1
///   (halted), which the VP's activity holds. Whatever the activity was, it clears the latched INIT
///   and SIPI (`LATCHED_INIT_SIPI`, hv's own register).
/// - The latched INIT and SIPI take a value that `abi::latched::valid` allows, which replaces both.
///   So a call that restores them sets the internal activity state first.
/// - IA32_TSC_DEADLINE takes a 64-bit deadline, which arms the timer only in TSC-deadline mode,
///   and is ignored otherwise, as the guest's WRMSR is.
/// - CR8 sets the TPR's class, with the sub-class clear, as MOV to CR8 does.
/// - The pending interruption takes what it takes on its own, and clears the VP's PIC origin
///   (`PENDING_INTERRUPTION_ORIGIN`, hv's own register): a delivery that the VMM sets is the
///   vLAPIC's.
/// - The PIC origin takes 0, or 1 while the pending interruption, as the earlier entries left it,
///   is an external interrupt from vector 16 (`origin_takes`), which it marks the PIC's. So a call
///   that restores the PIC's delivery sets the pending interruption first.
/// - The others take what they take on their own (`abi::value_valid`).
pub open spec fn apic_entry(cur: Vp, w: Regs, activity: Activity, id: RegId, value: int) -> Option<
    (Regs, Activity),
> {
    if id == reg(name::APIC_BASE) {
        let maxphyaddr = crate::exit::maxphyaddr(cur) as u64;
        if 0 <= value < U64_RANGE && !hv_hwspec::msr::apic_base_write_faults(
            true,
            false,
            maxphyaddr,
            apic::base(cur.regs),
            value as u64,
        ) {
            Some(
                (
                    w.union_prefer_right(apic::base_effect(cur, value as u64)).insert(id, value),
                    activity,
                ),
            )
        } else {
            None
        }
    } else if id == reg(name::INITIAL_APIC_ID) {
        if 0 <= value < 0xffff_ffff {
            Some((w.insert(id, value), activity))
        } else {
            None
        }
    } else if id == reg(name::INTERNAL_ACTIVITY_STATE) {
        let written = w.insert(id, value).insert(reg(name::LATCHED_INIT_SIPI), 0);
        if value == 0 {
            Some((written, Activity::Active))
        } else if value == 1 {
            Some((written, Activity::WaitForSipi))
        } else if value == 2 {
            Some((written, Activity::Halted))
        } else {
            None
        }
    } else if id == reg(name::LATCHED_INIT_SIPI) {
        if latched::valid(value) {
            Some((w.insert(id, value), activity))
        } else {
            None
        }
    } else if id == reg(name::TSC_DEADLINE) {
        if !(0 <= value < U64_RANGE) {
            None
        } else if apic::deadline_mode(cur.regs) {
            Some((w.insert(id, value), activity))
        } else {
            Some((w, activity))
        }
    } else if id == reg(name::CR8) {
        if 0 <= value < 0x10 {
            Some((w.insert(apic::APIC_TPR, value * 16), activity))
        } else {
            None
        }
    } else if id == reg(name::PENDING_INTERRUPTION) {
        if crate::abi::value_valid(cur, id, value) {
            Some((w.insert(id, value).insert(reg(name::PENDING_INTERRUPTION_ORIGIN), 0), activity))
        } else {
            None
        }
    } else if id == reg(name::PENDING_INTERRUPTION_ORIGIN) {
        if origin_takes(cur, value) {
            Some((w.insert(id, value), activity))
        } else {
            None
        }
    } else if crate::abi::value_valid(cur, id, value) {
        Some((w.insert(id, value), activity))
    } else {
        None
    }
}

/// What the first `n` `RegisterAssoc`s after a 16-byte header write to VP `v` of a stage B
/// partition, applied in order, each against the state that the earlier ones left, and the VP's
/// activity after them (`apic_entry`), or `None` once one fails: then the call fails with
/// INVALID_REGISTER_VALUE and writes nothing (docs/abi.md, "Stage B").
pub open spec fn folded(v: Vp, p: Seq<u8>, n: nat) -> Option<(Regs, Activity)>
    decreases n,
{
    if n == 0 {
        Some((Map::empty(), v.activity))
    } else {
        match folded(v, p, (n - 1) as nat) {
            None => None,
            Some((w, activity)) => {
                let off = 16 + 32 * (n - 1);
                apic_entry(
                    Vp { regs: v.regs.union_prefer_right(w), ..v },
                    w,
                    activity,
                    le_u32(p, off) as nat,
                    le_u128(p, off + 16) as int,
                )
            },
        }
    }
}

/// The first `n` `RegisterAssoc`s after a 16-byte header name `InitialApicId`.
pub open spec fn names_initial_id(p: Seq<u8>, n: nat) -> bool {
    exists|k: int| 0 <= k < n && #[trigger] le_u32(p, 16 + 32 * k) == name::INITIAL_APIC_ID.0
}

/// The register names of the first `n` names after a 16-byte header.
pub open spec fn names(p: Seq<u8>, n: nat) -> Set<RegId>
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        names(p, (n - 1) as nat).insert(le_u32(p, 16 + 4 * (n - 1)) as nat)
    }
}

/// The registers that the first `n` `RegisterAssoc`s after a 16-byte header set: a later entry
/// for a name replaces an earlier one.
pub open spec fn assocs(p: Seq<u8>, n: nat) -> Regs
    decreases n,
{
    if n == 0 {
        Map::empty()
    } else {
        let off = 16 + 32 * (n - 1);
        assocs(p, (n - 1) as nat).insert(le_u32(p, off) as nat, le_u128(p, off + 16) as int)
    }
}

/// The `RegisterAssoc` at index `k` after a 16-byte header holds a value that VP `v` may hold
/// (`abi::value_valid`).
pub open spec fn entry_valid(v: Vp, p: Seq<u8>, k: int) -> bool {
    let off = 16 + 32 * k;
    crate::abi::value_valid(v, le_u32(p, off) as nat, le_u128(p, off + 16) as int)
}

/// The registers that the first `n` `RegisterAssoc`s after a 16-byte header write to VP `v`, as
/// `SET_VP_REGISTERS` takes them: in order, a later entry for a name replacing an earlier one, but
/// a name keeps the first value written to it that `v` can't hold. hv checks every value before
/// it writes any, so an invalid entry fails the call even if a later entry for its name is valid:
/// the map's values are all valid exactly when every entry's is, and then the map is `assocs`'s
/// (`lemma_written`).
pub open spec fn written(v: Vp, p: Seq<u8>, n: nat) -> Regs
    decreases n,
{
    if n == 0 {
        Map::empty()
    } else {
        let regs = written(v, p, (n - 1) as nat);
        let off = 16 + 32 * (n - 1);
        let id = le_u32(p, off) as nat;
        if regs.contains_key(id) && !crate::abi::value_valid(v, id, regs[id]) {
            regs
        } else {
            regs.insert(id, le_u128(p, off + 16) as int)
        }
    }
}

/// The registers that `SET_VP_REGISTERS` writes hold valid values exactly when every entry does,
/// and then they're the entries with later ones replacing earlier ones.
pub proof fn lemma_written(v: Vp, p: Seq<u8>, n: nat)
    ensures
        crate::hypercall::vp::values_valid(v, written(v, p, n)) <==> forall|k: int|
            0 <= k < n ==> #[trigger] entry_valid(v, p, k),
        (forall|k: int| 0 <= k < n ==> #[trigger] entry_valid(v, p, k)) ==> written(v, p, n)
            == assocs(p, n),
    decreases n,
{
    reveal(crate::hypercall::vp::values_valid);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_written(v, p, m);
        let prev = written(v, p, m);
        let off = 16 + 32 * (n - 1);
        let id = le_u32(p, off) as nat;
        let value = le_u128(p, off + 16) as int;
        if prev.contains_key(id) && !crate::abi::value_valid(v, id, prev[id]) {
            assert(!crate::hypercall::vp::values_valid(v, prev));
            assert(!forall|k: int| 0 <= k < n ==> #[trigger] entry_valid(v, p, k));
        } else {
            let next = prev.insert(id, value);
            assert(written(v, p, n) == next);
            assert(entry_valid(v, p, m as int) == crate::abi::value_valid(v, id, value));
            if crate::hypercall::vp::values_valid(v, next) {
                assert forall|r: RegId| #[trigger]
                    prev.contains_key(r) implies crate::abi::value_valid(v, r, prev[r]) by {
                    if r != id {
                        assert(next.contains_key(r) && next[r] == prev[r]);
                    }
                }
                assert(next.contains_key(id) && next[id] == value);
                assert(crate::abi::value_valid(v, id, value));
            }
            if crate::hypercall::vp::values_valid(v, prev) && crate::abi::value_valid(
                v,
                id,
                value,
            ) {
                assert forall|r: RegId| #[trigger]
                    next.contains_key(r) implies crate::abi::value_valid(v, r, next[r]) by {
                    if r != id {
                        assert(prev.contains_key(r) && next[r] == prev[r]);
                    }
                }
            }
            assert((forall|k: int| 0 <= k < n ==> #[trigger] entry_valid(v, p, k)) <==> (
            entry_valid(v, p, m as int) && forall|k: int|
                0 <= k < m ==> #[trigger] entry_valid(v, p, k)));
        }
    }
}

/// The `RegisterAssoc` at `off` has zero reserved fields.
pub open spec fn assoc_reserved_zero(p: Seq<u8>, off: int) -> bool {
    le_u32(p, off + 4) == 0 && le_u32(p, off + 8) == 0 && le_u32(p, off + 12) == 0
}

/// The model's names of VP `v`'s XSAVE state (`abi::xsave`): XMM0 to XMM15, which the register
/// calls reach too, and `XSAVE_REST`, everything else of the area of the components that `v`'s
/// CPUID table enables.
#[verifier::opaque]
pub open spec fn xsave_ids(v: Vp) -> Set<RegId> {
    Set::<nat>::range(xmm(0), xmm(16)).insert(xsave::XSAVE_REST)
}

/// The size, in bytes, of VP `v`'s XSAVE state: the compacted area of the components that `v`'s
/// CPUID table enables, with the CPU's sizes and alignments for them (`abi::xsave`).
#[verifier::opaque]
pub open spec fn xsave_size(v: Vp) -> nat {
    xsave::area_size(xsave::features(v.cpuid))
}

/// The registers that XSAVE state `state` gives VP `v`, or `None` if XRSTORS wouldn't take it as
/// an area of the components that `v`'s CPUID table enables (`abi::xsave`): its XMM registers,
/// and `XSAVE_REST`, the rest of it.
#[verifier::opaque]
pub open spec fn xsave_regs(v: Vp, state: Seq<u8>) -> Option<Regs> {
    let e = xsave::features(v.cpuid);
    if xsave::area_valid(e, state) {
        Some(xsave::xmms(state).insert(xsave::XSAVE_REST, xsave::rest(e, state) as int))
    } else {
        None
    }
}

/// The model's name for XMM register `n`.
pub open spec fn xmm(n: nat) -> RegId {
    reg(name::XMM0) + n
}

/// Registers `first` to `first + n - 1`, with the values that register page `p` holds from `off`
/// on, `width` bytes each: 8, or 16 for the XMM and segment registers.
pub open spec fn page_regs(p: Seq<u8>, first: RegId, n: nat, off: int, width: int) -> Regs
    decreases n,
{
    if n == 0 {
        Map::empty()
    } else {
        let k = (n - 1) as nat;
        let at = off + width * k;
        let value = if width == 16 {
            le_u128(p, at) as int
        } else {
            le_u64(p, at) as int
        };
        page_regs(p, first, k, off, width).insert(first + k, value)
    }
}

/// `regs` if dirty bits `bits` include `bit`, and no register otherwise.
pub open spec fn if_dirty(bits: u32, bit: u32, regs: Regs) -> Regs {
    if bits & bit != 0 {
        regs
    } else {
        Map::empty()
    }
}

/// The registers that register page `p` marks dirty, with their values there.
pub open spec fn dirty(p: Seq<u8>) -> Regs {
    let bits = le_u32(p, 4);
    let gp = page_regs(p, reg(name::RAX), 16, 8, 8);
    let rip = page_regs(p, reg(name::RIP), 1, 136, 8);
    let rflags = page_regs(p, reg(name::RFLAGS), 1, 144, 8);
    let xmms = page_regs(p, xmm(0), 6, 160, 16);
    let segments = page_regs(p, reg(name::ES), 6, 256, 16);
    if_dirty(bits, page::DIRTY_GENERAL_PURPOSE, gp).union_prefer_right(
        if_dirty(bits, page::DIRTY_INSTRUCTION_POINTER, rip),
    ).union_prefer_right(if_dirty(bits, page::DIRTY_FLAGS, rflags)).union_prefer_right(
        if_dirty(bits, page::DIRTY_XMM, xmms),
    ).union_prefer_right(if_dirty(bits, page::DIRTY_SEGMENTS, segments))
}

/// Register page `p` sets no reserved dirty bit.
pub open spec fn dirty_wf(p: Seq<u8>) -> bool {
    le_u32(p, 4) & page::DIRTY_RESERVED == 0
}

/// The pending interruption of type `kind` with vector `vector`, with no other field set.
pub open spec fn pending_event(kind: u8, vector: nat) -> nat {
    pending::PENDING as nat + kind as nat * pow2(pending::TYPE_SHIFT as nat) + vector * pow2(
        pending::VECTOR_SHIFT as nat,
    )
}

/// The event that control page `c` asks hv to inject: `Some(None)` for none, `Some(Some(v))` for
/// the model's vector `v`, 2 for an NMI, or `None` if the injection is invalid.
pub open spec fn injection(c: Seq<u8>) -> Option<Option<nat>> {
    let v = le_u64(c, 256) as nat;
    let vector = field(v, pending::VECTOR_SHIFT as nat, 0x1_0000);
    if v == 0 {
        Some(None)
    } else if v == pending_event(pending::EXTERNAL_INTERRUPT, vector) && 16 <= vector <= 255 {
        Some(Some(vector))
    } else if v == pending_event(pending::NMI, 2) {
        Some(Some(2))
    } else {
        None
    }
}

/// Control page `c` requests each window with 0 or 1, and gives a priority class from 0 to 15, or
/// 0 in a stage B partition (`apic`), whose window waits only for the PIC's interrupt, which the
/// TPR doesn't hold back (hv-abi's `ControlPage::interrupt_priority`).
pub open spec fn windows_wf(c: Seq<u8>, apic: bool) -> bool {
    &&& c[265] <= 1 && c[266] <= 1
    &&& if apic {
        c[267] == 0
    } else {
        c[267] <= 15
    }
}

/// The VP that a fast VP call names: the partition in RDX, and the VP index in R8.
pub open spec fn fast_vp(i: Inputs) -> VpRef {
    VpRef { partition: i.rdx, index: i.r8 }
}

/// VP `v` has a run page: it exists, in a child. The root's VPs have none (`system`), so the
/// calls on them read no run page, and fail as their validity says.
pub open spec fn has_run_page(s: State, v: VpRef) -> bool {
    s.is_child(v.partition) && s.has_vp(v)
}

/// The dirty registers of VP `v`'s register page, as the calls that read registers see them:
/// none if `v` has no run page.
pub open spec fn vp_dirty(s: State, i: Inputs, v: VpRef) -> Regs {
    if has_run_page(s, v) {
        dirty(i.registers)
    } else {
        Map::empty()
    }
}

/// Interrupt state `value` without an STI or MOV SS shadow: with bit 0
/// (`interrupt_state::INTERRUPT_SHADOW`) clear.
pub open spec fn without_shadow(value: int) -> int {
    value - value % 2
}

/// The registers that a call that sets VP `v`'s state takes from its register page `p`: the
/// dirty fields, and with a dirty RIP the interrupt state without a shadow, since the VMM sets
/// RIP when it completes the instruction that exited.
pub open spec fn taken(p: Seq<u8>, v: Vp) -> Regs {
    let state = reg(name::INTERRUPT_STATE);
    let old = reg_value(v.regs, state);
    if dirty(p).contains_key(reg(name::RIP)) {
        dirty(p).insert(state, without_shadow(old))
    } else {
        dirty(p)
    }
}

/// `taken` for VP `v`: none if `v` has no run page.
pub open spec fn vp_taken(s: State, i: Inputs, v: VpRef) -> Regs {
    if has_run_page(s, v) {
        taken(i.registers, s.vp(v))
    } else {
        Map::empty()
    }
}

/// The registers in `regs` whose values VP `v` can't hold (`abi::value_valid`).
pub open spec fn invalid_in(v: Vp, regs: Regs) -> Set<RegId> {
    regs.dom().filter(|id: RegId| !crate::abi::value_valid(v, id, regs[id]))
}

/// The registers that a call that sets VP `v`'s state writes: its own values, `high`, over what
/// it takes from the register page, `low`, except that a register keeps a value of `low`'s that
/// `v` can't hold. hv checks the dirty fields as `SET_VP_REGISTERS` checks its values, before it
/// writes any, so an invalid dirty field fails the call even if the call sets that register: the
/// map's values are all valid exactly when both `low`'s and `high`'s are (`lemma_merged`).
pub open spec fn merged(v: Vp, low: Regs, high: Regs) -> Regs {
    low.union_prefer_right(high.remove_keys(invalid_in(v, low)))
}

/// A call's merged registers hold valid values exactly when both the dirty fields that it takes
/// and its own values do, and then they're its own values over the dirty fields.
pub proof fn lemma_merged(v: Vp, low: Regs, high: Regs)
    ensures
        crate::hypercall::vp::values_valid(v, merged(v, low, high)) <==> (
        crate::hypercall::vp::values_valid(v, low) && crate::hypercall::vp::values_valid(v, high)),
        crate::hypercall::vp::values_valid(v, low) ==> merged(v, low, high)
            == low.union_prefer_right(high),
{
    reveal(crate::hypercall::vp::values_valid);
    let m = merged(v, low, high);
    if crate::hypercall::vp::values_valid(v, low) {
        assert(invalid_in(v, low) =~= Set::empty());
        assert(high.remove_keys(invalid_in(v, low)) =~= high);
    }
    if crate::hypercall::vp::values_valid(v, m) {
        assert forall|id: RegId| #[trigger] low.contains_key(id) implies crate::abi::value_valid(
            v,
            id,
            low[id],
        ) by {
            if !crate::abi::value_valid(v, id, low[id]) {
                assert(invalid_in(v, low).contains(id));
                assert(m.contains_key(id) && m[id] == low[id]);
            }
        }
        assert forall|id: RegId| #[trigger] high.contains_key(id) implies crate::abi::value_valid(
            v,
            id,
            high[id],
        ) by {
            assert(m.contains_key(id) && m[id] == high[id]);
        }
    }
}

/// `DISPATCH_VP`, with the run page's inputs if the VP has a run page. Inputs that aren't well
/// formed don't fail the decode: hv reads the run page only after its checks of the partition,
/// the VP, and the calling CPU, so the call carries them as such (`Call::DispatchVp`'s
/// `inputs_wf`), and its validity and explanations order them.
pub open spec fn dispatch(s: State, i: Inputs) -> Hypercall {
    let v = fast_vp(i);
    if !has_run_page(s, v) {
        simple(
            Call::DispatchVp {
                vp: v,
                dirty: Map::empty(),
                event: None,
                window: false,
                inputs_wf: true,
            },
        )
    } else {
        match injection(i.control) {
            Some(event) => if dirty_wf(i.registers) && windows_wf(
                i.control,
                s.partitions[v.partition].apic,
            ) {
                simple(
                    Call::DispatchVp {
                        vp: v,
                        dirty: taken(i.registers, s.vp(v)),
                        event,
                        window: i.control[265] == 1,
                        inputs_wf: true,
                    },
                )
            } else {
                simple(ill_formed(v))
            },
            None => simple(ill_formed(v)),
        }
    }
}

/// DispatchVp of VP `v` with run-page inputs that aren't well formed.
pub open spec fn ill_formed(v: VpRef) -> Call {
    Call::DispatchVp { vp: v, dirty: Map::empty(), event: None, window: false, inputs_wf: false }
}

/// `GET_VP_REGISTERS` and `SET_VP_REGISTERS`, which name the VP's registers (`vp_register`): v0's,
/// and a child's synthetic MSRs' while hv keeps their page. Writing the internal activity state,
/// which takes only zero, makes the VP active.
pub open spec fn registers_call(s: State, i: Inputs) -> Hypercall {
    let p = i.page;
    let v = header_vp(p);
    let count = le_u32(p, 12) as nat;
    let run_wf = !has_run_page(s, v) || dirty_wf(i.registers);
    if code(i.rcx) == value(GET_VP_REGISTERS) {
        if count > GET_REGISTERS_MAX {
            invalid(i)
        } else if exists|k: int|
            0 <= k < count && !vp_register(s, v, #[trigger] le_u32(p, 16 + 4 * k) as nat) {
            malformed(i.rcx, status::UNKNOWN_REGISTER_NAME)
        } else if !run_wf {
            invalid(i)
        } else {
            simple(Call::GetVpState { vp: v, ids: names(p, count), dirty: vp_dirty(s, i, v) })
        }
    } else if count > SET_REGISTERS_MAX || exists|k: int|
        0 <= k < count && !#[trigger] assoc_reserved_zero(p, 16 + 32 * k) {
        invalid(i)
    } else if exists|k: int|
        0 <= k < count && !vp_register(s, v, #[trigger] le_u32(p, 16 + 32 * k) as nat) {
        malformed(i.rcx, status::UNKNOWN_REGISTER_NAME)
    } else if !run_wf {
        invalid(i)
    } else if apic_partition(s, v) && idle_child_vp(s, v) && names_initial_id(p, count)
        && !crate::hypercall::partition::in_setup(s, v.partition) {
        // hv checks the partition's phase once it holds the VP, as `xsave_call` checks the size.
        malformed(i.rcx, status::INVALID_PARTITION_STATE)
    } else if apic_partition(s, v) {
        let low = vp_taken(s, i, v);
        match folded(s.vp(v), p, count) {
            Some((w, activity)) => simple(
                Call::SetVpState { vp: v, regs: merged(s.vp(v), low, w), activity },
            ),
            None => simple(
                Call::SetVpState {
                    vp: v,
                    regs: merged(s.vp(v), low, map![apic::INVALID => 0]),
                    activity: s.vp(v).activity,
                },
            ),
        }
    } else {
        let regs = written(s.vp(v), p, count);
        let activity = if regs.contains_key(reg(name::INTERNAL_ACTIVITY_STATE)) {
            Activity::Active
        } else {
            s.vp(v).activity
        };
        simple(Call::SetVpState { vp: v, regs: merged(s.vp(v), vp_taken(s, i, v), regs), activity })
    }
}

/// `GET_VP_STATE` and `SET_VP_STATE`. v0 has the XSAVE state only: the APIC state needs hv's APIC,
/// so only a stage B partition has it (`apic_state_call`), and the others fail with
/// `FEATURE_UNAVAILABLE`. For an idle VP of a child, pages that can't hold its state fail with
/// `INSUFFICIENT_BUFFER`, and `GET_VP_STATE` still reports the size then, so a VMM asks for it with
/// no pages (docs/abi.md). hv checks the size once it holds the VP, so any other VP fails as the
/// call's validity says.
pub open spec fn xsave_call(s: State, i: Inputs) -> Hypercall {
    let p = i.page;
    let v = header_vp(p);
    let kind = le_u32(p, 12);
    let pages = le_u32(p, 16) as nat;
    if le_u32(p, 20) != 0 || pages > VP_STATE_MAX_PAGES || (kind != state_type::XSAVE.0 && kind
        != state_type::APIC.0) {
        invalid(i)
    } else if kind == state_type::APIC.0 {
        if apic_partition(s, v) {
            apic_state_call(s, i)
        } else {
            malformed(i.rcx, status::FEATURE_UNAVAILABLE)
        }
    } else if exists|k: int|
        0 <= k < pages && !root_ram(s, #[trigger] le_u64(p, 24 + 8 * k) as nat) {
        malformed(i.rcx, status::ACCESS_DENIED)
    } else if idle_child_vp(s, v) && pages * 4096 < xsave_size(s.vp(v)) {
        malformed(i.rcx, status::INSUFFICIENT_BUFFER)
    } else if has_run_page(s, v) && !dirty_wf(i.registers) {
        invalid(i)
    } else if code(i.rcx) == value(GET_VP_STATE) {
        simple(Call::GetVpState { vp: v, ids: xsave_ids(s.vp(v)), dirty: vp_dirty(s, i, v) })
    } else if !idle_child_vp(s, v) {
        // hv holds the VP before it reads the state, so any other VP fails as the call's validity
        // says, whatever the pages hold.
        simple(Call::SetVpState { vp: v, regs: vp_taken(s, i, v), activity: s.vp(v).activity })
    } else {
        match xsave_regs(s.vp(v), i.state) {
            Some(regs) => simple(
                Call::SetVpState {
                    vp: v,
                    regs: merged(s.vp(v), vp_taken(s, i, v), regs),
                    activity: s.vp(v).activity,
                },
            ),
            None => invalid(i),
        }
    }
}

/// The size, in bytes, of the `APIC` state: 44 dwords.
pub open spec fn apic_state_size() -> nat {
    4 * apic::state::DWORDS
}

/// The `APIC` state in the pages of a `SET_VP_STATE`, `state`: 44 dwords, little-endian.
pub open spec fn apic_words(state: Seq<u8>) -> Seq<u32> {
    Seq::new(apic::state::DWORDS, |j: int| le_u32(state, 4 * j))
}

/// `GET_VP_STATE` and `SET_VP_STATE` of the `APIC` state, in a stage B partition, as `xsave_call`
/// does the XSAVE state's: its size is fixed (`apic_state_size`), `GET_VP_STATE` reads the APIC's
/// registers (`apic::state::state_ids`), and `SET_VP_STATE` takes a state that the VP's APIC can
/// hold in its current mode, or fails with `INVALID_PARAMETER` and changes nothing
/// (`apic::state::state_valid`). The timer's count starts by the host's TSC, `i.tsc`.
pub open spec fn apic_state_call(s: State, i: Inputs) -> Hypercall {
    let p = i.page;
    let v = header_vp(p);
    let pages = le_u32(p, 16) as nat;
    if exists|k: int| 0 <= k < pages && !root_ram(s, #[trigger] le_u64(p, 24 + 8 * k) as nat) {
        malformed(i.rcx, status::ACCESS_DENIED)
    } else if idle_child_vp(s, v) && pages * 4096 < apic_state_size() {
        malformed(i.rcx, status::INSUFFICIENT_BUFFER)
    } else if has_run_page(s, v) && !dirty_wf(i.registers) {
        invalid(i)
    } else if code(i.rcx) == value(GET_VP_STATE) {
        simple(Call::GetVpState { vp: v, ids: apic::state::state_ids(), dirty: vp_dirty(s, i, v) })
    } else if !idle_child_vp(s, v) {
        simple(Call::SetVpState { vp: v, regs: vp_taken(s, i, v), activity: s.vp(v).activity })
    } else if apic::state::state_valid(s.vp(v), apic_words(i.state), i.tsc) {
        simple(
            Call::SetVpState {
                vp: v,
                regs: merged(
                    s.vp(v),
                    vp_taken(s, i, v),
                    apic::state::state_regs(s.vp(v), apic_words(i.state), i.tsc),
                ),
                activity: s.vp(v).activity,
            },
        )
    } else {
        invalid(i)
    }
}

/// The VP call that the well-formed VMCALL with inputs `i` makes in state `s`. The register and
/// state calls see the register page's dirty fields (GET) or take them, below their own values
/// (SET).
pub open spec fn decode(s: State, i: Inputs) -> Hypercall {
    let p = i.page;
    let code = code(i.rcx);
    if code == value(CREATE_VP) {
        if le_u32(p, 12) != 0 || le_u64(p, 16) == le_u64(p, 24) {
            invalid(i)
        } else {
            let run_page = Set::empty().insert(le_u64(p, 16) as nat).insert(le_u64(p, 24) as nat);
            simple(Call::CreateVp { vp: header_vp(p), run_page })
        }
    } else if code == value(DELETE_VP) {
        simple(Call::DeleteVp { vp: fast_vp(i) })
    } else if code == value(DISPATCH_VP) {
        dispatch(s, i)
    } else if code == value(GET_VP_REGISTERS) || code == value(SET_VP_REGISTERS) {
        registers_call(s, i)
    } else {
        xsave_call(s, i)
    }
}

} // verus!

const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::register::RegisterAssoc;
    use hv_abi_verus::register::register_name::{PENDING_EVENT1, PENDING_INTERRUPTION};
    use hv_abi_verus::run_page::{ControlPage, RegisterPage};
    use hv_abi_verus::vp::{CreateVpInput, VpRegistersHeader, VpStateHeader};

    // `known_register`'s event range ends at pending event 1.
    assert!(PENDING_EVENT1.0 == PENDING_INTERRUPTION.0 + 3);

    assert!(offset_of!(CreateVpInput, vp) == 8 && offset_of!(CreateVpInput, flags) == 12);
    assert!(offset_of!(CreateVpInput, run_page) == 16);
    assert!(offset_of!(VpRegistersHeader, vp) == 8 && offset_of!(VpRegistersHeader, count) == 12);
    assert!(size_of::<VpRegistersHeader>() == 16);
    assert!(offset_of!(RegisterAssoc, reserved) == 4 && offset_of!(RegisterAssoc, value) == 16);
    assert!(size_of::<RegisterAssoc>() == 32);
    assert!(offset_of!(VpStateHeader, state) == 12 && offset_of!(VpStateHeader, count) == 16);
    assert!(offset_of!(VpStateHeader, reserved) == 20 && size_of::<VpStateHeader>() == 24);
    assert!(offset_of!(ControlPage, injection) == 256);
    assert!(offset_of!(ControlPage, interrupt_window) == 265);
    assert!(offset_of!(ControlPage, nmi_window) == 266);
    assert!(offset_of!(ControlPage, interrupt_priority) == 267);
    assert!(hv_abi_verus::register::InterruptState::INTERRUPT_SHADOW == 1);
    assert!(offset_of!(RegisterPage, dirty) == 4 && offset_of!(RegisterPage, gp) == 8);
    assert!(offset_of!(RegisterPage, rip) == 136 && offset_of!(RegisterPage, rflags) == 144);
    assert!(offset_of!(RegisterPage, xmm) == 160 && offset_of!(RegisterPage, segments) == 256);
};
