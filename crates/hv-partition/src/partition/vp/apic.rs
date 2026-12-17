// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The table's stage B VP calls. FinalizePartition's check of a stage B child's VPs: no two may
//! share an APIC ID (docs/abi.md, "Stage B"), by which IPIs address them. SetVpRegisters of a
//! stage B VP: the registers that its APIC side holds go there, through the VP port, and the
//! others to its record.

use super::*;
#[cfg(verus_only)]
use crate::ports::spec::{
    apic_fold, apic_written, marked_origin, origin_after, origin_kept, origins_valid, record_regs,
    record_valid,
};
use crate::ports::vps::PENDING_INTERRUPTION_ORIGIN;
#[cfg(verus_only)]
use hv_abi_verus::register::register_name as name;
use hv_abi_verus::register::register_name::{INITIAL_APIC_ID, PENDING_INTERRUPTION};
use hv_abi_verus::vp::SET_REGISTERS_MAX;
#[cfg(verus_only)]
use hv_spec::abi::apic::{apic_id, checked, folded_name, ids_unique};
#[cfg(verus_only)]
use hv_spec::abi::reg;
#[cfg(verus_only)]
use hv_spec::abi::registers::pending_external;
#[cfg(verus_only)]
use spec::{
    apic_checks, apic_lists, apic_registers, dirty_list, only_vps, page_taken, pages_mapped,
    record_entries, record_regs_agree, records_regs, still, targets_found, targets_mapped,
    targets_rooted,
};

#[cfg(verus_keep_ghost)]
mod proofs;
mod state;

verus! {

/// The VPs that a child may have, as an array length.
const SLOTS: usize = MAX_VPS as usize;

/// The pairs that SetVpRegisters may take, as an array length.
const PAIRS: usize = SET_REGISTERS_MAX as usize;

/// What `record_pairs` wrote into `records` for the input's `pairs`, its first `m`: the pairs that
/// name the record's registers (`spec::record_entries`). The table's calls state what an array
/// holds through its value, as the callee's facts give it, not through its view, which a call's
/// own query would have to relate to the value at much cost.
spec fn records_out(records: [(u32, u128); PAIRS], m: int, pairs: Seq<(u32, u128)>) -> bool {
    &&& 0 <= m <= PAIRS
    &&& records@.take(m) == record_entries(pairs, pairs.len())
}

/// What `apic_fields` wrote into `fields` of register page `page`, its first `n`: the page's dirty
/// fields, which name distinct registers.
spec fn fields_out(fields: [(u32, u128); DIRTY_MAX], n: int, page: Seq<u8>) -> bool {
    &&& 0 <= n <= DIRTY_MAX
    &&& regs_of(fields@.take(n)) == dirty(page)
    &&& forall|k: int| 0 <= k < n ==> dirty_name(#[trigger] fields@[k].0 as nat)
    &&& forall|a: int, b: int|
        #![trigger fields@[a], fields@[b]]
        0 <= a < b < n ==> fields@[a].0 != fields@[b].0
}

/// The pairs of `pairs` that name the record's registers rather than the APIC side's
/// (`ports::spec::apic_held`), in their order, but the PIC origin's (`spec::record_entries`), into
/// `out`: how many there are.
fn record_pairs(pairs: &[(u32, u128)], out: &mut [(u32, u128); PAIRS]) -> (m: usize)
    requires
        pairs@.len() <= SET_REGISTERS_MAX,
    ensures
        records_out(*final(out), m as int, pairs@),
{
    let mut m: usize = 0;
    let mut k: usize = 0;
    while k < pairs.len()
        invariant
            k <= pairs@.len() <= PAIRS,
            m <= k,
            out@.len() == PAIRS,
            out@.take(m as int) == record_entries(pairs@, k as nat),
        decreases pairs@.len() - k,
    {
        if !ApicRegs::holds(pairs[k].0) && pairs[k].0 != PENDING_INTERRUPTION_ORIGIN {
            let ghost before = out@;
            out[m] = pairs[k];
            proof {
                assert(out@.take(m + 1) =~= before.take(m as int).push(pairs@[k as int]));
            }
            m += 1;
        }
        k += 1;
    }
    m
}

/// The record's pairs that `record_pairs` wrote into `records`, its first `m`.
fn record_prefix(
    records: &[(u32, u128); PAIRS],
    m: usize,
    Ghost(pairs): Ghost<Seq<(u32, u128)>>,
) -> (r: &[(u32, u128)])
    requires
        records_out(*records, m as int, pairs),
    ensures
        r@ == record_entries(pairs, pairs.len()),
{
    let all: &[(u32, u128)] = records;
    vstd::slice::slice_subrange(all, 0, m)
}

/// `page::dirty_fields`, with what it wrote as one fact (`fields_out`).
fn apic_fields(page: &Page, fields: &mut [(u32, u128); DIRTY_MAX]) -> (r: Option<usize>)
    ensures
        r is Some == dirty_wf(page@),
        r matches Some(n) ==> fields_out(*final(fields), n as int, page@),
{
    dirty_fields(page, fields)
}

/// The register page's dirty fields that `apic_fields` wrote into `fields`, its first `n`.
fn fields_prefix(fields: &[(u32, u128); DIRTY_MAX], n: usize, Ghost(page): Ghost<Seq<u8>>) -> (r:
    &[(u32, u128)])
    requires
        fields_out(*fields, n as int, page),
    ensures
        regs_of(r@) == dirty(page),
        dirty_list(r@),
{
    let all: &[(u32, u128)] = fields;
    vstd::slice::slice_subrange(all, 0, n)
}

/// The interrupt state that SetVpRegisters takes with the register page's dirty fields `changed`
/// of VP `i` of child `p`, which is still: with a dirty RIP, the VP's, without its shadow. What
/// the call then takes from the page (`spec::taken`) names none of the registers that the APIC
/// side folds, nor the hypercall page's or the TSC. `q` is the child's ID, as the table's calls
/// name it.
fn taken_state<V: Vps>(
    vps: &V,
    p: u16,
    i: u32,
    changed: &[(u32, u128)],
    Ghost(q): Ghost<nat>,
) -> (state: Option<u128>)
    requires
        vps.wf(),
        vps.vps(p as nat).contains_key(i as nat),
        vps.phase(p as nat) == Some(hv_spec::state::Phase::Setup) || vps.held() == Some(
            VpRef { partition: p as nat, index: i as nat },
        ),
        V::known(INTERRUPT_STATE as nat),
        INTERRUPT_STATE != TSC,
        dirty_list(changed@),
        p as nat == q,
    ensures
        ({
            let (d, vp) = (regs_of(changed@), vps.vps(q)[i as nat]);
            &&& state is Some == d.contains_key(RIP as nat)
            &&& state matches Some(value) ==> value as int == spec::without_shadow(
                reg_value::<V>(vp.regs, INTERRUPT_STATE as nat),
            )
            &&& written(d, state, Map::empty()) == taken::<V>(d, vp)
            &&& page_taken(written(d, state, Map::empty()))
        }),
{
    let state = match lookup(changed, RIP) {
        Some(_) => {
            let value = vps.get(p, i, INTERRUPT_STATE);
            Some(value - value % 2)
        },
        None => None,
    };
    proof {
        super::proofs::lemma_taken_written::<V>(
            vps.vps(q)[i as nat],
            regs_of(changed@),
            state,
            Map::empty(),
        );
        proofs::lemma_taken_unfolded(changed, state);
    }
    state
}

/// Whether VP `i` of child `p` may hold each of the record's pairs `rec` (`regs::pairs_ok`).
fn records_ok<V: Vps>(vps: &V, p: u16, i: u32, rec: &[(u32, u128)]) -> (ok: bool)
    requires
        vps.wf(),
        vps.vps(p as nat).contains_key(i as nat),
        lists::<V>(rec@, Seq::empty()),
    ensures
        ok == pairs_valid::<V>(vps.vps(p as nat)[i as nat].cpuid, rec@),
{
    regs::pairs_ok(vps, p, i, rec)
}

/// Whether pending-interruption value `value` is an external interrupt from vector 16 (hv-spec's
/// `abi::registers::pending_external`).
fn external(value: u128) -> (r: bool)
    ensures
        r == pending_external(value as int),
{
    proof {
        reveal(pending_external);
        assert(value % 2 == value & 1 && (value / 2) % 8 == (value >> 1) & 7 && (value / 0x1_0000)
            % 0x1_0000 == (value >> 16) & 0xffff) by (bit_vector);
    }
    value & 1 == 1 && (value >> 1) & 7 == 0 && (value >> 16) & 0xffff >= 16
}

/// Whether each of the input's `pairs` that sets the PIC origin of VP `i` of child `p`, which is
/// still, sets it to 0, or to 1 over an external interrupt from vector 16 in the pending
/// interruption as the earlier pairs left it (`ports::spec::origins_valid`), and the origin that
/// the pairs leave once the record's other pairs are written (`ports::spec::origin_after`).
fn origins_ok<V: Vps>(vps: &V, p: u16, i: u32, pairs: &[(u32, u128)]) -> (r: (bool, Option<u128>))
    requires
        vps.wf(),
        vps.vps(p as nat).contains_key(i as nat),
        vps.phase(p as nat) == Some(hv_spec::state::Phase::Setup) || vps.held() == Some(
            VpRef { partition: p as nat, index: i as nat },
        ),
    ensures
        r.0 == origins_valid(vps.vps(p as nat)[i as nat], pairs@, pairs@.len()),
        r.1 == origin_after(pairs@, pairs@.len()),
{
    let ghost vp = vps.vps(p as nat)[i as nat];
    let ghost pi = reg(name::PENDING_INTERRUPTION);
    proof {
        V::lemma_abi();
        assert(vp.regs.union_prefer_right(record_regs(pairs@, 0)) =~= vp.regs);
    }
    let mut pending = vps.get(p, i, PENDING_INTERRUPTION.0);
    let mut ok = true;
    let mut origin: Option<u128> = None;
    let mut k: usize = 0;
    proof {
        reveal(origins_valid);
    }
    while k < pairs.len()
        invariant
            k <= pairs@.len(),
            pi == reg(name::PENDING_INTERRUPTION),
            pending as int == hv_spec::abi::reg_value(
                vp.regs.union_prefer_right(record_regs(pairs@, k as nat)),
                pi,
            ),
            ok == origins_valid(vp, pairs@, k as nat),
            origin == origin_after(pairs@, k as nat),
        decreases pairs@.len() - k,
    {
        let (n, value) = pairs[k];
        proof {
            reveal(origins_valid);
            assert(pairs@[k as int] == (n, value));
        }
        if n == PENDING_INTERRUPTION_ORIGIN {
            ok = ok && (value == 0 || value == 1 && external(pending));
            origin = Some(value);
        } else if n == PENDING_INTERRUPTION.0 {
            pending = value;
            origin = None;
        }
        k += 1;
    }
    (ok, origin)
}

/// Writes the PIC origin `origin` that a stage B SetVpRegisters' pairs leave (`origin_after`), if
/// any, into VP `i` of child `p`, which is still, after the record's other pairs: the port marks
/// only an external interrupt the PIC's (`ports::spec::marked_origin`).
fn write_origin<V: Vps>(vps: &mut V, p: u16, i: u32, origin: Option<u128>)
    requires
        old(vps).wf(),
        old(vps).vps(p as nat).contains_key(i as nat),
        still(*old(vps), p as nat, i as nat),
        stage_b(old(vps).vps(p as nat)[i as nat]),
        origin matches Some(value) ==> value < 2,
    ensures
        only_vps(*old(vps), *final(vps), p as nat),
        ({
            let vp = old(vps).vps(p as nat)[i as nat];
            final(vps).vps(p as nat) == old(vps).vps(p as nat).insert(
                i as nat,
                Vp { regs: marked_origin(vp.regs, origin), ..vp },
            )
        }),
{
    let ghost vp = vps.vps(p as nat)[i as nat];
    if let Some(value) = origin {
        proof {
            V::lemma_abi();
            V::lemma_known_only();
            hv_spec::abi::registers::proofs::lemma_origin_valid(vp.cpuid, value as int);
            assert(!hv_spec::abi::decode::vp::known_register(PENDING_INTERRUPTION_ORIGIN as nat));
        }
        vps.set(p, i, PENDING_INTERRUPTION_ORIGIN, value);
    } else {
        proof {
            assert(vps.vps(p as nat).insert(i as nat, Vp { regs: vp.regs, ..vp }) =~= vps.vps(
                p as nat,
            ));
        }
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Whether the VPs of stage B child `p`, which is in setup, have distinct APIC IDs (hv-spec's
    /// `abi::apic::ids_unique`), as their APIC sides hold them in their records (`Vps::get_apic`).
    /// It reads each VP's ID once, then compares them. Nothing that hv-spec sees changes, so the
    /// table still refines `_pre`.
    pub(in crate::partition) fn apic_ids_unique(&mut self, p: usize, _pre: Ghost<State>) -> (r:
        bool)
        requires
            old(self).refines(_pre@),
            old(self).live(p as nat),
            old(self).child(p as nat).apic,
            old(self).child(p as nat).phase == Phase::Setup,
        ensures
            *final(self) == (Partitions { vps: final(self).vps, ..*old(self) }),
            final(self).refines(_pre@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            r == ids_unique(_pre@.partitions[p as nat]),
    {
        let ghost before = *self;
        let ghost vps = before.vps.vps(p as nat);
        let slot = p as u16;
        proof {
            assert(_pre@.partitions[p as nat] == before.child_view(p as nat));
            assert(before.vps.phase(p as nat) == before.phase(p as nat));
        }
        let mut ids = [0u32;SLOTS];
        let mut present = [false;SLOTS];
        let mut k: u32 = 0;
        while k < MAX_VPS
            invariant
                *self == (Partitions { vps: self.vps, ..before }),
                super::spec::only_vps(before.vps, self.vps, p as nat),
                self.vps.vps(p as nat) == vps,
                before.wf(),
                before.live(p as nat),
                before.child(p as nat).apic,
                before.vps.phase(p as nat) == Some(hv_spec::state::Phase::Setup),
                vps == before.vps.vps(p as nat),
                slot as nat == p as nat,
                k <= MAX_VPS,
                ids@.len() == SLOTS && present@.len() == SLOTS,
                forall|j: int| 0 <= j < k ==> #[trigger] present@[j] == vps.contains_key(j as nat),
                forall|j: int| k <= j < SLOTS ==> !#[trigger] present@[j],
                forall|j: int|
                    0 <= j < k && #[trigger] present@[j] ==> ids@[j] == apic_id(vps[j as nat].regs),
            decreases MAX_VPS - k,
        {
            if self.vps.exists(slot, k) {
                proof {
                    // The table's invariant marks a stage B child's VPs as stage B ones.
                    assert(crate::ports::spec::stage_b(before.vps.vps(p as nat)[k as nat]));
                }
                let regs = self.vps.get_apic(slot, k);
                proof {
                    proofs::lemma_id_read(vps[k as nat], regs);
                }
                ids[k as usize] = regs.initial_apic_id as u32;
                present[k as usize] = true;
            }
            k += 1;
        }
        proof {
            super::proofs::lemma_kept(before, *self, _pre@);
            assert forall|i: nat| #[trigger] vps.contains_key(i) implies i < SLOTS by {
                assert(before.vps.vps(p as nat)[i] == vps[i]);
            }
            proofs::lemma_ids(_pre@.partitions[p as nat], ids@, present@);
        }
        distinct(&ids, &present)
    }

    /// SetVpRegisters of VP `index` of child `p`, a stage B one, all or none: what
    /// `set_vp_registers` does for a stage A child, but the input's `pairs` that name a register
    /// that the VP's APIC side holds (`ports::spec::apic_held`) go there, in their order, through
    /// the VP port (`Vps::set_apic`), each against the VP as the earlier ones left it
    /// (`ports::spec::apic_fold`); `InitialApicId` takes a pair only in setup, and the call refuses
    /// it once the child is finalized (INVALID_PARTITION_STATE). The side's write of the internal
    /// activity state sets the VP's activity, and revives a shut-down VP, so the call doesn't make
    /// the VP active itself (`spec::apic_registers`). It takes effect in `r.2`, where the VP is as
    /// the hold found it, or, once the record's values passed their checks
    /// (`spec::apic_checks`), the side's write.
    #[verifier::spinoff_prover]
    pub fn set_apic_registers(
        &mut self,
        p: u64,
        index: u32,
        pairs: &[(u32, u128)],
        page: &mut Page,
        me: u32,
        pre: Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>, Ghost<Output>))
        requires
            old(self).refines(pre@),
            inv(pre@),
            pre@.is_child(p as nat),
            pre@.partitions[p as nat].apic,
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
            pairs@.len() <= SET_REGISTERS_MAX,
            apic_lists::<V>(pairs@),
            forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            runs_settle(pre@, r.2@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin, out) = (r.1@, r.2@, r.3@);
                let call = apic_registers::<V>(lin, v, pairs@, dirty(final(page)@));
                let checks = apic_checks::<V>(lin, v, pairs@, dirty(final(page)@));
                match r.0 {
                    Ok(()) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& checks
                        &&& valid(lin, call)
                        &&& output(lin, call, out)
                        &&& post == model::set_state(lin, v, call->regs, call->activity, out->value)
                        &&& pre@.partitions[p as nat].phase is Finalized ==> !regs_of(
                            pairs@,
                        ).contains_key(name::INITIAL_APIC_ID.0 as nat)
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& !(checks && values_valid(lin.vp(v), checked(true, call->regs))
                            && page_regs_valid(lin.partitions[p as nat], call->regs))
                        &&& lin.is_child(p as nat)
                        &&& lin.vp(v).run is Idle
                        &&& post == lin
                        &&& pre@.partitions[p as nat].phase is Finalized ==> !regs_of(
                            pairs@,
                        ).contains_key(name::INITIAL_APIC_ID.0 as nat)
                    },
                    Err(Error::Invalid(Reason::State)) => {
                        &&& dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& inv(lin)
                        &&& lin.is_child(p as nat)
                        &&& lin.partitions[p as nat].phase is Finalized
                        &&& lin.vp(v).run is Idle
                        &&& exists|k: int|
                            0 <= k < pairs@.len() && #[trigger] pairs@[k].0
                                == name::INITIAL_APIC_ID.0
                        &&& post == lin
                    },
                    Err(Error::Invalid(Reason::Parameter)) => {
                        &&& !dirty_wf(final(page)@)
                        &&& refreshed(pre@, lin, v)
                        &&& lin.is_child(p as nat)
                        &&& inv(lin)
                        &&& post == lin
                    },
                    Err(e) => {
                        &&& post == pre@
                        &&& final(page)@ == old(page)@
                        &&& match e {
                            Error::Invalid(Reason::VpIndex) => lin == pre@ && !pre@.has_vp(v),
                            Error::Invalid(Reason::VpState) => hold_failed(pre@, lin, v, me as nat),
                            _ => false,
                        }
                    },
                }
            }),
    {
        let (i, held, (target, tsc_target), before, lin) = match self.set_hold(
            p,
            index,
            pairs,
            me,
            pre,
        ) {
            Ok(found) => found,
            Err((e, lin)) => return (Err(e), pre, lin, Ghost(Output::None)),
        };
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost mid = self.vps.vps(p as nat)[index as nat];
        let slot = i as u16;
        proof {
            super::proofs::lemma_held_at(before@, *self, pre@, lin@, p as nat, index as nat, held);
            reveal(targets_found);
        }
        self.vps.copy_registers(slot, index, page);
        let mut fields: [(u32, u128); DIRTY_MAX] = blank();
        let n = match apic_fields(page, &mut fields) {
            Some(n) => n,
            None => {
                self.release_held(Ghost(p), Ghost(index), held, pre, before, lin);
                return (Err(Error::Invalid(Reason::Parameter)), lin, lin, Ghost(Output::None));
            },
        };
        let changed = fields_prefix(&fields, n, Ghost(page@));
        // `InitialApicId` takes a pair only in setup (docs/abi.md, "Stage B").
        if held && lookup(pairs, INITIAL_APIC_ID.0).is_some() {
            self.release_held(Ghost(p), Ghost(index), held, pre, before, lin);
            proof {
                proofs::lemma_initial_named(pairs);
            }
            return (Err(Error::Invalid(Reason::State)), lin, lin, Ghost(Output::None));
        }
        let mut records: [(u32, u128); PAIRS] = blank();
        let m = record_pairs(pairs, &mut records);
        let rec = record_prefix(&records, m, Ghost(pairs@));
        proof {
            proofs::lemma_record_entries::<V>(mid, pairs@);
            proofs::lemma_apic_lists::<V>(pairs, rec, changed);
        }
        let state = taken_state(&self.vps, slot, index, changed, Ghost(p as nat));
        let (origins, origin) = origins_ok(&self.vps, slot, index, pairs);
        if !origins || !records_ok(&self.vps, slot, index, rec) || !regs::taken_ok(
            &self.vps,
            slot,
            index,
            changed,
            state,
        ) || !regs::values_ok(&self.vps, slot, index, rec, changed, state) || target.is_err()
            || tsc_target.is_err() {
            self.release_held(Ghost(p), Ghost(index), held, pre, before, lin);
            proof {
                proofs::lemma_apic_unchecked::<V>(
                    pre@,
                    lin@,
                    v,
                    pairs,
                    changed,
                    state,
                    rec,
                    target,
                    tsc_target,
                    origins,
                );
            }
            return (Err(Error::Invalid(Reason::RegisterValue)), lin, lin, Ghost(Output::None));
        }
        self.write_apic_registers(
            Ghost(p),
            index,
            i,
            pairs,
            rec,
            changed,
            state,
            origin,
            held,
            target,
            tsc_target,
            Ghost(me),
            pre,
            before,
            lin,
        )
    }

    /// The writes of `set_apic_registers`, once the values that the VP's record takes passed
    /// their checks: the input's `pairs` that the VP's APIC side holds go there, in their order,
    /// through the VP port (`Vps::set_apic`), all or none, and then the record's pairs `rec` over
    /// the register page's fields `changed`, with the interrupt state `state` that a dirty RIP
    /// takes, the PIC origin `origin` that the pairs leave, the TSC offset, and the synthetic MSRs,
    /// with the hypercall page at `target` and the reference TSC page at `tsc_target` if the pairs
    /// move them. The call takes effect where the side's write found the VP.
    #[allow(clippy::too_many_arguments, reason = "the call's inputs, what the checks found, and its ghost state")]
    #[verifier::spinoff_prover]
    fn write_apic_registers(
        &mut self,
        Ghost(p): Ghost<u64>,
        index: u32,
        i: usize,
        pairs: &[(u32, u128)],
        rec: &[(u32, u128)],
        changed: &[(u32, u128)],
        state: Option<u128>,
        origin: Option<u128>,
        held: bool,
        target: Result<Option<u64>, ()>,
        tsc_target: Result<Option<u64>, ()>,
        Ghost(me): Ghost<u32>,
        Ghost(pre): Ghost<State>,
        Ghost(before): Ghost<Self>,
        Ghost(lin): Ghost<State>,
    ) -> (r: (Result<(), Error>, Ghost<State>, Ghost<State>, Ghost<Output>))
        requires
            before.held_at(*old(self), pre, lin, p as nat, index as nat, held),
            before.child(p as nat).apic,
            stage_b(old(self).vps.vps(p as nat)[index as nat]),
            i == p,
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
            lists::<V>(rec@, changed@),
            dirty_list(changed@),
            rec@ == record_entries(pairs@, pairs@.len()),
            records_regs(pairs@),
            origin == origin_after(pairs@, pairs@.len()),
            ({
                let mid = old(self).vps.vps(p as nat)[index as nat];
                let d = regs_of(changed@);
                &&& record_valid(mid, pairs@, pairs@.len())
                &&& state matches Some(value) ==> value as int == super::spec::without_shadow(
                    reg_value::<V>(mid.regs, INTERRUPT_STATE as nat),
                )
                &&& state is Some == d.contains_key(RIP as nat)
                &&& valid_all::<V>(mid.cpuid, written(d, state, Map::empty()))
                &&& valid_all::<V>(mid.cpuid, written(d, state, regs_of(rec@)))
            }),
            ({
                let pr = regs_of(pairs@);
                pr.contains_key(HYPERCALL as nat) && pr[HYPERCALL as nat] <= u64::MAX as int
                    ==> hv_spec::exit::page_mapped(
                    pre.partitions[p as nat],
                    pr[HYPERCALL as nat] as nat,
                )
            }),
            target is Ok,
            target matches Ok(Some(f)) ==> crate::ports::spec::root_page(before.frames@, f as nat),
            ({
                let (pr, t) = (regs_of(pairs@), REFERENCE_TSC as nat);
                pr.contains_key(t) && pr[t] <= u64::MAX as int
                    ==> hv_spec::exit::time::tsc_page_mapped(pre.partitions[p as nat], pr[t] as nat)
            }),
            tsc_target matches Ok(Some(f)) ==> crate::ports::spec::root_page(
                before.frames@,
                f as nat,
            ),
            targets_mapped(pre.partitions[p as nat], regs_of(pairs@), target, tsc_target),
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), before),
            runs_settle(pre, r.2@, me as nat),
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                let (post, lin, out) = (r.1@, r.2@, r.3@);
                let d = regs_of(changed@);
                let call = apic_registers::<V>(lin, v, pairs@, d);
                let checks = apic_checks::<V>(lin, v, pairs@, d);
                &&& refreshed(pre, lin, v)
                &&& inv(lin)
                &&& lin.is_child(p as nat)
                &&& lin.partitions[p as nat].apic
                &&& match r.0 {
                    Ok(()) => {
                        &&& checks
                        &&& valid(lin, call)
                        &&& output(lin, call, out)
                        &&& post == model::set_state(lin, v, call->regs, call->activity, out->value)
                    },
                    Err(Error::Invalid(Reason::RegisterValue)) => {
                        &&& !checks
                        &&& lin.vp(v).run is Idle
                        &&& post == lin
                    },
                    Err(_) => false,
                }
            }),
    {
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost mid = self.vps.vps(p as nat)[index as nat];
        let ghost d = regs_of(changed@);
        let slot = i as u16;
        proof {
            super::proofs::lemma_register_slot(before, pre, v);
        }
        let (ok, Ghost(found)) = self.vps.set_apic(slot, index, pairs);
        let ghost lin2 = pre.with_vp(v, found);
        proof {
            proofs::lemma_found(pre, v, mid, found);
            super::proofs::lemma_shut_read(pre.vp(v), mid, found, v.partition);
            super::proofs::lemma_settles(pre, lin2, v, me as nat);
            super::proofs::lemma_taken_written::<V>(found, d, state, Map::empty());
            proofs::lemma_taken_unfolded(changed, state);
            assert(self.vps.vps(p as nat)[index as nat].cpuid == mid.cpuid);
        }
        if !ok {
            if held {
                self.vps.release();
            }
            proof {
                assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                    index as nat,
                    found,
                ));
                super::proofs::lemma_refreshed(before, *self, pre, v);
                proofs::lemma_apic_refused::<V>(lin2, v, pairs, d);
            }
            return (
                Err(Error::Invalid(Reason::RegisterValue)),
                Ghost(lin2),
                Ghost(lin2),
                Ghost(Output::None),
            );
        }
        let ghost call = apic_registers::<V>(lin2, v, pairs@, d);
        proof {
            proofs::lemma_record_valid::<V>(mid, found, pairs@, pairs@.len());
            assert(pages_mapped(pre.partitions[v.partition], regs_of(pairs@))) by {
                reveal(pages_mapped);
            }
            proofs::lemma_apic_set::<V>(
                pre,
                lin2,
                v,
                pairs,
                changed,
                state,
                rec,
                origin,
                target,
                tsc_target,
            );
            assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                index as nat,
                self.vps.vps(p as nat)[index as nat],
            ));
        }
        let _offset = self.write_record(
            Ghost(p),
            index,
            i,
            rec,
            changed,
            state,
            origin,
            held,
            target,
            tsc_target,
            Ghost(pre),
            Ghost(before),
            Ghost(found),
            Ghost(call->regs),
            Ghost(call->activity),
        );
        let ghost out = offset_output(_offset);
        let ghost post = model::set_state(lin2, v, call->regs, call->activity, out->value);
        (Ok(()), Ghost(post), Ghost(lin2), Ghost(out))
    }

    /// The record's writes of `write_apic_registers`, once the APIC side of VP `index` of child `p`
    /// (slot `i`) took the input's pairs, which the call found as `found`: the record's pairs
    /// `rec` over the register page's fields `changed`, with the interrupt state `state` that a
    /// dirty RIP takes; the TSC offset, if `rec` sets the TSC, into the child's record and the VP
    /// port, which it returns; the hypercall page at `target` and the reference TSC page at
    /// `tsc_target` if the pairs move them; and the synthetic MSRs as `regs`, the call's registers,
    /// give them; then the VP's register page, and the VP's release if the call `held` it. The table
    /// then refines hv-spec's SetVpState of `regs` with `activity` on `pre`, with the VP as found
    /// (`proofs::lemma_apic_written`). Apart from
    /// `write_apic_registers`, the chain of the port's writes and the refinement that it gives are
    /// a query of their own (#2354).
    #[allow(clippy::too_many_arguments, reason = "the call's record, page and target, and its ghost state")]
    #[verifier::spinoff_prover]
    fn write_record(
        &mut self,
        Ghost(p): Ghost<u64>,
        index: u32,
        i: usize,
        rec: &[(u32, u128)],
        changed: &[(u32, u128)],
        state: Option<u128>,
        origin: Option<u128>,
        held: bool,
        target: Result<Option<u64>, ()>,
        tsc_target: Result<Option<u64>, ()>,
        Ghost(pre): Ghost<State>,
        Ghost(before): Ghost<Self>,
        Ghost(found): Ghost<hv_spec::state::Vp>,
        Ghost(regs): Ghost<Regs>,
        Ghost(activity): Ghost<hv_spec::state::Activity>,
    ) -> (offset: Option<u64>)
        requires
            i == p,
            p <= u16::MAX,
            before.refines(pre),
            before.live(p as nat),
            before.child(p as nat).apic,
            before.vps.held() is None,
            before.vps.vps(p as nat).contains_key(index as nat),
            found.run == before.vps.vps(p as nat)[index as nat].run,
            stage_b(found),
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            *old(self) == (Partitions { vps: old(self).vps, ..before }),
            old(self).vps.wf(),
            old(self).vps.cpus() == before.vps.cpus(),
            old(self).vps.enterable() == before.vps.enterable(),
            old(self).vps.held() == (if held {
                Some(VpRef { partition: p as nat, index: index as nat })
            } else {
                None::<VpRef>
            }),
            held || old(self).vps.phase(p as nat) == Some(hv_spec::state::Phase::Setup),
            forall|q: nat| #[trigger] old(self).vps.phase(q) == before.vps.phase(q),
            forall|q: nat| q != p ==> #[trigger] old(self).vps.vps(q) == before.vps.vps(q),
            forall|q: nat| #[trigger] old(self).vps.metadata(q) == before.vps.metadata(q),
            forall|q: nat| #[trigger] old(self).vps.tsc_offset(q) == before.vps.tsc_offset(q),
            forall|q: nat| #[trigger] old(self).vps.msrs(q) == before.vps.msrs(q),
            forall|q: nat| #[trigger]
                old(self).vps.hypercall_page(q) == before.vps.hypercall_page(q),
            old(self).vps.vps(p as nat) == before.vps.vps(p as nat).insert(
                index as nat,
                old(self).vps.vps(p as nat)[index as nat],
            ),
            lists::<V>(rec@, changed@),
            stage_b(old(self).vps.vps(p as nat)[index as nat]),
            origin matches Some(value) ==> value < 2,
            ({
                let y = old(self).vps.vps(p as nat)[index as nat];
                let w = written(regs_of(changed@), state, regs_of(rec@));
                &&& valid_all::<V>(y.cpuid, w)
                &&& (Vp {
                    regs: marked_origin(
                        origin_kept(
                            y,
                            regs_of(rec@),
                            y.regs.union_prefer_right(
                                w.remove(TSC as nat).remove_keys(
                                    hv_spec::hypercall::vp::page_registers(),
                                ),
                            ),
                        ),
                        origin,
                    ),
                    ..y
                }) == (Vp {
                    regs: found.regs.union_prefer_right(
                        hv_spec::hypercall::vp::own_regs(hv_spec::abi::apic::kept(regs)).remove(
                            tsc_register(),
                        ),
                    ),
                    activity,
                    events: hv_spec::abi::apic::set_irr(
                        hv_spec::hypercall::vp::unlatched(found.events, regs),
                        regs,
                    ),
                    ..found
                })
            }),
            target matches Ok(Some(f)) ==> crate::ports::spec::root_page(before.frames@, f as nat),
            tsc_target matches Ok(Some(f)) ==> crate::ports::spec::root_page(
                before.frames@,
                f as nat,
            ),
            record_regs_agree(regs, regs_of(rec@)),
            targets_mapped(pre.partitions[p as nat], regs, target, tsc_target),
        ensures
            ({
                let v = VpRef { partition: p as nat, index: index as nat };
                final(self).refines(
                    model::set_state(
                        pre.with_vp(v, found),
                        v,
                        regs,
                        activity,
                        offset_output(offset)->value,
                    ),
                )
            }),
            crate::partition::o1::call::kept(*final(self), before),
            offset is Some == regs_of(rec@).contains_key(TSC as nat),
    {
        proof {
            reveal(record_regs_agree);
        }
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let slot = i as u16;
        regs::write(&mut self.vps, slot, index, rec, changed, state);
        write_origin(&mut self.vps, slot, index, origin);
        let mut offset = None;
        if let Some(value) = lookup(rec, TSC) {
            let o = (value as u64).wrapping_sub(self.vps.tsc());
            let child = self.children[i].take().unwrap();
            self.children[i] = Some(Child { tsc_offset: Some(o), ..child });
            offset = Some(o);
        }
        proof {
            assert(targets_rooted(self.frames@, target, tsc_target)) by {
                reveal(targets_rooted);
            }
        }
        let set = (lookup(rec, HYPERCALL), lookup(rec, GUEST_OS_ID), lookup(rec, REFERENCE_TSC));
        regs::write_page_regs(
            &mut self.vps,
            &self.frames,
            slot,
            set,
            target,
            tsc_target,
            offset,
            Ghost(regs),
            Ghost(pre.partitions[p as nat]),
        );
        self.vps.rewrite_page(slot, index);
        if held {
            self.vps.release();
        }
        proof {
            assert(self.children@ =~= before.children@.update(i as int, self.children@[i as int]));
            assert(self.vps.vps(p as nat) =~= before.vps.vps(p as nat).insert(
                index as nat,
                self.vps.vps(p as nat)[index as nat],
            ));
            proofs::lemma_apic_written(
                before,
                *self,
                pre,
                v,
                found,
                regs,
                activity,
                offset,
                offset_output(offset)->value,
            );
        }
        offset
    }
}

/// The output of a SetVpRegisters that set the partition's TSC offset to `offset`, if it set one.
spec fn offset_output(offset: Option<u64>) -> Output {
    match offset {
        Some(o) => Output::Value { value: o as int },
        None => Output::None,
    }
}

/// Whether the IDs `ids` of the slots that `present` marks differ pairwise.
fn distinct(ids: &[u32; SLOTS], present: &[bool; SLOTS]) -> (r: bool)
    ensures
        r == (forall|i: int, j: int|
            #![trigger ids@[i], ids@[j]]
            0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present@[i] && present@[j] ==> ids@[i]
                != ids@[j]),
{
    let mut a: usize = 0;
    while a < SLOTS
        invariant
            a <= SLOTS,
            forall|i: int, j: int|
                #![trigger ids@[i], ids@[j]]
                0 <= i < a && 0 <= j < SLOTS && i != j && present@[i] && present@[j] ==> ids@[i]
                    != ids@[j],
        decreases SLOTS - a,
    {
        if present[a] {
            let mut b: usize = a + 1;
            while b < SLOTS
                invariant
                    a < b <= SLOTS,
                    present@[a as int],
                    forall|i: int, j: int|
                        #![trigger ids@[i], ids@[j]]
                        0 <= i < a && 0 <= j < SLOTS && i != j && present@[i] && present@[j]
                            ==> ids@[i] != ids@[j],
                    forall|j: int|
                        #![trigger ids@[j]]
                        a < j < b && present@[j] ==> ids@[a as int] != ids@[j],
                decreases SLOTS - b,
            {
                if present[b] && ids[a] == ids[b] {
                    proof {
                        assert(present@[a as int] && present@[b as int] && ids@[a as int]
                            == ids@[b as int]);
                    }
                    return false;
                }
                b += 1;
            }
        }
        a += 1;
    }
    true
}

} // verus!
