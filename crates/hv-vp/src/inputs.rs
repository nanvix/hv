// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The register-page fields that a VMM changed for a dispatch, and the event that it asks hv to
//! inject (docs/abi.md, "The run page"). A dispatch takes the fields into the VP's record (`take`)
//! before it checks the VP for an entry, and puts back what they replaced (`restore`) if the check
//! fails, so a DispatchVp that fails leaves the VP's registers as they were.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
use hv_virt::event::Injection;

use crate::directory::Records;
use crate::record::Record;
#[cfg(verus_only)]
use crate::record::spec::{checkable, ready};
#[cfg(verus_only)]
use crate::vps::regs::Loc;
#[cfg(verus_only)]
use crate::vps::regs::proofs::lemma_loc_injective;
#[cfg(verus_only)]
use crate::vps::regs::spec::{
    area, at, fits, held, interrupt_bits, kept, loc, names, placed, value,
};
use crate::vps::regs::{read, write};
#[cfg(verus_only)]
use crate::vps::xsave::proofs::lemma_rest_kept;
#[cfg(verus_only)]
use crate::vps::xsave::spec::{mxcsr_loaded, xstate_ok};
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::without_shadow;
#[cfg(verus_only)]
use hv_spec::abi::reg_value;
#[cfg(verus_only)]
use hv_spec::abi::xsave::{XSAVE_REST, area_size, mxcsr_byte};
#[cfg(verus_only)]
use hv_spec::prim::{RegId, Regs};
#[cfg(verus_only)]
use hv_spec::state::Event;

verus! {

/// The most fields that a register page holds: the 16 general registers, RIP, RFLAGS, XMM0 to
/// XMM5, and the six segment registers.
pub const MAX_FIELDS: usize = 30;

/// The register-page fields that the VMM changed for a dispatch, which the host read once each: the
/// first `len` of `fields`, as the register names and values that SetVpRegisters would take; and
/// the event that the run page's injection asks hv to inject, if any.
pub struct Inputs {
    pub fields: [(u32, u128); MAX_FIELDS],
    pub len: usize,
    pub event: Option<Injection>,
}

/// Event `e` is one that a run page's injection may ask for: an NMI, or an external interrupt with
/// a vector from 16 to 255 (docs/abi.md, the run page's injection), as hv-spec's decode takes it.
pub open spec fn spec_event_ok(e: Option<Injection>) -> bool {
    match e {
        Some(Injection::Interrupt { vector }) => vector >= 16,
        Some(Injection::Nmi) | None => true,
        _ => false,
    }
}

/// `spec_event_ok`.
#[verifier::when_used_as_spec(spec_event_ok)]
pub fn event_ok(e: Option<Injection>) -> (r: bool)
    ensures
        r == spec_event_ok(e),
{
    match e {
        Some(Injection::Interrupt { vector }) => vector >= 16,
        Some(Injection::Nmi) | None => true,
        _ => false,
    }
}

impl Inputs {
    /// Each field is a register-page field with a value of its width, in increasing order of name,
    /// as the register page lists them.
    pub open spec fn wf(self) -> bool {
        &&& self.len <= MAX_FIELDS
        &&& forall|k: int|
            0 <= k < self.len ==> field(#[trigger] self.fields@[k].0, self.fields@[k].1)
        &&& forall|j: int, k: int|
            #![trigger self.fields@[j], self.fields@[k]]
            0 <= j < k < self.len ==> self.fields@[j].0 < self.fields@[k].0
    }

    /// The fields' names.
    pub open spec fn names(self) -> Seq<u32> {
        Seq::new(self.len as nat, |k: int| self.fields@[k].0)
    }

    /// RIP is among the fields, so taking them ends an STI or MOV SS interrupt shadow.
    pub open spec fn rip(self) -> bool {
        exists|k: int| 0 <= k < self.len && #[trigger] self.fields@[k].0 == name::RIP.0
    }

    /// Taking the fields leaves register `n` alone: it's none of theirs, nor the rest of the XSAVE
    /// state, nor the interrupt state when RIP is among them.
    pub open spec fn spares(self, n: RegId) -> bool {
        &&& n != XSAVE_REST
        &&& none_of(loc(n), self.names(), 0, self.len as int)
        &&& !(self.rip() && loc(n) == Loc::Interrupt)
    }
}

/// Record `after` is `before` with the fields of `inputs` taken, as SetVpRegisters takes them (hv-
/// spec's `take_inputs` of `taken`): each field's place holds the field's value; with RIP among
/// them, the interrupt state holds its value without a shadow; and every other place holds
/// `before`'s.
pub open spec fn took<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    inputs: Inputs,
) -> bool {
    &&& forall|k: int|
        0 <= k < inputs.len ==> at(after, loc(#[trigger] inputs.fields@[k].0 as nat))
            == inputs.fields@[k].1 as int
    &&& inputs.rip() ==> at(after, Loc::Interrupt) == without_shadow(at(before, Loc::Interrupt))
    &&& forall|m: Loc|
        #![trigger at(after, m)]
        placed(m) && none_of(m, inputs.names(), 0, inputs.len as int) && !(inputs.rip() && m
            == Loc::Interrupt) ==> at(after, m) == at(before, m)
}

/// What `take` replaced in a record: the value before of each field that it took, and of the
/// interrupt state if a change of RIP ended an interrupt shadow.
pub struct Undo {
    names: [u32; MAX_FIELDS],
    olds: [u128; MAX_FIELDS],
    len: usize,
    interrupt: Option<u128>,
}

/// Register `n` is a field of the register page: a general register, RIP, RFLAGS, XMM0 to XMM5, or
/// ES, CS, SS, DS, FS, or GS.
pub open spec fn page_register(n: u32) -> bool {
    ||| name::RAX.0 <= n <= name::RFLAGS.0
    ||| name::XMM0.0 <= n < name::XMM0.0 + 6
    ||| name::ES.0 <= n <= name::GS.0
}

/// `v` is a value of register-page field `n`: 64 bits for the general registers, RIP, and RFLAGS.
pub open spec fn field(n: u32, v: u128) -> bool {
    &&& page_register(n)
    &&& name::RAX.0 <= n <= name::RFLAGS.0 ==> v < 0x1_0000_0000_0000_0000
}

/// `field`.
fn is_field(n: u32, v: u128) -> (ok: bool)
    ensures
        ok == field(n, v),
{
    if (name::RAX.0..=name::RFLAGS.0).contains(&n) {
        v < 0x1_0000_0000_0000_0000
    } else {
        (name::XMM0.0..name::XMM0.0 + 6).contains(&n) || (name::ES.0..=name::GS.0).contains(&n)
    }
}

/// A register-page field's value fits the field's place in a record.
proof fn lemma_field_fits(n: u32, v: u128)
    requires
        field(n, v),
    ensures
        fits(loc(n as nat), v as int),
{
}

/// A register-page field's place in a record holds a value that fits it.
proof fn lemma_held_fits<B: ControlBlock>(rec: Record<B>, n: u32)
    requires
        page_register(n),
    ensures
        fits(loc(n as nat), at(rec, loc(n as nat))),
{
}

/// The interrupt state's name is its place's.
proof fn lemma_interrupt_loc()
    ensures
        loc(name::INTERRUPT_STATE.0 as nat) == Loc::Interrupt,
{
}

/// Distinct register-page fields have distinct places, each one where a register is, and none is
/// nowhere, nor the interrupt state's, XCR0's, the pending interruption's, or pending event 0's;
/// and no field is the rest of the XSAVE state.
proof fn lemma_field_places(n1: u32, n2: u32)
    requires
        page_register(n1),
        page_register(n2),
    ensures
        n1 != n2 ==> loc(n1 as nat) != loc(n2 as nat),
        placed(loc(n1 as nat)),
        !(loc(n1 as nat) is Zero),
        loc(n1 as nat) != Loc::Interrupt,
        loc(n1 as nat) != Loc::Xcr0,
        loc(n1 as nat) != Loc::Pending,
        loc(n1 as nat) != Loc::Event,
        n1 as nat != XSAVE_REST,
{
}

/// An interrupt state reads as below 4: its interrupt shadow and NMI blocking.
pub(crate) proof fn lemma_interrupt_small(shadow: bool, nmi: bool)
    ensures
        interrupt_bits(shadow, nmi) < 4,
{
    assert(interrupt_state::INTERRUPT_SHADOW == 1 && interrupt_state::NMI_MASKED == 2)
        by (compute_only);
    assert((1u64 | 2u64) == 3u64) by (bit_vector);
    assert((1u64 | 0u64) == 1u64) by (bit_vector);
    assert((0u64 | 2u64) == 2u64) by (bit_vector);
    assert((0u64 | 0u64) == 0u64) by (bit_vector);
}

/// Keeping a record's other parts across two changes keeps them across both.
pub(crate) proof fn lemma_kept_trans<B: ControlBlock>(a: Record<B>, b: Record<B>, c: Record<B>)
    requires
        kept(a, b),
        kept(b, c),
    ensures
        kept(a, c),
{
    assert forall|k: int|
        0 <= k < area(a).len() && !(160 <= k < 416) && k != 512 && !mxcsr_byte(
            k,
        ) implies #[trigger] area(c)[k] == area(a)[k] by {
        assert(area(b)[k] == area(a)[k]);
    }
    assert forall|k: int| 24 <= k < 28 implies #[trigger] mxcsr_loaded(area(c), k) == mxcsr_loaded(
        area(a),
        k,
    ) by {
        assert(mxcsr_loaded(area(b), k) == mxcsr_loaded(area(a), k));
    }
}

/// A record keeps its own other parts (`kept`).
pub(crate) proof fn lemma_kept_same<B: ControlBlock>(a: Record<B>)
    ensures
        kept(a, a),
{
}

/// A record that keeps another's other parts (`kept`) is as well formed as it, as idle, and as
/// checkable: `kept` carries what `record::spec::ready` reads of the control block. It also has the
/// other's stage, activity, last CPU, areas, and limits, for a proof that doesn't look into `kept`
/// (`dispatch::dispatch`).
pub proof fn lemma_kept_idle<B: ControlBlock>(a: Record<B>, b: Record<B>, caps: Caps)
    requires
        kept(a, b),
    ensures
        a.wf() ==> b.wf(),
        a.idle(caps) ==> b.idle(caps),
        checkable(a, caps) ==> checkable(b, caps),
        b.apic == a.apic,
        b.block.guest().activity == a.block.guest().activity,
        b.last_cpu == a.last_cpu,
        b.keeps_areas(a),
        b.limits == a.limits,
{
    reveal(ready);
}

/// Every name's place is one where a register is (`regs::locate` says so of every `u32` name).
pub proof fn lemma_loc_placed(n: nat)
    ensures
        placed(loc(n)),
{
}

/// A record that holds `before`'s value in every place, and keeps its other parts and its mark of
/// the PIC's delivery, as `restore` leaves it, has `before`'s view (#912), whatever the events: a
/// refused DispatchVp changes no state of hv-spec's VP (T7). XSAVE_REST agrees too, since `rest`
/// reads MXCSR as XRSTORS loads it and masks XSTATE_BV's SSE bit, which `kept` keeps; it needs the
/// area to hold the components' layout, as every VP's does.
pub proof fn lemma_restored_view<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    events: Set<Event>,
)
    requires
        kept(before, after),
        after.redo_pic == before.redo_pic,
        forall|m: Loc| #![trigger at(after, m)] placed(m) ==> at(after, m) == at(before, m),
        area_size(before.limits.features) <= area(before).len(),
    ensures
        after.view(events) == before.view(events),
{
    let e = before.limits.features;
    let (a, b) = (area(after), area(before));
    assert forall|k: int|
        0 <= k < area_size(e) && !(24 <= k < 28) && !(160 <= k < 416) && k
            != 512 implies #[trigger] a[k] == b[k] by {
        assert(!mxcsr_byte(k));
    }
    lemma_rest_kept(e, a, b);
    assert forall|n: RegId| #[trigger] names().contains(n) && n != XSAVE_REST implies value(
        after,
        n,
    ) == value(before, n) by {
        lemma_loc_placed(n);
    }
    assert(held(after, after.limits.features) =~= held(before, e));
}

/// A record that `take` made from `before` (`took`), keeping its other parts and its mark of the
/// PIC's delivery, has `before`'s view but for the registers that the fields set and, with RIP
/// among them, the interrupt state without its shadow: hv-spec's `take_inputs` of `taken`,
/// register by register (T7).
pub proof fn lemma_taken_view<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    inputs: Inputs,
    events: Set<Event>,
)
    requires
        inputs.wf(),
        kept(before, after),
        after.redo_pic == before.redo_pic,
        took(before, after, inputs),
        area_size(before.limits.features) <= area(before).len(),
    ensures
        ({
            let (v, w) = (before.view(events), after.view(events));
            &&& w.run == v.run && w.activity == v.activity && w.events == v.events
            &&& w.cpuid == v.cpuid && w.run_page == v.run_page
            &&& forall|k: int|
                0 <= k < inputs.len ==> reg_value(w.regs, #[trigger] inputs.fields@[k].0 as nat)
                    == inputs.fields@[k].1 as int
            &&& inputs.rip() ==> reg_value(w.regs, name::INTERRUPT_STATE.0 as nat)
                == without_shadow(reg_value(v.regs, name::INTERRUPT_STATE.0 as nat))
            &&& reg_value(w.regs, XSAVE_REST) == reg_value(v.regs, XSAVE_REST)
            &&& forall|n: RegId|
                #![trigger names().contains(n)]
                names().contains(n) && inputs.spares(n) ==> reg_value(w.regs, n) == reg_value(
                    v.regs,
                    n,
                )
        }),
{
    let e = before.limits.features;
    let (a, b) = (area(after), area(before));
    let (v, w) = (before.view(events), after.view(events));
    assert forall|k: int|
        0 <= k < area_size(e) && !(24 <= k < 28) && !(160 <= k < 416) && k
            != 512 implies #[trigger] a[k] == b[k] by {
        assert(!mxcsr_byte(k));
    }
    lemma_rest_kept(e, a, b);
    assert(names().contains(XSAVE_REST));
    assert forall|k: int| 0 <= k < inputs.len implies reg_value(
        w.regs,
        #[trigger] inputs.fields@[k].0 as nat,
    ) == inputs.fields@[k].1 as int by {
        assert(names().contains(inputs.fields@[k].0 as nat));
    }
    lemma_interrupt_loc();
    assert(names().contains(name::INTERRUPT_STATE.0 as nat));
    // No field is the pending interruption, whose place the PIC origin reads.
    assert forall|j: int| 0 <= j < inputs.len implies Loc::Pending != loc(
        #[trigger] inputs.names()[j] as nat,
    ) by {
        let n = inputs.names()[j] as nat;
        assert(field(inputs.fields@[j].0, inputs.fields@[j].1));
        if loc(n) == Loc::Pending {
            lemma_loc_injective(n, name::PENDING_INTERRUPTION.0 as nat);
        }
    }
    assert(at(after, Loc::Pending) == at(before, Loc::Pending));
    assert forall|n: RegId|
        #![trigger names().contains(n)]
        names().contains(n) && inputs.spares(n) implies reg_value(w.regs, n) == reg_value(
        v.regs,
        n,
    ) by {
        lemma_loc_placed(n);
    }
}

/// The registers that the fields of `inputs` set, by name, with the fields' values: hv-spec's
/// `dirty` of the register page from which the host read them.
pub open spec fn fields_of(inputs: Inputs) -> Regs {
    Map::new(
        Seq::new(inputs.len as nat, |k: int| inputs.fields@[k].0 as nat).to_set(),
        |n: RegId|
            inputs.fields@[choose|k: int|
                0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n].1 as int,
    )
}

/// `fields_of(inputs)` has the registers of the fields.
pub(crate) proof fn lemma_fields_of(inputs: Inputs)
    ensures
        forall|n: RegId| #[trigger]
            fields_of(inputs).contains_key(n) <==> exists|k: int|
                0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n,
{
    let names = Seq::new(inputs.len as nat, |k: int| inputs.fields@[k].0 as nat);
    names.to_set_ensures();
    assert forall|n: RegId| #[trigger]
        fields_of(inputs).contains_key(n) <==> exists|k: int|
            0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n by {
        if exists|k: int| 0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n {
            let k = choose|k: int|
                0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n;
            assert(names[k] == n);
        }
    }
}

/// The registers that DispatchVp takes from the fields of `inputs` into a VP whose registers are
/// `regs`, as hv-spec's decode of its register page takes them (`abi::decode::vp::taken`): the
/// fields, and with RIP among them the interrupt state without its shadow.
pub open spec fn dirty_of(inputs: Inputs, regs: Regs) -> Regs {
    let state = name::INTERRUPT_STATE.0 as nat;
    if inputs.rip() {
        fields_of(inputs).insert(state, without_shadow(reg_value(regs, state)))
    } else {
        fields_of(inputs)
    }
}

/// A record that `take` made from `before` has the registers of `before`'s view with the fields'
/// registers taken over them, as hv-spec's `take_inputs` takes them (`dirty_of`, T7), and keeps
/// `before`'s delivery to redo, as its pending interruption, and its pending event 0.
pub proof fn lemma_taken_regs<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    inputs: Inputs,
    events: Set<Event>,
)
    requires
        inputs.wf(),
        kept(before, after),
        after.redo_pic == before.redo_pic,
        took(before, after, inputs),
        area_size(before.limits.features) <= area(before).len(),
    ensures
        after.view(events).regs == before.view(events).regs.union_prefer_right(
            dirty_of(inputs, before.view(events).regs),
        ),
        at(after, Loc::Pending) == at(before, Loc::Pending),
        after.event0 == before.event0,
{
    lemma_taken_view(before, after, inputs, events);
    lemma_fields_of(inputs);
    let (v, w) = (before.view(events).regs, after.view(events).regs);
    let state = name::INTERRUPT_STATE.0 as nat;
    let d = dirty_of(inputs, v);
    let u = v.union_prefer_right(d);
    lemma_interrupt_loc();
    assert(names().contains(state));
    assert forall|j: int| 0 <= j < inputs.len implies {
        &&& Loc::Pending != loc(#[trigger] inputs.names()[j] as nat)
        &&& Loc::Event != loc(inputs.names()[j] as nat)
    } by {
        assert(field(inputs.fields@[j].0, inputs.fields@[j].1));
        lemma_field_places(inputs.fields@[j].0, inputs.fields@[j].0);
    }
    assert(at(after, Loc::Pending) == at(before, Loc::Pending));
    assert(at(after, Loc::Event) == at(before, Loc::Event));
    assert forall|n: RegId| #[trigger] d.contains_key(n) implies names().contains(n) by {
        if n != state {
            let k = choose|k: int|
                0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n;
            assert(names().contains(inputs.fields@[k].0 as nat));
        }
    }
    assert forall|n: RegId| #[trigger] names().contains(n) implies w[n] == u[n] by {
        if exists|k: int| 0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n {
            let k = choose|k: int|
                0 <= k < inputs.len && #[trigger] inputs.fields@[k].0 as nat == n;
            let j = choose|j: int|
                0 <= j < inputs.len && #[trigger] inputs.fields@[j].0 as nat == n;
            assert(j == k) by {
                if j < k {
                    assert(inputs.fields@[j].0 < inputs.fields@[k].0);
                } else if k < j {
                    assert(inputs.fields@[k].0 < inputs.fields@[j].0);
                }
            }
            assert(field(inputs.fields@[k].0, inputs.fields@[k].1));
            lemma_field_places(inputs.fields@[k].0, inputs.fields@[k].0);
            assert(n != state);
            assert(reg_value(w, inputs.fields@[k].0 as nat) == inputs.fields@[k].1 as int);
        } else if inputs.rip() && n == state {
        } else if n == XSAVE_REST {
        } else {
            assert(!d.contains_key(n));
            assert forall|j: int| 0 <= j < inputs.len implies loc(n) != loc(
                #[trigger] inputs.names()[j] as nat,
            ) by {
                let m = inputs.fields@[j].0;
                assert(field(m, inputs.fields@[j].1));
                lemma_field_places(m, m);
                if loc(n) == loc(m as nat) {
                    lemma_loc_injective(n, m as nat);
                }
            }
            if loc(n) == Loc::Interrupt {
                lemma_loc_injective(n, state);
            }
            assert(inputs.spares(n));
        }
    }
    assert(w =~= u);
}

/// Place `m` is none of the places of the names in `names[from..to]`.
pub open spec fn none_of(m: Loc, names: Seq<u32>, from: int, to: int) -> bool {
    forall|j: int| from <= j < to ==> m != loc(#[trigger] names[j] as nat)
}

/// Record `rec` holds `before`'s value in every place but those of the names in `names[from..to]`.
pub open spec fn same_but<B: ControlBlock>(
    rec: Record<B>,
    before: Record<B>,
    names: Seq<u32>,
    from: int,
    to: int,
) -> bool {
    forall|m: Loc|
        #![trigger at(rec, m)]
        placed(m) && none_of(m, names, from, to) ==> at(rec, m) == at(before, m)
}

impl Undo {
    /// Place `m` is none of those that `self` puts back: a field's that it names, or the interrupt
    /// state's if it holds it.
    pub closed spec fn other(self, m: Loc) -> bool {
        &&& none_of(m, self.names@, 0, self.len as int)
        &&& !(self.interrupt is Some && m == Loc::Interrupt)
    }

    /// `self` holds what a `take` from record `before` replaced: `before`'s value of each
    /// register-page field that it names, which fits its place, and of the interrupt state if it
    /// holds it.
    pub closed spec fn saved<B: ControlBlock>(self, before: Record<B>) -> bool {
        &&& self.len <= MAX_FIELDS
        &&& forall|k: int|
            0 <= k < self.len ==> {
                &&& page_register(self.names@[k])
                &&& fits(loc(self.names@[k] as nat), self.olds@[k] as int)
                &&& self.olds@[k] as int == #[trigger] at(before, loc(self.names@[k] as nat))
            }
        &&& self.interrupt matches Some(v) ==> v < 4 && v as int == at(before, Loc::Interrupt)
    }

    /// `self` puts back what a `take` from record `before` replaced, which gave a record whose
    /// places `after` has: `self` holds what the take replaced (`saved`), and `after` holds
    /// `before`'s value in every other place (`other`).
    pub closed spec fn undoes<B: ControlBlock>(self, before: Record<B>, after: Record<B>) -> bool {
        &&& self.saved(before)
        &&& forall|m: Loc|
            #![trigger at(after, m)]
            placed(m) && self.other(m) ==> at(after, m) == at(before, m)
    }
}

/// What `u` puts back of a `take` from record `before` that gave a record with `a`'s places, it
/// puts back of one that gave `b`'s, which holds `a`'s value in every place: so after a dispatch
/// refuses a stage B VP's latched state, whose record takes back its values from before the
/// latches (`signal::child::restore`), `restore` still undoes the take.
pub proof fn lemma_undoes_same<B: ControlBlock>(
    u: Undo,
    before: Record<B>,
    a: Record<B>,
    b: Record<B>,
)
    requires
        u.undoes(before, a),
        forall|m: Loc| #![trigger at(b, m)] placed(m) ==> at(b, m) == at(a, m),
    ensures
        u.undoes(before, b),
{
    assert forall|m: Loc| #![trigger at(b, m)] placed(m) && u.other(m) implies at(b, m) == at(
        before,
        m,
    ) by {
        assert(at(b, m) == at(a, m));
    }
}

/// Takes the fields of `inputs` into record `rec`, as SetVpRegisters would set them: a change of
/// RIP also ends an STI or MOV SS interrupt shadow, keeping NMI blocking (docs/abi.md, "The run
/// page"). Returns what it replaced, for `restore`, or none, with nothing changed, if a field isn't
/// one of the register page's, its value doesn't fit it, or the fields aren't in increasing order
/// of name, as the register page lists them.
pub fn take<B: ControlBlock, M: Records<Record<B>>>(rec: &mut Record<B>, inputs: &Inputs) -> (u:
    Option<Undo>)
    requires
        old(rec).areas::<M>(),
    ensures
        final(rec).areas::<M>(),
        u is None ==> *final(rec) == *old(rec) && !inputs.wf(),
        final(rec).redo_pic == old(rec).redo_pic,
        u matches Some(u) ==> {
            &&& inputs.wf()
            &&& kept(*old(rec), *final(rec))
            &&& took(*old(rec), *final(rec), *inputs)
            &&& u.undoes(*old(rec), *final(rec))
        },
        xstate_ok(*old(rec)) ==> xstate_ok(*final(rec)),
{
    let len = inputs.len;
    if len > MAX_FIELDS {
        return None;
    }
    let mut k: usize = 0;
    while k < len
        invariant
            len == inputs.len <= MAX_FIELDS,
            k <= len,
            *rec == *old(rec),
            rec.areas::<M>(),
            forall|j: int|
                0 <= j < k ==> field(#[trigger] inputs.fields@[j].0, inputs.fields@[j].1),
            forall|i: int, j: int|
                #![trigger inputs.fields@[i], inputs.fields@[j]]
                0 <= i < j < k ==> inputs.fields@[i].0 < inputs.fields@[j].0,
        decreases len - k,
    {
        if !is_field(inputs.fields[k].0, inputs.fields[k].1) {
            return None;
        }
        if k > 0 && inputs.fields[k - 1].0 >= inputs.fields[k].0 {
            return None;
        }
        proof {
            assert forall|i: int, j: int|
                #![trigger inputs.fields@[i], inputs.fields@[j]]
                0 <= i < j < k + 1 implies inputs.fields@[i].0 < inputs.fields@[j].0 by {
                if j == k && i < k - 1 {
                    assert(inputs.fields@[i].0 < inputs.fields@[k - 1].0);
                }
            }
        }
        k += 1;
    }
    let mut names = [0u32;MAX_FIELDS];
    let mut olds = [0u128;MAX_FIELDS];
    let mut rip = false;
    k = 0;
    while k < len
        invariant
            len == inputs.len <= MAX_FIELDS,
            k <= len,
            *rec == *old(rec),
            rec.areas::<M>(),
            inputs.wf(),
            forall|j: int| 0 <= j < k ==> #[trigger] names@[j] == inputs.fields@[j].0,
            forall|j: int|
                0 <= j < k ==> #[trigger] olds@[j] as int == at(*rec, loc(names@[j] as nat)),
            rip == exists|j: int| 0 <= j < k && #[trigger] inputs.fields@[j].0 == name::RIP.0,
        decreases len - k,
    {
        let n = inputs.fields[k].0;
        names[k] = n;
        olds[k] = read::<B, M>(rec, n);
        if n == name::RIP.0 {
            rip = true;
        }
        k += 1;
    }
    proof {
        lemma_interrupt_loc();
    }
    let interrupt = if rip {
        let v = read::<B, M>(rec, name::INTERRUPT_STATE.0);
        proof {
            lemma_interrupt_small(rec.block.guest().shadow, rec.block.guest().nmi_blocked);
        }
        Some(v)
    } else {
        None
    };
    let ghost before = *rec;
    k = 0;
    while k < len
        invariant
            len == inputs.len <= MAX_FIELDS,
            k <= len,
            rec.areas::<M>(),
            kept(before, *rec),
            rec.redo_pic == before.redo_pic,
            inputs.wf(),
            forall|j: int| 0 <= j < len ==> #[trigger] names@[j] == inputs.fields@[j].0,
            forall|j: int|
                0 <= j < k ==> at(*rec, loc(#[trigger] names@[j] as nat))
                    == inputs.fields@[j].1 as int,
            same_but(*rec, before, names@, 0, k as int),
            xstate_ok(before) ==> xstate_ok(*rec),
        decreases len - k,
    {
        let (n, v) = inputs.fields[k];
        proof {
            lemma_field_fits(n, v);
            lemma_field_places(n, n);
        }
        let ghost mid = *rec;
        write::<B, M>(rec, n, v);
        proof {
            lemma_kept_trans(before, mid, *rec);
            assert(names@[k as int] == n);
            assert forall|m: Loc|
                #![trigger at(*rec, m)]
                placed(m) && none_of(m, names@, 0, k + 1) implies at(*rec, m) == at(before, m) by {
                assert(m != loc(names@[k as int] as nat));
                assert(at(mid, m) == at(before, m));
            }
            assert forall|j: int| 0 <= j < k + 1 implies at(*rec, loc(#[trigger] names@[j] as nat))
                == inputs.fields@[j].1 as int by {
                if j < k {
                    lemma_field_places(names@[j], n);
                    assert(at(mid, loc(names@[j] as nat)) == inputs.fields@[j].1 as int);
                }
            }
        }
        k += 1;
    }
    let ghost fields = *rec;
    if let Some(i) = interrupt {
        // Ending the shadow keeps NMI blocking, the interrupt state's bit 1.
        let ended = i & 2;
        proof {
            assert(i & 2 < 4) by (bit_vector);
            assert(i & 2 == if i >= 2 {
                2u128
            } else {
                0u128
            }) by (bit_vector)
                requires
                    i < 4,
            ;
        }
        write::<B, M>(rec, name::INTERRUPT_STATE.0, ended);
        proof {
            lemma_kept_trans(before, fields, *rec);
            assert forall|j: int| 0 <= j < len implies at(*rec, loc(#[trigger] names@[j] as nat))
                == inputs.fields@[j].1 as int by {
                lemma_field_places(names@[j], names@[j]);
                assert(at(fields, loc(names@[j] as nat)) == inputs.fields@[j].1 as int);
            }
        }
    }
    let u = Undo { names, olds, len, interrupt };
    proof {
        assert forall|j: int| 0 <= j < len implies {
            &&& page_register(u.names@[j])
            &&& fits(loc(u.names@[j] as nat), u.olds@[j] as int)
            &&& u.olds@[j] as int == #[trigger] at(before, loc(u.names@[j] as nat))
        } by {
            assert(field(inputs.fields@[j].0, inputs.fields@[j].1));
            lemma_held_fits(before, names@[j]);
        }
        assert forall|m: Loc| #![trigger at(*rec, m)] placed(m) && u.other(m) implies at(*rec, m)
            == at(before, m) by {
            assert(none_of(m, names@, 0, len as int));
            assert(at(fields, m) == at(before, m));
        }
        assert forall|j: int| 0 <= j < len implies inputs.names()[j] == #[trigger] names@[j] by {}
        assert forall|m: Loc|
            #![trigger at(*rec, m)]
            placed(m) && none_of(m, inputs.names(), 0, len as int) && !(inputs.rip() && m
                == Loc::Interrupt) implies at(*rec, m) == at(before, m) by {
            assert(none_of(m, names@, 0, len as int));
            assert(at(fields, m) == at(before, m));
        }
        assert forall|k: int| 0 <= k < len implies at(
            *rec,
            loc(#[trigger] inputs.fields@[k].0 as nat),
        ) == inputs.fields@[k].1 as int by {
            assert(names@[k] == inputs.fields@[k].0);
        }
    }
    Some(u)
}

/// Puts back into record `rec` what `u` says that a `take` from `before` replaced, so that every
/// place of the record holds `before`'s value again.
pub fn restore<B: ControlBlock, M: Records<Record<B>>>(
    rec: &mut Record<B>,
    u: &Undo,
    Ghost(before): Ghost<Record<B>>,
)
    requires
        old(rec).areas::<M>(),
        kept(before, *old(rec)),
        u.undoes(before, *old(rec)),
    ensures
        final(rec).areas::<M>(),
        kept(before, *final(rec)),
        forall|m: Loc|
            #![trigger at(*final(rec), m)]
            placed(m) ==> at(*final(rec), m) == at(before, m),
        final(rec).redo_pic == old(rec).redo_pic,
        xstate_ok(*old(rec)) ==> xstate_ok(*final(rec)),
{
    let ghost after = *rec;
    proof {
        lemma_interrupt_loc();
    }
    if let Some(v) = u.interrupt {
        write::<B, M>(rec, name::INTERRUPT_STATE.0, v);
        proof {
            lemma_kept_trans(before, after, *rec);
        }
    }
    let len = u.len;
    let ghost (names, n) = (u.names@, len as int);
    proof {
        assert forall|m: Loc|
            #![trigger at(*rec, m)]
            placed(m) && none_of(m, names, 0, n) implies at(*rec, m) == at(before, m) by {
            if !(u.interrupt is Some && m == Loc::Interrupt) {
                assert(u.other(m));
                assert(at(after, m) == at(before, m));
            }
        }
    }
    let mut k: usize = 0;
    while k < len
        invariant
            len == u.len <= MAX_FIELDS,
            names == u.names@,
            n == len as int,
            k <= len,
            rec.areas::<M>(),
            kept(before, *rec),
            rec.redo_pic == after.redo_pic,
            u.undoes(before, after),
            same_but(*rec, before, names, k as int, n),
            xstate_ok(after) ==> xstate_ok(*rec),
        decreases len - k,
    {
        proof {
            assert(u.olds@[k as int] as int == at(before, loc(names[k as int] as nat)));
            lemma_field_places(names[k as int], names[k as int]);
        }
        let ghost mid = *rec;
        write::<B, M>(rec, u.names[k], u.olds[k]);
        proof {
            lemma_kept_trans(before, mid, *rec);
            assert forall|m: Loc|
                #![trigger at(*rec, m)]
                placed(m) && none_of(m, names, k + 1, n) implies at(*rec, m) == at(before, m) by {
                if m != loc(names[k as int] as nat) {
                    assert forall|j: int| k <= j < n implies m != loc(
                        #[trigger] names[j] as nat,
                    ) by {
                        if j > k {
                            assert(none_of(m, names, k + 1, n));
                        }
                    }
                    assert(at(mid, m) == at(before, m));
                }
            }
        }
        k += 1;
    }
}

} // verus!
