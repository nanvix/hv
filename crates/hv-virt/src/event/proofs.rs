// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power2::lemma2_to64;
use vstd::prelude::*;

use hv_hwspec::lapic::proofs::lemma_highest;
use hv_spec::abi::apic::{irr, lapic_of, nmi_pending, vlapic_events};
use hv_spec::abi::field;
use hv_spec::exit as model;
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, ROOT, VpRef};
use hv_spec::state::{Event, IrqSource, State, pic_lone, pic_one};

use super::spec::*;
use super::*;

verus! {

/// What `plan` injects fresh is hv-spec's injection of a pending event: if a pending NMI and a
/// pending interrupt stand for pending hv-spec events, and hv-spec's `exit::can_take` agrees with
/// `state` on them (a fact of the register refinement, which defines it), the planned injection
/// delivers one of them, and injecting it is hv-spec's `exit::inject` step. With `first_pending`,
/// which relates hv's view to every event that waits, no event that the VP can take outranks the
/// injected one in hv-abi's order (an NMI first, then the highest vector). The VP's partition is
/// stage A's, whose VMM keeps the APIC, so hv-spec's `delivers` lets every event through, and hv
/// plans a child's interrupt only above its CR8 (`exit::above_cr8`). A debug exception that the
/// entry delivers first (`debug`), the processor's trap of the VP's last instruction, goes ahead of
/// them all: hv then injects nothing fresh, and every event stays pending.
pub proof fn lemma_plan_injects_pending(
    s: State,
    cpu: CpuId,
    nmi: bool,
    interrupt: Option<u8>,
    state: Interruptibility,
    debug: bool,
    nmi_event: Event,
    interrupt_event: Event,
)
    requires
        s.cpus.contains_key(cpu),
        !s.partitions[s.running(cpu).partition].apic,
        nmi ==> s.vp(s.running(cpu)).events.contains(nmi_event) && nmi_event.vector == 2,
        interrupt matches Some(vector) ==> s.vp(s.running(cpu)).events.contains(interrupt_event)
            && interrupt_event.vector == vector as nat,
        state.can_take(Injection::Nmi) ==> model::can_take(
            s.vp(s.running(cpu)).regs,
            s.vp(s.running(cpu)).activity,
            nmi_event,
        ),
        interrupt matches Some(vector) ==> (state.can_take(Injection::Interrupt { vector })
            ==> model::can_take(
            s.vp(s.running(cpu)).regs,
            s.vp(s.running(cpu)).activity,
            interrupt_event,
        )),
        interrupt is Some && s.running(cpu).partition != ROOT ==> model::above_cr8(
            s.vp(s.running(cpu)).regs,
            interrupt_event,
        ),
        first_pending(s.vp(s.running(cpu)), nmi, interrupt, state),
    ensures
        chosen(None, nmi, interrupt, state, debug) matches Some(i) ==> {
            let e = if i is Nmi {
                nmi_event
            } else {
                interrupt_event
            };
            delivers(i, e) && model::inject(s, after_inject(s, cpu, e), cpu, e)
        },
        debug ==> chosen(None, nmi, interrupt, state, debug) is None,
{
    reveal(model::above_cr8);
}

/// The child loop's premises for `lemma_plan_injects_pending` (T5), from what it knows of the VP
/// that `cpu` runs. `nmi` and `vectors` are a snapshot of the events asserted for it, which stands
/// for hv-spec's pending events, none of them the VMM's PIC's (stage A, whose events are the VMM's,
/// in a partition whose VMM keeps the APIC), and `interrupt` is the highest of `vectors`. `state` is
/// hv's view of what the VP can take, which agrees with hv-spec's, and `cr8` is the VP's CR8, which
/// holds `interrupt` back unless its class is higher (`spec::above_cr8`). Then what `plan` injects
/// fresh is hv-spec's injection of a pending event `e`, which comes first in hv-abi's order, unless
/// the entry delivers a debug exception first (`debug`), which goes ahead of every event, so that hv
/// injects nothing fresh.
pub proof fn lemma_plan_injects_first(
    s: State,
    cpu: CpuId,
    nmi: bool,
    vectors: Set<nat>,
    interrupt: Option<u8>,
    cr8: u8,
    state: Interruptibility,
    debug: bool,
) -> (e: Event)
    requires
        s.cpus.contains_key(cpu),
        !s.partitions[s.running(cpu).partition].apic,
        stands_for(s.vp(s.running(cpu)).events, nmi, vectors),
        without_pic(s.vp(s.running(cpu)).events),
        highest(vectors, interrupt),
        model::cr8(s.vp(s.running(cpu)).regs) == cr8,
        agrees(state, s.vp(s.running(cpu)).regs, s.vp(s.running(cpu)).activity),
    ensures
        chosen(None, nmi, spec::above_cr8(interrupt, cr8), state, debug) matches Some(i) ==> {
            &&& s.vp(s.running(cpu)).events.contains(e)
            &&& delivers(i, e)
            &&& model::inject(s, after_inject(s, cpu, e), cpu, e)
        },
        debug ==> chosen(None, nmi, spec::above_cr8(interrupt, cr8), state, debug) is None,
{
    let vp = s.vp(s.running(cpu));
    let interrupt = spec::above_cr8(interrupt, cr8);
    // Without a pending NMI, an event with an NMI's vector still tells what `state` says of NMIs.
    let nmi_event = if nmi {
        choose|f: Event| #[trigger] vp.events.contains(f) && f.vector == 2
    } else {
        Event { source: IrqSource::Vmm, vector: 2 }
    };
    let interrupt_event = match interrupt {
        Some(v) => {
            assert(vectors.contains(v as nat));
            choose|f: Event| #[trigger] vp.events.contains(f) && f.vector == v as nat
        },
        None => nmi_event,
    };
    assert(first_pending(vp, nmi, interrupt, state)) by {
        assert forall|f: Event| #[trigger]
            vp.events.contains(f) && f.vector == 2 && !(nmi && state.can_take(
                Injection::Nmi,
            )) implies !model::can_take(vp.regs, vp.activity, f) by {
            assert(model::can_take(vp.regs, vp.activity, f) == state.can_take(Injection::Nmi));
        }
        if let Some(v) = interrupt {
            assert forall|f: Event| #[trigger]
                vp.events.contains(f) && f.vector != 2 && model::can_take(
                    vp.regs,
                    vp.activity,
                    f,
                ) implies f.vector <= v as nat by {
                assert(vectors.contains(f.vector));
            }
        }
    }
    if let Some(v) = interrupt {
        assert(interrupt_event.vector == v as nat && interrupt_event.vector < 256);
        assert(model::above_cr8(vp.regs, interrupt_event)) by {
            reveal(model::above_cr8);
        }
    }
    lemma_plan_injects_pending(s, cpu, nmi, interrupt, state, debug, nmi_event, interrupt_event);
    match chosen(None, nmi, interrupt, state, debug) {
        Some(Injection::Nmi) => nmi_event,
        _ => interrupt_event,
    }
}

/// Stage B's counterpart of `lemma_plan_injects_first` (T5), in a partition whose APICs hv keeps:
/// hv plans the entry of the VP that `cpu` runs from its pending NMI, as the model derives it from
/// the VP's events, and from the interrupt that the PIC's vector `pic` in its run page and its
/// vLAPIC give (`interrupt_b`). `pic` stands for the VP's PIC event (`pic_alone`), and `state`
/// agrees with hv-spec's blocking. Then what `plan` injects fresh is hv-spec's injection of a
/// pending event that the vLAPIC lets through (`exit::delivers`) and that comes first in hv-abi's
/// order: an NMI, then the PIC's interrupt, then the vLAPIC's highest vector above its processor
/// priority. A debug exception that the entry delivers first goes ahead of every event.
pub proof fn lemma_plan_injects_first_b(
    s: State,
    cpu: CpuId,
    pic: Option<u8>,
    state: Interruptibility,
    debug: bool,
) -> (e: Event)
    requires
        s.cpus.contains_key(cpu),
        s.partitions[s.running(cpu).partition].apic,
        pic_alone(s.vp(s.running(cpu)).events, pic),
        agrees(state, s.vp(s.running(cpu)).regs, s.vp(s.running(cpu)).activity),
    ensures
        ({
            let vp = s.vp(s.running(cpu));
            let i = chosen(None, nmi_pending(vp.events), interrupt_b(vp, pic), state, debug);
            &&& i matches Some(j) ==> {
                &&& vp.events.contains(e)
                &&& delivers(j, e)
                &&& model::inject(s, after_inject(s, cpu, e), cpu, e)
            }
            &&& debug ==> i is None
        }),
{
    let vp = s.vp(s.running(cpu));
    let (nmi, interrupt, l) = (nmi_pending(vp.events), interrupt_b(vp, pic), lapic_of(vp));
    // An NMI that the VP can take is one that `plan` would inject first.
    assert forall|f: Event| #[trigger]
        vp.events.contains(f) && f.vector == 2 && model::can_take(
            vp.regs,
            vp.activity,
            f,
        ) implies nmi && state.can_take(Injection::Nmi) by {}
    match chosen(None, nmi, interrupt, state, debug) {
        Some(Injection::Nmi) => choose|e: Event| #[trigger] vp.events.contains(e) && e.vector == 2,
        Some(Injection::Interrupt { vector }) => if pic is Some && model::accepts_pic(vp) {
            Event { source: IrqSource::Pic, vector: vector as nat }
        } else {
            lemma_highest(l.irr);
            assert(hv_hwspec::lapic::highest(l.irr) == Some(vector) && irr(
                vp.events,
            )[vector as int]);
            let e = choose|e: Event| #[trigger]
                vlapic_events(vp.events).contains(e) && e.vector == vector as nat;
            assert forall|f: Event| #[trigger]
                vp.events.contains(f) && model::can_take(vp.regs, vp.activity, f)
                    && model::delivers(true, vp, f) implies !model::outranks(f, e) by {
                if f.source is Pic {
                    assert(pic == Some(f.vector as u8));
                }
            }
            e
        },
        _ => Event { source: IrqSource::Vmm, vector: 2 },
    }
}

/// Pending events that hold at most one PIC event, with an external interrupt's vector (hv-spec's
/// `pic_one`), have its vector stand for it alone (`pic_alone`).
pub proof fn lemma_pic_vector(events: Set<Event>)
    requires
        pic_one(events),
    ensures
        pic_alone(events, pic_vector(events)),
{
    if exists|e: Event| #[trigger] events.contains(e) && e.source is Pic {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.source is Pic;
        assert(pic_lone(events, e));
        assert(e == Event { source: IrqSource::Pic, vector: (e.vector as u8) as nat });
    }
}

/// Every VP of a state that meets hv-spec's invariant has the vector of its PIC event, if any,
/// stand for it alone (`pic_alone`), as the invariant keeps at most one (`invariant::inv_pic`): the
/// premise that the finalized scan's observation of each receiver takes (hv-vp's
/// `Directory::lemma_bus_observation` and `lemma_pin_observation`), whichever CPU runs it.
pub proof fn lemma_pic_alone(s: State, v: VpRef)
    requires
        inv(s),
        s.has_vp(v),
    ensures
        pic_alone(s.vp(v).events, pic_vector(s.vp(v).events)),
{
    hv_spec::invariant::pic::lemma_pic_one(s, v);
    lemma_pic_vector(s.vp(v).events);
}

/// A TLFS pending interruption without an error code, of a type below 8 and a length below 16, is
/// the sum of its fields, as hv-spec's `exit::cut_short` builds it.
proof fn lemma_event_value(kind: u64, vector: u8, insn_len: u8)
    requires
        kind < 8,
        insn_len < 16,
    ensures
        event_bits(kind, vector, insn_len) as int == 1 + 2 * kind + 0x20 * insn_len + 0x1_0000
            * vector,
{
    let (x, l) = (vector as u64, insn_len as u64);
    assert((insn_len & 0xf) as u64 == l) by (bit_vector)
        requires
            insn_len < 16,
            l == insn_len as u64,
    ;
    let w = 1u64 | (kind << 1u64) | (l << 5u64) | (x << 16u64);
    assert(w == add(add(add(1, mul(2, kind)), mul(0x20, l)), mul(0x1_0000, x))) by (bit_vector)
        requires
            kind < 8,
            l < 16,
            x < 0x100,
            w == 1u64 | (kind << 1u64) | (l << 5u64) | (x << 16u64),
    ;
}

/// A TLFS pending interruption with error code `code` is the one without, plus the error code's
/// valid bit and the code in bits 63:32.
proof fn lemma_code_value(kind: u64, vector: u8, code: u32)
    requires
        kind < 8,
    ensures
        pending_bits(kind, vector, Some(code), 0) as int == event_bits(kind, vector, 0) as int
            + 0x10 + 0x1_0000_0000 * code,
{
    let (e, c, x) = (event_bits(kind, vector, 0), code as u64, vector as u64);
    assert((0u8 & 0xf) as u64 == 0) by (bit_vector);
    let p = e | 0x10u64 | (c << 32u64);
    assert(e < 0x100_0000 && p == add(add(e, 0x10), mul(0x1_0000_0000, c))) by (bit_vector)
        requires
            e == 1u64 | (kind << 1u64) | (0u64 << 5u64) | (x << 16u64),
            kind < 8,
            x < 0x100,
            c < 0x1_0000_0000,
            p == e | 0x10u64 | (c << 32u64),
    ;
}

/// The fields of IDT-vectoring information `info` that hv-spec's `exit::cut_short` reads, as bits.
proof fn lemma_vectoring_fields(info: u32)
    ensures
        field(info as nat, 0, 0x100) == (info & 0xff) as nat,
        field(info as nat, 8, 8) == ((info >> 8u32) & 7) as nat,
        (field(info as nat, 11, 2) == 1) == (info & 0x800 != 0),
        (field(info as nat, 31, 2) == 0) == (info & 0x8000_0000 == 0),
{
    lemma2_to64();
    assert(info % 0x100 == info & 0xff && (info / 0x100) % 8 == (info >> 8u32) & 7) by (bit_vector);
    assert(((info / 0x800) % 2 == 1) == (info & 0x800 != 0) && ((info / 0x8000_0000) % 2 == 0) == (
    info & 0x8000_0000 == 0)) by (bit_vector);
}

/// The event whose delivery an exit cut short, as hv-spec reads it from the exit's report `m`
/// (`exit::cut_short`), is the one that the report's IDT-vectoring information and error code
/// give (`spec::vectored`), as hv delivers it again (`spec::interruption`), with the report's
/// instruction length, for a length that fits the interruption's 4 bits.
pub proof fn lemma_vectored(m: model::ExitInfo, info: u32, error_code: u32, insn_len: u8)
    requires
        m.idt_vectoring_info == info as nat,
        m.idt_vectoring_error_code == error_code as nat,
        m.instruction_length == insn_len as nat,
        insn_len <= 15,
    ensures
        model::cut_short(m) == interruption(vectored(info, error_code, insn_len)) as int,
{
    lemma_vectoring_fields(info);
    lemma2_to64();
    assert(field(error_code as nat, 0, 0x1_0000_0000) == error_code as nat);
    let vector = (info & 0xff) as u8;
    assert(vector as nat == (info & 0xff) as nat) by (bit_vector)
        requires
            vector == (info & 0xff) as u8,
    ;
    match vectored(info, error_code, insn_len) {
        None => {},
        Some(Injection::Interrupt { vector }) => lemma_event_value(0, vector, 0),
        Some(Injection::Nmi) => lemma_event_value(2, 2, 0),
        Some(Injection::Exception { vector, error_code: code }) => {
            lemma_event_value(3, vector, 0);
            if let Some(c) = code {
                lemma_code_value(3, vector, c);
            }
        },
        Some(Injection::Software { vector, insn_len, exception }) => {
            let kind: u64 = if !exception {
                4
            } else if vector == 1 {
                5
            } else {
                6
            };
            lemma_event_value(kind, vector, insn_len);
        },
    }
}

/// The fields that `vectored` reads of IDT-vectoring information `b | x`, valid, with type and
/// error-code bits from `b`, and vector `x`.
proof fn lemma_encoded_fields(b: u32, x: u8)
    requires
        b & 0x8000_0000 != 0,
        b & 0xff == 0,
    ensures
        (b | x as u32) & 0x8000_0000 != 0,
        ((b | x as u32) & 0xff) as u8 == x,
        ((b | x as u32) >> 8u32) & 7 == (b >> 8u32) & 7,
        ((b | x as u32) & 0x800 != 0) == (b & 0x800 != 0),
{
    let v = x as u32;
    assert({
        &&& (b | v) & 0x8000_0000 != 0
        &&& (b | v) & 0xff == v
        &&& ((b | v) >> 8u32) & 7 == (b >> 8u32) & 7
        &&& ((b | v) & 0x800 != 0) == (b & 0x800 != 0)
    }) by (bit_vector)
        requires
            b & 0x8000_0000 != 0,
            b & 0xff == 0,
            v < 0x100,
    ;
}

/// `vectored` decodes the IDT-vectoring information and error code that report the delivery of
/// `i` cut short (`spec::encoded`) as `i`, with instruction length `len` for a software event.
pub proof fn lemma_encoded(i: Option<Injection>, len: u8)
    ensures
        vectored(encoded(i).0, encoded(i).1, len) == match i {
            Some(Injection::Software { vector, exception, .. }) => Some(
                Injection::Software { vector, insn_len: len, exception },
            ),
            _ => i,
        },
{
    match i {
        None => assert(0u32 & 0x8000_0000 == 0) by (bit_vector),
        Some(Injection::Interrupt { vector }) => {
            assert(0x8000_0000u32 & 0x8000_0000 != 0 && 0x8000_0000u32 & 0xff == 0) by (bit_vector);
            assert((0x8000_0000u32 >> 8u32) & 7 == 0) by (bit_vector);
            lemma_encoded_fields(0x8000_0000, vector);
        },
        Some(Injection::Nmi) => {
            assert(0x8000_0202u32 & 0x8000_0000 != 0) by (bit_vector);
            assert((0x8000_0202u32 >> 8u32) & 7 == 2) by (bit_vector);
        },
        Some(Injection::Exception { vector, .. }) => {
            assert(0x8000_0b00u32 & 0x8000_0000 != 0 && 0x8000_0b00u32 & 0xff == 0) by (bit_vector);
            assert((0x8000_0b00u32 >> 8u32) & 7 == 3 && 0x8000_0b00u32 & 0x800 != 0)
                by (bit_vector);
            assert(0x8000_0300u32 & 0x8000_0000 != 0 && 0x8000_0300u32 & 0xff == 0) by (bit_vector);
            assert((0x8000_0300u32 >> 8u32) & 7 == 3 && 0x8000_0300u32 & 0x800 == 0)
                by (bit_vector);
            lemma_encoded_fields(0x8000_0b00, vector);
            lemma_encoded_fields(0x8000_0300, vector);
        },
        Some(Injection::Software { vector, .. }) => {
            assert(0x8000_0600u32 & 0x8000_0000 != 0 && 0x8000_0600u32 & 0xff == 0) by (bit_vector);
            assert((0x8000_0600u32 >> 8u32) & 7 == 6) by (bit_vector);
            assert(0x8000_0400u32 & 0x8000_0000 != 0 && 0x8000_0400u32 & 0xff == 0) by (bit_vector);
            assert((0x8000_0400u32 >> 8u32) & 7 == 4) by (bit_vector);
            lemma_encoded_fields(0x8000_0600, vector);
            lemma_encoded_fields(0x8000_0400, vector);
        },
    }
}

} // verus!
