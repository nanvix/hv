// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The switch of the soft registers (`vmcs::Soft`: CR2, DR0 to DR3, and DR6) around a guest's run,
//! which no VM transition does (hv-hwspec's `regs`). At each of its entries, each guest finds its
//! own values in them: what it left there, or what hv has set for it since (T6, `spec`). The same
//! holds of the general registers but RSP, which the entry and exit stubs switch, on the bits that
//! the guest's mode has (`spec::in_mode`).
//!
//! The root's stay in the processor while it runs, and a child's go in before each of its entries
//! and come out after it ran: the root's are saved at the first child entry after the root ran,
//! and come back at the root's next entry. Only the registers that differ from what the processor
//! holds are written, since a write to CR2 or a debug register serializes, and a root's entries
//! and exits touch none while no child runs.
//!
//! `run` alone reaches the entry here (`enter_checked`), which its glue makes with VMLAUNCH or
//! VMRESUME (`run::CpuRegFile`), after it has checked the shadow and written it to the VMCS (T8).

use core::sync::atomic::AtomicU32;

use hv_hwspec::regs::{Mode, Reg};
use hv_intrinsics::vmx::{Entry, Gprs, Switch, VmFail};
#[cfg(verus_keep_ghost)]
use hv_virt::block::spec::IA32_XSS;
use hv_virt::held::Held;
#[cfg(verus_keep_ghost)]
use hv_virt::held::{keeps, software};
use vstd::prelude::*;

use super::Prepared;
use super::exited::Exited;
#[cfg(verus_keep_ghost)]
use super::fields;
use crate::caps::Caps;
use crate::filter::Filter;
use crate::vmcs::{
    SOFT_ALL, SOFT_CR2, SOFT_DR0, SOFT_DR1, SOFT_DR2, SOFT_DR3, SOFT_DR6, Soft, Vmcs,
};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A guest's run on a processor: what the guest found in each register as it entered, and what it
/// left there as it exited, as `RegFile::held` gives them, and, for the registers that the VM
/// transitions switch, as `fields::held` does; what hv prepared for the entry; and the mode in
/// which the guest exited. Of a general register, `found` and `left` are the part that the guest's
/// mode has (`spec::in_mode`), and of IA32_SPEC_CTRL, if hv switches the MSR, what the entry code
/// loaded and the exit code saved.
pub ghost struct Run {
    pub found: spec_fn(Reg) -> int,
    pub left: spec_fn(Reg) -> int,
    pub prepared: Prepared<'static>,
    pub exited_in: Mode,
    /// All 64 bits of each general register but RSP, as hv handed it to the entry's stub, and as it
    /// got it back from the exit's, whatever the guest's mode has of it.
    pub given: [u64; 16],
    pub taken: [u64; 16],
    /// What the VMCS held as the exit left it, each field as a whole, by encoding
    /// (`Exited::fields`): the guest state that the exit saved, and what it reports.
    pub saved: Map<u32, u64>,
}

impl Run {
    /// The mode in which the guest entered, by the guest-state fields that hv wrote for the entry.
    pub open spec fn entered_in(self) -> Mode {
        fields::mode(
            self.prepared.vmcs.checked.controls,
            fields::within(self.prepared.writes.fields()).guest,
        )
    }
}

/// A processor's register file, as hv uses it around a guest's run, and the run. hv reads and
/// writes the soft registers in it with MOV, the entry's stubs load and save the general ones, and
/// the VM transitions switch others themselves (`fields::moved`). Of the rest, the contracts say
/// nothing.
pub trait RegFile {
    /// What the processor holds in register `r`: its bits, as a number.
    spec fn held(&self, r: Reg) -> int;

    /// What DR6 holds once `v` is written to it: the processor fixes some of its bits, which ones
    /// depending on what it supports.
    spec fn dr6(&self, v: u64) -> u64;

    /// The guests' runs on the processor so far, the last one last.
    spec fn runs(&self) -> Seq<Run>;

    /// The processor's hold on the hardware, through which its entries go.
    type Hold;

    /// Whether the processor may enter a guest with hold `hold`, a child's if `child`, whose MSR
    /// bitmap is `filter`'s: its current VMCS holds the controls that hv wrote for the entry
    /// (`hardware::machine::entry_ready`), and they make the guest's NMIs exit, its physical
    /// interrupts too if it's a child's, and, with MSR bitmaps, its writes of the x2APIC ICR, as
    /// `filter`'s word for them says (`hardware::machine::interrupts_ready`, T5).
    spec fn ready(hold: &Self::Hold, child: bool, filter: Filter) -> bool;

    /// Whether hold `new` is still the one that `old` was: hv's index of the processor stays.
    spec fn kept(old: &Self::Hold, new: &Self::Hold) -> bool;

    /// MOV from soft register `r`. Written back, a value that DR6 holds stays as it is.
    fn read(&mut self, r: Reg) -> (v: u64)
        requires
            spec::soft(r),
        ensures
            v == old(self).held(r),
            r == Reg::Dr(6) ==> v >> 32 == 0 && old(self).dr6(v) == v,
            forall|q: Reg| spec::soft(q) ==> #[trigger] final(self).held(q) == old(self).held(q),
            forall|x: u64| #[trigger] final(self).dr6(x) == old(self).dr6(x),
            final(self).runs() == old(self).runs(),
        no_unwind
    ;

    /// MOV of `v` to soft register `r`. DR6's bits 63:32 are reserved.
    fn write(&mut self, r: Reg, v: u64)
        requires
            spec::soft(r),
            r == Reg::Dr(6) ==> v >> 32 == 0,
        ensures
            final(self).held(r) == if r == Reg::Dr(6) {
                old(self).dr6(v)
            } else {
                v
            } as int,
            forall|q: Reg|
                spec::soft(q) && q != r ==> #[trigger] final(self).held(q) == old(self).held(q),
            forall|x: u64| #[trigger] final(self).dr6(x) == old(self).dr6(x),
            final(self).runs() == old(self).runs(),
        no_unwind
    ;

    /// Enters the guest of the current VMCS, with VMRESUME if `launched` and VMLAUNCH otherwise, as
    /// `hardware::vmlaunch` does, through the processor's hold, `hold`, whose VMCS holds the
    /// controls that hv wrote for the entry, which make the guest's NMIs exit, its physical
    /// interrupts too if it's a child's (`prepared.child`), and its writes of the x2APIC ICR
    /// (`ready`, T5). Each entry uses up what hv prepared for it (`Prepared::ok`, T8): the
    /// VMCS holds the shadow that `run` checked and wrote, and the trampoline does what `prepared`
    /// says around the run. `caps` are the processor's capabilities, by which the shadow passed the
    /// checks, and are here for that alone. If the guest ran, it found what the processor held in
    /// each soft register that no VM entry loads, and the processor holds what it left in each that
    /// no VM exit overwrites, which hv-hwspec's model of the transitions says (`spec::unswitched`).
    /// In the general registers but RSP, it found `gprs`' values, and `gprs` then holds what it
    /// left there, each on the bits that the guest's mode has then (`spec::in_mode`): the
    /// trampoline loads them last before the entry, and saves them first after the exit. The fields
    /// say in which mode the guest entered and exited. And in each register that the transitions
    /// switch with the VMCS's controls (`fields::moved`), it found what the VMCS's guest-state
    /// fields held, before any event that the entry injects, and those fields then hold what it
    /// left, RIP and RFLAGS.RF as the exit saves them (§30.3.3). In the registers that hv switches
    /// itself (`held::software`), which neither the transitions nor the trampoline touch, it found
    /// what the processor held, which `held` says, and `held` then says what it left there. It left
    /// XCR0 as it found it, since only XSETBV leaves another value in it, which always exits
    /// (§28.1.2), and IA32_XSS, if the entry's controls and the MSR bitmap of the guest's `filter`
    /// make each write of it exit (`spec::writes_exit`). The controls name `filter`'s bitmaps,
    /// whose word for the x2APIC ICR `ready` speaks of, and for these alone `filter` is here. `run`
    /// reads the VMCS as the exit left it with the token that comes back. An entry that the
    /// processor refuses comes back as an exit (SDM Vol. 3C §29.8), so it counts as the run of a
    /// guest that did nothing, whose fields stay. In IA32_SPEC_CTRL, if hv switches the MSR, the
    /// guest found the value that `switch` has for it, which the entry code loads, and `switch`
    /// then holds what it left there, which the exit code saves. A gated entry, and one whose VMX
    /// instruction fails, make no transition. The run's record keeps `prepared`, `gprs` as a whole,
    /// as hv handed them over and got them back, and the fields as the exit left them, which the
    /// token has.
    ///
    /// # Safety
    ///
    /// As for `hardware::vmlaunch`.
    #[allow(clippy::too_many_arguments, reason = "the entry's, what it uses up, and the processor's token")]
    unsafe fn enter_checked(
        &mut self,
        hold: &mut Self::Hold,
        launched: bool,
        gprs: &mut Gprs,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        caps: &Caps,
        filter: &Filter,
        Tracked(prepared): Tracked<Prepared<'_>>,
        held: &mut Tracked<Held>,
    ) -> (e: (Result<Entry, VmFail>, Tracked<Option<Exited>>))
        requires
            Self::ready(old(hold), prepared.child, *filter),
            filter.named_by(prepared.vmcs.checked.controls),
            prepared.ok(launched),
            prepared.switch == *old(switch) && prepared.caps == caps@,
        ensures
            Self::kept(old(hold), final(hold)),
            if e.0 matches Ok(Entry::Exited) {
                let run = final(self).runs().last();
                let c = prepared.vmcs.checked.controls;
                &&& final(self).runs() == old(self).runs().push(run)
                &&& run.prepared == prepared
                &&& run.given == old(gprs).regs && run.taken == final(gprs).regs
                &&& old(switch).spec_ctrl ==> {
                    &&& (run.found)(spec::SPEC_CTRL) == old(switch).guest_spec_ctrl
                    &&& (run.left)(spec::SPEC_CTRL) == final(switch).guest_spec_ctrl
                }
                &&& forall|r: Reg|
                    spec::soft(r) && spec::unswitched(r) ==> #[trigger] (run.found)(r) == old(
                        self,
                    ).held(r)
                &&& forall|r: Reg|
                    spec::soft(r) && spec::unswitched(r) ==> #[trigger] final(self).held(r) == (
                    run.left)(r)
                &&& forall|r: Reg|
                    software(r) && spec::unswitched(r) ==> #[trigger] (run.found)(r) == old(
                        held,
                    )@.at(r)
                &&& forall|r: Reg|
                    software(r) && spec::unswitched(r) ==> #[trigger] final(held)@.at(r) == (
                    run.left)(r)
                &&& (run.left)(Reg::Xcr0) == (run.found)(Reg::Xcr0)
                &&& spec::writes_exit(c, *filter, IA32_XSS) ==> (run.left)(Reg::Msr(IA32_XSS)) == (
                run.found)(Reg::Msr(IA32_XSS))
                &&& forall|r: Reg|
                    spec::general(r) && spec::unswitched(r) ==> #[trigger] (run.found)(r)
                        == spec::in_mode(run.entered_in(), r, spec::gpr(old(gprs).regs, r) as int)
                &&& forall|r: Reg|
                    spec::general(r) && spec::unswitched(r) ==> #[trigger] (run.left)(r)
                        == spec::in_mode(run.exited_in, r, spec::gpr(final(gprs).regs, r) as int)
                &&& forall|r: Reg|
                    fields::moved(c, r) ==> #[trigger] (run.found)(r) == fields::held(
                        fields::within(prepared.writes.fields()),
                        r,
                    )
                &&& e.1@ matches Some(x) && run.saved == x.fields() && run.exited_in
                    == fields::mode(c, fields::within(x.fields()).guest) && forall|r: Reg|
                    fields::moved(c, r) ==> #[trigger] (run.left)(r) == fields::held(
                        fields::within(x.fields()),
                        r,
                    )
            } else {
                &&& final(self).runs() == old(self).runs()
                &&& forall|r: Reg|
                    spec::soft(r) ==> #[trigger] final(self).held(r) == old(self).held(r)
                &&& final(held)@ == old(held)@
            },
            forall|x: u64| #[trigger] final(self).dr6(x) == old(self).dr6(x),
        no_unwind
    ;
}

/// A processor's soft registers, `regs`, and whose they are, so that hv switches them only between
/// the root and a child, or between children.
pub struct SoftSwitch<R: RegFile> {
    regs: R,
    /// The root's, saved while a child's are in the processor; `None` while the root's are.
    root: Option<Soft>,
    /// What the processor holds, while hv knows it: what hv last loaded or saved. A guest's run may
    /// change them, so hv forgets them then.
    live: Option<Soft>,
}

/// The processor's soft registers.
fn read<R: RegFile>(regs: &mut R) -> (s: Soft)
    ensures
        forall|r: Reg| spec::soft(r) ==> #[trigger] spec::at(s, r) == old(regs).held(r),
        forall|r: Reg|
            spec::soft(r) ==> spec::loaded(*old(regs), r, #[trigger] spec::at(s, r)) == spec::at(
                s,
                r,
            ),
        forall|r: Reg| spec::soft(r) ==> #[trigger] final(regs).held(r) == old(regs).held(r),
        spec::same_dr6(*old(regs), *final(regs)),
        final(regs).runs() == old(regs).runs(),
    no_unwind
{
    let s = Soft {
        cr2: regs.read(Reg::Cr2),
        dr: [
            regs.read(Reg::Dr(0)),
            regs.read(Reg::Dr(1)),
            regs.read(Reg::Dr(2)),
            regs.read(Reg::Dr(3)),
        ],
        dr6: regs.read(Reg::Dr(6)),
    };
    proof {
        let v = s.dr6;
        assert(v & 0xffff_ffff == v) by (bit_vector)
            requires
                v >> 32u64 == 0,
        ;
    }
    s
}

/// `from` where `mask` has `bit`, and `keep` otherwise.
fn pick(mask: u8, bit: u8, keep: u64, from: u64) -> (v: u64)
    ensures
        v == if mask & bit != 0 {
            from
        } else {
            keep
        },
{
    if mask & bit != 0 {
        from
    } else {
        keep
    }
}

/// `s` with the soft registers in `mask` (`vmcs::SOFT_*` bits) taken from `from`.
fn merge(s: Soft, from: &Soft, mask: u8) -> (m: Soft)
    ensures
        forall|r: Reg|
            spec::soft(r) ==> #[trigger] spec::at(m, r) == if mask & spec::bit(r) != 0 {
                spec::at(*from, r)
            } else {
                spec::at(s, r)
            },
{
    Soft {
        cr2: pick(mask, SOFT_CR2, s.cr2, from.cr2),
        dr: [
            pick(mask, SOFT_DR0, s.dr[0], from.dr[0]),
            pick(mask, SOFT_DR1, s.dr[1], from.dr[1]),
            pick(mask, SOFT_DR2, s.dr[2], from.dr[2]),
            pick(mask, SOFT_DR3, s.dr[3], from.dr[3]),
        ],
        dr6: pick(mask, SOFT_DR6, s.dr6, from.dr6),
    }
}

/// Whether to write a soft register whose bit is `bit` to `want`: `mask` has the bit, and the
/// processor holds something else (`now`), or hv doesn't know what it holds (`!known`).
fn stale(mask: u8, bit: u8, known: bool, now: u64, want: u64) -> (w: bool)
    ensures
        w == (mask & bit != 0 && (!known || now != want)),
    no_unwind
{
    mask & bit != 0 && (!known || now != want)
}

/// Writes the soft registers in `mask` from `s` to the processor, where they differ from `live`'s
/// or `live` is unknown. DR6's bits 63:32 are reserved, so it writes its low 32.
fn write<R: RegFile>(regs: &mut R, s: &Soft, live: Option<Soft>, mask: u8)
    requires
        live matches Some(l) ==> forall|r: Reg|
            spec::soft(r) ==> #[trigger] old(regs).held(r) == spec::loaded(
                *old(regs),
                r,
                spec::at(l, r),
            ),
    ensures
        forall|r: Reg|
            spec::soft(r) ==> #[trigger] final(regs).held(r) == if mask & spec::bit(r) != 0 {
                spec::loaded(*old(regs), r, spec::at(*s, r)) as int
            } else {
                old(regs).held(r)
            },
        spec::same_dr6(*old(regs), *final(regs)),
        final(regs).runs() == old(regs).runs(),
    no_unwind
{
    let known = live.is_some();
    let l = match live {
        Some(l) => l,
        None => *s,
    };
    if stale(mask, SOFT_CR2, known, l.cr2, s.cr2) {
        regs.write(Reg::Cr2, s.cr2);
    }
    if stale(mask, SOFT_DR0, known, l.dr[0], s.dr[0]) {
        regs.write(Reg::Dr(0), s.dr[0]);
    }
    if stale(mask, SOFT_DR1, known, l.dr[1], s.dr[1]) {
        regs.write(Reg::Dr(1), s.dr[1]);
    }
    if stale(mask, SOFT_DR2, known, l.dr[2], s.dr[2]) {
        regs.write(Reg::Dr(2), s.dr[2]);
    }
    if stale(mask, SOFT_DR3, known, l.dr[3], s.dr[3]) {
        regs.write(Reg::Dr(3), s.dr[3]);
    }
    if stale(mask, SOFT_DR6, known, l.dr6, s.dr6) {
        let v = s.dr6;
        proof {
            assert((v & 0xffff_ffffu64) >> 32u64 == 0) by (bit_vector);
        }
        regs.write(Reg::Dr(6), v & 0xffff_ffff);
    }
}

impl<R: RegFile> SoftSwitch<R> {
    /// What hv keeps is right: the processor holds `live`, if hv knows it, and held `root` once, so
    /// it holds exactly that again when hv loads it.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.live matches Some(l) ==> forall|r: Reg|
            spec::soft(r) ==> #[trigger] self.regs.held(r) == self.loaded(r, spec::at(l, r))
        &&& self.root matches Some(x) ==> forall|r: Reg|
            spec::soft(r) ==> self.loaded(r, #[trigger] spec::at(x, r)) == spec::at(x, r)
    }

    /// The root's own soft register `r`, as the root left it when it last ran on this processor:
    /// the processor's, or the one that hv saved while a child's is there.
    pub closed spec fn roots(&self, r: Reg) -> int {
        match self.root {
            Some(root) => spec::at(root, r) as int,
            None => self.regs.held(r),
        }
    }

    /// What the processor holds in soft register `r` once hv has loaded `v` into it.
    pub closed spec fn loaded(&self, r: Reg, v: u64) -> u64 {
        spec::loaded(self.regs, r, v)
    }

    /// The guests' runs on the processor so far (`RegFile::runs`).
    pub closed spec fn runs(&self) -> Seq<Run> {
        self.regs.runs()
    }

    /// The switch of a processor that holds the root's soft registers, whatever they are.
    pub const fn new(regs: R) -> Self {
        SoftSwitch { regs, root: None, live: None }
    }

    /// Puts the guest's soft registers in the processor before an entry: all of a child's, and of
    /// the root's, the ones that hv set since it last ran (`Vmcs::soft_set`), after the root's own
    /// come back from a child's.
    fn load(&mut self, vmcs: &mut Vmcs, child: bool)
        ensures
            *final(vmcs) == (Vmcs { soft_set: 0, ..*old(vmcs) }),
            forall|r: Reg|
                spec::soft(r) ==> #[trigger] final(self).regs.held(r) == spec::due(
                    *old(self),
                    spec::own(*old(vmcs), child),
                    r,
                ),
            final(self).root is Some == child,
            child ==> forall|r: Reg|
                spec::soft(r) ==> final(self).roots(r) == #[trigger] old(self).roots(r),
            spec::same_dr6(old(self).regs, final(self).regs),
            final(self).runs() == old(self).runs(),
    {
        proof {
            use_type_invariant(&*self);
            proofs::lemma_masks();
        }
        if child {
            if self.root.is_none() {
                let root = read(&mut self.regs);
                self.root = Some(root);
                self.live = Some(root);
            }
            let live = self.live.take();
            write(&mut self.regs, &vmcs.soft, live, SOFT_ALL);
            self.live = Some(vmcs.soft);
        } else {
            let live = self.live.take();
            match self.root.take() {
                Some(root) => {
                    let back = merge(root, &vmcs.soft, vmcs.soft_set);
                    write(&mut self.regs, &back, live, SOFT_ALL);
                    self.live = Some(back);
                },
                None => {
                    write(&mut self.regs, &vmcs.soft, live, vmcs.soft_set);
                    self.live = match live {
                        Some(l) => Some(merge(l, &vmcs.soft, vmcs.soft_set)),
                        None => None,
                    };
                },
            }
        }
        vmcs.soft_set = 0;
    }

    /// Takes a child's soft registers back after it ran. The root's stay in the processor, where hv
    /// doesn't know them (`live`).
    fn save(&mut self, vmcs: &mut Vmcs, child: bool)
        ensures
            *final(vmcs) == (Vmcs { soft: final(vmcs).soft, ..*old(vmcs) }),
            if child {
                &&& forall|r: Reg|
                    spec::soft(r) ==> #[trigger] spec::at(final(vmcs).soft, r) == old(
                        self,
                    ).regs.held(r)
                &&& forall|r: Reg|
                    spec::soft(r) ==> old(self).loaded(r, #[trigger] spec::at(final(vmcs).soft, r))
                        == spec::at(final(vmcs).soft, r)
            } else {
                final(vmcs).soft == old(vmcs).soft
            },
            forall|r: Reg|
                spec::soft(r) ==> #[trigger] final(self).regs.held(r) == old(self).regs.held(r),
            spec::same_dr6(old(self).regs, final(self).regs),
            final(self).root == old(self).root,
            final(self).runs() == old(self).runs(),
    {
        proof {
            use_type_invariant(&*self);
        }
        if child {
            vmcs.soft = read(&mut self.regs);
            self.live = Some(vmcs.soft);
        }
    }

    /// Enters the guest of `vmcs`, the current VMCS's shadow, a child's if `child`, through the
    /// processor's hold, `hold` (`RegFile::enter_checked`), with its general and soft registers in
    /// the processor, and takes both back after it ran. An entry that
    /// didn't happen leaves them in `vmcs` as they were. `prepared` is what hv prepared for this
    /// entry, of this shadow, on a processor with capabilities `caps`, and `filter` is the guest's,
    /// whose bitmaps the shadow's controls name.
    /// A run's record says that it was of this shadow, with this switch (`spec::ran_as`). What the
    /// guest left in the registers that the VM transitions switch is in the VMCS then
    /// (`fields::passed`), which the token that comes back lets hv read.
    ///
    /// # Safety
    ///
    /// As for `hardware::vmlaunch`.
    #[allow(clippy::too_many_arguments, reason = "the entry's, what it uses up, and the processor's token")]
    pub(super) unsafe fn enter_checked(
        &mut self,
        hold: &mut R::Hold,
        vmcs: &mut Vmcs,
        child: bool,
        gate: Option<&AtomicU32>,
        switch: &mut Switch,
        caps: &Caps,
        filter: &Filter,
        Tracked(prepared): Tracked<Prepared<'_>>,
        held: &mut Tracked<Held>,
    ) -> (e: (Result<Entry, VmFail>, Tracked<Option<Exited>>))
        requires
            R::ready(old(hold), child, *filter),
            filter.named_by(old(vmcs).checked.controls),
            prepared.ok(old(vmcs).launched),
            prepared.vmcs == *old(vmcs) && prepared.child == child,
            prepared.switch == *old(switch) && prepared.caps == caps@,
        ensures
            R::kept(old(hold), final(hold)),
            if e.0 matches Ok(Entry::Exited) {
                &&& e.1@ matches Some(x) && fields::passed(
                    final(self).runs().last(),
                    *old(vmcs),
                    x.fields(),
                )
                &&& spec::ran(
                    *old(self),
                    spec::own(*old(vmcs), child),
                    *final(self),
                    spec::own(*final(vmcs), child),
                )
                &&& spec::ran_as(
                    final(self).runs().last(),
                    *old(vmcs),
                    child,
                    *old(switch),
                    *final(switch),
                )
                &&& spec::passed_on(final(self).runs().last(), old(held)@, final(held)@)
                &&& keeps(
                    old(held)@,
                    final(held)@,
                    spec::writes_exit(old(vmcs).checked.controls, *filter, IA32_XSS),
                )
                &&& *final(vmcs) == (Vmcs {
                    gprs: final(vmcs).gprs,
                    soft: final(vmcs).soft,
                    soft_set: 0,
                    ..*old(vmcs)
                })
            } else {
                &&& spec::waits(
                    *old(self),
                    spec::own(*old(vmcs), child),
                    *final(self),
                    spec::own(*final(vmcs), child),
                )
                &&& final(held)@ == old(held)@
                &&& *final(vmcs) == (Vmcs { soft_set: 0, ..*old(vmcs) })
            },
    {
        self.load(vmcs, child);
        proof {
            use_type_invariant(&*self);
        }
        let live = self.live.take();
        let mut gprs = Gprs { regs: vmcs.gprs };
        proof {
            fields::lemma_written(prepared, old(vmcs).launched);
        }
        // SAFETY: as the caller guarantees.
        let (e, exited) = unsafe {
            self.regs.enter_checked(
                hold,
                vmcs.launched,
                &mut gprs,
                gate,
                switch,
                caps,
                filter,
                Tracked(prepared),
                held,
            )
        };
        if matches!(e, Ok(Entry::Exited)) {
            vmcs.gprs = gprs.regs;
            self.save(vmcs, child);
        } else {
            self.live = live;
        }
        proof {
            reveal(spec::ran);
            reveal(spec::waits);
            reveal(fields::passed);
            proofs::lemma_unswitched();
            proofs::lemma_masks();
        }
        (e, exited)
    }
}

} // verus!
