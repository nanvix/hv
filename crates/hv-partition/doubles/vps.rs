// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A double of the VP directory for host tests: the phase, TSC offset, MSR policy, hypercall policy,
//! and hypercall page's MSRs of each slot that holds a child, and the VPs, by partition and index,
//! with their run pages, the pool frames of their records, their registers, whether they're active,
//! their pending events, and their CPUID tables; the VP that the lock holder holds; and the host's
//! TSC.

extern crate std;

use core::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

use hv_abi_verus::diag::VpStats;
use hv_abi_verus::policy::{
    MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC, MSR_TIME_REF_COUNT, MTRR_MSRS,
    XSAVE_COMPONENTS, hypercall_msr, reference_tsc_msr,
};
use hv_abi_verus::register::RegisterName;
use hv_abi_verus::register::held_events::RESERVED;
use hv_abi_verus::register::register_name as name;
use hv_abi_verus::tlfs;
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
use hv_partition::partition::Phase;
use hv_partition::ports::vps::*;
use hv_partition::ports::{AddressSpace, CurrentRoot, NestedRoot, NoMemory, Stores};
use hv_spec::prim::{Gfn, Mapping};
use hv_spec::state::{Receipt, Vp};
use vstd::prelude::{Ghost, Map, Seq, Tracked, nat};

/// What CreateVp records of a VP: the pool frames that hold its control block, registers, and
/// XSAVE area, and the root of its child's nested tables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub frames: Vec<u64>,
    pub nested_root: u64,
}

/// A write of the words that a child's dispatches read without the lock: the child, the TSC offset
/// that it sets, and the synthetic MSRs that it sets, the guest OS ID, the hypercall MSR and the
/// reference TSC MSR.
pub type WordWrite = (u16, Option<u64>, Option<(u64, u64, u64)>);

#[derive(Default)]
pub struct Directory {
    pub phases: BTreeMap<u16, Phase>,
    pub empty_destinations: BTreeMap<u16, u64>,
    pub run_pages: BTreeMap<(u16, u32), [u64; 2]>,
    pub records: BTreeMap<(u16, u32), Record>,
    /// The VPs that a dispatch runs, and their CPUs.
    pub running: BTreeMap<(u16, u32), u32>,
    /// The registers that the VPs' records hold, by name; the others read as their reset values.
    pub regs: BTreeMap<(u16, u32), BTreeMap<u32, u128>>,
    /// The VPs that aren't active, such as halted ones.
    pub halted: BTreeSet<(u16, u32)>,
    /// The VPs that a triple fault shut down, which `park_shut` parked: inactive too, and a
    /// stage B one's internal activity state reads 0, as hv-spec derives it (`get_apic`).
    pub shut: BTreeSet<(u16, u32)>,
    /// The VPs that wait for a SIPI, as an internal activity state of 1 leaves them (`set_apic`):
    /// inactive too, and their internal activity state reads 1 (`get_apic`).
    pub sipi: BTreeSet<(u16, u32)>,
    /// The stage B VPs' latched INIT and SIPI, as their register holds them, 0 unless set
    /// (`get_apic`).
    pub latches: BTreeMap<(u16, u32), u64>,
    /// The rates of the clocks that the stage B VPs' timers count on.
    pub clock_rates: BTreeMap<(u16, u32), u64>,
    /// The task priority that a stage B VP's APIC side holds, 0 unless set, whose class its CR8
    /// reads (`get_apic`), and its register page shows (`rewrite_page`), as hv-spec derives CR8
    /// from the TPR: a write of CR8 to the record (`set`) doesn't reach it.
    pub tpr: BTreeMap<(u16, u32), u64>,
    /// The `APIC` states that SetVpState last set of the stage B VPs, whose IRR words the VPs'
    /// events give instead (`get_apic_state`).
    pub apic_states: BTreeMap<(u16, u32), [u32; APIC_STATE_DWORDS]>,
    /// The vectors of the events that the VMM asserted for the VPs, 2 for an NMI.
    pub events: BTreeMap<(u16, u32), BTreeSet<u32>>,
    /// The caller's CPU that each assertion passed, in order.
    pub assert_cpus: Vec<u32>,
    /// The VP that the lock holder holds.
    pub held: Option<(u16, u32)>,
    /// The VPs' register pages, as the VMM and hv last wrote them; a VP without one has a zeroed
    /// page. hv writes them through a shared reference to the directory.
    pub register_pages: RefCell<BTreeMap<(u16, u32), Page>>,
    /// The host's TSC.
    pub tsc: u64,
    /// The children's TSC offsets.
    pub tsc_offsets: BTreeMap<u16, u64>,
    /// The children's hypercall page's MSRs: the guest OS ID, and the hypercall MSR.
    pub page_msrs: BTreeMap<u16, (u64, u64)>,
    /// The children's reference TSC MSRs.
    pub tsc_page_msrs: BTreeMap<u16, u64>,
    /// The writes, in order, of the words that the children's dispatches read without the lock.
    pub word_writes: Vec<WordWrite>,
    /// The MSR ranges of the children whose VMM set an MSR policy.
    pub msr_policies: BTreeMap<u16, Vec<(u32, u32)>>,
    /// The children's hypercall policies, as the table publishes them: their fast paths, by bit.
    pub hypercall_policies: RefCell<BTreeMap<u16, u64>>,
    /// The VPs' CPUID tables.
    pub cpuid: BTreeMap<(u16, u32), CpuidTable>,
    /// The VPs' XSAVE states, `STATE_SIZE` bytes each; a VP without one has `reset_state`.
    pub states: BTreeMap<(u16, u32), Vec<u8>>,
    /// The root's pages, by page number, as hv reads and writes them; the others read as zeros.
    pub root: RefCell<BTreeMap<u64, Page>>,
    /// The hypercall pages that hv wrote, in order: the root page, and how many word writes
    /// (`word_writes`) came before it.
    pub hypercall_pages: RefCell<Vec<(u64, usize)>>,
}

/// The size of the double's XSAVE states: the legacy area, the XSAVE header, and AVX's state.
pub const STATE_SIZE: usize = 832;

/// The XCOMP_BV that the double's XSAVE states have: x87, SSE, and AVX, compacted.
pub const XCOMP_BV: u64 = 0x8000_0000_0000_0007;

/// The double's XSAVE state at reset: MXCSR's power-up value, SSE's state present, and its
/// XCOMP_BV.
pub fn reset_state() -> Vec<u8> {
    let mut state = std::vec![0; STATE_SIZE];
    state[24..28].copy_from_slice(&0x1f80u32.to_le_bytes());
    state[512] = 2;
    state[520..528].copy_from_slice(&XCOMP_BV.to_le_bytes());
    state
}

/// A VP's CPUID table, by leaf and subleaf, if it's significant.
pub type CpuidTable = BTreeMap<(u32, Option<u32>), [u32; 4]>;

/// The MSRs that the double can handle: the SYSENTER MSRs, EFER, and the fast paths' synthetic MSRs:
/// the hypercall page's, the VP index's, and reference time's. It handles fast path 5's MSRs too,
/// hv-abi's `MTRR_MSRS`.
pub const HANDLEABLE: [u32; 10] = [
    0x174,
    0x175,
    0x176,
    0xc000_0080,
    0x4000_0000,
    0x4000_0001,
    0x4000_0002,
    0x4000_0022,
    0x4000_0020,
    0x4000_0021,
];

/// The leaf that the double refuses in a CPUID table, Intel PT's.
pub const HIDDEN_LEAF: u32 = 0x14;

/// AMX's XSAVE components, its tile configuration (XTILECFG, component 17) and its tile data
/// (XTILEDATA, component 18), whose state hv doesn't switch: the double refuses them where leaf
/// 0Dh lists the components, in its subleaf 0.
pub const AMX: u32 = (1 << 17) | (1 << 18);

/// RFLAGS' register name (hv-abi's `RegisterName::RFLAGS`).
pub const RFLAGS: u32 = 0x0002_0011;
/// XMM0's register name (hv-abi's `RegisterName::XMM0`); XMM1 to XMM15 follow it.
pub const XMM0: u32 = 0x0003_0000;
/// A value that the double's registers never hold.
pub const INVALID: u128 = u128::MAX;

// hv-abi's names of the other registers whose reset value isn't zero.
const CR0: u32 = 0x0004_0000;
const XFEM: u32 = 0x0004_0005;
const DR6: u32 = 0x0005_0004;
const DR7: u32 = 0x0005_0005;
const ES: u32 = 0x0006_0000;
const CS: u32 = 0x0006_0001;
const SS: u32 = 0x0006_0002;
const GS: u32 = 0x0006_0005;
const LDTR: u32 = 0x0006_0006;
const TR: u32 = 0x0006_0007;
const IDTR: u32 = 0x0007_0000;
const GDTR: u32 = 0x0007_0001;
const PAT: u32 = 0x0008_0004;

/// What register `name` reads as in the power-up state, for the double: hv-spec's `reset_value`,
/// with the segments in hv-abi's `SegmentRegister` format (the base from bit 0, the limit from bit
/// 64, the selector from bit 96, and the attributes from bit 112) and GDTR and IDTR in its
/// `TableRegister` format (the limit from bit 48, and the base from bit 64).
pub fn reset_value(name: u32) -> u128 {
    let segment = |base: u128, limit: u128, selector: u128, attributes: u128| {
        base | limit << 64 | selector << 96 | attributes << 112
    };
    match name {
        RIP => 0xfff0,
        RFLAGS => 2,
        CR0 => 0x6000_0010,
        XFEM => 1,
        DR6 => 0xffff_0ff0,
        DR7 => 0x400,
        PAT => 0x0007_0406_0007_0406,
        CS => segment(0xffff_0000, 0xffff, 0xf000, 0x9b),
        // ES, SS, DS, FS, and GS.
        ES | SS..=GS => segment(0, 0xffff, 0, 0x93),
        LDTR => segment(0, 0xffff, 0, 0x82),
        TR => segment(0, 0xffff, 0, 0x8b),
        IDTR | GDTR => 0xffff << 48,
        _ => 0,
    }
}

/// Registers `regs` are a stage B VP's, as hv-partition's `ports::spec::stage_b` has it: they hold
/// IA32_APIC_BASE and `InitialApicId`, which CreateVp gives a stage B VP.
fn stage_b(regs: &BTreeMap<u32, u128>) -> bool {
    regs.contains_key(&name::APIC_BASE.0) && regs.contains_key(&name::INITIAL_APIC_ID.0)
}

impl Directory {
    /// Whether stage B VP `i` of child `p` has its timer in TSC-deadline mode, as hv-spec's
    /// `abi::apic::deadline_mode` reads it: the LVT timer entry of the `APIC` state that
    /// SetVpState last set has bits 18:17 at 10b. The power-up entry is masked, in one-shot mode.
    fn deadline_mode(&self, p: u16, i: u32) -> bool {
        self.apic_states
            .get(&(p, i))
            .is_some_and(|s| (s[32] >> 17) & 3 == 2)
    }

    /// Whether child `p`'s MSR policy holds MSR `msr`.
    fn holds(&self, p: u16, msr: u32) -> bool {
        self.msr_policies.get(&p).is_some_and(|ranges| {
            ranges
                .iter()
                .any(|&(first, last)| first <= msr && msr <= last)
        })
    }
}

impl Vps for Directory {
    fn open(&mut self, p: u16) {
        assert!(self.phases.insert(p, Phase::Setup).is_none());
        self.empty_destinations.insert(p, 0);
        self.tsc_offsets.insert(p, 0);
        self.page_msrs.insert(p, (0, 0));
        self.tsc_page_msrs.insert(p, 0);
        self.msr_policies.remove(&p);
        self.hypercall_policies.borrow_mut().insert(p, 0);
    }

    fn finalize(&mut self, p: u16) {
        assert_eq!(self.phases.insert(p, Phase::Finalized), Some(Phase::Setup));
    }

    fn close(&mut self, p: u16) {
        assert!(self.is_empty(p));
        assert!(self.phases.remove(&p).is_some());
    }

    fn is_empty(&self, p: u16) -> bool {
        !self.run_pages.keys().any(|&(q, _)| q == p)
    }

    fn exists(&self, p: u16, i: u32) -> bool {
        self.run_pages.contains_key(&(p, i))
    }

    fn vp_count(&self, p: u16) -> u32 {
        self.run_pages.keys().filter(|&&(q, _)| q == p).count() as u32
    }

    fn empty_destinations(&self, p: u16) -> u64 {
        self.empty_destinations[&p]
    }

    fn vp_frames(&self, p: u16) -> u64 {
        let records = self.records.iter().filter(|&(&(q, _), _)| q == p);
        records.map(|(_, record)| record.frames.len() as u64).sum()
    }

    fn stats(&self, p: u16, i: u32) -> VpStats {
        assert!(self.exists(p, i));
        VpStats {
            dispatches: i.into(),
            ..VpStats::default()
        }
    }

    fn in_run_page(&self, frame: u64) -> bool {
        self.run_pages.values().any(|pages| pages.contains(&frame))
    }

    fn create(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        nested_root: (u64, Tracked<CurrentRoot<'_>>),
        run_page: [u64; 2],
        apic: Option<u64>,
    ) -> Result<(), (NoMemory, Tracked<NestedRoot>)> {
        assert_eq!(self.phases.get(&p), Some(&Phase::Setup));
        assert!(i < MAX_VPS && !self.exists(p, i) && run_page[0] != run_page[1]);
        let mut taken = Vec::new();
        while taken.len() < 3 {
            match frames.take(p) {
                Ok(frame) => taken.push(frame),
                Err(_) => {
                    for frame in taken {
                        frames.release(frame, p).unwrap();
                    }
                    return Err((NoMemory, Tracked::assume_new()));
                }
            }
        }
        self.run_pages.insert((p, i), run_page);
        if let Some(rate) = apic {
            self.clock_rates.insert((p, i), rate);
            let base = if i == 0 { 0xfee0_0900 } else { 0xfee0_0800 };
            let regs = [
                (name::APIC_BASE.0, base),
                (name::INITIAL_APIC_ID.0, i as u128),
            ];
            self.regs.insert((p, i), regs.into_iter().collect());
        }
        self.records.insert(
            (p, i),
            Record {
                frames: taken,
                nested_root: nested_root.0,
            },
        );
        Ok(())
    }

    fn delete(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        me: u32,
    ) -> Result<Tracked<NestedRoot>, Running> {
        if let Some(&cpu) = self.running.get(&(p, i)) {
            assert_eq!(self.phases.get(&p), Some(&Phase::Finalized));
            assert_ne!(cpu, me);
            return Err(Running { cpu });
        }
        assert!(self.run_pages.remove(&(p, i)).is_some());
        self.regs.remove(&(p, i));
        self.halted.remove(&(p, i));
        self.shut.remove(&(p, i));
        self.sipi.remove(&(p, i));
        self.latches.remove(&(p, i));
        self.tpr.remove(&(p, i));
        self.apic_states.remove(&(p, i));
        self.events.remove(&(p, i));
        self.cpuid.remove(&(p, i));
        self.states.remove(&(p, i));
        if let Some(record) = self.records.remove(&(p, i)) {
            for frame in record.frames {
                frames.release(frame, p).unwrap();
            }
        }
        Ok(Tracked::assume_new())
    }

    fn hold(&mut self, p: u16, i: u32, me: u32) -> Result<(), Running> {
        assert_eq!(self.phases.get(&p), Some(&Phase::Finalized));
        assert!(self.exists(p, i) && self.held.is_none());
        if let Some(&cpu) = self.running.get(&(p, i)) {
            assert_ne!(cpu, me);
            return Err(Running { cpu });
        }
        self.held = Some((p, i));
        Ok(())
    }

    fn release(&mut self) {
        assert!(self.held.take().is_some());
    }

    type Shut = ();

    fn park_shut(&mut self, p: u16, i: u32, _: ()) {
        assert_eq!(self.phases.get(&p), Some(&Phase::Finalized));
        assert!(self.exists(p, i) && self.held.is_none());
        // Only a VP that a triple fault shut down parks, and the double has no Shutdown activity
        // of its own: `halted` marks it inactive, and `shut` shut down.
        assert!(self.halted.contains(&(p, i)));
        self.shut.insert((p, i));
        // The dispatch that kept the VP ends.
        assert!(self.running.remove(&(p, i)).is_some());
    }

    fn copy_registers(&self, p: u16, i: u32, page: &mut Page) {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        *page = self
            .register_pages
            .borrow()
            .get(&(p, i))
            .copied()
            .unwrap_or([0; 4096]);
    }

    fn rewrite_page(&self, p: u16, i: u32) -> Ghost<Seq<u8>> {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        // A stage B VP's CR8 reads as its TPR's class, as GetVpRegisters reads it (`get_apic`).
        let tpr = self
            .regs
            .get(&(p, i))
            .is_some_and(stage_b)
            .then(|| self.tpr.get(&(p, i)).copied().unwrap_or(0));
        let get = |n: RegisterName| match tpr {
            Some(tpr) if n.0 == name::CR8.0 => u128::from(tpr >> 4),
            _ => self.get(p, i, n.0),
        };
        let mut page = [0; 4096];
        let mut put =
            |off: usize, bytes: &[u8]| page[off..off + bytes.len()].copy_from_slice(bytes);
        // Version 1, valid, VTL 0, and no field dirty.
        put(0, &[1, 0, 1, 0]);
        for k in 0..16 {
            put(
                8 + 8 * k,
                &(get(RegisterName(name::RAX.0 + k as u32)) as u64).to_le_bytes(),
            );
        }
        put(136, &(get(name::RIP) as u64).to_le_bytes());
        put(144, &(get(name::RFLAGS) as u64).to_le_bytes());
        for k in 0..6 {
            put(
                160 + 16 * k,
                &get(RegisterName(name::XMM0.0 + k as u32)).to_le_bytes(),
            );
            put(
                256 + 16 * k,
                &get(RegisterName(name::ES.0 + k as u32)).to_le_bytes(),
            );
        }
        let tail = [
            name::CR0,
            name::CR3,
            name::CR4,
            name::CR8,
            name::EFER,
            name::DR7,
            name::PENDING_INTERRUPTION,
            name::INTERRUPT_STATE,
        ];
        for (k, n) in tail.into_iter().enumerate() {
            put(352 + 8 * k, &(get(n) as u64).to_le_bytes());
        }
        self.register_pages.borrow_mut().insert((p, i), page);
        Ghost::assume_new()
    }

    fn get(&self, p: u16, i: u32, name: u32) -> u128 {
        assert!(self.exists(p, i) && name != TSC);
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        let regs = self.regs.get(&(p, i));
        if name == PENDING_INTERRUPTION_ORIGIN {
            assert!(regs.is_some_and(stage_b), "a stage B VP's PIC origin");
        }
        match regs.and_then(|regs| regs.get(&name)) {
            Some(&value) => value,
            None => reset_value(name),
        }
    }

    /// The double keeps no APIC side: a stage B VP's registers read as its map holds them, with
    /// IA32_TSC_DEADLINE as written in TSC-deadline mode and 0 otherwise (`deadline_mode`), CR8 as
    /// its TPR's class (`tpr`), a shut-down VP's internal activity state as 0, one that waits for
    /// a SIPI's as 1, and another VP that isn't active as halted, as hv-spec derives them.
    fn get_apic(&mut self, p: u16, i: u32) -> ApicRegs {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        let regs = self.regs.get(&(p, i)).expect("a stage B VP's registers");
        assert!(stage_b(regs), "a stage B VP");
        let reg = |n: RegisterName| regs.get(&n.0).copied().unwrap_or(0) as u64;
        let activity = if !self.halted.contains(&(p, i)) || self.shut.contains(&(p, i)) {
            0
        } else if self.sipi.contains(&(p, i)) {
            1
        } else {
            2
        };
        let tsc_deadline = if self.deadline_mode(p, i) {
            reg(name::TSC_DEADLINE)
        } else {
            0
        };
        ApicRegs {
            apic_base: reg(name::APIC_BASE),
            initial_apic_id: reg(name::INITIAL_APIC_ID),
            tsc_deadline,
            cr8: self.tpr.get(&(p, i)).copied().unwrap_or(0) >> 4,
            latched: self.latches.get(&(p, i)).copied().unwrap_or(0),
            activity,
        }
    }

    /// The double keeps no APIC side: it takes the entries for the side's registers all or none,
    /// as the VP's registers, refusing an internal activity state above 2, a CR8 above 15, an
    /// `InitialApicId` of FFFF_FFFFh or more, and an IA32_TSC_DEADLINE or IA32_APIC_BASE wider
    /// than 64 bits, but none of IA32_APIC_BASE's WRMSR checks, which are the side's. CR8 sets the
    /// TPR's class (`tpr`), with the sub-class clear. IA32_TSC_DEADLINE takes effect only in
    /// TSC-deadline mode (`deadline_mode`), as the guest's WRMSR does. An internal activity state
    /// of 0 makes the VP active, 1 makes it wait for a SIPI (`sipi`), and 2 halts it, and each
    /// clears the latched INIT and SIPI (`latches`), which their own register replaces: it takes no
    /// bit but 0, 1, and 15:8, and bits 15:8 only with bit 1.
    fn set_apic(&mut self, p: u16, i: u32, entries: &[(u32, u128)]) -> (bool, Ghost<Vp>) {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        assert!(self.regs.get(&(p, i)).is_some_and(stage_b), "a stage B VP");
        let ok = entries.iter().all(|&(n, value)| {
            if n == name::INTERNAL_ACTIVITY_STATE.0 {
                value <= 2
            } else if n == name::CR8.0 {
                value < 16
            } else if n == name::LATCHED_INIT_SIPI.0 {
                value & !0xff03 == 0 && (value >> 8 == 0 || value & 2 != 0)
            } else if n == name::INITIAL_APIC_ID.0 {
                value < 0xffff_ffff
            } else if n == name::TSC_DEADLINE.0 || n == name::APIC_BASE.0 {
                value >> 64 == 0
            } else {
                true
            }
        });
        if ok {
            for &(n, value) in entries {
                if n == name::INTERNAL_ACTIVITY_STATE.0 {
                    self.latches.remove(&(p, i));
                    self.shut.remove(&(p, i));
                    if value == 0 {
                        self.halted.remove(&(p, i));
                    } else {
                        self.halted.insert((p, i));
                    }
                    if value == 1 {
                        self.sipi.insert((p, i));
                    } else {
                        self.sipi.remove(&(p, i));
                    }
                } else if n == name::LATCHED_INIT_SIPI.0 {
                    self.latches.insert((p, i), value as u64);
                } else if n == name::CR8.0 {
                    self.tpr.insert((p, i), (value as u64) << 4);
                } else if n == name::TSC_DEADLINE.0 {
                    if self.deadline_mode(p, i) {
                        self.regs.entry((p, i)).or_default().insert(n, value);
                    }
                } else if n == name::APIC_BASE.0 || n == name::INITIAL_APIC_ID.0 {
                    self.regs.entry((p, i)).or_default().insert(n, value);
                }
            }
        }
        (ok, Ghost::assume_new())
    }

    /// The double keeps no APIC side: a stage B VP's `APIC` state is the one that
    /// SetVpState last set, or else its power-up one: the vLAPIC's version, the DFR's and the LVT's
    /// power-up values, and an SVR of FFh. Either way, the ID, the LDR and the DFR read as the mode
    /// that IA32_APIC_BASE selects reads them: in x2APIC mode, `InitialApicId`, the logical ID that
    /// it derives, and 0; in xAPIC mode, `InitialApicId` in bits 31:24, the LDR as set, and the DFR
    /// with bits 27:0 set. Its IRR words are its events', with bit 2 for a pending NMI.
    fn get_apic_state(&mut self, p: u16, i: u32) -> [u32; APIC_STATE_DWORDS] {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        let regs = self.regs.get(&(p, i)).expect("a stage B VP's registers");
        assert!(stage_b(regs), "a stage B VP");
        let base = regs[&name::APIC_BASE.0];
        let id = regs[&name::INITIAL_APIC_ID.0] as u32;
        let mut s = self.apic_states.get(&(p, i)).copied().unwrap_or_else(|| {
            let mut s = [0; APIC_STATE_DWORDS];
            (s[1], s[3], s[4]) = (0x0005_0014, 0xffff_ffff, 0xff);
            s[32..38].fill(0x1_0000);
            s
        });
        // IA32_APIC_BASE's EN and EXTD select x2APIC mode.
        if base & 0xc00 == 0xc00 {
            let logical = (((id & 0xf_fff0) >> 4) << 16) | (1 << (id & 0xf));
            (s[0], s[2], s[3]) = (id, logical, 0);
        } else {
            (s[0], s[3]) = (id << 24, s[3] | 0x0fff_ffff);
        }
        s[21..29].fill(0);
        for &v in self.events.get(&(p, i)).into_iter().flatten() {
            if v == 2 || (16..256).contains(&v) {
                s[21 + v as usize / 32] |= 1 << (v % 32);
            }
        }
        s
    }

    /// The double keeps no APIC side: it takes a state whose ID and version are the ones that the
    /// VP reports (`get_apic_state`), as the side checks first, but none of the side's other
    /// checks, and only checks it unless `take`. A state that it takes then replaces the VP's
    /// events with its IRR vectors, IRR bit 2 for an NMI, and clears its latches, and a state whose
    /// LVT timer entry changes the timer's mode, bits 18:17, disarms the timer, so that
    /// IA32_TSC_DEADLINE reads 0, as the side's does.
    fn set_apic_state(
        &mut self,
        p: u16,
        i: u32,
        s: &[u32; APIC_STATE_DWORDS],
        take: bool,
    ) -> (bool, Ghost<Vp>, Ghost<u64>) {
        let reported = self.get_apic_state(p, i);
        if s[..2] != reported[..2] {
            return (false, Ghost::assume_new(), Ghost::assume_new());
        }
        if !take {
            return (true, Ghost::assume_new(), Ghost::assume_new());
        }
        let mode = |timer: u32| (timer >> 17) & 3;
        if mode(s[32]) != mode(reported[32]) {
            self.regs
                .entry((p, i))
                .or_default()
                .insert(name::TSC_DEADLINE.0, 0);
        }
        let events = (0..256u32)
            .filter(|&v| v == 2 || v >= 16)
            .filter(|&v| s[21 + v as usize / 32] & (1 << (v % 32)) != 0)
            .collect();
        self.events.insert((p, i), events);
        self.latches.remove(&(p, i));
        self.apic_states.insert((p, i), *s);
        (true, Ghost::assume_new(), Ghost::assume_new())
    }

    fn state_size(&self, p: u16, i: u32) -> u64 {
        assert!(self.exists(p, i));
        STATE_SIZE as u64
    }

    fn read_root(&self, _frames: &Frames, page: u64, out: &mut Page) {
        *out = self.root.borrow().get(&page).copied().unwrap_or([0; 4096]);
    }

    fn write_hypercall_page(
        &self,
        _frames: &Frames,
        page: u64,
        _aspace: Ghost<Map<Gfn, Mapping>>,
        _msr: Ghost<nat>,
    ) -> Stores {
        let code = tlfs::hypercall_code(tlfs::VMCALL);
        let mut bytes = [tlfs::INT3; 4096];
        bytes[..code.len()].copy_from_slice(&code);
        self.root.borrow_mut().insert(page, bytes);
        self.hypercall_pages
            .borrow_mut()
            .push((page, self.word_writes.len()));
        Stores::new(page)
    }

    fn write_state(
        &self,
        _frames: &Frames,
        p: u16,
        i: u32,
        dirty: &[(u32, u128)],
        page: u64,
    ) -> Ghost<Seq<u8>> {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        let mut state = self
            .states
            .get(&(p, i))
            .cloned()
            .unwrap_or_else(reset_state);
        // The VP's XMM registers, with the register page's dirty ones in their place, and SSE's
        // state present, as hv-spec's `xsave::area` has them.
        let regs = self.regs.get(&(p, i));
        let xmms = (0..16).filter_map(|n| Some((XMM0 + n, *regs?.get(&(XMM0 + n))?)));
        for (name, value) in xmms.chain(dirty.iter().copied()) {
            if let Some(n) = name.checked_sub(XMM0).filter(|&n| n < 16) {
                let at = 160 + 16 * n as usize;
                state[at..at + 16].copy_from_slice(&value.to_le_bytes());
            }
        }
        state[512] |= 2;
        // hv writes the root's RAM through a shared reference to the directory.
        let mut root = self.root.borrow_mut();
        let out = root.entry(page).or_insert([0; 4096]);
        out[..STATE_SIZE].copy_from_slice(&state);
        Ghost::assume_new()
    }

    fn write_root(&self, _frames: &Frames, page: u64, bytes: &[u8]) -> Ghost<Seq<u8>> {
        assert!(bytes.len() <= 4096);
        let mut root = self.root.borrow_mut();
        let out = root.entry(page).or_insert([0; 4096]);
        out[..bytes.len()].copy_from_slice(bytes);
        Ghost::assume_new()
    }

    fn takes_state(&self, p: u16, i: u32, state: &Page) -> bool {
        assert!(self.exists(p, i));
        // hv-spec's `xsave::area_valid` for the double's components: the compacted format, only
        // those components in XSTATE_BV, zero reserved header bytes, and no reserved MXCSR bit.
        let word = |at: usize| u64::from_le_bytes(state[at..at + 8].try_into().unwrap());
        word(520) == XCOMP_BV
            && word(512) & !(XCOMP_BV & !(1 << 63)) == 0
            && state[528..576].iter().all(|&b| b == 0)
            && u32::from_le_bytes(state[24..28].try_into().unwrap()) >> 16 == 0
    }

    fn state_valid(&self, p: u16, i: u32, state: &Page) -> bool {
        assert!(self.takes_state(p, i, state));
        // The state's XMM registers, which it gives only with SSE's bit set; the rest of the state
        // holds no value that the double refuses.
        state[512] & 2 == 0
            || (0..16).all(|n| {
                let at = 160 + 16 * n;
                u128::from_le_bytes(state[at..at + 16].try_into().unwrap()) != INVALID
            })
    }

    fn tsc(&self) -> u64 {
        self.tsc
    }

    fn translate<A: AddressSpace>(
        &self,
        _space: &A,
        p: u16,
        i: u32,
        _dirty: &[(u32, u128)],
        gva_page: u64,
        flags: u64,
    ) -> (u32, u64) {
        assert!(self.exists(p, i) && flags < 16);
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        // The double maps the first 4096 guest-virtual pages 0x100 pages up.
        if gva_page < 0x1000 {
            (0, gva_page + 0x100)
        } else {
            (1, 0)
        }
    }

    fn set_tsc_offset(&mut self, p: u16, offset: u64) {
        assert!(self.phases.contains_key(&p));
        self.tsc_offsets.insert(p, offset);
        self.word_writes.push((p, Some(offset), None));
    }

    fn page_msrs(&self, p: u16) -> (u64, u64) {
        assert!(self.phases.contains_key(&p));
        self.page_msrs.get(&p).copied().unwrap_or((0, 0))
    }

    fn keeps_page(&self, p: u16) -> bool {
        assert!(self.phases.contains_key(&p));
        self.holds(p, MSR_GUEST_OS_ID) && self.holds(p, MSR_HYPERCALL)
    }

    fn keeps_tsc_page(&self, p: u16) -> bool {
        assert!(self.phases.contains_key(&p));
        self.holds(p, MSR_TIME_REF_COUNT) && self.holds(p, MSR_REFERENCE_TSC)
    }

    fn set_page_msrs(
        &mut self,
        _frames: &Frames,
        p: u16,
        page: (u64, u64),
        reference_tsc: u64,
        tsc_page: Option<u64>,
        offset: Option<u64>,
        _tsc_hz: u64,
        _aspace: Ghost<Map<Gfn, Mapping>>,
    ) -> Option<Stores> {
        assert!(self.phases.contains_key(&p));
        if let Some(tsc_page) = tsc_page {
            // hv-vp's port numbers the pages and computes the scale; the double writes a first
            // page's sequence, 1, and zeros.
            let mut bytes = [0; 4096];
            bytes[0] = 1;
            self.root.borrow_mut().insert(tsc_page, bytes);
        }
        self.page_msrs.insert(p, page);
        self.tsc_page_msrs.insert(p, reference_tsc);
        if let Some(offset) = offset {
            self.tsc_offsets.insert(p, offset);
        }
        self.word_writes
            .push((p, offset, Some((page.0, page.1, reference_tsc))));
        tsc_page.map(Stores::new)
    }

    fn tsc_page_msr(&self, p: u16) -> u64 {
        assert!(self.phases.contains_key(&p));
        self.tsc_page_msrs.get(&p).copied().unwrap_or(0)
    }

    fn check(&self, p: u16, i: u32, name: u32, value: u128) -> bool {
        assert!(self.exists(p, i));
        match name {
            HYPERCALL => {
                value <= u64::MAX.into() && value & u128::from(hypercall_msr::RESERVED) == 0
            }
            GUEST_OS_ID => value <= u64::MAX.into(),
            REFERENCE_TSC => {
                value <= u64::MAX.into() && value & u128::from(reference_tsc_msr::RESERVED) == 0
            }
            PENDING_INTERRUPTION_ORIGIN => value < 2,
            HELD_EVENTS0 => value & RESERVED == 0,
            _ => value != INVALID,
        }
    }

    /// A write of a stage B VP's pending interruption clears its PIC origin, and a write of the
    /// origin marks only an external interrupt from vector 16 the PIC's, as `Vps::set` has it.
    fn set(&mut self, p: u16, i: u32, name: u32, value: u128) {
        assert!(self.exists(p, i) && name != TSC && value != INVALID);
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        let regs = self.regs.entry((p, i)).or_default();
        if name == PENDING_INTERRUPTION_ORIGIN {
            assert!(stage_b(regs) && value < 2, "a stage B VP's PIC origin");
            let pending = regs
                .get(&name::PENDING_INTERRUPTION.0)
                .copied()
                .unwrap_or(0);
            let external =
                pending & 1 == 1 && (pending >> 1) & 7 == 0 && (pending >> 16) & 0xffff >= 16;
            regs.insert(name, u128::from(value == 1 && external));
            return;
        }
        if name == name::PENDING_INTERRUPTION.0 && stage_b(regs) {
            regs.remove(&PENDING_INTERRUPTION_ORIGIN);
        }
        regs.insert(name, value);
    }

    fn held_events(&self, p: u16, i: u32) -> (u128, u128) {
        assert!(self.exists(p, i) && !self.regs.get(&(p, i)).is_some_and(stage_b));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        let events = self.events.get(&(p, i)).into_iter().flatten();
        events.fold((0, 0), |(low, high), &v| match v {
            0..128 => (low | 1 << v, high),
            _ => (low, high | 1 << (v - 128)),
        })
    }

    fn set_held_events(&mut self, p: u16, i: u32, low: Option<u128>, high: Option<u128>) {
        assert!(self.exists(p, i) && !self.regs.get(&(p, i)).is_some_and(stage_b));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        assert!(low.is_none_or(|v| v & RESERVED == 0), "a reserved bit");
        let events = self.events.entry((p, i)).or_default();
        for (first, value) in [(0, low), (128, high)] {
            let Some(value) = value else { continue };
            events.retain(|v| !(first..first + 128).contains(v));
            events.extend((0..128).filter(|b| value >> b & 1 != 0).map(|b| first + b));
        }
    }

    fn activate(&mut self, p: u16, i: u32) {
        assert!(self.exists(p, i));
        assert!(!self.regs.get(&(p, i)).is_some_and(stage_b));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        self.halted.remove(&(p, i));
        self.shut.remove(&(p, i));
        self.sipi.remove(&(p, i));
    }

    fn set_state(&mut self, p: u16, i: u32, state: &Page) {
        assert!(self.takes_state(p, i, state) && self.state_valid(p, i, state));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        let sse = state[512] & 2 != 0;
        let regs = self.regs.entry((p, i)).or_default();
        for n in 0..16 {
            let at = 160 + 16 * n as usize;
            let bytes = state[at..at + 16].try_into().unwrap();
            regs.insert(XMM0 + n, if sse { u128::from_le_bytes(bytes) } else { 0 });
        }
        let mut kept = state[..STATE_SIZE].to_vec();
        // Without SSE's state, XRSTORS loads MXCSR's initial value, as hv-spec's `xsave::rest`
        // has it, whatever the area's MXCSR bytes hold.
        if !sse {
            kept[24..28].copy_from_slice(&0x1f80u32.to_le_bytes());
        }
        self.states.insert((p, i), kept);
    }

    fn assert(&mut self, p: u16, i: u32, vector: u32, me: u32) -> Ghost<(Vp, Receipt)> {
        assert!(self.exists(p, i) && (vector == 2 || (16..=255).contains(&vector)));
        self.assert_cpus.push(me);
        if let Some(regs) = self.regs.get(&(p, i)).filter(|r| stage_b(r)) {
            assert!(self.phases[&p] == Phase::Setup || self.held.is_none());
            if vector != 2 {
                let Some(state) = self
                    .apic_states
                    .get_mut(&(p, i))
                    .filter(|s| regs[&name::APIC_BASE.0] & (1 << 11) != 0 && s[4] & (1 << 8) != 0)
                else {
                    return Ghost::assume_new();
                };
                // An accepted VP-addressed fixed vector is edge-triggered.
                state[13 + vector as usize / 32] &= !(1 << (vector % 32));
            }
        }
        self.events.entry((p, i)).or_default().insert(vector);
        Ghost::assume_new()
    }

    fn handles(&self, first: u32, last: u32) -> bool {
        assert!(first <= last);
        let within =
            (HANDLEABLE.iter().chain(&MTRR_MSRS)).filter(|&&msr| first <= msr && msr <= last);
        within.count() as u64 == u64::from(last - first) + 1
    }

    fn set_msr_policy(&mut self, p: u16, ranges: &[(u32, u32)]) {
        assert_eq!(self.phases.get(&p), Some(&Phase::Setup));
        assert!(
            ranges
                .iter()
                .all(|&(first, last)| self.handles(first, last))
        );
        self.msr_policies.insert(p, ranges.to_vec());
    }

    fn set_hypercall_policy(&self, p: u16, calls: u64) {
        assert_eq!(self.phases.get(&p), Some(&Phase::Setup));
        self.hypercall_policies.borrow_mut().insert(p, calls);
    }

    fn allowed(&self, entry: CpuidEntry) -> bool {
        // Intel PT, and AMX's components in leaf 0Dh's subleaf 0, by the subleaf's entry or the
        // leaf's entry for every subleaf.
        let components = entry.leaf == 0xd && (entry.subleaf == 0 || !entry.significant);
        entry.leaf != HIDDEN_LEAF && !(components && entry.result[0] & AMX != 0)
    }

    fn supported_cpuid(&self, leaf: u32, subleaf: u32) -> [u32; 4] {
        if (0x4000_0000..0x5000_0000).contains(&leaf) {
            [0; 4]
        } else {
            [leaf, subleaf, 0, 0]
        }
    }

    fn keeps_pkru(&self, p: u16, i: u32, entries: &[CpuidEntry]) -> bool {
        assert_eq!(self.phases.get(&p), Some(&Phase::Setup));
        assert!(self.exists(p, i));
        let mut table = self.cpuid.get(&(p, i)).cloned().unwrap_or_default();
        for entry in entries {
            let subleaf = entry.significant.then_some(entry.subleaf);
            table.insert((entry.leaf, subleaf), entry.result);
        }
        pkru_saved(&table)
    }

    fn set_cpuid(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        entries: &[CpuidEntry],
    ) -> Result<(), NoMemory> {
        assert_eq!(self.phases.get(&p), Some(&Phase::Setup));
        assert!(self.exists(p, i) && self.keeps_pkru(p, i, entries));
        // The table's first entries take a pool frame.
        if !self.cpuid.contains_key(&(p, i)) {
            let frame = frames.take(p).map_err(|_| NoMemory)?;
            self.records.get_mut(&(p, i)).unwrap().frames.push(frame);
        }
        let before = features(self.cpuid.get(&(p, i)));
        let table = self.cpuid.entry((p, i)).or_default();
        for entry in entries {
            let subleaf = entry.significant.then_some(entry.subleaf);
            table.insert((entry.leaf, subleaf), entry.result);
        }
        // A change in the XSAVE components that the table enables resets XFEM and the rest of the
        // XSAVE state, `XSAVE_REST`, but not the XMM registers (hv-spec's `cpuid_reset_regs`).
        if features(self.cpuid.get(&(p, i))) != before {
            if let Some(regs) = self.regs.get_mut(&(p, i)) {
                regs.remove(&XFEM);
            }
            self.states.remove(&(p, i));
        }
        Ok(())
    }
}

/// The XSAVE components that CPUID table `table` enables, as hv-spec's `xsave::features` has them:
/// x87 and SSE, and those that leaf 0Dh gives for subleaf 0, by its entry for the subleaf or else
/// its entry for every subleaf, that a child may use.
fn features(table: Option<&CpuidTable>) -> u64 {
    let eax = table
        .and_then(|t| t.get(&(0xd, Some(0))).or_else(|| t.get(&(0xd, None))))
        .map_or(0, |r| r[0]);
    (3 | u64::from(eax)) & XSAVE_COMPONENTS
}

/// Whether CPUID table `table` keeps a VP's PKRU, as hv-spec's `pkru_saved` has it: it reports
/// protection keys, CPUID.(07H,0):ECX[3], by its entry for the subleaf or else its entry for every
/// subleaf, only with XSAVE's PKRU component, component 9.
fn pkru_saved(table: &CpuidTable) -> bool {
    let ecx = (table.get(&(7, Some(0))).or_else(|| table.get(&(7, None)))).map_or(0, |r| r[2]);
    ecx & 1 << 3 == 0 || features(Some(table)) & 1 << 9 != 0
}
