// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A double of the VP directory for host tests: the phase, TSC offset, and MSR policy of each slot
//! that holds a child, and the VPs, by partition and index, with their run pages, the pool frames of
//! their records, their registers, whether they're active, their pending events, and their CPUID
//! tables; the VP that the lock holder holds; and the host's TSC.

extern crate std;

use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

use hv_abi_verus::diag::VpStats;
use hv_abi_verus::policy::XSAVE_COMPONENTS;
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
use hv_partition::partition::Phase;
use hv_partition::ports::vps::*;
use hv_partition::ports::{AddressSpace, NoMemory};

/// What CreateVp records of a VP: the pool frames that hold its control block, registers, and
/// XSAVE area, and its child's EPT root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub frames: Vec<u64>,
    pub ept: u64,
}

#[derive(Default)]
pub struct Directory {
    pub phases: BTreeMap<u16, Phase>,
    pub run_pages: BTreeMap<(u16, u32), [u64; 2]>,
    pub records: BTreeMap<(u16, u32), Record>,
    /// The VPs that a dispatch runs, and their CPUs.
    pub running: BTreeMap<(u16, u32), u32>,
    /// The registers that the VPs' records hold, by name; the others read as their reset values.
    pub regs: BTreeMap<(u16, u32), BTreeMap<u32, u128>>,
    /// The VPs that aren't active, such as halted ones.
    pub halted: BTreeSet<(u16, u32)>,
    /// The vectors of the events that the VMM asserted for the VPs, 2 for an NMI.
    pub events: BTreeMap<(u16, u32), BTreeSet<u32>>,
    /// The VP that the lock holder holds.
    pub held: Option<(u16, u32)>,
    /// The VPs' register pages, as the VMM wrote them; a VP without one has a zeroed page.
    pub register_pages: BTreeMap<(u16, u32), Page>,
    /// The host's TSC.
    pub tsc: u64,
    /// The children's TSC offsets.
    pub tsc_offsets: BTreeMap<u16, u64>,
    /// The MSR ranges of the children whose VMM set an MSR policy.
    pub msr_policies: BTreeMap<u16, Vec<(u32, u32)>>,
    /// The VPs' CPUID tables.
    pub cpuid: BTreeMap<(u16, u32), CpuidTable>,
}

/// A VP's CPUID table, by leaf and subleaf, if it's significant.
pub type CpuidTable = BTreeMap<(u32, Option<u32>), [u32; 4]>;

/// The MSRs that the double can handle: the SYSENTER MSRs and EFER.
pub const HANDLEABLE: [u32; 4] = [0x174, 0x175, 0x176, 0xc000_0080];

/// The leaf that the double refuses in a CPUID table, Intel PT's.
pub const HIDDEN_LEAF: u32 = 0x14;

/// AMX's XSAVE components, its tile configuration (XTILECFG, component 17) and its tile data
/// (XTILEDATA, component 18), whose state hv doesn't switch: the double refuses them where leaf
/// 0Dh lists the components, in its subleaf 0.
pub const AMX: u32 = (1 << 17) | (1 << 18);

/// RFLAGS' register name (hv-abi's `RegisterName::RFLAGS`).
pub const RFLAGS: u32 = 0x0002_0011;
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

impl Vps for Directory {
    fn open(&mut self, p: u16) {
        assert!(self.phases.insert(p, Phase::Setup).is_none());
        self.tsc_offsets.insert(p, 0);
        self.msr_policies.remove(&p);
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
        ept: u64,
        run_page: [u64; 2],
    ) -> Result<(), NoMemory> {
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
                    return Err(NoMemory);
                }
            }
        }
        self.run_pages.insert((p, i), run_page);
        self.records.insert((p, i), Record { frames: taken, ept });
        Ok(())
    }

    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32, me: u32) -> Result<(), Running> {
        if let Some(&cpu) = self.running.get(&(p, i)) {
            assert_eq!(self.phases.get(&p), Some(&Phase::Finalized));
            assert_ne!(cpu, me);
            return Err(Running { cpu });
        }
        assert!(self.run_pages.remove(&(p, i)).is_some());
        self.regs.remove(&(p, i));
        self.halted.remove(&(p, i));
        self.events.remove(&(p, i));
        self.cpuid.remove(&(p, i));
        if let Some(record) = self.records.remove(&(p, i)) {
            for frame in record.frames {
                frames.release(frame, p).unwrap();
            }
        }
        Ok(())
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

    fn copy_registers(&self, p: u16, i: u32, page: &mut Page) {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        *page = self
            .register_pages
            .get(&(p, i))
            .copied()
            .unwrap_or([0; 4096]);
    }

    fn get(&self, p: u16, i: u32, name: u32) -> u128 {
        assert!(self.exists(p, i) && name != TSC);
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        match self.regs.get(&(p, i)).and_then(|regs| regs.get(&name)) {
            Some(&value) => value,
            None => reset_value(name),
        }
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
    }

    fn check(&self, p: u16, i: u32, _name: u32, value: u128) -> bool {
        assert!(self.exists(p, i));
        value != INVALID
    }

    fn set(&mut self, p: u16, i: u32, name: u32, value: u128) {
        assert!(self.exists(p, i) && name != TSC && value != INVALID);
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        self.regs.entry((p, i)).or_default().insert(name, value);
    }

    fn activate(&mut self, p: u16, i: u32) {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        self.halted.remove(&(p, i));
    }

    fn assert(&mut self, p: u16, i: u32, vector: u32) {
        assert!(self.exists(p, i) && (vector == 2 || (16..=255).contains(&vector)));
        self.events.entry((p, i)).or_default().insert(vector);
    }

    fn handles(&self, first: u32, last: u32) -> bool {
        assert!(first <= last);
        let within = HANDLEABLE
            .iter()
            .filter(|&&msr| first <= msr && msr <= last);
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

    fn set_cpuid(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        entries: &[CpuidEntry],
    ) -> Result<(), NoMemory> {
        assert_eq!(self.phases.get(&p), Some(&Phase::Setup));
        assert!(self.exists(p, i));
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
        // A change in the XSAVE components that the table enables resets XFEM (hv-spec's
        // `cpuid_reset_regs`).
        if features(self.cpuid.get(&(p, i))) != before
            && let Some(regs) = self.regs.get_mut(&(p, i))
        {
            regs.remove(&XFEM);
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
