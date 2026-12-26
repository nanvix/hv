// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The initial state that boot's record describes, and what it rests on.

use hv_mm::table::PARTITIONS;
use hv_mm::table::build::spec::booting;
use hv_smp::topology::spec::{listed, may_share_core, runs_root_smt};
use hv_spec::hypercall::partition::default_props;
use hv_spec::prim::*;
use hv_spec::state::{
    Activity, Cpu, CpuMode, Domain, HypercallPage, Partition, Phase, Platform, Policy, RunState,
    State, Vp, root_domain, root_space,
};
use vstd::prelude::*;

use super::Boot;
use crate::partition::fast_paths_at;
use crate::partition::spec::{boot_params, frame_of, ones_ok};
use crate::root::proofs::{backend, hidden, intercepts, polices};

verus! {

/// The root's VP on CPU `c` at boot: running there, with registers `regs` and activity `activity`
/// (`Boot::root_vps`), no pending event and no run page. hv-spec leaves its registers and activity
/// free in an initial state, and `Partitions::new`'s refinement holds whatever they are, but the
/// root's next steps read them: a SIPI exit takes only a VP that waits for one.
pub open spec fn root_vp(c: CpuId, regs: Regs, activity: Activity) -> Vp {
    Vp {
        run: RunState::Running { cpu: c },
        activity,
        regs,
        events: Set::empty(),
        cpuid: Map::empty(),
        run_page: Set::empty(),
        window: false,
    }
}

/// A CPU at boot: in the root, having flushed and cached nothing.
pub open spec fn idle() -> Cpu {
    Cpu { mode: CpuMode::Root, flushed: Map::empty(), tlb: Set::empty() }
}

impl Boot {
    /// hv-spec's CPUs: those that hv runs on, by index.
    pub open spec fn cpus(self) -> Set<CpuId> {
        Set::<nat>::range(0, self.ids.len())
    }

    /// Only CPUs that run guests have root vCPUs in the record (`root_vps`): hv calls `root::run`
    /// only on the root's CPUs, not on parked SMT siblings, and it returns before the INIT on one
    /// that doesn't run guests.
    pub open spec fn recorded(self) -> bool {
        self.root_vps.dom().subset_of(self.guest_cpus)
    }

    /// The registers of the root's VP on CPU `c` at boot: those recorded (`root_vps`), or none on a
    /// CPU whose root vCPU boot didn't initialize, a parked SMT sibling, one without VMX or SVM, or
    /// one whose loop stopped before the INIT, whose VP makes no step.
    pub open spec fn root_regs(self, c: CpuId) -> Regs {
        if self.root_vps.contains_key(c) {
            self.root_vps[c].0
        } else {
            Map::empty()
        }
    }

    /// The activity of the root's VP on CPU `c` at boot: that recorded (`root_vps`), or waiting
    /// for a SIPI on a CPU whose root vCPU boot didn't initialize, which never starts.
    pub open spec fn root_activity(self, c: CpuId) -> Activity {
        if self.root_vps.contains_key(c) {
            self.root_vps[c].1
        } else {
            Activity::WaitForSipi
        }
    }

    /// The platform that boot found and set up. SMT is as the record says (`smt`), and so is
    /// whether it runs stage B partitions (`apic`). The CPUs that run children are those that run
    /// guests and can. The backend is the MSR policy's vendor's, the root's intercepts are
    /// hv-partition's description of its policies (`root::proofs::intercepts`) on a platform whose
    /// PM1 control registers are its only sleep registers, and the fast paths are those that hv has
    /// at the TSC's frequency. hv stops at start where the FADT names a sleep register that it can't
    /// police, and assumes that the platform has no other (docs/threat-model.md).
    pub open spec fn platform(self) -> Platform {
        Platform {
            locked: self.locked,
            smt: self.smt,
            cores: self.cores,
            guest_cpus: self.guest_cpus,
            tsc_frequency: self.tsc_hz as nat,
            partition_cap: self.cap,
            enterable: self.enterable,
            child_cpus: self.guest_cpus.intersect(self.runs_children),
            backend: backend(self.msrs.vendor),
            root_intercepts: intercepts(
                self.io,
                self.pm1s,
                true,
                self.smi_cmd,
                self.s4bios_req,
                self.iommus,
                self.msrs,
            ),
            ecam: frame_of(self.ecam),
            ones: frame_of(self.ones),
            fast_paths: fast_paths_at(self.tsc_hz as nat),
            apic: self.apic,
        }
    }

    /// The state that boot leaves: the frame table; the root alone, finalized, with the default
    /// properties, its space on the platform, and its VP on each CPU, running there, with the
    /// registers and activity that boot left it (`root_vps`); its identity domain, which every
    /// device uses; each CPU idle; the shootdown port's generations; and the platform. What
    /// hv-spec's initial states leave free, the root's policies and hypercall page among them,
    /// the record leaves empty: `Partitions::new`'s refinement holds whatever it is.
    pub open spec fn state(self) -> State {
        let platform = self.platform();
        let root = Partition {
            phase: Phase::Finalized,
            props: default_props(),
            policy: Policy { msrs: Set::empty() },
            hypercall_policy: Set::empty(),
            hypercall_page: HypercallPage { guest_os_id: 0, msr: 0, reference_tsc: 0 },
            stale: Set::empty(),
            flushes: Map::empty(),
            aspace: root_space(self.frames, platform),
            large: Set::empty(),
            vps: Map::new(
                self.cpus(),
                |c: CpuId| root_vp(c, self.root_regs(c), self.root_activity(c)),
            ),
            ept_gen: self.root_gen,
            apic: false,
        };
        State {
            frames: self.frames,
            partitions: map![ROOT => root],
            domains:
                map![ROOT_DOMAIN => Domain { owner: ROOT, map: root_domain(self.frames, platform) }],
            devices: Map::new(self.devices, |d: DeviceId| ROOT_DOMAIN),
            routes: Set::empty(),
            cpus: Map::new(self.cpus(), |c: CpuId| idle()),
            iotlb: Set::empty(),
            last_gen: self.last,
            platform,
        }
    }

    /// What the record's state has of boot's parameters, those that `Partitions::new`'s refinement
    /// takes (`boot_params`, which `new`'s contract states): the record's frames, cap,
    /// generations, CPUs, stage, enterable states, frame of all ones, ECAM frame, and hidden
    /// functions, and the fast paths at its TSC's frequency.
    pub open spec fn starts(self, s: State) -> bool {
        boot_params(
            s,
            self.frames,
            self.cap,
            self.last,
            self.root_gen,
            self.ids.len(),
            self.tsc_hz as nat,
            self.apic,
            self.enterable,
            self.ones,
            self.ecam,
            self.io.hidden@,
        )
    }

    /// What boot's checks establish, each from where it comes:
    /// - every frame is hv's, the root's, or reserved: hv-mm's `FrameTable::from_platform`;
    /// - the frame of all ones and the hidden functions' ECAM pages are as hv-spec's initial
    ///   states have them (`ones_ok`), the cap is within hv-mm's limit, and the root's generation
    ///   is at most the last: `Partitions::new`, which refuses otherwise, and its premises;
    /// - the host bridge's lock bits are closed: hv's lock check, unless the development-only
    ///   override waives it, which leaves the record unlocked;
    /// - the CPUs are the bootstrap processor's, then those that would run root vCPUs with SMT
    ///   off, then the others, each once, with SMT on or off: hv-smp's `topology::list`;
    /// - the CPUs that run guests run root vCPUs by hv-smp's role rule, with SMT as the record says
    ///   (`topology::spec::runs_root_smt`): hv's CPU roles and `sipi::root_cpus`;
    /// - the root's port policy has every PM1 control register that hv takes from the FADT
    ///   (`pm1s`), each with SLP_EN's byte, polices the FADT's SMI command port against its S4BIOS
    ///   request, and hides the IOMMUs that are PCI functions: hv-acpi's `sleep::controls::find`,
    ///   `root::io_policy` and the IOMMUs' discovery.
    pub open spec fn checked(self) -> bool {
        &&& booting(self.frames)
        &&& ones_ok(self.frames, self.ones, self.ecam, self.io.hidden@)
        &&& 1 <= self.cap <= PARTITIONS as nat
        &&& self.root_gen <= self.last
        &&& self.locked
        &&& listed(self.ids, self.bsp, self.thread_bits)
        &&& forall|c: CpuId| #[trigger]
            self.guest_cpus.contains(c) ==> c < self.ids.len() && runs_root_smt(
                self.ids[c as int],
                self.bsp,
                self.thread_bits,
                self.smt,
            )
        &&& self.io.pm1a matches Some(b) ==> b.len >= 2
        &&& self.io.pm1b matches Some(b) ==> b.len >= 2
        &&& polices(self.io, self.pm1s)
        &&& self.smi_cmd != 0 ==> (self.io.smi matches Some(s) && s.port as nat == self.smi_cmd
            && s.s4bios as nat == self.s4bios_req)
        &&& forall|k: int|
            #![trigger self.iommus[k]]
            0 <= k < self.iommus.len() ==> hidden(self.io).contains(self.iommus[k])
    }

    /// What the record rests on that no check establishes: `cores` maps each CPU that hv runs on
    /// to its physical core, and threads of one core have x2APIC IDs that agree above the bits
    /// that number a core's threads, where CPUID gives them (SDM Vol. 3A §11.9; AMD's APM Vol. 3,
    /// §E.3.8, defines CPUID leaf 0x0B's shift alike).
    pub open spec fn topology(self) -> bool {
        &&& self.cores.dom() == self.cpus()
        &&& forall|c: CpuId, d: CpuId|
            #![trigger self.cores[c], self.cores[d]]
            self.cores.contains_key(c) && self.cores.contains_key(d) && self.cores[c]
                == self.cores[d] ==> may_share_core(
                self.ids[c as int],
                self.ids[d as int],
                self.thread_bits,
            )
    }
}

} // verus!
