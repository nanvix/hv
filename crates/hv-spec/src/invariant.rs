// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The global invariant: the well-formedness of every reachable state.
use vstd::prelude::*;

use crate::hypercall::partition::handleable_msrs;
use crate::intercepts::confines;
use crate::prim::*;
use crate::state::*;

pub mod pic;

verus! {

/// The global invariant. Its first conjunct is the boot preconditions that this state records:
/// the lock bits and SMT, which hv checks or establishes before it starts the root, and which no
/// step changes. hv's other boot checks, such as the IOMMUs' drain support and RWBF = 0, are
/// about the hardware, so hv-hwspec's models state them. The invariant holds in every initial
/// state, and every step preserves it (`system::proofs`).
pub open spec fn inv(s: State) -> bool {
    &&& inv_platform(s)
    &&& inv_root(s)
    &&& inv_stages(s)
    &&& inv_frames(s)
    &&& inv_children(s)
    &&& inv_policies(s)
    &&& inv_domains(s)
    &&& inv_vps(s)
    &&& inv_interrupts(s)
    &&& inv_pic(s)
    &&& inv_tlbs(s)
}

/// The platform (§4.2, docs/threat-model.md): the chipset's decode and the IOMMUs' register
/// windows are fixed, by the lock bits and IA_UNTRUSTED, since hv refuses to start otherwise, and
/// unless SMT was enabled explicitly, no two CPUs that run guests are threads of the same core
/// (`threads`). The TSC's frequency fits in 64 bits, and the partition cap is between 1, for the
/// root, and hv-mm's limit of 16,384.
/// The root's intercepts confine it (T3), and a platform where hv hides PCI functions has the ECAM
/// window through which it hides their pages, and the frame of all ones that the root reads there,
/// so that its PCI scan finds no device at them rather than a fault (`root_space`). The fast paths
/// that hv has are among hv-abi's, so discovery's fast-path leaf sets no other bit, and hv has
/// reference time, fast path 4, only where the TSC runs faster than 10 MHz, so that the reference
/// TSC page's scale fits in 64 bits (`exit::time::proofs::lemma_scale_fits`). No step changes the
/// platform, so these hold from boot on.
pub open spec fn inv_platform(s: State) -> bool {
    &&& s.platform.locked
    &&& s.platform.cores.dom() == s.cpus.dom()
    &&& threads(s.platform)
    &&& s.platform.tsc_frequency < 0x1_0000_0000_0000_0000
    &&& 1 <= s.platform.partition_cap <= 16384
    &&& confines(s.platform.root_intercepts, s.platform.backend)
    &&& s.platform.root_intercepts.hidden.len() > 0 ==> s.platform.ecam is Some
        && s.platform.ones is Some
    &&& s.platform.fast_paths < vstd::arithmetic::power2::pow2(crate::hypercall::fast_path::count())
    &&& crate::hypercall::fast_path::has(s.platform, 4) ==> 10_000_000 < s.platform.tsc_frequency
}

/// The CPUs that run guests (`Platform::guest_cpus`) include those that run children, and unless
/// SMT was enabled explicitly, no two of them are threads of the same core. The siblings that hv
/// parks share their cores, but they run no guest. It's opaque, since no proof of a step needs
/// it: no step changes the platform.
#[verifier::opaque]
pub open spec fn threads(p: Platform) -> bool {
    &&& p.child_cpus.subset_of(p.guest_cpus)
    &&& !p.smt ==> forall|c1: CpuId, c2: CpuId|
        #![trigger p.cores[c1], p.cores[c2]]
        p.guest_cpus.contains(c1) && p.guest_cpus.contains(c2) && p.cores.contains_key(c1)
            && p.cores.contains_key(c2) && p.cores[c1] == p.cores[c2] ==> c1 == c2
}

/// The root exists, is finalized, and is stage A: hv keeps no APIC of the root's, whose APICs are
/// its CPUs' (`Partition::apic`). Its address space is the identity map, with all rights,
/// over the frames it may access, but the frame of all ones, which a reserved frame holds, and
/// which it maps read-only at the ECAM pages of the PCI functions that hv hides, whose own frames
/// are hv's (`root_space`). It has one VP per CPU, bound to that CPU (§4.2).
pub open spec fn inv_root(s: State) -> bool {
    &&& s.partitions.contains_key(ROOT)
    &&& s.partitions[ROOT].phase is Finalized
    &&& !s.partitions[ROOT].apic
    &&& s.aspace(ROOT) == root_space(s.frames, s.platform)
    &&& s.platform.ones matches Some(o) ==> s.frames.contains_key(o) && s.frames[o] is Reserved
    &&& forall|f: Frame| #[trigger]
        hidden_pages(s.platform).contains(f) ==> s.frames.contains_key(f) && s.frames[f] is Hv
    &&& s.partitions[ROOT].vps.dom() == s.cpus.dom()
    &&& forall|c: CpuId| #[trigger]
        s.cpus.contains_key(c) ==> s.partitions[ROOT].vps[c].run == (RunState::Running { cpu: c })
}

/// A partition is stage B, with its APICs kept by hv, only on a platform that runs stage B
/// partitions: CreatePartition gives a child the flag only then, the root never has it
/// (`inv_root`), and no step changes a partition's flag.
pub open spec fn inv_stages(s: State) -> bool {
    forall|p: PartitionId|
        #![trigger s.partitions[p].apic]
        s.partitions.contains_key(p) && s.partitions[p].apic ==> s.platform.apic
}

/// A shared frame is mapped by its child, and a pool frame holds metadata only of a live
/// partition (§4.5). Run pages are root-owned RAM, never shared or deposited, so hv writes exit
/// messages only to the root.
pub open spec fn inv_frames(s: State) -> bool {
    &&& forall|f: Frame| #[trigger]
        s.frames.contains_key(f) ==> match s.frames[f] {
            FrameState::Shared { child } => s.is_child(child) && s.cpu_reaches(child, f),
            FrameState::HvPool { user: Some(p) } => s.partitions.contains_key(p),
            _ => true,
        }
    &&& forall|v: VpRef, f: Frame|
        s.has_vp(v) && #[trigger] s.vp(v).run_page.contains(f) ==> s.frames.contains_key(f)
            && s.frames[f] is Root
}

/// A child translates only to frames shared with it, with valid rights, and never two of its
/// guest frames to the same host frame (§4.5). Each of its large pages maps a whole aligned
/// 2 MiB range.
pub open spec fn inv_children(s: State) -> bool {
    &&& forall|p: PartitionId, g: Gfn|
        #![trigger s.aspace(p)[g]]
        s.is_child(p) && s.aspace(p).contains_key(g) ==> {
            &&& s.frames.contains_key(s.aspace(p)[g].frame)
            &&& s.frames[s.aspace(p)[g].frame] == (FrameState::Shared { child: p })
            &&& s.aspace(p)[g].perms.wf()
        }
    &&& forall|p: PartitionId, g1: Gfn, g2: Gfn|
        #![trigger s.aspace(p)[g1], s.aspace(p)[g2]]
        {
            &&& s.is_child(p)
            &&& s.aspace(p).contains_key(g1)
            &&& s.aspace(p).contains_key(g2)
            &&& s.aspace(p)[g1].frame == s.aspace(p)[g2].frame
        } ==> g1 == g2
    &&& forall|p: PartitionId, b: Gfn|
        #![trigger s.partitions[p].large.contains(b)]
        s.is_child(p) && s.partitions[p].large.contains(b) ==> large_mapped(s.aspace(p), b)
}

/// The aligned 2 MiB range from guest frame `b` is one large page in address space `a`: its
/// guest frames all translate, with the same rights, to the contiguous frames from an aligned
/// one. It's opaque, so that proofs about other parts of the state carry it over unexamined.
#[verifier::opaque]
pub open spec fn large_mapped(a: Map<Gfn, Mapping>, b: Gfn) -> bool {
    &&& b % LARGE_PAGE_FRAMES == 0
    &&& a.contains_key(b)
    &&& a[b].frame % LARGE_PAGE_FRAMES == 0
    &&& forall|g: Gfn|
        #![trigger a.contains_key(g)]
        b <= g < b + LARGE_PAGE_FRAMES ==> {
            &&& a.contains_key(g)
            &&& a[g].frame == a[b].frame + (g - b)
            &&& a[g].perms == a[b].perms
        }
}

/// A child's MSR policy holds only MSRs that hv can handle: a new child's default policy does,
/// SetMsrPolicy refuses others, and no other step writes a policy.
pub open spec fn inv_policies(s: State) -> bool {
    forall|p: PartitionId|
        #![trigger s.partitions[p].policy.msrs]
        s.is_child(p) ==> handleable(s.partitions[p].policy.msrs)
}

/// hv can handle every MSR in `msrs` for a child. It's opaque, so that proofs about other parts of
/// the state carry it over unexamined.
#[verifier::opaque]
pub open spec fn handleable(msrs: Set<nat>) -> bool {
    msrs.subset_of(handleable_msrs())
}

/// Device domains belong to live partitions and translate only what their owner's address
/// space translates, with no more rights. The root's identity domain is the identity map, with
/// DMA rights, over the frames the root may access, but the frame of all ones (`root_domain`):
/// its devices reach what its CPUs reach, child memory included, since children trust the root.
/// Every device uses a live domain (§4.2).
pub open spec fn inv_domains(s: State) -> bool {
    &&& s.domains.contains_key(ROOT_DOMAIN)
    &&& s.domains[ROOT_DOMAIN].owner == ROOT
    &&& s.domains[ROOT_DOMAIN].map == root_domain(s.frames, s.platform)
    &&& forall|d: DomainId| #[trigger]
        s.domains.contains_key(d) ==> s.partitions.contains_key(s.domains[d].owner)
    &&& forall|d: DomainId, g: Gfn|
        #![trigger s.domains[d].map.contains_key(g)]
        #![trigger s.domains[d].map[g]]
        s.domains.contains_key(d) && s.domains[d].map.contains_key(g) ==> {
            let a = s.aspace(s.domains[d].owner);
            &&& a.contains_key(g)
            &&& a[g].frame == s.domains[d].map[g].frame
            &&& s.domains[d].map[g].perms.within(a[g].perms)
        }
    &&& forall|dev: DeviceId| #[trigger]
        s.devices.contains_key(dev) ==> s.domains.contains_key(s.devices[dev])
}

/// Run ownership (§4.4): a CPU runs a child VP exactly when that VP is running on it, and only
/// VPs of finalized children run.
pub open spec fn inv_vps(s: State) -> bool {
    &&& forall|c: CpuId| #[trigger]
        s.cpus.contains_key(c) && s.cpus[c].mode is Child ==> {
            let v = s.cpus[c].mode->vp;
            &&& s.is_child(v.partition)
            &&& s.partitions[v.partition].phase is Finalized
            &&& s.has_vp(v)
            &&& s.vp(v).run == (RunState::Running { cpu: c })
        }
    &&& forall|v: VpRef|
        #![trigger s.vp(v)]
        s.has_vp(v) && v.partition != ROOT && s.vp(v).run is Running ==> {
            let c = s.vp(v).run->cpu;
            &&& s.cpus.contains_key(c)
            &&& s.cpus[c].mode is Child
            &&& s.cpus[c].mode->vp == v
        }
}

/// Interrupts (T5): a route targets a VP of the partition that owns its device, and every
/// pending interrupt has a permitted source.
pub open spec fn inv_interrupts(s: State) -> bool {
    &&& forall|r: IrqRoute| #[trigger]
        s.routes.contains(r) ==> {
            &&& s.devices.contains_key(r.device)
            &&& s.has_vp(r.target)
            &&& s.device_owner(r.device) == r.target.partition
        }
    &&& forall|v: VpRef, e: Event|
        s.has_vp(v) && #[trigger] s.vp(v).events.contains(e) ==> s.permitted_source(v, e.source)
}

/// The VMM's PIC events (T5): every VP holds at most one, with an external interrupt's vector, from
/// 16 to 255 (`pic_one`), so that its vector stands for it alone (hv-virt's
/// `event::spec::pic_alone`). DispatchVp makes the run page's vector a stage B VP's only one
/// (`hypercall::vp::input_events`), an `Untake` puts one back only as the VP's only one
/// (`exit::untake`), and no other step adds one.
pub open spec fn inv_pic(s: State) -> bool {
    pics_alone(s.partitions)
}

/// Every VP of `partitions` holds at most one PIC event (`pic_one`). It's opaque, so that proofs
/// about other parts of the state carry it over unexamined (`pic::lemma_pic_kept`).
#[verifier::opaque]
pub open spec fn pics_alone(partitions: Map<PartitionId, Partition>) -> bool {
    forall|p: PartitionId, i: VpIndex|
        #![trigger partitions[p].vps[i]]
        partitions.contains_key(p) && partitions[p].vps.contains_key(i) ==> pic_one(
            partitions[p].vps[i].events,
        )
}

/// Invalidation (§4.5): no partition has, and no CPU has flushed, a generation newer than the
/// last one issued. CPUs cache translations only of live partitions, so an identifier that no
/// partition holds names no cached translation (T4's reuse rule). A CPU holds a stale translation
/// of a partition only while it doesn't run that partition and its flushed generation is behind,
/// and the IOTLBs hold only current translations.
pub open spec fn inv_tlbs(s: State) -> bool {
    &&& forall|p: PartitionId| #[trigger]
        s.partitions.contains_key(p) ==> s.partitions[p].ept_gen <= s.last_gen
    &&& forall|c: CpuId, p: PartitionId|
        s.cpus.contains_key(c) ==> #[trigger] s.cpus[c].flushed_gen(p) <= s.last_gen
    &&& forall|c: CpuId, e: TlbEntry|
        s.cpus.contains_key(c) && #[trigger] s.cpus[c].tlb.contains(e)
            ==> s.partitions.contains_key(e.partition)
    &&& forall|c: CpuId, e: TlbEntry|
        s.cpus.contains_key(c) && #[trigger] s.cpus[c].tlb.contains(e) && !s.tlb_current(e) ==> {
            &&& s.running(c).partition != e.partition
            &&& s.partitions.contains_key(e.partition) ==> s.cpus[c].flushed_gen(e.partition)
                < s.partitions[e.partition].ept_gen
        }
    &&& forall|e: IotlbEntry| #[trigger] s.iotlb.contains(e) ==> s.iotlb_current(e)
}

} // verus!
