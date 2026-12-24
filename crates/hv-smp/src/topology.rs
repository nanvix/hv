// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which CPUs run root vCPUs while SMT is off, hv's default (docs/architecture/boot.md). A CPU's
//! x2APIC ID numbers its hardware thread within its core in its low bits, as many as CPUID leaf
//! 0x0B's SMT level gives, and its core in the bits above (SDM Vol. 3A §11.9). The bootstrap
//! processor runs a root vCPU, and so does the first thread of every other core. So each core runs
//! at most one root vCPU, and the other threads stay parked in hv.
//!
//! Where CPUID doesn't give the SMT level, gives it fewer bits than its threads take, or gives it
//! differently in its other topology leaves, which threads share a core is unknown, which isn't the
//! same as no SMT ([`thread_bits_from_cpuid`]). Then only the bootstrap processor runs a root vCPU,
//! and every other CPU stays parked: the rule fails closed, and hv logs why ([`UnknownTopology`]).
//!
//! With SMT on, which takes `hv.toml`'s explicit opt-in and the SMT level that CPUID gives
//! ([`smt_on`]), every CPU runs a root vCPU ([`runs_root_smt`]).
//!
//! hv runs on the bootstrap processor and the MADT's enabled processors: those that run root vCPUs
//! with SMT off first, then the other threads, parked or, with SMT on, running root vCPUs too
//! ([`list`]). It refuses to start where there are more than it has room for ([`More`]).

use core::fmt;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU, where the bootstrap processor's ID is
/// `bsp` and the low `thread_bits` bits of an ID number a core's threads. If it does, no other
/// thread of its core does.
pub fn runs_root(id: u32, bsp: u32, thread_bits: u32) -> (root: bool)
    requires
        thread_bits < 32,
    ensures
        root == spec::runs_root(id, bsp, thread_bits),
        root ==> forall|other: u32|
            #![trigger spec::runs_root(other, bsp, thread_bits)]
            spec::runs_root(other, bsp, thread_bits) && spec::core(other, thread_bits)
                == spec::core(id, thread_bits) ==> other == id,
{
    let core = id >> thread_bits;
    id == bsp || (core << thread_bits == id && core != bsp >> thread_bits)
}

/// The first level, subleaf 0, of one of CPUID's topology leaves: its EAX, EBX, and ECX.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    pub eax: u32,
    pub ebx: u32,
    pub ecx: u32,
}

/// CPUID's topology leaves, 0x0B, 0x1F (SDM Vol. 2A, CPUID), and AMD's 0x8000_0026 (APM Vol. 3,
/// §E.4), with the maximum basic and extended leaves, above which a leaf's registers don't count:
/// they hold another leaf's values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leaves {
    pub max_basic: u32,
    pub max_extended: u32,
    pub leaf_0b: Level,
    pub leaf_1f: Level,
    pub leaf_8000_0026: Level,
}

impl Level {
    /// The thread bits that the level gives, as `spec::level_bits` says: its shift, EAX[4:0], where
    /// it's the SMT level (ECX[15:8] is 1; AMD's leaf calls it the core level) and the shift
    /// numbers the threads that the level counts in a core, EBX[15:0]. Some processors with SMT
    /// count two threads at a shift of 0, which Linux corrects (`parse_topology_leaf`).
    fn bits(self) -> (bits: Option<u32>)
        ensures
            bits == spec::level_bits(self),
            bits matches Some(b) ==> b < 32,
    {
        let (bits, threads) = (self.eax & 0x1f, self.ebx & 0xffff);
        proof {
            proofs::lemma_shift_field(self.eax);
        }
        if (self.ecx >> 8) & 0xff == 1 && threads != 0 && threads <= 1u32 << bits {
            Some(bits)
        } else {
            None
        }
    }

    /// Whether the level's leaf leaves the thread bits at `bits`, as `spec::agrees` says.
    fn agrees(self, bits: u32) -> (r: bool)
        ensures
            r == spec::agrees(self, bits),
    {
        let empty = self.ebx & 0xffff == 0 && (self.ecx >> 8) & 0xff == 0;
        empty || match self.bits() {
            Some(b) => b == bits,
            None => false,
        }
    }

    /// Whether it's the SMT level and counts a core's threads, whether its shift numbers them or
    /// not, as `spec::is_smt` says.
    fn is_smt(self) -> (r: bool)
        ensures
            r == spec::is_smt(self),
    {
        (self.ecx >> 8) & 0xff == 1 && self.ebx & 0xffff != 0
    }
}

impl Leaves {
    /// Why the leaves give no thread bits, where they give none, as `spec::unknown_topology` says.
    fn unknown(&self) -> (why: UnknownTopology)
        ensures
            why == spec::unknown_topology(*self),
    {
        let (basic, extended) = (self.max_basic, self.max_extended);
        if (basic >= 0xb && self.leaf_0b.is_smt()) || (basic >= 0x1f && self.leaf_1f.is_smt()) || (
        extended >= 0x8000_0026 && self.leaf_8000_0026.is_smt()) {
            UnknownTopology::Contradiction
        } else {
            UnknownTopology::NoSmtLevel
        }
    }
}

/// The low x2APIC ID bits that number a core's threads, if CPUID gives them, or why it doesn't:
/// leaf 0x0B must give them, and each of the other topology leaves must give the same bits or be
/// empty.
///
/// The root's kernel, Linux, goes by the first leaf that it finds valid: 0x1F, then 0x8000_0026,
/// then 0x0B (`cpu_parse_topology_ext`). If two gave different bits, hv and the root would count a
/// core's threads differently, and with SMT on, the root could take siblings for cores of their
/// own, whose VMMs then need no cookies. A leaf that has a level type but counts no threads isn't
/// empty, since the root's view of it gets a count by that type (hv-partition's `root::cpuid`). The
/// rule takes each leaf to list the SMT level once, first, as the manuals do, and every CPU to have
/// the bootstrap processor's bits, as docs/composition.md's `Boot::topology` does.
pub fn thread_bits_from_cpuid(c: &Leaves) -> (thread_bits: Result<u32, UnknownTopology>)
    ensures
        thread_bits.ok() == spec::thread_bits_from_cpuid(*c),
        thread_bits matches Ok(bits) ==> bits < 32,
        thread_bits matches Err(why) ==> why == spec::unknown_topology(*c),
{
    match c.leaf_0b.bits() {
        Some(bits) if c.max_basic >= 0xb && (c.max_basic < 0x1f || c.leaf_1f.agrees(bits)) && (
        c.max_extended < 0x8000_0026 || c.leaf_8000_0026.agrees(bits)) => Ok(bits),
        _ => Err(c.unknown()),
    }
}

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU, where the bootstrap processor's ID is
/// `bsp` and `thread_bits` are [`thread_bits_from_cpuid`]'s, if CPUID gives them: [`runs_root`]'s
/// rule, or, without them, only the bootstrap processor. Either way, no two CPUs that may be
/// threads of one core both run one.
pub fn runs_root_with(id: u32, bsp: u32, thread_bits: Option<u32>) -> (root: bool)
    requires
        thread_bits matches Some(bits) ==> bits < 32,
    ensures
        root == spec::runs_root_with(id, bsp, thread_bits),
        root ==> forall|other: u32|
            #![trigger spec::runs_root_with(other, bsp, thread_bits)]
            spec::runs_root_with(other, bsp, thread_bits) && spec::may_share_core(
                other,
                id,
                thread_bits,
            ) ==> other == id,
{
    match thread_bits {
        Some(bits) => runs_root(id, bsp, bits),
        None => id == bsp,
    }
}

/// Whether the CPU whose x2APIC ID is `id` runs a root vCPU, where the bootstrap processor's ID is
/// `bsp`, `thread_bits` are [`thread_bits_from_cpuid`]'s, if CPUID gives them, and `smt` says
/// whether SMT is on: with SMT off, [`runs_root_with`]'s rule, so no two CPUs that may be threads
/// of one core both run one; with SMT on, every CPU.
pub fn runs_root_smt(id: u32, bsp: u32, thread_bits: Option<u32>, smt: bool) -> (root: bool)
    requires
        thread_bits matches Some(bits) ==> bits < 32,
    ensures
        root == spec::runs_root_smt(id, bsp, thread_bits, smt),
        root && !smt ==> forall|other: u32|
            #![trigger spec::runs_root_smt(other, bsp, thread_bits, smt)]
            spec::runs_root_smt(other, bsp, thread_bits, smt) && spec::may_share_core(
                other,
                id,
                thread_bits,
            ) ==> other == id,
{
    smt || runs_root_with(id, bsp, thread_bits)
}

/// Whether SMT is on, where `hv.toml`'s `smt` asks for it (`setting`) and `thread_bits` are
/// [`thread_bits_from_cpuid`]'s, if CPUID gives them: only with both. Without the bits, which
/// threads share a core is unknown to hv, and to the root's kernel, which reads the same CPUID, so
/// the root's core scheduling couldn't keep a core's threads apart: SMT stays off, and the rule
/// fails closed, as [`runs_root_with`]'s does.
pub fn smt_on(setting: bool, thread_bits: Option<u32>) -> (on: bool)
    ensures
        on == (setting && thread_bits is Some),
{
    setting && thread_bits.is_some()
}

/// The x2APIC ID of the processor whose CPUID gives these registers (SDM Vol. 2A, CPUID): leaf
/// 0x0B's EDX, `edx`, where the leaf exists by the maximum leaf `max_leaf` (leaf 0's EAX) and its
/// first level is valid (leaf 0x0B's `ebx`, whose bits 15:0 aren't 0), else the 8-bit initial APIC
/// ID in bits 31:24 of leaf 1's EBX, `leaf_1_ebx`.
pub fn apic_id_from_cpuid(max_leaf: u32, ebx: u32, edx: u32, leaf_1_ebx: u32) -> (id: u32)
    ensures
        id == spec::apic_id_from_cpuid(max_leaf, ebx, edx, leaf_1_ebx),
{
    if max_leaf >= 0xb && ebx & 0xffff != 0 {
        edx
    } else {
        leaf_1_ebx >> 24
    }
}

/// The most CPUs that hv runs on, which [`list`] has room for. hv refuses to start where the
/// firmware lists more processors ([`More`]).
pub const MAX_CPUS: usize = 64;

/// Lists in `cpus` the CPUs that hv runs on, by x2APIC ID: the bootstrap processor's, `bsp`, then
/// those of `processors`, the MADT's enabled processors in its order, that run root vCPUs
/// ([`runs_root_with`]), then the others, each ID once and as many in all as `cpus` holds. Returns
/// how many it listed, and how many more processors there were, each ID counted once.
pub fn list(processors: &[u32], bsp: u32, thread_bits: Option<u32>, cpus: &mut [u32]) -> (r: (
    usize,
    usize,
))
    requires
        old(cpus).len() >= 1,
        processors.len() <= usize::MAX / 2,
        thread_bits matches Some(bits) ==> bits < 32,
    ensures
        final(cpus).len() == old(cpus).len(),
        1 <= r.0 <= final(cpus).len(),
        (final(cpus)@.take(r.0 as int), r.1 as nat) == spec::listing(
            processors@,
            bsp,
            thread_bits,
            old(cpus).len() as nat,
        ),
        spec::listed(final(cpus)@.take(r.0 as int), bsp, thread_bits),
{
    proof {
        proofs::lemma_listing(processors@, bsp, thread_bits, cpus.len() as nat);
    }
    cpus[0] = bsp;
    assert(cpus@.take(1) =~= seq![bsp]);
    let (count, more) = pass(processors, true, bsp, thread_bits, cpus, 1, 0);
    pass(processors, false, bsp, thread_bits, cpus, count, more)
}

/// One of [`list`]'s passes over `processors`, for the CPUs whose role is `root`, from the first
/// `count` CPUs of `cpus` and `more` processors past them.
fn pass(
    processors: &[u32],
    root: bool,
    bsp: u32,
    thread_bits: Option<u32>,
    cpus: &mut [u32],
    count: usize,
    more: usize,
) -> (r: (usize, usize))
    requires
        1 <= count <= old(cpus).len(),
        more + processors.len() <= usize::MAX,
        thread_bits matches Some(bits) ==> bits < 32,
    ensures
        final(cpus).len() == old(cpus).len(),
        1 <= r.0 <= final(cpus).len(),
        r.1 <= more + processors.len(),
        (final(cpus)@.take(r.0 as int), r.1 as nat) == spec::pass(
            processors@,
            root,
            bsp,
            thread_bits,
            old(cpus).len() as nat,
            (old(cpus)@.take(count as int), more as nat),
        ),
{
    let ghost start = (cpus@.take(count as int), more as nat);
    let ghost cap = cpus.len() as nat;
    let ghost first = more;
    let mut count = count;
    let mut more = more;
    let mut j = 0;
    while j < processors.len()
        invariant
            j <= processors.len(),
            1 <= count <= cpus.len(),
            cpus.len() == cap,
            more <= first + j,
            first + processors.len() <= usize::MAX,
            thread_bits matches Some(bits) ==> bits < 32,
            (cpus@.take(count as int), more as nat) == spec::pass(
                processors@.take(j as int),
                root,
                bsp,
                thread_bits,
                cap,
                start,
            ),
        decreases processors.len() - j,
    {
        let id = processors[j];
        assert(processors@.take(j + 1).drop_last() =~= processors@.take(j as int));
        if runs_root_with(id, bsp, thread_bits) == root && !holds(cpus, count, id) {
            if count < cpus.len() {
                let ghost before = cpus@;
                cpus[count] = id;
                assert(cpus@.take(count + 1) =~= before.take(count as int).push(id));
                count += 1;
            } else if !holds(processors, j, id) {
                more += 1;
            }
        }
        j += 1;
    }
    assert(processors@.take(j as int) =~= processors@);
    (count, more)
}

/// Whether the first `n` IDs of `ids` include `id`.
fn holds(ids: &[u32], n: usize, id: u32) -> (r: bool)
    requires
        n <= ids.len(),
    ensures
        r == ids@.take(n as int).contains(id),
{
    let mut i = 0;
    while i < n
        invariant
            i <= n <= ids.len(),
            forall|k: int| 0 <= k < i ==> ids@[k] != id,
        decreases n - i,
    {
        if ids[i] == id {
            assert(ids@.take(n as int)[i as int] == id);
            return true;
        }
        i += 1;
    }
    assert(forall|k: int| 0 <= k < n ==> ids@.take(n as int)[k] != id);
    false
}

/// Why CPUID doesn't give the bits that number a core's threads, so that only the bootstrap
/// processor runs a root vCPU ([`thread_bits_from_cpuid`]). The two point at different faults.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnknownTopology {
    /// None of the topology leaves gives the SMT level.
    NoSmtLevel,
    /// A leaf gives the SMT level, but CPUID contradicts itself on it: the shift is too small for
    /// the threads that the level counts, leaf 0x0B doesn't give the level and another leaf does,
    /// or another leaf isn't empty and doesn't give leaf 0x0B's bits.
    Contradiction,
}

/// The line that hv logs, which the bare-metal probe's predictions must match. Verus has no model
/// of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for UnknownTopology {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let why = match self {
            UnknownTopology::NoSmtLevel => "doesn't give the SMT level",
            UnknownTopology::Contradiction => "contradicts itself on the SMT level",
        };
        write!(f, "CPUID {why}: only the bootstrap processor runs a root vCPU")
    }
}

/// The MADT lists `more` processors past the `max` that hv runs on. hv refuses to start then: the
/// root could run code of its own on a processor outside hv (`crate::startup`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct More {
    pub more: usize,
    pub max: usize,
}

/// The line that hv logs, which the bare-metal probe's predictions must match. Verus has no model
/// of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for More {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "hv refuses to start: the firmware lists {} more processors than the {} that hv runs \
             on: switch SMT off in the firmware, or some cores",
            self.more,
            self.max
        )
    }
}

} // verus!
