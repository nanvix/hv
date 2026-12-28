// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's side of the EPT invalidation protocol (hv-shootdown, through hv-vp's verified `shootdown`;
//! docs/architecture/memory.md, "Unmap and TLB shootdown"): the protocol's shared parts, each
//! CPU's dispatcher, the kicks and purges, and the TLB.
//!
//! The partition table starts the protocol on every listed CPU and takes its generations
//! (`start`). Each CPU publishes the partition that it enters, and checks the partition's
//! generation, before every entry (`enter`). An unmap's wait kicks the CPUs that run the partition
//! with an NMI. A CPU in a guest exits to hv, and hv's NMI handler serves the protocol (`nmi`): it
//! refreshes the partition that the CPU publishes, so a CPU that waits in hv, for the partition
//! table's lock for example, acks too. A retirement's purge round flags each CPU and kicks it, and
//! the CPU purges its whole TLB when it serves the NMI. The CPU that waits serves itself rather
//! than kick itself. A CPU that wasn't online when the protocol started takes no part: it never
//! runs a partition, and whoever runs a purge round purges for it.
//!
//! Under VMX, a CPU's flush of a partition invalidates the context of the partition's nested root
//! alone, the root of the block that the CPU enters the partition with (`enter`), which its
//! dispatcher keeps; a purge invalidates every context. Under SVM, the CPU's flushes and purges ask
//! its processor for a flush of every guest ASID, which its next VMRUN takes with GIF clear
//! (`Tlb`): the CPU's ASID pool, which hv may be using when the NMI comes, is the processor's
//! alone.
//!
//! An NMI can interrupt the CPU's own use of its dispatcher, in `enter`, or its walk of the EPT of
//! the partition that it publishes (`withheld`). The CPU marks itself busy meanwhile, and an NMI
//! that finds it busy leaves its work to it: the CPU serves the protocol as soon as it's done. So a
//! walking CPU acks no unmap before its walk ends, and no table that the walk may reach goes back
//! to the pool meanwhile. This rests on how NMIs run: each one runs to completion between two of
//! the CPU's instructions, and NMIs don't nest. Both mark the CPU busy with a read-modify-write,
//! which reads the flag that the last one to use the dispatcher cleared, so that use ends before the
//! next one starts. The CPU's own read must find the flag clear, and hv stops otherwise: a nested
//! use would leave the CPU's own work behind it.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use hv_intrinsics::vmx::{InveptType, VmFail};
use hv_shootdown::cpu::{Dispatcher, Tlb};
use hv_shootdown::partition::{Kick, Purge};
use hv_virt::flush::{CheckSlot, Loan, Refreshed};
use hv_vp::shootdown::{self as protocol, Cpus, Shared, Table};
use vstd::prelude::{Ghost, Tracked};

use crate::log::error;
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::{smp, stop, svm};

/// The partition table's EPT generations.
pub type Generations = Table<'static, Kicks>;

/// A CPU's side of the protocol.
struct Local {
    /// The CPU's dispatcher, which only the CPU itself uses, or whoever purges for a CPU that takes
    /// no part.
    dispatcher: UnsafeCell<Option<Dispatcher>>,
    /// The CPU takes part: it was online when the protocol started.
    member: AtomicBool,
    /// The partition that the CPU publishes, plus 1, or 0 before it first enters one.
    published: AtomicU32,
    /// The CPU has entered a partition, so its TLB may cache the partition's translations.
    ran: AtomicBool,
    /// The CPU uses its dispatcher, or walks its partition's EPT, so an NMI leaves its work to it.
    busy: AtomicBool,
    /// An NMI found the CPU busy.
    deferred: AtomicBool,
    /// A retirement asked the CPU to purge its TLB.
    purge: AtomicBool,
}

// SAFETY: a CPU's dispatcher is used only by the CPU itself, which marks itself busy so that its
// NMIs don't use it meanwhile, or by the CPU that purges for a CPU that takes no part, which never
// uses it, under the partition table's lock.
unsafe impl Sync for Local {}

impl Local {
    const fn new() -> Self {
        Self {
            dispatcher: UnsafeCell::new(None),
            member: AtomicBool::new(false),
            published: AtomicU32::new(0),
            ran: AtomicBool::new(false),
            busy: AtomicBool::new(false),
            deferred: AtomicBool::new(false),
            purge: AtomicBool::new(false),
        }
    }
}

static LOCALS: [Local; MAX_CPUS] = [const { Local::new() }; MAX_CPUS];

/// The protocol's shared parts: written once (`claimed`), then `published`.
struct Global {
    claimed: AtomicBool,
    published: AtomicBool,
    shared: UnsafeCell<Option<Shared>>,
}

// SAFETY: only the call to `start` that claims the protocol writes its parts, before it publishes
// them, and `shared` reads them only once they're published.
unsafe impl Sync for Global {}

static GLOBAL: Global = Global {
    claimed: AtomicBool::new(false),
    published: AtomicBool::new(false),
    shared: UnsafeCell::new(None),
};

/// The protocol's shared parts, once it has started.
fn shared() -> Option<&'static Shared> {
    if GLOBAL.published.load(Ordering::Acquire) {
        // SAFETY: the parts never change once published.
        unsafe { (*GLOBAL.shared.get()).as_ref() }
    } else {
        None
    }
}

/// Starts the protocol on every listed CPU, with the partition identifiers below `ids`, and
/// returns the partition table's generations, with the root's live. The bootstrap processor calls
/// it once the APs are online and before any CPU runs a partition. Only the first call starts it.
pub fn start(ids: u16) -> Option<Generations> {
    if GLOBAL.claimed.swap(true, Ordering::AcqRel) {
        return None;
    }
    let cpus = percpu::cpus();
    let (parts, owned, dispatchers) = protocol::start(cpus.len(), ids);
    for (cpu, dispatcher) in cpus.iter().zip(dispatchers) {
        let local = &LOCALS[cpu.index as usize];
        // SAFETY: no CPU uses its dispatcher before the protocol is published, below.
        unsafe { *local.dispatcher.get() = Some(dispatcher) };
        let online = cpu.online.load(Ordering::Acquire);
        local.member.store(online, Ordering::Relaxed);
        if !online {
            error!(
                "shootdown: CPU {} wasn't online, and runs no partition",
                cpu.index
            );
        }
    }
    // SAFETY: only the call that claimed the protocol writes its parts, before it publishes them.
    unsafe { *GLOBAL.shared.get() = Some(parts) };
    GLOBAL.published.store(true, Ordering::Release);
    Some(Table::new(owned, shared()?, Kicks))
}

/// Whether `cpu` may run partitions: the protocol hasn't started, or the CPU takes part in it.
pub fn admits(cpu: &PerCpu) -> bool {
    shared().is_none() || LOCALS[cpu.index as usize].member.load(Ordering::Relaxed)
}

/// Publishes that this CPU enters partition `p` with a block whose nested root is `root`, and
/// makes what it caches of `p` current, as the protocol requires before every entry. The CPU's
/// dispatcher takes `root` as p's, the root whose translations its flushes of `p` drop
/// (`Dispatcher::adopt`): the caller hands the nested root of the very block that it enters next.
/// Returns the token of that check, for `root`, which the entry uses up (hv-virt's
/// `Processor::enter`), or none if `p` is closing, so the CPU must not enter it. The token borrows
/// `checks`, this CPU's slot for its checks, so the CPU publishes no other partition before the
/// entry. Without the protocol, before the partition table starts it, there's nothing to do.
pub fn enter<'a>(p: u16, root: u64, _checks: &'a mut CheckSlot) -> Option<Tracked<Refreshed<'a>>> {
    enter_with(p, Some(root))
}

/// `enter`, before a VMRUN that SVM's processor makes again by itself, of the block whose root the
/// run's `enter` handed the dispatcher, which keeps it. The token is for that root, and borrows the
/// CPU's slot on from the one that `enter` gave (`_loan`).
pub fn reenter<'b>(p: u16, _loan: &'b mut Loan<'_>) -> Option<Tracked<Refreshed<'b>>> {
    enter_with(p, None)
}

/// `enter`, with the dispatcher taking `root` as p's if there's one. Returns the check's token, which
/// verified code can't make (hv-virt's `Refreshed`): it's for the root that the dispatcher holds for
/// `p`, and comes only once the dispatcher found `p` open and what the CPU caches of it current, or
/// where the protocol hasn't started.
fn enter_with(p: u16, root: Option<u64>) -> Option<Tracked<Refreshed<'static>>> {
    let Some(shared) = shared() else {
        return Some(Tracked::assume_new());
    };
    let index = percpu::current().index as usize;
    let local = &LOCALS[index];
    if !local.member.load(Ordering::Relaxed) {
        stop::fatal(|| error!("shootdown: CPU {index} enters a partition, but takes no part"));
    }
    if local.busy.swap(true, Ordering::SeqCst) {
        stop::fatal(|| error!("shootdown: CPU {index} nests uses of its dispatcher"));
    }
    local.ran.store(true, Ordering::Relaxed);
    // SAFETY: this is the CPU's own dispatcher, and the CPU is busy.
    let dispatcher = unsafe { dispatcher(local) };
    if let Some(root) = root {
        dispatcher.adopt(p, root, &mut OwnTlb);
    }
    let (words, generation) = (shared.words(index), shared.generation(p));
    let published = u32::from(p) + 1;
    let entered = if local.published.load(Ordering::Relaxed) == published {
        dispatcher.refresh(words, p, generation, &mut OwnTlb)
    } else {
        local.published.store(published, Ordering::Relaxed);
        dispatcher.dispatch(words, p, generation, &mut OwnTlb)
    };
    settle(local, shared, index);
    entered.ok().map(|()| Tracked::assume_new())
}

/// Runs `walk`, a walk of the EPT of the partition that this CPU publishes that takes no lock,
/// while the CPU holds its side of the protocol back: an NMI meanwhile leaves its purge and
/// refresh to the CPU, which serves them as soon as the walk ends. So the CPU acks no unmap before
/// the walk ends, and an unmap's tables, which stay in the pool until every CPU that runs the
/// partition has acked, outlast the walk. Without the protocol, or on a CPU that takes no part,
/// which runs no partition, it only runs `walk`.
pub fn withheld<T>(walk: impl FnOnce() -> T) -> T {
    let Some(shared) = shared() else {
        return walk();
    };
    let index = percpu::current().index as usize;
    let local = &LOCALS[index];
    if !local.member.load(Ordering::Relaxed) {
        return walk();
    }
    if local.busy.swap(true, Ordering::SeqCst) {
        stop::fatal(|| error!("shootdown: CPU {index} nests uses of its dispatcher"));
    }
    let seen = walk();
    settle(local, shared, index);
    seen
}

/// Serves this CPU's side of the protocol after an NMI: it purges the TLB if a retirement asked,
/// and refreshes the partition that the CPU publishes, which acks an unmap's wait. If the CPU is
/// busy with its dispatcher, it leaves that to the CPU. hv's NMI handler calls it for every NMI.
pub fn nmi() {
    let Some(shared) = shared() else {
        return;
    };
    let index = percpu::current().index as usize;
    let local = &LOCALS[index];
    if !local.member.load(Ordering::Relaxed) {
        return;
    }
    if local.busy.swap(true, Ordering::SeqCst) {
        local.deferred.store(true, Ordering::SeqCst);
        return;
    }
    serve(local, shared, index);
    settle(local, shared, index);
}

/// Ends the CPU's busy spell, and serves what NMIs left to it meanwhile.
fn settle(local: &Local, shared: &Shared, index: usize) {
    loop {
        local.busy.store(false, Ordering::SeqCst);
        if !local.deferred.swap(false, Ordering::SeqCst) {
            return;
        }
        if local.busy.swap(true, Ordering::SeqCst) {
            stop::fatal(|| error!("shootdown: CPU {index} nests uses of its dispatcher"));
        }
        serve(local, shared, index);
    }
}

/// Purges the TLB if a retirement asked, then refreshes the partition that the CPU publishes. A
/// closing partition stays published: the CPU's run loop finds it closed before its next entry.
fn serve(local: &Local, shared: &Shared, index: usize) {
    // SAFETY: this is the CPU's own dispatcher, and the CPU is busy.
    let dispatcher = unsafe { dispatcher(local) };
    let words = shared.words(index);
    if local.purge.swap(false, Ordering::SeqCst) {
        dispatcher.purge(shared.shootdown(), words, &mut OwnTlb);
    }
    if let Some(p) = local.published.load(Ordering::Relaxed).checked_sub(1) {
        let p = p as u16;
        let _ = dispatcher.refresh(words, p, shared.generation(p), &mut OwnTlb);
    }
}

/// The dispatcher of the CPU whose part is `local`.
///
/// # Safety
///
/// The caller is that CPU, busy, or it purges for that CPU, which takes no part, under the
/// partition table's lock.
#[allow(clippy::mut_from_ref, reason = "the dispatcher is in an UnsafeCell")]
unsafe fn dispatcher(local: &Local) -> &mut Dispatcher {
    // SAFETY: as the caller guarantees, nothing else uses the dispatcher meanwhile, and `start` set
    // it before it published the protocol.
    match unsafe { (*local.dispatcher.get()).as_mut() } {
        Some(dispatcher) => dispatcher,
        None => stop::fatal(|| error!("shootdown: a listed CPU without a dispatcher")),
    }
}

/// The kicks, purges, and stop that the protocol needs from hv.
pub struct Kicks;

impl Kick for Kicks {
    fn kick(&self, cpu: usize) {
        let target = &percpu::cpus()[cpu];
        if target.index == percpu::current().index {
            nmi();
        } else if LOCALS[cpu].member.load(Ordering::Relaxed) {
            smp::kick(target);
        }
    }
}

impl Purge for Kicks {
    fn purge(&self, cpu: usize) {
        let local = &LOCALS[cpu];
        local.purge.store(true, Ordering::SeqCst);
        if cpu == percpu::current().index as usize {
            nmi();
        } else if local.member.load(Ordering::Relaxed) {
            smp::kick(&percpu::cpus()[cpu]);
        } else if let Some(shared) = shared() {
            local.purge.store(false, Ordering::Relaxed);
            // SAFETY: the CPU takes no part, so it never uses its dispatcher, and only the
            // retirement, under the partition table's lock, purges for it.
            unsafe { dispatcher(local) }.purge(shared.shootdown(), shared.words(cpu), &mut OwnTlb);
        }
    }
}

impl Cpus for Kicks {
    fn stop(&self) -> ! {
        stop::fatal(|| {
            error!("shootdown: the EPT generations ran out, or an identifier is too big")
        })
    }
}

/// The TLB of the CPU that runs this. Under VMX, a flush of a partition invalidates the context of
/// the nested root that the CPU's dispatcher holds for it, the root of the block that the CPU
/// enters the partition with (`enter`), with INVEPT, single context (`invept_root`), or every
/// context where the processor refuses that, and a purge invalidates every context. Under SVM,
/// both ask the CPU's processor for a flush of every guest ASID (`percpu`'s `flush_asids`), which
/// the processor's next VMRUN takes with GIF clear, before it takes an ASID
/// (`hv_svm::cpu::Cpu::take_flush_request`), and makes with TLB_CONTROL 1. The CPU runs no guest
/// from the request to that VMRUN, and an NMI that comes once it has taken the request waits for
/// GIF, and so for the VMRUN, whose guest exits at once, before it runs a guest instruction, since
/// every guest intercepts NMIs. That VMRUN may first deliver an injected event through the old
/// translations, but before its #VMEXIT, and so before hv takes the NMI, stores the request, and
/// acknowledges. So the flush takes effect at the request, which comes before the protocol's
/// acknowledgment, in program order.
struct OwnTlb;

impl OwnTlb {
    /// Invalidates what the CPU caches under nested root `root`, or everything if `root` is `None`.
    fn invalidate(root: Option<u64>) {
        let cpu = percpu::current();
        // A CPU that never entered a partition caches none of a partition's translations, since
        // VMXON's INVEPT dropped the rest under VMX, and the processor runs no guest with an ASID
        // of the CPU's pool before a VMRUN under SVM. It may not even be in VMX operation, where
        // INVEPT faults.
        if !LOCALS[cpu.index as usize].ran.load(Ordering::Relaxed) {
            return;
        }
        if svm::shared().is_some() {
            cpu.flush_asids.store(true, Ordering::Release);
        } else if !root.is_some_and(invept_root) && invept(InveptType::AllContext, 0).is_err() {
            stop::fatal(|| error!("shootdown: INVEPT failed"));
        }
    }
}

impl Tlb for OwnTlb {
    fn flush(&mut self, root: u64) {
        Self::invalidate(Some(root));
    }

    fn flush_all(&mut self) {
        Self::invalidate(None);
    }
}

/// The low bits of the EPT pointers that hv's VMCSs hold (`hv_vmx`'s blocks): write-back paging
/// structures, and a page walk of 4 levels.
const EPT_POINTER_LOW: u64 = 0x1e;

/// INVEPT, single context, of the EPT whose root table is at `root`, through the pointer that hv's
/// VMCSs give it. The invalidation reads only the pointer's root address, and its low bits make it
/// one that VM entry takes, as INVEPT requires. Returns whether it took: never for a root that isn't
/// page-aligned, which no VMCS of hv's holds, and otherwise unless the processor refuses it, though
/// hv requires the single-context type of every CPU that runs guests (IA32_VMX_EPT_VPID_CAP[25],
/// A.10, `hv_vmx::caps::discover`).
pub(crate) fn invept_root(root: u64) -> bool {
    root & 0xfff == 0 && invept(InveptType::SingleContext, root | EPT_POINTER_LOW).is_ok()
}

/// INVEPT of `kind`, with EPT pointer `eptp`, on the CPU that runs this, through hv's handle on the
/// hardware, which needs no `Core`: it runs on the NMI path too, where the CPU's processor may be
/// in use, even inside one of the machine's atomic blocks. It's the NMI path's only use of the
/// machine.
fn invept(kind: InveptType, eptp: u64) -> Result<(), VmFail> {
    // Trusted premises (`Handle::invept`): the ghost CPU is the one that runs this, and the NMI
    // path reaches the machine only here (docs/TRUSTED.md, "The machine").
    percpu::handle().invept(kind, eptp, Ghost::assume_new())
}
