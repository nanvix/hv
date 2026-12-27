// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port (`vps::Children`) as the partition table drives it and DispatchVp shares it: VPs on
//! virt-arch-abstraction's mock control blocks, whose records the port writes in host memory that
//! stands for physical memory, in frames from hv-mm's pool. The tests go through the port's calls
//! and the directory's slots, as hv does, and check what a VP's records and slot show at each step.

#[path = "../../hv-virt/tests/mock/mod.rs"]
#[allow(dead_code)]
mod mock;

use std::alloc::{GlobalAlloc, Layout, System, alloc_zeroed};
use std::cell::{Cell, RefCell};
use std::ops::{Deref, DerefMut};

use hv_abi_verus::boot::PARTITION_BYTES;
use hv_abi_verus::register::register_name as name;
use hv_abi_verus::tlfs;
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
use hv_mm::region::{Region, RegionKind};
use hv_mm::table::{FrameTable, Owner};
use hv_paging::mem::DirectMem;
use hv_partition::ports::interrupt::{Kind, Outcome, Request, SetupInterrupts};
use hv_partition::ports::vps::{ApicRegs, Running};
use hv_partition::ports::{CurrentRoot, HostRam, NoMemory, Stores, Vps};
use hv_spec::prim::{Gfn, Mapping};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::guest::{Activity, Reg};
use hv_vlapic::registers::Effect;
use hv_vlapic::regs::VERSION;
use hv_vp::apic::access::{self, Access, apply};
use hv_vp::apic::send::{Pend, Sender};
use hv_vp::apic::{Local, store};
use hv_vp::child::Events;
use hv_vp::directory::slot::{Observed, Slot};
use hv_vp::directory::{Directory, Phase, Records};
use hv_vp::exits::MsrRules;
use hv_vp::record::Record;
use hv_vp::switch::ChildFilter;
use hv_vp::tags::own_vp_tag;
use hv_vp::vps::Children;
use hv_vp::vps::blocks::Blocks;
use vstd::prelude::{Ghost, Map, Tracked};
use vstd::raw_ptr::PointsTo;

use mock::Block;

/// The child that the tests give VPs, and the partition identifiers that the port has.
const P: u16 = 1;
const IDS: u16 = 3;
/// The CPUs that may run VPs, the caller's, and the one that dispatches.
const CPUS: u64 = 5;
/// The switched MSRs' rules of the CPUs that run the VPs: Intel's, with 4-level paging.
const RULES: MsrRules = MsrRules {
    la57: false,
    star_low_reserved: true,
};
const ME: u32 = 0;
const CPU: u64 = 2;
/// The child's EPT root and the VP's run page, which the port only records.
const EPT: (u64, Tracked<CurrentRoot<'static>>) = (0x10_0000, Tracked::assume_new());
const RUN_PAGE: [u64; 2] = [0x80, 0x81];
/// The APIC of a stage B VP whose timer's clock stands still, for `create`.
const APIC: Option<u64> = Some(0);
/// The RAM frames of the tests' physical memory, from frame 0.
const FRAMES: u64 = 0x20;
/// The TSC's frequency, 1 GHz, at which the reference TSC page's scale is 100 ns a tick.
const GHZ: u64 = 1_000_000_000;
/// What hv-abi's `PARTITION_BYTES` leaves for each partition beyond its VP slots and port: its
/// state in the EPT invalidation protocol, with a flushed generation and a root for each of hv's at
/// most 64 CPUs (1 KiB), and its slot in the partition table.
const REST: u64 = 3 << 9;

thread_local! {
    /// Where this thread's test keeps its physical memory: physical address `a` is at this plus `a`.
    static RAM: Cell<u64> = const { Cell::new(0) };
    /// The host's TSC.
    static TSC: Cell<u64> = const { Cell::new(0) };
    /// The bytes that this thread allocated, which hv's heap, which never frees, would hand out.
    static ALLOCATED: Cell<usize> = const { Cell::new(0) };
    /// The CPUs for which the port requested a timer rearm during this call.
    static REARMS: Cell<[u64; 2]> = const { Cell::new([0; 2]) };
    static RUNNER_KICKS: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
    /// The VP of `P` whose APIC side each runner kick takes, as the kicked runner would: the take
    /// waits for a held lock, and the kick checks that the side already holds the event.
    static KICKED_VP: Cell<Option<u64>> = const { Cell::new(None) };
    /// The bytes that the port last wrote to the root's RAM: a VP's register page.
    static WRITTEN: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    /// The directory of this thread's port.
    static DIRECTORY: Cell<Option<&'static VpDirectory>> = const { Cell::new(None) };
    /// The reference TSC pages that the port wrote: their root page, sequence, and scale, and the
    /// reference TSC MSR that `P`'s directory words held as the port wrote the page.
    static TSC_PAGES: RefCell<Vec<(u64, u32, u64, u64)>> = const { RefCell::new(Vec::new()) };
    /// The word stores to the root's pages since the last one that published a reference TSC
    /// page: their root page, word, and value.
    static WORD_STORES: RefCell<Vec<(u64, usize, u64)>> = const { RefCell::new(Vec::new()) };
}

/// The system's allocator, which counts the bytes that it hands out on each thread.
struct Counting;

// SAFETY: it forwards every call to the system's allocator.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATED.try_with(|n| n.set(n.get() + layout.size()));
        // SAFETY: the caller's layout has a nonzero size.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the system's allocator handed out `ptr` for `layout`.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// The tests' records, in their physical memory, and their CPUs, which force no exit on, read none
/// of the root's memory, and panic where hv would stop.
struct Host;

impl Records<Record<Block>> for Host {
    fn exec_page<T>(frame: u64) -> *mut T {
        assert!(size_of::<T>() <= 4096, "a record fits its frame");
        (RAM.with(Cell::get) + frame) as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

impl Blocks<Block> for Host {
    fn child_filter() -> ChildFilter {
        ChildFilter { spec_ctrl: true }
    }

    unsafe fn fresh(region: u64) -> Block {
        let mut b = Block::for_child(region, Self::forced());
        b.set_filter(&mock::Filter::build(&Self::child_filter()));
        b
    }

    fn retire(_: Block) {}

    fn forced() -> Intercepts {
        Intercepts {
            external_interrupt: false,
            nmi: false,
            hlt: false,
            mwait: false,
            monitor: false,
            pause: false,
            wbinvd: false,
            rdpmc: false,
            cr8: false,
            exceptions: 0,
        }
    }

    fn read_root(_: u64, _: &mut Page) {
        unreachable!()
    }

    unsafe fn write_root(_: u64, bytes: &[u8]) {
        WRITTEN.with(|written| *written.borrow_mut() = bytes.to_vec());
    }

    unsafe fn write_root_word(stores: &mut Stores, index: usize, value: u64) {
        let page = stores.page();
        let stores = WORD_STORES.with_borrow_mut(|stores| {
            stores.push((page, index, value));
            // The store of a valid sequence number, which comes last, publishes a TSC page, whose
            // invalid one came first.
            if index == 0 && value != 0 && stores.first() == Some(&(page, 0, 0)) {
                std::mem::take(stores)
            } else {
                Vec::new()
            }
        });
        if let [first, scale, zeros @ .., last] = &stores[..] {
            // The invalid sequence number first, then the scale and zeros, word by word.
            assert_eq!(*first, (page, 0, 0));
            assert_eq!((scale.0, scale.1), (page, 1));
            assert_eq!(zeros.len(), 510);
            for (n, zero) in zeros.iter().enumerate() {
                assert_eq!(*zero, (page, n + 2, 0));
            }
            let mirror = DIRECTORY.get().unwrap().reference_tsc(P.into());
            TSC_PAGES.with_borrow_mut(|pages| pages.push((page, last.2 as u32, scale.2, mirror)));
        }
    }

    fn hypercall_instruction() -> [u8; 3] {
        tlfs::VMCALL
    }

    fn cpuid(_: u32, _: u32) -> [u32; 4] {
        [0; 4]
    }

    fn tsc() -> u64 {
        TSC.get()
    }

    fn kick_runner(cpu: usize) {
        RUNNER_KICKS.with_borrow_mut(|kicks| kicks.push(cpu));
        if let Some(i) = KICKED_VP.get() {
            on_side(DIRECTORY.get().unwrap(), i, |l| {
                assert!(
                    l.nmi || l.vlapic.pending().is_some(),
                    "kicked before the event"
                )
            });
        }
    }

    fn defer_tsc_rearms(words: &[u64], _: hv_vp::directory::rearm::RearmCpus) {
        let mut pending = REARMS.get();
        assert!(words.len() <= pending.len());
        for (dst, src) in pending.iter_mut().zip(words) {
            *dst |= src;
        }
        REARMS.set(pending);
    }

    type Ram = NoRam;

    fn ram() -> NoRam {
        NoRam
    }

    fn stop() {
        panic!("hv stops");
    }
}

/// Host RAM, which no test reads.
struct NoRam;

impl HostRam for NoRam {
    fn load_ram(&self, _: u64, _: Ghost<Map<Gfn, Mapping>>, _: Ghost<u64>) -> u64 {
        unreachable!()
    }
}

/// The port, whose calls leave out the VPs' tokens that they give back.
struct Port(Children<Block, Host>);

impl Deref for Port {
    type Target = Children<Block, Host>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for Port {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl Port {
    fn create(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        nested_root: (u64, Tracked<CurrentRoot<'_>>),
        run_page: [u64; 2],
        apic: Option<u64>,
    ) -> Result<(), NoMemory> {
        let made = self.0.create(frames, p, i, nested_root, run_page, apic);
        made.map_err(|(e, _)| e)
    }

    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32, me: u32) -> Result<(), Running> {
        self.0.delete(frames, p, i, me).map(|_| ())
    }
}

type VpDirectory = Directory<Record<Block>, Host>;

/// The port, with child `P` in setup, over a directory, and hv-mm's pool over this thread's
/// physical memory, into which the root deposited `deposits`, in order.
fn port(deposits: impl IntoIterator<Item = u64>) -> (Port, &'static VpDirectory, Frames) {
    port_on(CPUS, deposits)
}

fn port_on(
    cpus: u64,
    deposits: impl IntoIterator<Item = u64>,
) -> (Port, &'static VpDirectory, Frames) {
    let layout = Layout::from_size_align((FRAMES * 4096) as usize, 4096).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) };
    assert!(!base.is_null());
    RAM.with(|ram| ram.set(base as u64));
    let regions = [Region {
        start: 0,
        pages: FRAMES,
        kind: RegionKind::Ram,
    }];
    // SAFETY: the pool zeroes only frames below `FRAMES`, which the memory at `base` holds at
    // their address plus `base`, once the port no longer uses them.
    let memory = unsafe { DirectMem::new(base as u64) };
    let mut frames = Frames::new(FrameTable::new(&regions, 1 << 24), FRAMES as usize, memory);
    for frame in deposits {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    let directory: &'static VpDirectory =
        Box::leak(Box::new(Directory::new(IDS.into(), cpus, RULES, true)));
    DIRECTORY.set(Some(directory));
    let mut port = Port(Children::new::<mock::Cpu>(
        directory,
        IDS,
        Ghost::assume_new(),
    ));
    port.open(P);
    (port, directory, frames)
}

/// The frames that hold partition `p`'s records, in order.
fn pool_of(frames: &Frames, p: u16) -> Vec<u64> {
    (0..FRAMES)
        .filter(|&f| frames.table().owner(f) == Owner::Pool { user: Some(p) })
        .collect()
}

/// Whether frame `f` of the physical memory holds only zeros. Every byte of it must be initialized,
/// as once the pool zeroed it: a record's padding may not be.
fn zeroed(f: u64) -> bool {
    let start = (RAM.with(Cell::get) + f * 4096) as *const u8;
    // SAFETY: the frame lies in this thread's physical memory, which nothing writes meanwhile, and
    // its bytes are initialized.
    (0..4096).all(|k| unsafe { start.add(k).read_volatile() } == 0)
}

/// Creates VP 0 of `P`, and has a dispatch run it on `CPU` until a triple fault shuts it down and
/// hv's glue parks it shut. Returns what `port` gives.
fn shut_down(deposits: impl IntoIterator<Item = u64>) -> (Port, &'static VpDirectory, Frames) {
    let (mut port, directory, mut frames) = port(deposits);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, None), Ok(()));
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
    claim.get_mut().block.set_activity(Activity::Shutdown);
    // Until the glue parks the VP, a hold finds it running.
    assert_eq!(port.hold(P, 0, ME), Err(Running { cpu: CPU as u32 }));
    port.park_shut(P, 0, claim);
    (port, directory, frames)
}

#[test]
fn create_takes_a_vps_frames_and_delete_gives_them_back_zeroed() {
    let (mut port, directory, mut frames) = port(1..=6);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, None), Ok(()));
    // The VP's four frames come from the pool.
    let own = pool_of(&frames, P);
    assert_eq!(own.len(), 4);
    assert!(port.exists(P, 0) && !port.exists(P, 1));
    assert_eq!((port.vp_count(P), port.vp_frames(P)), (1, 4));
    assert!(port.in_run_page(RUN_PAGE[0]) && port.in_run_page(RUN_PAGE[1]));
    assert!(!port.in_run_page(own[0]));
    // In setup, the port reads and writes the VP's record in those frames: its reset state, then
    // what it set.
    assert_eq!(port.get(P, 0, name::RIP.0), 0xfff0);
    port.set(P, 0, name::RAX.0, 0x1234);
    assert_eq!(port.get(P, 0, name::RAX.0), 0x1234);
    assert_eq!(port.delete(&mut frames, P, 0, ME), Ok(()));
    assert!(pool_of(&frames, P).is_empty());
    // The pool zeroed every byte of them.
    assert!(own.iter().all(|&f| zeroed(f)));
    assert!(!port.exists(P, 0) && port.is_empty(P));
    assert_eq!((port.vp_count(P), port.vp_frames(P)), (0, 0));
    assert!(!port.in_run_page(RUN_PAGE[0]));
    let slot = directory.slot(P.into(), 0);
    assert_eq!(slot.hold(CPU).err(), Some(Observed::Empty));
    port.close(P);
    assert_eq!(directory.phase(P.into()), Phase::None);
}

#[test]
fn create_gives_each_vp_a_vp_tag_of_its_own() {
    let (mut port, directory, mut frames) = port(1..=8);
    for (i, page) in [(0, 0x80), (1, 0x82)] {
        assert_eq!(
            port.create(&mut frames, P, i, EPT, [page, page + 1], None),
            Ok(())
        );
    }
    port.finalize(P);
    for i in 0..2 {
        let slot = directory.slot(P.into(), i);
        let claim = slot.hold(CPU).unwrap();
        assert_eq!(claim.get().block.vp_tag(), own_vp_tag(P, i as u32));
        slot.park(claim);
    }
}

#[test]
fn the_hypercall_page_is_stored_word_by_word_from_the_first() {
    let (port, _, frames) = port(0..0);
    port.write_hypercall_page(&frames, 9, Ghost::assume_new(), Ghost::assume_new());
    let code = tlfs::hypercall_code(tlfs::VMCALL);
    let mut bytes = [tlfs::INT3; 4096];
    bytes[..code.len()].copy_from_slice(&code);
    let words: Vec<_> = bytes
        .chunks(8)
        .enumerate()
        .map(|(k, word)| (9, k, u64::from_le_bytes(word.try_into().unwrap())))
        .collect();
    assert_eq!(WORD_STORES.take(), words);
    assert!(TSC_PAGES.take().is_empty());
}

#[test]
fn each_reference_tsc_page_takes_the_partitions_next_sequence() {
    let (mut port, directory, frames) = port(0..0);
    let scale = u64::MAX / 100;
    // A page at root page 5, a write that disables it, which writes no page, and one at 6. The
    // port writes each page before the directory's words take its MSR, so that a VP that reads the
    // MSR there finds the page written.
    port.set_page_msrs(
        &frames,
        P,
        (0, 0),
        0x5001,
        Some(5),
        None,
        GHZ,
        Ghost::assume_new(),
    );
    port.set_page_msrs(
        &frames,
        P,
        (0, 0),
        0x5000,
        None,
        None,
        GHZ,
        Ghost::assume_new(),
    );
    port.set_page_msrs(
        &frames,
        P,
        (0, 0),
        0x6001,
        Some(6),
        None,
        GHZ,
        Ghost::assume_new(),
    );
    assert_eq!(TSC_PAGES.take(), [(5, 1, scale, 0), (6, 2, scale, 0x5000)]);
    assert_eq!(port.tsc_page_msr(P), 0x6001);
    assert_eq!(directory.reference_tsc(P.into()), 0x6001);
    // A write of the hypercall page's MSRs passes the reference TSC MSR that the port holds and no
    // page, as the partition table's callers do: the MSR and its mirror stay, no page is written,
    // and the next page takes the next sequence number.
    let (page, tsc) = ((0x8100_0000_0000_0000, 0x1001), port.tsc_page_msr(P));
    port.set_page_msrs(&frames, P, page, tsc, None, None, GHZ, Ghost::assume_new());
    assert!(TSC_PAGES.take().is_empty());
    assert_eq!(
        (
            port.page_msrs(P),
            port.tsc_page_msr(P),
            directory.reference_tsc(P.into())
        ),
        (page, 0x6001, 0x6001)
    );
    port.set_page_msrs(
        &frames,
        P,
        page,
        0x6001,
        Some(6),
        None,
        GHZ,
        Ghost::assume_new(),
    );
    assert_eq!(TSC_PAGES.take(), [(6, 3, scale, 0x6001)]);
    // A new child in the slot starts over.
    port.close(P);
    port.open(P);
    assert_eq!(
        (port.tsc_page_msr(P), directory.reference_tsc(P.into())),
        (0, 0)
    );
    port.set_page_msrs(
        &frames,
        P,
        (0, 0),
        0x7001,
        Some(7),
        None,
        GHZ,
        Ghost::assume_new(),
    );
    assert_eq!(TSC_PAGES.take(), [(7, 1, scale, 0)]);
}

/// IA32_APIC_BASE of the APIC side that VP `i` of `P`'s slot holds, if it holds one.
fn apic_base(directory: &VpDirectory, i: u64) -> Option<u64> {
    let (lock, _) = directory.slot(P.into(), i).local();
    let read = lock.acquire_read();
    let base = read.borrow().local.as_ref().map(|l| l.vlapic.apic_base());
    read.release_read();
    base
}

#[test]
fn a_stage_b_vps_slot_holds_its_apic_side_from_finalize_to_delete() {
    let (mut port, directory, mut frames) = port(1..=16);
    for (i, page, apic) in [
        (0, 0x80, true),
        (1, 0x82, true),
        (2, 0x84, false),
        (3, 0x86, true),
    ] {
        assert_eq!(
            port.create(&mut frames, P, i, EPT, [page, page + 1], apic.then_some(0)),
            Ok(())
        );
    }
    // In setup, a stage B VP's record holds its APIC side, which only the port's calls reach, and
    // goes with it.
    assert_eq!(apic_base(directory, 0), None);
    assert_eq!(apic_base(directory, 1), None);
    assert_eq!(port.delete(&mut frames, P, 3, ME), Ok(()));
    port.finalize(P);
    // At power-up, in xAPIC mode, with VP 0 the bootstrap processor.
    assert_eq!(apic_base(directory, 0), Some(0xfee0_0900));
    assert_eq!(apic_base(directory, 1), Some(0xfee0_0800));
    // A stage A VP's slot holds none, nor does an empty one.
    assert_eq!(apic_base(directory, 2), None);
    assert_eq!(apic_base(directory, 3), None);
    assert_eq!(port.delete(&mut frames, P, 1, ME), Ok(()));
    assert_eq!(apic_base(directory, 1), None);
    assert_eq!(apic_base(directory, 0), Some(0xfee0_0900));
}

#[test]
fn a_changed_offset_rearms_only_this_partitions_running_stage_b_vps() {
    let other = 2;
    let (mut port, directory, mut frames) = port_on(65, 1..=24);
    port.open(other);
    for (p, i, apic, page) in [
        (P, 0, true, 0x80),
        (P, 7, true, 0x82),
        (P, 3, false, 0x84),
        (P, 2, true, 0x86),
        (other, 0, true, 0x88),
        (P, 6, true, 0x8a),
    ] {
        assert_eq!(
            port.create(&mut frames, p, i, EPT, [page, page + 1], apic.then_some(0)),
            Ok(())
        );
    }
    port.set_tsc_offset(P, 100);
    assert_eq!(REARMS.take(), [0, 0]);
    port.finalize(P);
    port.finalize(other);
    let run = |p: u16, i, cpu| {
        let slot = directory.slot(p.into(), i);
        (slot, slot.run(slot.hold(cpu).unwrap(), cpu))
    };
    let (b0, c0) = run(P, 0, 1);
    let (b7, c7) = run(P, 7, 63);
    let (b6, c6) = run(P, 6, 64);
    let (a, ca) = run(P, 3, 3);
    let (peer, cp) = run(other, 0, 4);

    port.set_tsc_offset(P, 100);
    assert_eq!(REARMS.take(), [0, 0]);
    let before = ALLOCATED.get();
    port.set_tsc_offset(P, 200);
    assert_eq!(ALLOCATED.get(), before);
    assert_eq!(directory.tsc_offset(P.into()), 200);
    assert_eq!(directory.tsc_offset(other.into()), 0);
    assert_eq!(REARMS.take(), [(1 << 1) | (1 << 63), 1]);
    b7.park(c7);
    b6.park(c6);
    port.set_tsc_offset(P, 0);
    assert_eq!(REARMS.take(), [1 << 1, 0]);
    // SetVpRegisters' offset, which comes with the hypercall page's MSRs in one write, rearms
    // them the same way, and an unchanged one rearms none.
    port.set_page_msrs(
        &frames,
        P,
        (0x8100_0000_0000_0000, 0x1001),
        0,
        None,
        Some(300),
        GHZ,
        Ghost::assume_new(),
    );
    assert_eq!(directory.tsc_offset(P.into()), 300);
    assert_eq!(REARMS.take(), [1 << 1, 0]);
    port.set_page_msrs(
        &frames,
        P,
        (0x8100_0000_0000_0000, 0x1001),
        0,
        None,
        Some(300),
        GHZ,
        Ghost::assume_new(),
    );
    assert_eq!(REARMS.take(), [0, 0]);
    b0.park(c0);
    a.park(ca);
    peer.park(cp);
}

#[test]
fn create_takes_nothing_from_a_pool_without_a_vps_frames() {
    let (mut port, _, mut frames) = port(1..=3);
    assert_eq!(
        port.create(&mut frames, P, 0, EPT, RUN_PAGE, None),
        Err(NoMemory)
    );
    assert!(pool_of(&frames, P).is_empty() && !port.exists(P, 0));
    assert_eq!(frames.deposit(4), Ok(()));
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, None), Ok(()));
}

#[test]
fn a_dispatch_runs_the_record_that_finalize_parks() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, None), Ok(()));
    port.set(P, 0, name::RAX.0, 0x1234);
    port.finalize(P);
    assert_eq!(directory.phase(P.into()), Phase::Finalized);
    // A dispatch takes the record, with what the VMM set, and runs it.
    let slot = directory.slot(P.into(), 0);
    let claim = slot.hold(CPU).unwrap();
    assert_eq!(claim.get().block.reg(Reg::Gpr(0)), 0x1234);
    let mut claim = slot.run(claim, CPU);
    // While it runs, the calls that need the VP idle change nothing.
    let running = Err(Running { cpu: CPU as u32 });
    assert_eq!(port.hold(P, 0, ME), running);
    assert_eq!(port.delete(&mut frames, P, 0, ME), running);
    assert!(port.exists(P, 0));
    assert_eq!(pool_of(&frames, P), [1, 2, 3, 4]);
    // A hold sees what the run left, once the dispatch parks the record.
    claim.get_mut().block.set_reg(Reg::Gpr(0), 0x5678);
    slot.park(claim);
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get(P, 0, name::RAX.0), 0x5678);
    port.release();
    assert_eq!(port.delete(&mut frames, P, 0, ME), Ok(()));
    assert!(pool_of(&frames, P).is_empty());
}

#[test]
fn a_shut_down_vp_stays_parked_shut_through_holds_until_it_goes() {
    let (mut port, directory, mut frames) = shut_down(1..=4);
    // No dispatch takes it, and a call that holds it parks it shut again.
    let slot = directory.slot(P.into(), 0);
    assert_eq!(slot.hold(CPU).err(), Some(Observed::Shutdown));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    port.release();
    assert_eq!(slot.hold(CPU).err(), Some(Observed::Shutdown));
    // DeleteVp takes the parked record, and gives its frames back.
    assert_eq!(port.delete(&mut frames, P, 0, ME), Ok(()));
    assert!(pool_of(&frames, P).is_empty() && !port.exists(P, 0));
    assert_eq!(slot.hold(CPU).err(), Some(Observed::Empty));
}

#[test]
fn a_call_that_activates_a_shut_down_vp_lets_dispatches_take_it() {
    let (mut port, directory, _frames) = shut_down(1..=4);
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    port.activate(P, 0);
    port.release();
    let slot = directory.slot(P.into(), 0);
    let claim = slot.hold(CPU).unwrap();
    assert_eq!(claim.get().block.activity(), Activity::Active);
    slot.park(claim);
}

struct NoKick;

impl hv_shootdown::partition::Kick for NoKick {
    fn kick(&self, _: usize) {
        panic!("no remote VP should be running");
    }
}

#[test]
fn empty_destinations_belong_to_one_lifetime_of_one_child() {
    let (mut port, directory, _) = port([]);
    let other = P + 1;
    port.open(other);
    port.finalize(P);
    port.finalize(other);
    for p in [P, other, P] {
        directory.deliver_nmi(p.into(), 0, 0, false, &NoKick);
    }
    assert_eq!(
        (port.empty_destinations(P), port.empty_destinations(other)),
        (2, 1)
    );
    port.close(P);
    port.open(P);
    assert_eq!(
        (port.empty_destinations(P), port.empty_destinations(other)),
        (0, 1)
    );
}

#[test]
fn a_childs_hypercall_page_msrs_start_cleared_and_the_directory_mirrors_them() {
    let (mut port, directory, frames) = port([]);
    assert_eq!(port.page_msrs(P), (0, 0));
    port.set_page_msrs(
        &frames,
        P,
        (0x8100_0000_0000_0000, 0x1001),
        0,
        None,
        None,
        GHZ,
        Ghost::assume_new(),
    );
    assert_eq!(port.page_msrs(P), (0x8100_0000_0000_0000, 0x1001));
    // DispatchVp reads the directory's copy without the lock.
    let mirror = |d: &VpDirectory| (d.guest_os_id(P.into()), d.hypercall_msr(P.into()));
    assert_eq!(mirror(directory), (0x8100_0000_0000_0000, 0x1001));
    // A child that takes the slot next starts with them cleared.
    port.close(P);
    port.open(P);
    assert_eq!((port.page_msrs(P), mirror(directory)), ((0, 0), (0, 0)));
}

#[test]
fn hv_keeps_a_childs_pages_only_when_its_msr_policy_holds_all_of_a_pages_msrs() {
    let (mut port, _directory, _frames) = port([]);
    // The default policy holds none of the hypervisor range's MSRs.
    assert!(!port.keeps_page(P) && !port.keeps_tsc_page(P));
    // The hypercall page's MSRs are 4000_0000h and 4000_0001h, and reference time's 4000_0020h
    // and 4000_0021h.
    for (ranges, keeps) in [
        (&[(0x4000_0000, 0x4000_0001)][..], (true, false)),
        (
            &[(0x4000_0001, 0x4000_0001), (0x4000_0000, 0x4000_0000)][..],
            (true, false),
        ),
        (&[(0x4000_0001, 0x4000_0001)][..], (false, false)),
        (&[(0x4000_0020, 0x4000_0021)][..], (false, true)),
        (
            &[(0x4000_0021, 0x4000_0021), (0x4000_0000, 0x4000_0020)][..],
            (true, true),
        ),
        (&[(0x4000_0021, 0x4000_0021)][..], (false, false)),
        (&[(0x174, 0x176)][..], (false, false)),
    ] {
        port.set_msr_policy(P, ranges);
        assert_eq!(
            (port.keeps_page(P), port.keeps_tsc_page(P)),
            keeps,
            "{ranges:x?}"
        );
    }
    // A child that takes the slot next starts with the default policy again.
    port.set_msr_policy(P, &[(0x4000_0000, 0x4000_0021)]);
    port.close(P);
    port.open(P);
    assert!(!port.keeps_page(P) && !port.keeps_tsc_page(P));
}

/// The bytes that a VP directory and its port allocate for `ids` partition identifiers.
fn boot_bytes(ids: u16) -> u64 {
    let before = ALLOCATED.with(Cell::get);
    let directory: &'static VpDirectory =
        Box::leak(Box::new(Directory::new(ids.into(), CPUS, RULES, true)));
    drop(Children::<Block, Host>::new::<mock::Cpu>(
        directory,
        ids,
        Ghost::assume_new(),
    ));
    (ALLOCATED.with(Cell::get) - before) as u64
}

#[test]
fn a_partitions_vp_slots_and_port_entries_fit_its_boot_budget() {
    // hv allocates them at boot for each partition identifier up to its cap, from the bytes that
    // the boot pool holds for each, and its heap never frees.
    let per_partition = boot_bytes(2) - boot_bytes(1);
    assert!(
        per_partition + REST <= PARTITION_BYTES,
        "{per_partition} bytes for each partition's VPs, and {REST} for the rest, exceed \
         {PARTITION_BYTES}"
    );
}

/// Runs `f` on the APIC side that VP `i` of `P`'s slot holds, under the slot's lock, as a sender
/// or a dispatch on another CPU would.
fn on_side(directory: &VpDirectory, i: u64, f: impl FnOnce(&mut Local)) {
    let (lock, _) = directory.slot(P.into(), i).local();
    let (mut cell, handle) = lock.acquire_write();
    f(cell.local.as_mut().expect("an APIC side"));
    handle.release_write(cell);
}

/// Arms the timer of VP `i` of `P`'s vLAPIC in TSC-deadline mode, at `deadline`, as its guest's
/// writes would.
fn arm(directory: &VpDirectory, i: u64, deadline: u64) {
    on_side(directory, i, |l| {
        assert_eq!(l.vlapic.xapic_write(0xf, 0x1ff), Some(Effect::None));
        assert_eq!(l.vlapic.xapic_write(0x32, 0x4_0040), Some(Effect::None));
        l.vlapic.set_tsc_deadline(deadline);
    });
}

#[test]
fn a_hold_reads_a_stage_b_vps_deadline_from_its_apic_side() {
    let (mut port, directory, mut frames) = port(1..=8);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    assert_eq!(
        port.create(&mut frames, P, 1, EPT, [0x82, 0x83], None),
        Ok(())
    );
    // A new VP's view has no deadline yet: IA32_TSC_DEADLINE reads its reset value.
    assert_eq!(port.get(P, 0, name::TSC_DEADLINE.0), 0);
    port.finalize(P);
    arm(directory, 0, 1000);
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get(P, 0, name::TSC_DEADLINE.0), 1000);
    port.release();
    // Each hold reads the side again.
    on_side(directory, 0, |l| l.vlapic.set_tsc_deadline(2000));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get(P, 0, name::TSC_DEADLINE.0), 2000);
    // `set` writes the view's deadline, which `get` reads back: 0, the only value that `Vps::set`
    // takes for it (hv-spec's `abi::value_valid`).
    port.set(P, 0, name::TSC_DEADLINE.0, 0);
    assert_eq!(port.get(P, 0, name::TSC_DEADLINE.0), 0);
    port.release();
    // A stage A VP holds the register at zero, in its record.
    assert_eq!(port.hold(P, 1, ME), Ok(()));
    assert_eq!(port.get(P, 1, name::TSC_DEADLINE.0), 0);
    port.release();
}

#[test]
fn a_shut_down_stage_b_vp_shows_the_deadline_that_its_last_run_left() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
    // The run arms the timer, then a triple fault shuts the VP down, and hv's glue parks it shut.
    arm(directory, 0, 1000);
    claim.get_mut().block.set_activity(Activity::Shutdown);
    port.park_shut(P, 0, claim);
    // The first hold reads the side, as the run left it.
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get(P, 0, name::TSC_DEADLINE.0), 1000);
    port.release();
    // The release parks the VP shut again, and the next hold keeps its view.
    assert_eq!(slot.hold(CPU).err(), Some(Observed::Shutdown));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get(P, 0, name::TSC_DEADLINE.0), 1000);
    port.release();
}

/// The registers that a stage B VP's APIC side holds, as GetVpRegisters reads them, with no INIT and
/// no SIPI latched.
fn apic_regs(
    apic_base: u64,
    initial_apic_id: u64,
    tsc_deadline: u64,
    cr8: u64,
    activity: u64,
) -> ApicRegs {
    ApicRegs {
        apic_base,
        initial_apic_id,
        tsc_deadline,
        cr8,
        latched: 0,
        activity,
    }
}

#[test]
fn a_stage_b_vp_in_setup_reads_its_records_apic_side() {
    let (mut port, _, mut frames) = port(1..=8);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    assert_eq!(
        port.create(&mut frames, P, 1, EPT, [0x82, 0x83], APIC),
        Ok(())
    );
    // At power-up: xAPIC mode, VP 0 the bootstrap processor, the index as the ID, and active.
    assert_eq!(port.get_apic(P, 0), apic_regs(0xfee0_0900, 0, 0, 0, 0));
    assert_eq!(port.get_apic(P, 1), apic_regs(0xfee0_0800, 1, 0, 0, 0));
}

#[test]
fn a_setup_nmi_follows_the_addressed_vps_side_through_finalize() {
    let (mut port, directory, mut frames) = port(1..=8);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    assert_eq!(
        port.create(&mut frames, P, 1, EPT, [0x82, 0x83], APIC),
        Ok(())
    );
    // A VP-addressed NMI bypasses even the globally disabled APIC. Re-enabling it resets
    // the IRR, not the NMI; the stage A slot word must never receive a copy.
    assert!(port.set_apic(P, 1, &[(name::APIC_BASE.0, 0xfee0_0000)]).0);
    port.assert(P, 1, 2, ME);
    assert!(port.set_apic(P, 1, &[(name::APIC_BASE.0, 0xfee0_0800)]).0);
    assert!(!directory.slot(P.into(), 1).events().nmi);
    let state = port.get_apic_state(P, 1);
    assert_eq!((state[0], state[21]), (1 << 24, 4));
    assert_eq!(port.get_apic_state(P, 0)[21], 0);
    port.finalize(P);
    on_side(directory, 0, |l| assert!(!l.nmi));
    on_side(directory, 1, |l| assert!(l.nmi));
}

/// The events asserted for a slot's VP (`Slot::snapshot`), whose seal plain builds erase.
trait Asserted {
    fn events(&self) -> Events;
}

impl<R, M: Records<R>> Asserted for Slot<R, M> {
    fn events(&self) -> Events {
        self.snapshot(Tracked::assume_new(), Tracked::assume_new())
            .0
    }
}

/// The held events' registers that stand for `vectors`.
fn held(vectors: &[u32]) -> (u128, u128) {
    vectors.iter().fold((0, 0), |(low, high), &v| match v {
        0..128 => (low | 1 << v, high),
        _ => (low, high | 1 << (v - 128)),
    })
}

#[test]
fn a_stage_a_vps_held_events_read_and_write_in_its_slot() {
    let (mut port, directory, mut frames) = port(1..=8);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, None), Ok(()));
    let slot = directory.slot(P.into(), 0);
    assert_eq!(port.held_events(P, 0), (0, 0));
    // The first and last bits that each of the slot's words has for an interrupt, and the NMI's.
    let vectors = [2, 16, 63, 64, 127, 128, 191, 192, 255];
    for n in 0..vectors.len() {
        port.assert(P, 0, vectors[n], ME);
        assert_eq!(port.held_events(P, 0), held(&vectors[..=n]));
    }
    port.finalize(P);
    // What a dispatch takes is gone at the port's next hold.
    let run = slot.run(slot.hold(CPU).unwrap(), CPU);
    slot.take(Injection::Nmi, Tracked::assume_new(), Tracked::assume_new());
    slot.take(
        Injection::Interrupt { vector: 255 },
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    slot.park(run);
    assert!(port.hold(P, 0, ME).is_ok());
    let (low, high) = held(&vectors[1..8]);
    assert_eq!(port.held_events(P, 0), (low, high));
    // Each register replaces its own events alone.
    port.set_held_events(P, 0, Some(1 << 2 | 1 << 0x41), None);
    assert_eq!(port.held_events(P, 0), (1 << 2 | 1 << 0x41, high));
    port.set_held_events(P, 0, None, Some(1 << 1));
    assert_eq!(port.held_events(P, 0), (1 << 2 | 1 << 0x41, 1 << 1));
    assert!(slot.events().nmi);
    assert_eq!(slot.events().interrupt, Some(129));
    port.set_held_events(P, 0, Some(1 << 0x41), Some(0));
    assert!(!slot.events().nmi);
    assert_eq!(slot.events().interrupt, Some(0x41));
    port.set_held_events(P, 0, Some(0), Some(0));
    assert_eq!(slot.events().interrupt, None);
    port.release();
}

#[test]
fn finalized_addressed_interrupts_use_the_side_and_kick_only_an_accepted_remote_runner() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, APIC), Ok(()));
    assert!(port.set_apic(P, 1, &[(name::APIC_BASE.0, 0xfee0_0000)]).0);
    port.finalize(P);
    let slot = directory.slot(P.into(), 1);
    let run = slot.run(slot.hold(CPU).unwrap(), CPU);
    on_side(directory, 1, |l| assert!(l.dirty));
    KICKED_VP.set(Some(1));
    port.assert(P, 1, 0x51, ME);
    on_side(directory, 1, |l| {
        assert!(!l.dirty && l.vlapic.pending().is_none())
    });
    assert!(RUNNER_KICKS.take().is_empty(), "a named fixed drop");
    port.assert(P, 1, 2, ME);
    on_side(directory, 1, |l| {
        assert!(l.nmi, "an NMI pends even off the bus");
        assert!(l.vlapic.set_apic_base(0xfee0_0800, 39));
        assert_eq!(l.vlapic.xapic_write(0xf, 0x1ff), Some(Effect::None));
        l.nmi = false;
    });
    assert_eq!(RUNNER_KICKS.take(), [CPU as usize]);
    // With nothing else pending, the remote runner's kick must find this fresh vector.
    port.assert(P, 1, 0x50, ME);
    on_side(directory, 1, |l| assert_eq!(l.vlapic.pending(), Some(0x50)));
    assert_eq!(RUNNER_KICKS.take(), [CPU as usize]);
    port.assert(P, 1, 0x51, CPU as u32);
    on_side(directory, 1, |l| assert_eq!(l.vlapic.pending(), Some(0x51)));
    assert!(RUNNER_KICKS.take().is_empty(), "the caller is the runner");
    port.assert(P, 1, 0x51, ME);
    assert_eq!(
        RUNNER_KICKS.take(),
        [CPU as usize],
        "already pending is still accepted"
    );
    slot.park(run);
    port.assert(P, 1, 0x52, ME);
    on_side(directory, 1, |l| {
        assert_eq!(l.vlapic.xapic_read(0x22), Some(0x7_0000), "IRR");
        assert_eq!(l.vlapic.xapic_read(0x1a), Some(0), "edge-triggered");
    });
    assert!(RUNNER_KICKS.take().is_empty(), "no runner");
    let words = slot.events();
    assert!(!words.nmi && words.interrupt.is_none());
}

fn setup_interrupt(port: &mut Children<Block, Host>, q: Request) -> Option<Outcome> {
    port.deliver_setup_interrupt(P, q, Ghost::assume_new())
        .map(|(out, _)| out)
}

#[test]
fn invalid_finalized_requests_neither_touch_a_side_nor_count_a_miss() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, APIC), Ok(()));
    assert!(port.set_apic(P, 1, &[(name::APIC_BASE.0, 0xfee0_0c00)]).0);
    let mut state = port.get_apic_state(P, 1);
    state[4] |= 0x100;
    assert!(port.set_apic_state(P, 1, &state, true).0);
    port.finalize(P);
    let base = Request {
        kind: Kind::Fixed,
        dest: 1,
        logical: false,
        vector: 0x51,
        level: true,
    };
    for dest in [1, 7] {
        for kind in [Kind::Fixed, Kind::LowestPriority] {
            for vector in [15, 256, 0x151] {
                let q = Request {
                    kind,
                    dest,
                    vector,
                    ..base
                };
                assert!(port.deliver_finalized_interrupt(P, 0, q).is_none());
            }
        }
        for kind in [Kind::Lint0, Kind::Lint1] {
            let q = Request {
                kind,
                dest,
                logical: true,
                ..base
            };
            assert!(port.deliver_finalized_interrupt(P, 0, q).is_none());
        }
    }
    on_side(directory, 1, |l| {
        assert_eq!(
            l.vlapic.rdmsr(0x822),
            Some(0),
            "the truncated vector did not pend"
        );
        assert!(!l.nmi);
    });
    assert_eq!(port.empty_destinations(P), 0);
    let q = Request { dest: 7, ..base };
    let (out, _) = port.deliver_finalized_interrupt(P, 0, q).unwrap();
    assert!(out.empty_destination);
    assert_eq!(out.wake.0, [0; 32]);
    assert_eq!(port.empty_destinations(P), 1);
}

#[test]
fn finalized_port_routes_bus_requests_and_physical_pins_to_their_own_scans() {
    let (mut port, directory, mut frames) = port(1..=12);
    for (i, start) in [(7, 0x80), (8, 0x82), (9, 0x84)] {
        assert_eq!(
            port.create(&mut frames, P, i, EPT, [start, start + 1], APIC),
            Ok(())
        );
        let base = if i == 9 { 0xfee0_0000 } else { 0xfee0_0c00 };
        assert!(
            port.set_apic(
                P,
                i,
                &[
                    (name::APIC_BASE.0, base),
                    (name::INTERNAL_ACTIVITY_STATE.0, 2)
                ]
            )
            .0
        );
        if i != 9 {
            let mut s = port.get_apic_state(P, i);
            s[4] |= 0x100;
            assert!(port.set_apic_state(P, i, &s, true).0);
        }
    }
    port.finalize(P);
    let mut send = |kind, dest, logical, vector| {
        let q = Request {
            kind,
            dest,
            logical,
            vector,
            level: true,
        };
        let (out, _) = port.deliver_finalized_interrupt(P, CPU, q).unwrap();
        assert!(!out.empty_destination);
        out.wake.0
    };
    let both = (1 << 7) | (1 << 8);
    let mut wake = [0; 32];
    wake[0] = 0x80;
    assert_eq!(send(Kind::LowestPriority, both, true, 0x51), wake);
    wake[1] = 1;
    assert_eq!(send(Kind::Fixed, both, true, 0x52), wake);
    for (i, bits) in [(7, 0x6_0000), (8, 0x4_0000)] {
        on_side(directory, i, |l| {
            assert_eq!(l.vlapic.rdmsr(0x822), Some(bits), "IRR");
            assert_eq!(l.vlapic.rdmsr(0x81a), Some(bits), "TMR");
        });
    }
    wake[0] = 0;
    let slot = directory.slot(P.into(), 8);
    let running = slot.run(slot.hold(CPU).unwrap(), CPU);
    assert_eq!(send(Kind::Nmi, 8, false, u32::MAX), wake);
    slot.park(running);
    on_side(directory, 8, |l| assert!(l.nmi));
    assert_eq!(send(Kind::Lint0, 9, false, u32::MAX), [0; 32]);
    on_side(directory, 9, |l| assert!(!l.nmi));
    wake[1] = 2;
    assert_eq!(send(Kind::Lint1, 9, false, u32::MAX), wake);
    on_side(directory, 9, |l| assert!(l.nmi));
    assert_eq!(port.empty_destinations(P), 0);
}

/// A software-enabled, halted x2APIC side with ID `id`.
fn halted_side(id: u32) -> Local {
    let mut l = Local::power_up(id);
    assert!(l.vlapic.set_apic_base(0xfee0_0c00, 39));
    assert!(l.vlapic.wrmsr(0x80f, 0x1ff).is_some());
    l.activity = hv_vp::apic::Activity::Halted;
    l
}

#[test]
fn a_finalized_scan_holds_only_the_ports_vps_and_kicks_only_a_remote_runner() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    on_side(directory, 1, |l| *l = halted_side(1));
    // Slot 0 holds a side, but the port has no VP 0. The scan reaches index 0, below the child's
    // high-water mark, and never holds it.
    let (lock, history) = directory.slot(P.into(), 0).local();
    store(lock, history, Some(halted_side(0)), Tracked::assume_new());
    let fixed = |dest, vector| Request {
        kind: Kind::Fixed,
        dest,
        logical: true,
        vector,
        level: false,
    };
    let (out, _) = port
        .deliver_finalized_interrupt(P, ME.into(), fixed(0b11, 0x52))
        .unwrap();
    let mut wake = [0; 32];
    wake[0] = 2;
    assert_eq!((out.wake.0, out.empty_destination), (wake, false));
    on_side(directory, 1, |l| assert_eq!(l.vlapic.pending(), Some(0x52)));
    on_side(directory, 0, |l| assert_eq!(l.vlapic.pending(), None));
    assert!(RUNNER_KICKS.take().is_empty(), "no runner");
    // A runner on another CPU is kicked after the hold, and the caller's own CPU never is. A fresh
    // side drops 0x52, so the kick finds an event only if the scan's 0x53 is already there.
    on_side(directory, 1, |l| *l = halted_side(1));
    let slot = directory.slot(P.into(), 1);
    let run = slot.run(slot.hold(CPU).unwrap(), CPU);
    KICKED_VP.set(Some(1));
    port.deliver_finalized_interrupt(P, ME.into(), fixed(0b10, 0x53))
        .unwrap();
    assert_eq!(RUNNER_KICKS.take(), [CPU as usize]);
    on_side(directory, 1, |l| assert_eq!(l.vlapic.pending(), Some(0x53)));
    port.deliver_finalized_interrupt(P, CPU, fixed(0b10, 0x54))
        .unwrap();
    assert!(RUNNER_KICKS.take().is_empty(), "the caller is the runner");
    slot.park(run);
    assert_eq!(port.empty_destinations(P), 0);
}

#[test]
#[should_panic(expected = "hv stops")]
fn a_finalized_scan_stops_hv_at_a_vp_whose_slot_holds_no_side() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    let (lock, history) = directory.slot(P.into(), 1).local();
    store(lock, history, None, Tracked::assume_new());
    let q = Request {
        kind: Kind::Nmi,
        dest: 1,
        logical: false,
        vector: 0,
        level: false,
    };
    port.deliver_finalized_interrupt(P, ME.into(), q);
}

#[test]
fn invalid_setup_requests_neither_deliver_nor_count_a_miss() {
    let (mut port, _, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, APIC), Ok(()));
    let mut before = port.get_apic_state(P, 1);
    before[4] |= 0x100;
    assert!(port.set_apic_state(P, 1, &before, true).0);
    let base = Request {
        kind: Kind::Fixed,
        dest: 1,
        logical: false,
        vector: 16,
        level: false,
    };
    for dest in [1, 7] {
        for kind in [Kind::Fixed, Kind::LowestPriority] {
            for vector in [15, 256, 0x151] {
                let q = Request {
                    kind,
                    dest,
                    vector,
                    ..base
                };
                assert!(setup_interrupt(&mut port, q).is_none());
            }
        }
        for kind in [Kind::Lint0, Kind::Lint1] {
            let q = Request {
                kind,
                dest,
                logical: true,
                ..base
            };
            assert!(setup_interrupt(&mut port, q).is_none());
        }
    }
    assert_eq!(port.get_apic_state(P, 1), before);
    assert_eq!(port.empty_destinations(P), 0);
    for vector in [16, 255] {
        let out = setup_interrupt(&mut port, Request { vector, ..base }).unwrap();
        assert!(!out.empty_destination);
    }
    let after = port.get_apic_state(P, 1);
    assert_eq!((after[21], after[28]), (1 << 16, 1 << 31));
}

#[test]
fn setup_bus_nmis_match_claimed_records_before_their_slots_have_sides() {
    let (mut port, directory, mut frames) = port(1..=16);
    let send = |port: &mut Port, dest, logical| {
        setup_interrupt(
            port,
            Request {
                kind: Kind::Nmi,
                dest,
                logical,
                vector: u32::MAX,
                level: true,
            },
        )
        .unwrap()
    };
    assert!(send(&mut port, 0xff, false).empty_destination);
    port.open(2);
    for (p, i, start) in [(P, 7, 0x80), (P, 8, 0x82), (P, 255, 0x84), (2, 7, 0x86)] {
        assert_eq!(
            port.create(&mut frames, p, i, EPT, [start, start + 1], APIC),
            Ok(())
        );
    }
    let base = name::APIC_BASE.0;
    let activity = name::INTERNAL_ACTIVITY_STATE.0;
    for (p, i, id, state) in [(P, 7, 9, 2), (P, 8, 8, 1), (2, 7, 9, 2)] {
        assert!(
            port.set_apic(
                p,
                i,
                &[
                    (name::INITIAL_APIC_ID.0, id),
                    (base, 0xfee0_0c00),
                    (activity, state)
                ]
            )
            .0
        );
    }
    assert!(port.set_apic(P, 255, &[(base, 0xfee0_0000)]).0);

    let miss = send(&mut port, 255, false);
    assert!(miss.empty_destination);
    assert_eq!(miss.wake.0, [0; 32]);
    let mut wake = [0; 32];
    wake[0] = 0x80;
    let physical = send(&mut port, 9, false);
    assert_eq!(
        physical.wake.0, wake,
        "the APIC ID need not be the VP index"
    );
    assert_eq!(port.get_apic_state(P, 8)[21] & 4, 0);
    for _ in 0..2 {
        let out = send(&mut port, (1 << 9) | (1 << 8), true);
        assert!(!out.empty_destination);
        assert_eq!(out.wake.0, wake, "only the halted VP, even on a repeat");
    }
    assert_eq!(port.empty_destinations(P), 2);
    assert_eq!(port.empty_destinations(2), 0);
    for i in [7, 8] {
        assert_eq!(port.get_apic_state(P, i)[21] & 4, 4);
        assert!(!directory.slot(P.into(), i.into()).events().nmi);
    }
    assert_eq!(port.get_apic_state(2, 7)[21] & 4, 0);
    port.finalize(P);
    for (i, pending) in [(7, true), (8, true), (255, false)] {
        on_side(directory, i, |l| assert_eq!(l.nmi, pending));
    }
}

#[test]
fn a_setup_fixed_interrupt_never_reaches_the_stage_a_slot() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, APIC), Ok(()));
    port.assert(P, 1, 2, ME);
    let before = port.get_apic_state(P, 1);
    assert_eq!((before[4], before[21]), (0xff, 4));
    port.assert(P, 1, 0x30, ME);
    assert_eq!(
        port.get_apic_state(P, 1),
        before,
        "the disabled SVR drops it"
    );
    let slot = directory.slot(P.into(), 1);
    assert_eq!(slot.events().interrupt, None);
    port.finalize(P);
    assert_eq!(slot.events().interrupt, None);
    on_side(directory, 1, |l| assert!(l.nmi));
}

#[test]
fn setup_fixed_delivery_distinguishes_named_drops_and_keeps_the_trigger_mode() {
    let (mut port, directory, mut frames) = port(1..=12);
    for (i, start) in [(3, 0x80), (6, 0x82), (9, 0x84)] {
        assert_eq!(
            port.create(&mut frames, P, i, EPT, [start, start + 1], APIC),
            Ok(())
        );
        assert!(port.set_apic(P, i, &[(name::APIC_BASE.0, 0xfee0_0c00)]).0);
        if i != 3 {
            let mut s = port.get_apic_state(P, i);
            s[4] |= 0x100;
            assert!(port.set_apic_state(P, i, &s, true).0);
        }
        if i != 9 {
            assert!(
                port.set_apic(P, i, &[(name::INTERNAL_ACTIVITY_STATE.0, 2)])
                    .0
            );
        }
    }
    let send = |port: &mut Port, dest, logical, level| {
        let q = Request {
            kind: Kind::Fixed,
            dest,
            logical,
            vector: 0x51,
            level,
        };
        setup_interrupt(port, q).unwrap()
    };
    let drop = send(&mut port, 3, false, true);
    assert!(!drop.empty_destination);
    assert_eq!(drop.wake.0, [0; 32]);
    assert_eq!(port.empty_destinations(P), 0);
    assert!(send(&mut port, 4, false, true).empty_destination);
    let mut wake = [0; 32];
    wake[0] = 1 << 6;
    for _ in 0..2 {
        let out = send(&mut port, (1 << 3) | (1 << 6) | (1 << 9), true, true);
        assert!(!out.empty_destination);
        assert_eq!(out.wake.0, wake, "a repeat still reaches the halted VP");
    }
    // Vector 51h is bit 17 of IRR and TMR word 2. A later edge clears only its receiver's TMR bit.
    for (i, bit) in [(3, 0), (6, 1 << 17), (9, 1 << 17)] {
        let s = port.get_apic_state(P, i);
        assert_eq!((s[23], s[15]), (bit, bit));
        assert_eq!(directory.slot(P.into(), i.into()).events().interrupt, None);
    }
    assert_eq!(send(&mut port, 6, false, false).wake.0, wake);
    assert_eq!(port.empty_destinations(P), 1);
    port.finalize(P);
    for (i, tmr) in [(6, 0), (9, 1 << 17)] {
        assert_eq!(port.hold(P, i, ME), Ok(()));
        let s = port.get_apic_state(P, i);
        assert_eq!((s[23], s[15]), (1 << 17, tmr));
        port.release();
    }
}

#[test]
fn setup_lowest_delivers_to_one_enabled_match_or_drops_at_the_disabled_fallback() {
    let (mut port, directory, mut frames) = port(1..=12);
    for (i, start) in [(9, 0x80), (6, 0x82), (3, 0x84)] {
        assert_eq!(
            port.create(&mut frames, P, i, EPT, [start, start + 1], APIC),
            Ok(())
        );
        let activity = if i == 6 { 0 } else { 2 };
        assert!(
            port.set_apic(
                P,
                i,
                &[
                    (name::APIC_BASE.0, 0xfee0_0c00),
                    (name::INTERNAL_ACTIVITY_STATE.0, activity),
                ]
            )
            .0
        );
    }
    let send = |port: &mut Port, dest, level| {
        let q = Request {
            kind: Kind::LowestPriority,
            dest,
            logical: true,
            vector: 0x51,
            level,
        };
        setup_interrupt(port, q).unwrap()
    };
    let names = (1 << 3) | (1 << 6) | (1 << 9);
    assert!(send(&mut port, 1 << 7, false).empty_destination);
    let fallback = send(&mut port, names, true);
    assert!(!fallback.empty_destination);
    assert_eq!(fallback.wake.0, [0; 32]);
    for i in [3, 6, 9] {
        let mut s = port.get_apic_state(P, i);
        assert_eq!((s[23], s[15]), (0, 0));
        if i != 3 {
            s[4] |= 0x100;
            assert!(port.set_apic_state(P, i, &s, true).0);
        }
    }
    let active = send(&mut port, names, true);
    assert!(!active.empty_destination);
    assert_eq!(
        active.wake.0, [0; 32],
        "active VP 6 wins before halted VP 9"
    );
    for (i, expected) in [(3, 0), (6, 1 << 17), (9, 0)] {
        let s = port.get_apic_state(P, i);
        assert_eq!((s[23], s[15]), (expected, expected));
    }
    let mut wake = [0; 32];
    wake[1] = 1 << 1;
    for _ in 0..2 {
        let out = send(&mut port, (1 << 3) | (1 << 9), false);
        assert!(!out.empty_destination);
        assert_eq!(out.wake.0, wake, "VP 9 takes even a repeated vector");
    }
    assert_eq!(port.empty_destinations(P), 1);
    assert_eq!(directory.slot(P.into(), 9).events().interrupt, None);
    port.finalize(P);
    assert_eq!(port.hold(P, 9, ME), Ok(()));
    let s = port.get_apic_state(P, 9);
    assert_eq!((s[23], s[15]), (1 << 17, 0));
    port.release();
}

#[test]
fn a_held_stage_b_vp_reads_its_slots_apic_side_as_the_hold_finds_it() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    // A run leaves the timer armed, the TPR at class 3, and the VP halted.
    arm(directory, 0, 1000);
    on_side(directory, 0, |l| {
        assert_eq!(l.vlapic.xapic_write(0x8, 0x30), Some(Effect::None));
        l.activity = hv_vp::apic::Activity::Halted;
    });
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get_apic(P, 0), apic_regs(0xfee0_0900, 0, 1000, 3, 2));
    port.release();
}

#[test]
fn a_shut_down_stage_b_vp_reads_its_internal_activity_state_as_0() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
    // The run halts the VP, then a triple fault shuts it down, which only its record holds.
    on_side(directory, 0, |l| l.activity = hv_vp::apic::Activity::Halted);
    claim.get_mut().block.set_activity(Activity::Shutdown);
    port.park_shut(P, 0, claim);
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get_apic(P, 0).activity, 0);
    port.release();
}

#[test]
fn the_ports_refresh_of_a_shut_down_stage_b_vp_leaves_its_side_not_halted() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    assert!(port.set_apic(P, 0, &[(name::APIC_BASE.0, 0xfee0_0c00)]).0);
    let mut state = port.get_apic_state(P, 0);
    state[4] |= 0x100;
    assert!(port.set_apic_state(P, 0, &state, true).0);
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
    // A run that left the side halted, and a shutdown that only the record holds.
    on_side(directory, 0, |l| l.activity = hv_vp::apic::Activity::Halted);
    claim.get_mut().block.set_activity(Activity::Shutdown);
    port.park_shut(P, 0, claim);
    // The port's first hold refreshes its view, and leaves the side active.
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    on_side(directory, 0, |l| {
        assert_eq!(l.activity, hv_vp::apic::Activity::Active);
        assert!(!l.dirty);
    });
    port.release();
    // Parked shut by the port, the VP takes the VMM's fixed interrupt and NMI, without a wake.
    for (kind, vector) in [(Kind::Fixed, 0x51), (Kind::Nmi, 0)] {
        let q = Request {
            kind,
            dest: 0,
            logical: false,
            vector,
            level: false,
        };
        let (out, _) = port.deliver_finalized_interrupt(P, 0, q).unwrap();
        assert!(!out.empty_destination);
        assert_eq!(out.wake.0, [0; 32]);
    }
    on_side(directory, 0, |l| {
        assert_eq!(l.vlapic.pending(), Some(0x51));
        assert!(l.nmi);
        assert!(!l.dirty, "deliveries leave the side clean");
    });
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get_apic(P, 0).activity, 0);
    port.release();
}

#[test]
fn a_stage_b_vp_that_its_run_shut_down_refreshes_and_keeps_its_events() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    // The vLAPIC is software-enabled, so that fixed IPIs pend.
    let mut s = port.get_apic_state(P, 0);
    s[4] = 0x1ff;
    assert!(port.set_apic_state(P, 0, &s, true).0);
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    let (lock, history) = slot.local();
    let ipi = |vector| {
        let fixed = Pend::Fixed {
            vector,
            level: false,
        };
        let sender = Sender::Ipi(Ghost::assume_new());
        assert!(slot.deliver(Ghost::assume_new(), sender, fixed).0.is_some());
    };
    // The run's MOV to CR8 writes the side, which marks it dirty, and an IPI pends a vector. Then a
    // triple fault shuts the VP down, and hv's glue parks it shut.
    let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
    let (wrote, _) = apply(
        lock,
        history,
        Tracked::assume_new(),
        Ghost::assume_new(),
        Access::Cr8Write,
        3,
        39,
        0,
    );
    assert!(matches!(wrote, access::Outcome::Written(_)));
    ipi(0x41);
    claim.get_mut().block.set_activity(Activity::Shutdown);
    port.park_shut(P, 0, claim);
    on_side(directory, 0, |l| assert!(l.dirty));
    // Parked shut, the VP still takes IPIs. The first hold refreshes its view from the side, and
    // marks the side, so the calls that check it read it.
    ipi(0x42);
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    on_side(directory, 0, |l| assert!(!l.dirty));
    let regs = port.get_apic(P, 0);
    assert_eq!((regs.cr8, regs.activity), (3, 0));
    assert_eq!(port.get_apic_state(P, 0)[23] & 0b110, 0b110);
    port.release();
    // Parked shut by the port, it takes another IPI, which leaves the side clean, as the port's
    // writes do, SetVpState's check alone included, and keeps the vectors that the view had.
    ipi(0x43);
    on_side(directory, 0, |l| assert!(!l.dirty));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    let s = port.get_apic_state(P, 0);
    assert_eq!(s[23] & 0b1110, 0b1110);
    for take in [false, true] {
        assert!(port.set_apic_state(P, 0, &s, take).0);
        on_side(directory, 0, |l| assert!(!l.dirty));
    }
    assert!(port.set_apic(P, 0, &[(name::CR8.0, 3)]).0);
    on_side(directory, 0, |l| assert!(!l.dirty));
    assert_eq!(port.get_apic(P, 0).cr8, 3);
    port.release();
    // DeleteVp's write of no side, then FinalizePartition's of the next VP's side in the slot, mark
    // it dirty too. A run that only shuts that VP down leaves it so, and again the first hold marks
    // the side before the calls that check it.
    assert_eq!(port.delete(&mut frames, P, 0, ME), Ok(()));
    port.close(P);
    port.open(P);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
    claim.get_mut().block.set_activity(Activity::Shutdown);
    port.park_shut(P, 0, claim);
    on_side(directory, 0, |l| assert!(l.dirty));
    port.assert(P, 0, 2, ME);
    on_side(directory, 0, |l| assert!(!l.dirty && l.nmi));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    on_side(directory, 0, |l| assert!(!l.dirty));
    assert_eq!(port.get_apic(P, 0), apic_regs(0xfee0_0900, 0, 0, 0, 0));
    port.release();
    // The pending NMI does not revive it: a dispatch still finds it shut down.
    assert_eq!(slot.hold(CPU).err(), Some(Observed::Shutdown));
}

#[test]
fn a_vp_that_the_port_parked_shut_keeps_a_clean_side() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
    claim.get_mut().block.set_activity(Activity::Shutdown);
    port.park_shut(P, 0, claim);
    on_side(directory, 0, |l| assert!(l.dirty));
    // The port's first hold refreshes its view and marks and seals the side, and its release parks
    // the VP shut itself. No dispatch runs the VP then, so the side stays clean for the port's
    // later holds, which verification shows (#2293).
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    port.release();
    on_side(directory, 0, |l| assert!(!l.dirty));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(port.get_apic(P, 0), apic_regs(0xfee0_0900, 0, 0, 0, 0));
    on_side(directory, 0, |l| assert!(!l.dirty));
    port.release();
}

#[test]
fn a_stage_b_vp_in_setup_writes_its_records_apic_side_all_or_none() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    let (cr8, activity, id) = (
        name::CR8.0,
        name::INTERNAL_ACTIVITY_STATE.0,
        name::INITIAL_APIC_ID.0,
    );
    // An internal activity state of 3 is refused, and the side keeps every entry's register.
    assert!(!port.set_apic(P, 0, &[(cr8, 3), (activity, 3)]).0);
    assert_eq!(port.get_apic(P, 0), apic_regs(0xfee0_0900, 0, 0, 0, 0));
    assert!(port.set_apic(P, 0, &[(cr8, 3), (activity, 2), (id, 7)]).0);
    assert_eq!(port.get_apic(P, 0), apic_regs(0xfee0_0900, 7, 0, 3, 2));
    // FinalizePartition moves the side, as setup left it, into the VP's slot.
    port.finalize(P);
    on_side(directory, 0, |l| {
        assert_eq!((l.vlapic.id(), l.vlapic.cr8()), (7, 3));
        assert_eq!(l.activity, hv_vp::apic::Activity::Halted);
    });
}

#[test]
fn a_held_stage_b_vp_writes_its_slots_side_and_only_an_activity_write_drops_the_latches() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    // An INIT and a SIPI are latched at the side.
    on_side(directory, 0, |l| (l.init, l.sipi) = (true, Some(0x9a)));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    // A write of other registers keeps them.
    assert!(port.set_apic(P, 0, &[(name::CR8.0, 7)]).0);
    assert_eq!(port.get_apic(P, 0).cr8, 7);
    on_side(directory, 0, |l| {
        assert_eq!((l.vlapic.cr8(), l.init, l.sipi), (7, true, Some(0x9a)))
    });
    // A write of the internal activity state drops them, though the VP is active already.
    let activity = name::INTERNAL_ACTIVITY_STATE.0;
    assert!(port.set_apic(P, 0, &[(activity, 0)]).0);
    port.release();
    on_side(directory, 0, |l| {
        assert_eq!(l.activity, hv_vp::apic::Activity::Active);
        assert_eq!((l.init, l.sipi), (false, None));
    });
}

/// The CR8 that VP `i` of `P`'s register page shows once the port rewrites it: its word 47.
fn page_cr8(port: &Port, i: u32) -> u64 {
    let _ = port.rewrite_page(P, i);
    let page = WRITTEN.with(RefCell::take);
    u64::from_le_bytes(page[8 * 47..8 * 48].try_into().unwrap())
}

#[test]
fn a_stage_b_vps_register_page_shows_its_tprs_class_as_cr8() {
    let (mut port, directory, mut frames) = port(1..=8);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    assert_eq!(
        port.create(&mut frames, P, 1, EPT, [0x82, 0x83], None),
        Ok(())
    );
    // A stage A VP's page shows its record's CR8.
    port.set(P, 1, name::CR8.0, 4);
    assert_eq!(page_cr8(&port, 1), 4);
    // A stage B VP's shows the class of its side's TPR, which its record's CR8 doesn't reach: 0 at
    // power-up, then what the side's write of CR8 left.
    port.set(P, 0, name::CR8.0, 9);
    assert_eq!(page_cr8(&port, 0), 0);
    assert!(port.set_apic(P, 0, &[(name::CR8.0, 5)]).0);
    assert_eq!(page_cr8(&port, 0), 5);
    port.finalize(P);
    // A run sets the TPR's class to 3, which the next hold reads from the side.
    on_side(directory, 0, |l| assert!(l.vlapic.set_cr8(3)));
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    assert_eq!(page_cr8(&port, 0), 3);
    assert!(port.set_apic(P, 0, &[(name::CR8.0, 6)]).0);
    assert_eq!(page_cr8(&port, 0), 6);
    port.release();
}

#[test]
fn a_write_of_the_internal_activity_state_revives_a_shut_down_stage_b_vp() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    let activity = name::INTERNAL_ACTIVITY_STATE.0;
    for (value, side) in [
        (0, hv_vp::apic::Activity::Active),
        (2, hv_vp::apic::Activity::Halted),
    ] {
        let mut claim = slot.run(slot.hold(CPU).unwrap(), CPU);
        claim.get_mut().block.set_activity(Activity::Shutdown);
        port.park_shut(P, 0, claim);
        // A write of other registers leaves the VP shut down.
        assert_eq!(port.hold(P, 0, ME), Ok(()));
        assert!(port.set_apic(P, 0, &[(name::CR8.0, 1)]).0);
        port.release();
        assert_eq!(slot.hold(CPU).err(), Some(Observed::Shutdown));
        // The internal activity state's write revives it, whatever activity it writes: a dispatch
        // can take it again, and the side holds the activity, which a halt keeps there.
        assert_eq!(port.hold(P, 0, ME), Ok(()));
        assert!(port.set_apic(P, 0, &[(activity, value)]).0);
        assert_eq!(port.get_apic(P, 0).activity, value as u64);
        port.release();
        let claim = slot.hold(CPU).expect("an idle VP");
        assert_eq!(claim.get().block.activity(), Activity::Active);
        slot.park(claim);
        on_side(directory, 0, |l| assert_eq!(l.activity, side));
    }
}

#[test]
fn a_vmm_sets_no_star_bits_31_0_where_the_directorys_cpus_reserve_them() {
    let (mut port, _, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, None), Ok(()));
    assert!(!port.check(P, 0, name::STAR.0, 0x0023_0010_0003_0004));
    assert!(port.check(P, 0, name::STAR.0, 0x0023_0010_0000_0000));
}

#[test]
fn a_stage_b_vps_pic_origin_marks_only_an_external_interrupt_until_its_pending_one_is_written() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    let (pending, origin) = (
        name::PENDING_INTERRUPTION.0,
        name::PENDING_INTERRUPTION_ORIGIN.0,
    );
    let (nmi, ud, vector) = (0x2_0005, 0x6_0007, 0x30_0001);
    // A new VP owes no redelivery, and the origin takes only 0 and 1.
    assert_eq!(port.get(P, 0, origin), 0);
    assert!(port.check(P, 0, origin, 0) && port.check(P, 0, origin, 1));
    assert!(!port.check(P, 0, origin, 2));
    // The origin marks no delivery but an external interrupt the PIC's.
    for value in [0, nmi, ud] {
        port.set(P, 0, pending, value);
        port.set(P, 0, origin, 1);
        assert_eq!(port.get(P, 0, origin), 0);
    }
    port.set(P, 0, pending, vector);
    port.set(P, 0, origin, 1);
    assert_eq!(port.get(P, 0, origin), 1);
    // Another register's write keeps the mark, the origin's write of 0 drops it, and so does a
    // write of the pending interruption, even of the same delivery: the vLAPIC's then.
    port.set(P, 0, name::RAX.0, 5);
    assert_eq!(port.get(P, 0, origin), 1);
    port.set(P, 0, origin, 0);
    assert_eq!(port.get(P, 0, origin), 0);
    port.set(P, 0, origin, 1);
    port.set(P, 0, pending, vector);
    assert_eq!(port.get(P, 0, origin), 0);
    // A held VP's mark is its record's, which its next run reads.
    port.finalize(P);
    let slot = directory.slot(P.into(), 0);
    for mark in [true, false] {
        assert_eq!(port.hold(P, 0, ME), Ok(()));
        port.set(P, 0, origin, u128::from(mark));
        assert_eq!(port.get(P, 0, origin), u128::from(mark));
        port.release();
        let claim = slot.hold(CPU).expect("an idle VP");
        let rec = claim.get();
        assert_eq!(rec.redo, Some(Injection::Interrupt { vector: 0x30 }));
        assert_eq!(rec.redo_pic, mark);
        slot.park(claim);
    }
}

#[test]
fn a_saved_delivery_keeps_its_pic_origin_through_a_restore_that_writes_it_last() {
    let (mut port, directory, mut frames) = port(1..=12);
    for (i, page) in [(0, RUN_PAGE), (1, [0x82, 0x83]), (2, [0x84, 0x85])] {
        assert_eq!(port.create(&mut frames, P, i, EPT, page, APIC), Ok(()));
    }
    port.finalize(P);
    let (pending, origin) = (
        name::PENDING_INTERRUPTION.0,
        name::PENDING_INTERRUPTION_ORIGIN.0,
    );
    let delivery = 0x30_0001;
    for (i, mark) in [(1, 1), (2, 0)] {
        // VP 0 owes 30H, the PIC's or the vLAPIC's, as a run that cut its delivery short leaves
        // its record.
        assert_eq!(port.hold(P, 0, ME), Ok(()));
        port.set(P, 0, pending, delivery);
        port.set(P, 0, origin, mark);
        port.release();
        // The save makes GetVpRegisters' calls for the two names, under the VP's hold: a read of
        // each.
        assert_eq!(port.hold(P, 0, ME), Ok(()));
        let saved = [port.get(P, 0, pending), port.get(P, 0, origin)];
        port.release();
        assert_eq!(saved, [delivery, mark]);
        // The restore into VP `i` makes SetVpRegisters' calls for the two pairs, the pending
        // interruption's first, under the VP's hold: the read of the pending interruption that the
        // origin's check starts from; the pending interruption's value checks, of the record's
        // pairs and of what the call writes; the APIC side's write of the pairs, which holds
        // neither register; and the record's writes, the pending interruption's, then the origin's.
        let pairs = [(pending, saved[0]), (origin, saved[1])];
        assert_eq!(port.hold(P, i, ME), Ok(()));
        assert_eq!(port.get(P, i, pending), 0, "VP {i} owes nothing yet");
        assert!(port.check(P, i, pending, saved[0]));
        assert!(port.check(P, i, pending, saved[0]));
        assert!(port.set_apic(P, i, &pairs).0);
        port.set(P, i, pending, saved[0]);
        port.set(P, i, origin, saved[1]);
        port.release();
        // VP `i` owes the delivery as VP 0 did: the PIC's only where the save read the mark.
        let slot = directory.slot(P.into(), i.into());
        let claim = slot.hold(CPU).expect("an idle VP");
        let rec = claim.get();
        assert_eq!(rec.redo, Some(Injection::Interrupt { vector: 0x30 }));
        assert_eq!(rec.redo_pic, mark == 1);
        slot.park(claim);
    }
}

#[test]
fn a_setup_apic_restore_updates_only_the_claimed_side_and_its_cached_registers() {
    let (mut port, _, mut frames) = port(1..=8);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    assert_eq!(
        port.create(&mut frames, P, 1, EPT, [0x82, 0x83], APIC),
        Ok(())
    );
    let other = port.get_apic_state(P, 0);
    port.assert(P, 1, 2, ME);
    let mut armed = port.get_apic_state(P, 1);
    (armed[4], armed[32]) = (0x1ff, 0x4_0040); // Enabled, in TSC-deadline mode.
    assert!(port.set_apic_state(P, 1, &armed, true).0);
    assert!(
        port.set_apic(P, 1, &[(name::TSC_DEADLINE.0, 1000), (name::CR8.0, 5)])
            .0
    );
    let mut restored = armed;
    (restored[21], restored[23], restored[32]) = (0, 1, 0x40);
    assert!(!port.set_apic_state(P, 1, &other, true).0, "wrong APIC ID");
    assert!(port.set_apic_state(P, 1, &restored, false).0);
    assert_eq!(port.get_apic_state(P, 1), armed);
    assert_eq!(port.get(P, 1, name::TSC_DEADLINE.0), 1000);
    assert!(port.set_apic_state(P, 1, &restored, true).0);
    assert_eq!(port.get(P, 1, name::TSC_DEADLINE.0), 0);
    assert_eq!(page_cr8(&port, 1), 5);
    assert_eq!(port.get_apic_state(P, 0), other);
    // Each VP's side keeps its APIC state and the registers that it holds, its activity among
    // them, through finalization: VP 0 waits for a SIPI, and VP 1 is active.
    assert!(
        port.set_apic(P, 0, &[(name::INTERNAL_ACTIVITY_STATE.0, 1)])
            .0
    );
    let setup = [port.get_apic(P, 0), port.get_apic(P, 1)];
    assert_eq!((setup[0].activity, setup[1].activity), (1, 0));
    port.finalize(P);
    for (i, state) in [(0, other), (1, restored)] {
        assert_eq!(port.hold(P, i, ME), Ok(()));
        assert_eq!(port.get_apic_state(P, i), state);
        assert_eq!(port.get_apic(P, i), setup[i as usize]);
        port.release();
    }
}

#[test]
fn setup_lint_matches_the_full_pin_id_even_off_the_apic_bus() {
    let (mut port, directory, mut frames) = port(1..=12);
    port.open(2);
    for (p, i, start, activity) in [(P, 7, 0x80, 1), (P, 10, 0x82, 2), (2, 7, 0x84, 2)] {
        assert_eq!(
            port.create(&mut frames, p, i, EPT, [start, start + 1], APIC),
            Ok(())
        );
        assert!(
            port.set_apic(
                p,
                i,
                &[
                    (name::INITIAL_APIC_ID.0, 0x107),
                    (name::APIC_BASE.0, 0xfee0_0000),
                    (name::INTERNAL_ACTIVITY_STATE.0, activity),
                ]
            )
            .0
        );
    }
    let pulse = |port: &mut Port, dest, kind| {
        setup_interrupt(
            port,
            Request {
                kind,
                dest,
                logical: false,
                vector: u32::MAX,
                level: true,
            },
        )
        .unwrap()
    };
    for dest in [7, 0x1_0000_0107] {
        assert!(pulse(&mut port, dest, Kind::Lint1).empty_destination);
    }
    let pic = pulse(&mut port, 0x107, Kind::Lint0);
    assert!(!pic.empty_destination);
    assert_eq!(pic.wake.0, [0; 32]);
    assert_eq!(port.get_apic_state(P, 7)[21] & 4, 0);
    let nmi = pulse(&mut port, 0x107, Kind::Lint1);
    assert!(!nmi.empty_destination);
    let mut wake = [0; 32];
    wake[1] = 1 << 2;
    assert_eq!(
        nmi.wake.0, wake,
        "both take the NMI, only the halted VP wakes"
    );
    assert_eq!(port.get_apic_state(P, 7)[21] & 4, 4);
    assert_eq!(port.get_apic_state(P, 10)[21] & 4, 4);
    assert_eq!(port.get_apic_state(2, 7)[21] & 4, 0);
    assert_eq!(port.empty_destinations(P), 2);
    assert_eq!(port.empty_destinations(2), 0);
    assert!(!directory.slot(P.into(), 7).events().nmi);
    port.finalize(P);
    on_side(directory, 7, |l| assert!(l.nmi));
    on_side(directory, 10, |l| assert!(l.nmi));
}

#[test]
fn setup_lint_uses_each_receivers_lvt_and_preserves_a_latched_init_through_finalize() {
    let (mut port, directory, mut frames) = port(1..=8);
    // Both pins match ID 3. LINT0 delivers different fixed vectors; LINT1 is INIT or masked.
    for (i, start, lint0, lint1) in [(3, 0x80, 0x8041, 0x500), (4, 0x82, 0x52, 0x10000)] {
        assert_eq!(
            port.create(&mut frames, P, i, EPT, [start, start + 1], APIC),
            Ok(())
        );
        assert!(
            port.set_apic(
                P,
                i,
                &[
                    (name::INITIAL_APIC_ID.0, 3),
                    (name::INTERNAL_ACTIVITY_STATE.0, 2),
                    (name::CR8.0, 5),
                ]
            )
            .0
        );
        let mut s = port.get_apic_state(P, i);
        (s[4], s[35], s[36]) = (0x1ff, lint0, lint1);
        assert!(port.set_apic_state(P, i, &s, true).0);
    }
    let mut wake = [0; 32];
    for (kind, bits) in [
        (Kind::Lint0, 0x18),
        (Kind::Lint0, 0x18),
        (Kind::Lint1, 0x08),
    ] {
        wake[0] = bits;
        let out = setup_interrupt(
            &mut port,
            Request {
                kind,
                dest: 3,
                logical: false,
                vector: 0,
                level: false,
            },
        )
        .unwrap();
        assert!(!out.empty_destination);
        assert_eq!(out.wake.0, wake);
    }
    let s = port.get_apic_state(P, 3);
    assert_eq!((s[23], s[15]), (2, 2), "vector 41h in IRR and TMR word 2");
    let other = port.get_apic_state(P, 4);
    assert_eq!((other[23], other[15]), (1 << 18, 0), "edge vector 52h");
    assert_eq!(page_cr8(&port, 3), 5);
    assert_eq!(
        port.get_apic(P, 3).activity,
        2,
        "a pulse latches INIT; it does not apply it"
    );
    assert_eq!(directory.slot(P.into(), 3).events().interrupt, None);
    port.finalize(P);
    on_side(directory, 3, |l| {
        assert!(l.init);
        assert_eq!(l.activity, hv_vp::apic::Activity::Halted);
    });
    on_side(directory, 4, |l| assert!(!l.init));
}

#[test]
fn a_held_stage_b_vp_reads_and_writes_its_apic_state() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    // An INIT and a SIPI are latched at the side.
    on_side(directory, 1, |l| (l.init, l.sipi) = (true, Some(0x9a)));
    assert_eq!(port.hold(P, 1, ME), Ok(()));
    // VP 1's power-up state, in xAPIC mode: its ID in bits 31:24, the version, an SVR of FFh.
    let mut s = port.get_apic_state(P, 1);
    assert_eq!((s[0], s[1], s[4]), (1 << 24, VERSION, 0xff));
    // A state with another version is refused, checked or taken, and keeps the latches.
    s[1] = 0;
    assert!(!port.set_apic_state(P, 1, &s, false).0);
    assert!(!port.set_apic_state(P, 1, &s, true).0);
    on_side(directory, 1, |l| {
        assert_eq!((l.init, l.sipi), (true, Some(0x9a)))
    });
    // One that software-enables the APIC, with vector 30h and an NMI pending, passes the check,
    // which changes nothing, and is then taken: the side reports it back, and drops the latches.
    (s[1], s[4], s[21], s[22]) = (VERSION, 0x1ff, 4, 1 << 16);
    let before = port.get_apic_state(P, 1);
    assert!(port.set_apic_state(P, 1, &s, false).0);
    assert_eq!(port.get_apic_state(P, 1), before);
    on_side(directory, 1, |l| {
        assert_eq!((l.init, l.sipi), (true, Some(0x9a)))
    });
    assert!(port.set_apic_state(P, 1, &s, true).0);
    assert_eq!(port.get_apic_state(P, 1), s);
    port.release();
    on_side(directory, 1, |l| {
        assert_eq!((l.init, l.sipi, l.nmi), (false, None, true))
    });
}

#[test]
fn a_stage_b_vps_timer_has_the_clock_that_its_creation_gives() {
    let (mut port, _, mut frames) = port(1..=8);
    // VP 1's timer counts once every two cycles of the TSC, and VP 2's clock stands still.
    let clock = Some(1 << 63);
    assert_eq!(port.create(&mut frames, P, 1, EPT, RUN_PAGE, clock), Ok(()));
    let page = [0x82, 0x83];
    assert_eq!(port.create(&mut frames, P, 2, EPT, page, APIC), Ok(()));
    for finalized in [false, true] {
        if finalized {
            port.finalize(P);
        }
        for (i, left) in [(1, 2), (2, 4)] {
            if finalized {
                assert_eq!(port.hold(P, i, ME), Ok(()));
            }
            // In periodic mode, from 10, with 4 left.
            TSC.set(1000);
            let mut s = port.get_apic_state(P, i);
            (s[4], s[32], s[40], s[41]) = (0x1ff, 0x2_0060, 10, 4);
            assert!(port.set_apic_state(P, i, &s, true).0);
            assert_eq!(port.get_apic_state(P, i), s);
            // Eight cycles are four ticks of VP 1's clock, and two counts.
            TSC.set(1008);
            s[41] = left;
            assert_eq!(port.get_apic_state(P, i), s);
            if finalized {
                port.release();
            }
        }
    }
}

#[test]
fn an_apic_state_that_changes_the_timers_mode_disarms_its_deadline() {
    let (mut port, directory, mut frames) = port(1..=4);
    assert_eq!(port.create(&mut frames, P, 0, EPT, RUN_PAGE, APIC), Ok(()));
    port.finalize(P);
    arm(directory, 0, 1000);
    assert_eq!(port.hold(P, 0, ME), Ok(()));
    let mut s = port.get_apic_state(P, 0);
    assert_eq!(port.get_apic(P, 0).tsc_deadline, 1000);
    // The same vector in one-shot mode disarms the timer, and the cached deadline follows.
    s[32] = 0x40;
    assert!(port.set_apic_state(P, 0, &s, true).0);
    assert_eq!(port.get(P, 0, name::TSC_DEADLINE.0), 0);
    port.release();
    on_side(directory, 0, |l| {
        assert_eq!(l.vlapic.armed_deadline(), None)
    });
}
