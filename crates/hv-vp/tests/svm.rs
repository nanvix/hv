// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VP port (`vps::Children`) over a child VP's control block shaped as SVM's
//! (docs/architecture/svm-control-blocks.md, "Control blocks"). Both backends present hv-virt's
//! view, so the port places each register as on VMX (`vps::regs::locate`). SVM keeps no bit of
//! CR0 or CR4 set in it (`ControlBlock::fixed`), and its entry checks refuse some states that VMX's
//! take. Its block keeps the view's bits that the VMCB can't hold beside the VMCB, so that what a
//! VMM writes reads back, as the mock that stands for it here does.
//!
//! SVM's other differences don't reach the port. DR7, which SVM's backend switches, is a block
//! register on both backends, and IA32_DEBUGCTL isn't one of v0's registers. The SYSCALL MSRs and
//! KernelGsBase stay in the VP's record on both, and SVM's glue copies them to and from the VMCB.

#[path = "../../hv-virt/tests/mock/mod.rs"]
#[allow(dead_code)]
mod mock;

use std::alloc::{Layout, alloc_zeroed};
use std::cell::Cell;

use hv_abi_verus::register::register_name as name;
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
use hv_mm::region::{Region, RegionKind};
use hv_mm::table::FrameTable;
use hv_paging::mem::DirectMem;
use hv_partition::ports::{CurrentRoot, HostRam, Stores, Vps};
use hv_spec::prim::{Gfn, Mapping};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::{Interruptibility, Plan};
use hv_virt::guest::{Activity, Fixed, Owned, Reg, Segment};
use hv_vp::directory::{Directory, Records};
use hv_vp::exits::MsrRules;
use hv_vp::record::Record;
use hv_vp::switch::ChildFilter;
use hv_vp::vps::Children;
use hv_vp::vps::blocks::Blocks;
use vstd::prelude::{Ghost, Map, Tracked};
use vstd::raw_ptr::PointsTo;

/// The child that the tests give VPs, the partition identifiers that the port has, its CPUs, and
/// the one that looks at a VP's block, as a dispatch there would.
const P: u16 = 1;
const IDS: u16 = 2;
const CPUS: u64 = 4;
/// The switched MSRs' rules of the CPUs that run the VPs: AMD's, with 4-level paging, which take
/// STAR's bits 31:0 as legacy mode's SYSCALL target.
const RULES: MsrRules = MsrRules {
    la57: false,
    star_low_reserved: false,
};
const CPU: u64 = 2;
/// The root of the child's nested tables (SVM: its NPT), and the run pages of VPs 0 and 1.
const NESTED_ROOT: (u64, Tracked<CurrentRoot<'static>>) = (0x10_0000, Tracked::assume_new());
const RUN_PAGES: [[u64; 2]; 2] = [[0x80, 0x81], [0x82, 0x83]];
/// The RAM frames of the tests' physical memory, from frame 0.
const FRAMES: u64 = 0x10;

thread_local! {
    /// Where this thread's test keeps its physical memory: physical address `a` is at this plus `a`.
    static RAM: Cell<u64> = const { Cell::new(0) };
}

/// A child VP's control block as SVM's backend presents it: hv-virt's mock block, which keeps
/// every register of the view as written, with no bit that the backend keeps set.
struct SvmBlock(mock::Block);

impl ControlBlock for SvmBlock {
    type Filter = mock::Filter;

    fn fixed() -> Fixed {
        Fixed {
            cr0: 0,
            cr4: 0,
            efer: 0,
        }
    }

    fn syscall_in_block() -> bool {
        true
    }

    fn reg(&self, r: Reg) -> u64 {
        self.0.reg(r)
    }

    fn set_reg(&mut self, r: Reg, v: u64) {
        self.0.set_reg(r, v);
    }

    fn activity(&self) -> Activity {
        self.0.activity()
    }

    fn set_activity(&mut self, a: Activity) {
        self.0.set_activity(a);
    }

    fn interruptibility(&self) -> Interruptibility {
        self.0.interruptibility()
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool) {
        self.0.set_blocking(shadow, nmi_blocked);
    }

    fn set_plan(&mut self, p: Plan) {
        self.0.set_plan(p);
    }

    fn set_intercepts(&mut self, x: Intercepts) {
        self.0.set_intercepts(x);
    }

    fn set_filter(&mut self, filter: &mock::Filter) {
        self.0.set_filter(filter);
    }

    fn cr_ownership(&self) -> (Owned, Owned) {
        self.0.cr_ownership()
    }

    fn set_cr_ownership(&mut self, cr0: Owned, cr4: Owned) {
        self.0.set_cr_ownership(cr0, cr4);
    }

    fn set_timer(&mut self, deadline: Option<u64>) {
        self.0.set_timer(deadline);
    }

    fn set_tsc_offset(&mut self, offset: u64) {
        self.0.set_tsc_offset(offset);
    }

    fn nested_root(&self) -> u64 {
        self.0.nested_root()
    }

    fn vp_tag(&self) -> u64 {
        self.0.vp_tag()
    }

    fn set_translation(&mut self, nested_root: u64, vp_tag: u64) {
        self.0.set_translation(nested_root, vp_tag);
    }
}

/// The tests' records, in their physical memory, and their CPUs, which force no exit on, read none
/// of the root's memory, and panic where hv would stop.
struct Host;

impl Records<Record<SvmBlock>> for Host {
    fn exec_page<T>(frame: u64) -> *mut T {
        assert!(size_of::<T>() <= 4096, "a record fits its frame");
        (RAM.with(Cell::get) + frame) as *mut T
    }

    unsafe fn take<T>(_: u64) -> Tracked<PointsTo<T>> {
        Tracked::assume_new()
    }
}

impl Blocks<SvmBlock> for Host {
    fn child_filter() -> ChildFilter {
        ChildFilter { spec_ctrl: true }
    }

    unsafe fn fresh(region: u64) -> SvmBlock {
        let mut b = mock::Block::for_child(region, Self::forced());
        b.set_filter(&mock::Filter::build(&Self::child_filter()));
        SvmBlock(b)
    }

    fn retire(_: SvmBlock) {}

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

    unsafe fn write_root(_: u64, _: &[u8]) {
        unreachable!()
    }

    unsafe fn write_root_word(_: &mut Stores, _: usize, _: u64) {
        unreachable!()
    }

    fn hypercall_instruction() -> [u8; 3] {
        unreachable!()
    }

    fn cpuid(_: u32, _: u32) -> [u32; 4] {
        [0; 4]
    }

    fn tsc() -> u64 {
        0
    }

    fn kick_runner(_: usize) {
        unreachable!()
    }

    fn defer_tsc_rearms(words: &[u64], _: hv_vp::directory::rearm::RearmCpus) {
        assert!(words.iter().all(|&word| word == 0));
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

type Port = Children<SvmBlock, Host>;
type VpDirectory = Directory<Record<SvmBlock>, Host>;

/// The port, with VPs 0 to `count - 1` of child `P` in setup, at most two, over a directory, and
/// hv-mm's pool over this thread's physical memory, which holds their four frames each.
fn vps(count: u32) -> (Port, &'static VpDirectory) {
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
    for frame in 1..=8 {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    let directory: &'static VpDirectory =
        // As SVM's processors, which map the children's shared tag to ASIDs.
        Box::leak(Box::new(Directory::new(IDS.into(), CPUS, RULES, false)));
    let mut port = Children::new::<mock::Cpu>(directory, IDS, Ghost::assume_new());
    port.open(P);
    for i in 0..count {
        let run_page = RUN_PAGES[i as usize];
        let made = port.create(&mut frames, P, i, NESTED_ROOT, run_page, None);
        assert!(made.is_ok());
    }
    (port, directory)
}

/// Sets register `n` of VP `i` of `P` to `value`, which the port takes.
fn set(port: &mut Port, i: u32, n: u32, value: u128) {
    assert!(port.check(P, i, n, value), "{n:#x} takes {value:#x}");
    port.set(P, i, n, value);
}

/// What `look` sees of the control block of VP `i` of `P`, finalized, held on `CPU`.
fn block<T>(directory: &VpDirectory, i: u32, look: impl FnOnce(&SvmBlock) -> T) -> T {
    let slot = directory.slot(P.into(), i.into());
    let claim = slot.hold(CPU).unwrap();
    let seen = look(&claim.get().block);
    slot.park(claim);
    seen
}

#[test]
fn a_vmm_sets_a_star_with_bits_31_0_which_amds_cpus_take() {
    let (mut port, _) = vps(1);
    set(&mut port, 0, name::STAR.0, 0x0023_0010_0003_0004);
    assert_eq!(port.get(P, 0, name::STAR.0), 0x0023_0010_0003_0004);
}

#[test]
fn a_child_runs_with_its_own_cr0_and_cr4_bits_but_cd_nw_and_mce() {
    let (mut port, directory) = vps(2);
    // VP 0 keeps its reset values, and VP 1 takes a VMM's.
    set(&mut port, 1, name::CR0.0, 0x11);
    set(&mut port, 1, name::CR4.0, 0x20);
    let read = |i| (port.get(P, i, name::CR0.0), port.get(P, i, name::CR4.0));
    assert_eq!([read(0), read(1)], [(0x6000_0010, 0), (0x11, 0x20)]);
    port.finalize(P);
    // Each runs with CD and NW clear and MCE set, and with neither NE nor VMXE, which VMX's backend
    // adds.
    let runs = |i| block(directory, i, |b| (b.reg(Reg::Cr0), b.reg(Reg::Cr4)));
    assert_eq!([runs(0), runs(1)], [(0x10, 0x40), (0x11, 0x60)]);
}

#[test]
fn a_vmm_reads_back_the_states_that_only_svms_entry_checks_refuse() {
    // A segment register's value, with a limit of FFFFh and a null selector.
    let segment = |base: u64, attributes: u16| {
        u128::from(base) | 0xffff << 64 | u128::from(attributes) << 112
    };
    // Each register, the value that the port takes, and the part of the block that holds what
    // SVM's entry checks refuse there, which VMX's take.
    let cases: [(u32, u128, Reg, u64); 5] = [
        // The processor holds bits 15:0 of SYSENTER_CS, and 31:0 of SYSENTER_EIP.
        (name::SYSENTER_CS.0, 0x1_0008, Reg::SysenterCs, 0x1_0008),
        (
            name::SYSENTER_EIP.0,
            0x7fff_0000_1000,
            Reg::SysenterEip,
            0x7fff_0000_1000,
        ),
        // It holds bits 31:0 of DS's base, and loads LDTR's only if it's canonical, whether the
        // segment is usable or not, where VMX's checks skip unusable ones.
        (
            name::DS.0,
            segment(1 << 32, 0),
            Reg::Base(Segment::Ds),
            1 << 32,
        ),
        (
            name::LDTR.0,
            segment(1 << 63, 0),
            Reg::Base(Segment::Ldtr),
            1 << 63,
        ),
        // It doesn't observe AVL, which the attributes' one form that the backend fills has clear.
        (
            name::ES.0,
            segment(0, 0x1093),
            Reg::Attributes(Segment::Es),
            0x1093,
        ),
    ];
    let (mut port, directory) = vps(1);
    for (n, value, ..) in cases {
        set(&mut port, 0, n, value);
    }
    for (n, value, ..) in cases {
        assert_eq!(port.get(P, 0, n), value, "{n:#x}");
    }
    // The block holds each as written, so SVM's entry checks see it: DispatchVp then refuses the
    // VP as invalid, and runs nothing, until its VMM sets a state that SVM can load.
    port.finalize(P);
    for (n, _, r, v) in cases {
        assert_eq!(block(directory, 0, |b| b.reg(r)), v, "{n:#x}");
    }
    // EFER.SVME, which SVM keeps out of the view, the port refuses itself: no child's CPUID
    // reports SVM.
    assert!(!port.check(P, 0, name::EFER.0, 1 << 12));
}
