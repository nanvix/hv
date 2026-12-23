// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The calls and pages through which the BSP's cases drive a child (docs/abi.md): the root pages
//! that a case shares with hv and the child, a VP's run page, and the partition, memory, and VP
//! calls on them. The cases check each call's outcome themselves.

use core::cell::UnsafeCell;

use hv_abi::event::{TranslateFlags, TranslateResult};
use hv_abi::hypercall::{CallCode, Control, PAGE_SIZE, Status};
use hv_abi::memory::WITHDRAW_MAX_REPS;
use hv_abi::message::{InterceptHeader, IoPortIntercept, MessageType};
use hv_abi::policy::CpuidEntry;
use hv_abi::register::{PendingInterruption, RegisterName};
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::vp::DispatchOutcome;

use crate::catch::Exception;
use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};

#[repr(C, align(4096))]
struct Page([u8; PAGE_SIZE]);

/// `N` root pages that a case shares with hv and its child, which maps them: the case writes them
/// before the child runs, and reads them once a dispatch or a call that writes them has ended.
pub struct Pages<const N: usize>(UnsafeCell<[Page; N]>);

// SAFETY: only the BSP's cases use the pages, one call at a time, or an AP's call while the BSP
// waits for it.
unsafe impl<const N: usize> Sync for Pages<N> {}

impl<const N: usize> Pages<N> {
    pub const fn new() -> Self {
        Self(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; N]))
    }

    /// Page `i`.
    pub fn page(&self, i: usize) -> *mut u8 {
        assert!(i < N);
        self.0.get().cast::<Page>().wrapping_add(i).cast()
    }

    /// The frame number of page `i`.
    pub fn frame(&self, i: usize) -> u64 {
        hypercall::physical(self.page(i)) >> 12
    }

    /// Writes `bytes` at `offset` in page `i`.
    pub fn write<const M: usize>(&self, i: usize, (offset, bytes): (usize, [u8; M])) {
        assert!(offset + M <= PAGE_SIZE);
        for (k, byte) in bytes.into_iter().enumerate() {
            // SAFETY: the page is the case's, and the child doesn't run now.
            unsafe { self.page(i).add(offset + k).write_volatile(byte) };
        }
    }

    /// Fills page `i` with `byte`.
    pub fn fill(&self, i: usize, byte: u8) {
        for k in 0..PAGE_SIZE {
            // SAFETY: the page is the case's, and the child doesn't run now.
            unsafe { self.page(i).add(k).write_volatile(byte) };
        }
    }

    /// MapGpaPages of page `i` at guest page `page` of `child`, with rights `rights`.
    pub fn map(&self, child: u64, page: u64, i: usize, rights: u64) -> Status {
        let Some(control) = Control::rep(CallCode::MAP_GPA_PAGES, 1) else {
            return hypercall::RAISED;
        };
        // SAFETY: the page is the case's, which it shares with the child, and the payload reads
        // and writes it only through volatile accesses while the child doesn't run.
        status(unsafe { hypercall::paged(control, [child, page, rights, self.frame(i)]) })
    }
}

/// A VP's run page: its control page, where hv leaves the message that ended a dispatch, and its
/// register page (hv-abi's `run_page`).
pub struct RunPage(UnsafeCell<[Page; 2]>);

// SAFETY: only the BSP's cases use the run page, one call at a time, or an AP's call while the
// BSP waits for it.
unsafe impl Sync for RunPage {}

impl RunPage {
    pub const fn new() -> Self {
        Self(UnsafeCell::new([const { Page([0; PAGE_SIZE]) }; 2]))
    }

    /// The control page.
    fn control_page(&self) -> *mut ControlPage {
        self.0.get().cast()
    }

    /// The register page, which hv rewrites when a dispatch ends, and reads, with the fields that
    /// it marks dirty, when the next one starts.
    pub fn registers(&self) -> *mut RegisterPage {
        self.0.get().cast::<Page>().wrapping_add(1).cast()
    }

    /// CreateVp of VP `vp` of `child`, with this run page.
    pub fn create_vp(&self, child: u64, vp: u64) -> Status {
        let frame = |page: *mut u8| hypercall::physical(page) >> 12;
        let control = frame(self.control_page().cast());
        let registers = frame(self.registers().cast());
        let input = [child, vp, control, registers];
        // SAFETY: CreateVp makes the run page's frames the VP's, which the payload only reads and
        // writes as hv's run page.
        status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) })
    }

    /// The control page, as hv left it.
    pub fn control(&self) -> ControlPage {
        // SAFETY: hv writes the control page only while a dispatch runs.
        unsafe { self.control_page().read_volatile() }
    }

    /// Sets the control page's `armed`, the root's TSC at which hvdrv armed its timer for a stage B
    /// VP, or 0 for none, as hvdrv does when it arms its timer, and once that fired.
    pub fn set_armed(&self, armed: u64) {
        // SAFETY: the control page is the VP's, which hv reads only while a dispatch runs, and no
        // dispatch runs now.
        unsafe { (&raw mut (*self.control_page()).armed).write_volatile(armed) };
    }

    /// Has the VP's next dispatch take `event` from the control page's injection, as a VMM hands hv
    /// an event to inject.
    pub fn inject(&self, event: PendingInterruption) {
        // SAFETY: as in `set_armed`.
        unsafe { (&raw mut (*self.control_page()).injection).write_volatile(event) };
    }

    /// Asks hv for the interrupt window at priority 0 while the VP runs, or no longer.
    pub fn ask_window(&self, asks: bool) {
        // SAFETY: as in `set_armed`.
        unsafe { (&raw mut (*self.control_page()).interrupt_window).write_volatile(asks.into()) };
    }

    /// The last dispatch's exit, if it's a HLT's: its message's payload.
    pub fn halt(&self) -> Option<InterceptHeader> {
        let message = self.control().message;
        // SAFETY: the payload holds at least an InterceptHeader, which is plain data.
        let header = unsafe {
            message
                .payload
                .as_ptr()
                .cast::<InterceptHeader>()
                .read_unaligned()
        };
        (message.header.kind == MessageType::X64_HALT).then_some(header)
    }

    /// The last dispatch's exit, if it's a port access: its message's payload.
    pub fn io(&self) -> Option<IoPortIntercept> {
        let message = self.control().message;
        // SAFETY: the payload holds at least an IoPortIntercept, which is plain data.
        let io = unsafe {
            message
                .payload
                .as_ptr()
                .cast::<IoPortIntercept>()
                .read_unaligned()
        };
        (message.header.kind == MessageType::X64_IO_PORT_INTERCEPT).then_some(io)
    }

    /// The last dispatch's exit, if it's a write to `port`: the OUT's IP, RAX, and length.
    pub fn port_write(&self, port: u16) -> Option<(u64, u64, u64)> {
        let io = self.io().filter(|io| io.port == port)?;
        Some((
            io.header.rip,
            io.rax,
            u64::from(io.header.instruction_length_and_cr8 & 0xf),
        ))
    }

    /// After a dispatch that ended with `outcome`, the doubleword that the VP wrote to `port`, if it
    /// ended there; the VMM then completes the write, moving RIP past it.
    pub fn written(&self, port: u16, outcome: Result<DispatchOutcome, Status>) -> Option<u64> {
        let exited = outcome == Ok(DispatchOutcome::EXIT);
        let (rip, rax, len) = self.port_write(port).filter(|_| exited)?;
        self.set_rip(rip + len);
        Some(rax & 0xffff_ffff)
    }

    /// If the last dispatch's exit is a write to `port` by an OUT of `len` bytes, completes it, as
    /// the VMM does, and returns EAX. An OUT of another length means that something faulted or got
    /// through, and completing it would leave the VP spinning for the next dispatch.
    pub fn complete(&self, port: u16, len: u64) -> Option<u64> {
        let (rip, rax, wrote) = self.port_write(port)?;
        if wrote != len {
            return None;
        }
        self.set_rip(rip + len);
        Some(rax & 0xffff_ffff)
    }

    /// The VP's RIP, from its register page.
    pub fn rip(&self) -> u64 {
        // SAFETY: hv writes the register page only while a dispatch runs.
        unsafe { (&raw const (*self.registers()).rip).read_volatile() }
    }

    /// Sets the VP's RIP through its register page, as a VMM that completes an instruction does.
    pub fn set_rip(&self, rip: u64) {
        let registers = self.registers();
        // SAFETY: the register page is the VP's, which hv rewrote when the last dispatch ended,
        // and no dispatch runs now.
        unsafe {
            (&raw mut (*registers).rip).write_volatile(rip);
            let dirty = (&raw const (*registers).dirty).read_volatile();
            (&raw mut (*registers).dirty)
                .write_volatile(dirty | RegisterPage::DIRTY_INSTRUCTION_POINTER);
        }
    }

    /// Sets the VP's general registers through its register page: each `(index, value)` sets the
    /// register at `index` in the page's order, RAX 0, RCX 1, RDX 2, RBX 3, RSP 4, and so on, and
    /// the others stay as they are.
    pub fn set_gp<const N: usize>(&self, values: [(usize, u64); N]) {
        let registers = self.registers();
        // SAFETY: as in `set_rip`.
        unsafe {
            let mut gp = (&raw const (*registers).gp).read_volatile();
            for (index, value) in values {
                gp[index] = value;
            }
            (&raw mut (*registers).gp).write_volatile(gp);
            let dirty = (&raw const (*registers).dirty).read_volatile();
            (&raw mut (*registers).dirty)
                .write_volatile(dirty | RegisterPage::DIRTY_GENERAL_PURPOSE);
        }
    }

    /// Sets the VP's RSP through its register page, the other general registers as they are.
    pub fn set_rsp(&self, rsp: u64) {
        self.set_gp([(4, rsp)]);
    }
}

/// The fast call `code` with `rdx` and `r8`.
pub fn fast(code: CallCode, rdx: u64, r8: u64) -> Result<Regs, Exception> {
    // SAFETY: the fast VP and partition calls touch none of the root's memory but a VP's run page,
    // which the payload shares with hv as its run page.
    unsafe { hypercall::call(Control::fast(code), rdx, r8) }
}

/// A call's status, or [`hypercall::RAISED`].
pub fn status(regs: Result<Regs, Exception>) -> Status {
    hypercall::outcome(regs).0
}

/// UnmapGpaPages of guest page `page` of `child`.
pub fn unmap(child: u64, page: u64) -> Status {
    let Some(control) = Control::rep(CallCode::UNMAP_GPA_PAGES, 1) else {
        return hypercall::RAISED;
    };
    // SAFETY: UnmapGpaPages touches none of the root's memory.
    status(unsafe { hypercall::paged(control, [child, page, 0]) })
}

/// DispatchVp of VP `vp` of `child`: its outcome, or the status that it failed with.
pub fn dispatch(child: u64, vp: u64) -> Result<DispatchOutcome, Status> {
    match fast(CallCode::DISPATCH_VP, child, vp) {
        Ok(regs) if regs.result.status() == Status::SUCCESS => Ok(DispatchOutcome(regs.rdx)),
        regs => Err(status(regs)),
    }
}

/// Register `name` of VP 0 of `child`, through GetVpRegisters.
pub fn register(child: u64, name: RegisterName) -> Result<u64, Status> {
    vp_register(child, 0, name)
}

/// Register `name` of VP `vp` of `child`, through GetVpRegisters.
pub fn vp_register(child: u64, vp: u32, name: RegisterName) -> Result<u64, Status> {
    let input = [child, u64::from(vp) | 1 << 32, u64::from(name.0)];
    // SAFETY: GetVpRegisters writes only the output page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_REGISTERS), input) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// All 128 bits of register `name` of VP 0 of `child`, through GetVpRegisters.
pub fn wide_register(child: u64, name: RegisterName) -> Result<u128, Status> {
    let low = register(child, name)?;
    Ok(u128::from(low) | u128::from(hypercall::output(1)) << 64)
}

/// Sets register `name` of VP 0 of `child` to `value`, through SetVpRegisters.
pub fn set_register(child: u64, name: RegisterName, value: u64) -> Status {
    set_registers(child, &[(name, value, 0)])
}

/// SetVpRegisters of VP 0 of `child`, with each register's name and the low and high quadwords of
/// its value: the call's status.
pub fn set_registers(child: u64, registers: &[(RegisterName, u64, u64)]) -> Status {
    set_vp_registers(child, 0, registers)
}

/// SetVpRegisters of VP `vp` of `child`, as [`set_registers`].
pub fn set_vp_registers(child: u64, vp: u32, registers: &[(RegisterName, u64, u64)]) -> Status {
    let header = [child, u64::from(vp) | (registers.len() as u64) << 32];
    let words = registers
        .iter()
        .flat_map(|&(name, low, high)| [u64::from(name.0), 0, low, high]);
    let set = Control::simple(CallCode::SET_VP_REGISTERS);
    // SAFETY: SetVpRegisters writes none of the root's memory but the VP's register page and the
    // pages that a register enables in the child's memory, such as the hypercall page, which are
    // the case's [`Pages`].
    status(unsafe { hypercall::paged(set, header.into_iter().chain(words)) })
}

/// SetVpCpuid of `entries`, as (leaf, subleaf, EAX, EBX, ECX, EDX), each for its subleaf alone,
/// for VP `vp` of `child`.
pub fn set_cpuid(child: u64, vp: u32, entries: &[[u32; 6]]) -> Status {
    let pair = |low: u32, high: u32| u64::from(low) | u64::from(high) << 32;
    let header = [child, pair(vp, entries.len() as u32)];
    let words = entries.iter().flat_map(|&[leaf, subleaf, a, b, c, d]| {
        [
            pair(leaf, subleaf),
            pair(CpuidEntry::SUBLEAF_SIGNIFICANT, a),
            pair(b, c),
            pair(d, 0),
        ]
    });
    let control = Control::simple(CallCode::SET_VP_CPUID);
    // SAFETY: SetVpCpuid writes none of the root's memory.
    status(unsafe { hypercall::paged(control, header.into_iter().chain(words)) })
}

/// TranslateGva of guest-virtual page `page` of VP 0 of `child`, with `flags`: the walk's result
/// code and guest-physical page, or the status that the call failed with.
pub fn translate(
    child: u64,
    page: u64,
    flags: TranslateFlags,
) -> Result<(TranslateResult, u64), Status> {
    let input = [child, 0, flags.0, page];
    // SAFETY: TranslateGva writes only the output page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::TRANSLATE_GVA), input) }) {
        Status::SUCCESS => Ok((
            TranslateResult(hypercall::output(0) as u32),
            hypercall::output(1),
        )),
        status => Err(status),
    }
}

/// Withdraws hv's pool until it's empty: the status that ended it, NO_RESOURCES unless a call
/// failed otherwise, how many pages came back, and whether they're exactly `pool`'s pages, each
/// once.
pub fn withdraw_all<const N: usize>(pool: &Frames<N>) -> (Status, usize, bool) {
    let mut back = [false; N];
    let mut exact = true;
    let mut withdrawn = 0;
    for _ in 0..=N / usize::from(WITHDRAW_MAX_REPS) + 1 {
        let (status, reps) = hypercall::withdraw(WITHDRAW_MAX_REPS);
        for i in 0..usize::from(reps) {
            let frame = hypercall::output(i);
            match (0..N).find(|&k| pool.frame(k) == frame) {
                Some(k) if !back[k] => back[k] = true,
                _ => exact = false,
            }
        }
        withdrawn += usize::from(reps);
        if status != Status::SUCCESS {
            return (status, withdrawn, exact && back.iter().all(|&back| back));
        }
    }
    (Status::SUCCESS, withdrawn, false)
}

/// Withdraws the pool's pages, which must be exactly `pool`'s, those that the case deposited.
pub fn withdraw<const N: usize>(h: &mut Harness, pool: &Frames<N>) {
    let (status, withdrawn, exact) = withdraw_all(pool);
    h.check(
        format_args!(
            "WithdrawMemory gives back exactly the pages that the case deposited ({withdrawn} of \
             {N}, then {status:?})"
        ),
        status == Status::NO_RESOURCES && exact,
    );
}
