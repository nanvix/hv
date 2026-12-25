// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Stage B: partitions whose VPs' APICs hv keeps (`FLAG_APIC`), and whose halted VPs' threads
//! sleep in hvdrv until a wake, against the fake hv's stage B VPs: one whose RAX is `HALT` halts
//! at every dispatch, one whose RAX is `WAKE` wakes the VPs in its RBX's bits, and one whose RAX
//! is `SHUT` reports that wake set with a shutdown exit. `TIMER` halts until a deadline RBX
//! cycles ahead, and then exits; `PAST` does with a deadline that passes before hvdrv can arm its
//! timer, and `LATE` with one that has passed as hv reports it. One whose RAX is `TICK` runs on, with
//! deadlines RBX cycles apart. The fake's `ASSERT_VIRTUAL_INTERRUPT` names the halted VPs among those
//! that its destination names.

use std::{
    fs::File,
    io,
    mem::offset_of,
    process,
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::Duration,
};

use crate::{
    EINTR, EINVAL, ENOENT, Outcome, call, cookies, fails,
    hv_abi::{
        event::{
            AssertInterruptInput, AssertVirtualInterruptInput, InterruptControl, InterruptType,
        },
        hypercall::{CallCode, Status},
        message::MessageType,
        partition::{CreatePartitionInput, PartitionId},
        register::{RegisterAssoc, RegisterName},
        run_page::ControlPage,
        vp::{VpIndex, VpRegistersHeader, WakeSet},
    },
    hvcall::{EOPNOTSUPP, hvcall, vp_stats},
    open,
    partitions::{delete, finalize},
    run::{RAX, SIGUSR1, on_signal, pthread_kill, pthread_self, run_vp, signal, wait},
    uapi,
    vps::{RunPage, create_vp, run_page},
};

/// The fake hv's RAX commands (see `tests/fake_hv.rs`).
const HALT: u64 = 0x544c_4148;
const WAKE: u64 = 0x454b_4157;
const SHUT: u64 = 0x5455_4853;
const TIMER: u64 = 0x524d_4954;
const PAST: u64 = 0x5453_4150;
const LATE: u64 = 0x4554_414c;
const TICK: u64 = 0x4b43_4954;
const RCX: usize = RAX + size_of::<u64>();
const RBX: usize = RAX + 3 * size_of::<u64>();
const DEADLINE: usize = offset_of!(ControlPage, deadline);
const ARMED: usize = offset_of!(ControlPage, armed);
/// How long a halted VP must make no dispatch, as its thread sleeps.
const ASLEEP: Duration = Duration::from_millis(100);
/// What [`assert_virtual`]'s output holds until hvdrv copies hv's out: neither the ones that the
/// fake hv writes for a failed call, nor an empty set.
const UNTOUCHED: WakeSet = WakeSet([0x5a; 32]);

/// Creates a partition with `flags`, under a new cookie of the calling thread's where it needs one;
/// returns the result, the partition's ID, and the status.
fn create(file: &File, flags: u64) -> (io::Result<()>, u64, u16) {
    let mut arg = uapi::CreatePartition {
        flags,
        ..Default::default()
    };
    let result = cookies::fresh().and_then(|()| call(file, uapi::CREATE_PARTITION, &mut arg));
    (result, arg.partition, arg.status)
}

/// A finalized stage B partition with VPs 0 and 1, and their run pages.
fn stage_b(file: &File) -> Result<(u64, Vec<RunPage>), String> {
    let (result, id, _) = create(file, CreatePartitionInput::FLAG_APIC);
    result.map_err(|e| format!("CREATE_PARTITION in stage B: {e}"))?;
    let mut pages = Vec::new();
    for vp in 0..2 {
        let (result, offset, _) = create_vp(file, id, vp);
        result.map_err(|e| format!("CREATE_VP {vp}: {e}"))?;
        pages.push(run_page(file, offset)?);
    }
    finalize(file, id)
        .0
        .map_err(|e| format!("FINALIZE_PARTITION: {e}"))?;
    Ok((id, pages))
}

/// `CREATE_PARTITION` takes stage B's flag, which the fake hv's features have, and no other.
pub(crate) fn partitions(file: &File) -> Outcome {
    for flags in [2, CreatePartitionInput::FLAG_APIC | 2, 1 << 63] {
        let (result, _, status) = create(file, flags);
        fails(result, EINVAL, &format!("flags {flags:#x}"))?;
        if status != 0 {
            return Err(format!("flags {flags:#x}: status {status:#x}"));
        }
    }
    let (result, id, _) = create(file, CreatePartitionInput::FLAG_APIC);
    result.map_err(|e| format!("CREATE_PARTITION in stage B: {e}"))?;
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// A halted VP's thread sleeps until an interrupted return, a shutdown exit, or `ASSERT_INTERRUPT`
/// names it. A signal ends its run.
pub(crate) fn wakes(file: &File) -> Outcome {
    let (id, pages) = stage_b(file)?;
    pages[1].write(RAX, HALT);
    let dispatches = || vp_stats(file, id, 1).map(|stats| stats.dispatches);
    let (result, status) = running(file, id, 1, || {
        asleep(&dispatches, 1, "halting")?;
        // VP 0's wake set names VP 1, and VPs that the partition doesn't have.
        pages[0].write(RAX, WAKE);
        pages[0].write(RBX, (1u64 << 1) | (1 << 7) | (1 << 63));
        run_vp(file, id, 0)
            .0
            .map_err(|e| format!("RUN_VP of VP 0: {e}"))?;
        asleep(&dispatches, 2, "a wake from VP 0's return")?;
        // Only the VP that the call names wakes.
        assert_interrupt(file, id, 0)?;
        asleep(&dispatches, 2, "an interrupt for VP 0")?;
        assert_interrupt(file, id, 1)?;
        asleep(&dispatches, 3, "a wake from ASSERT_INTERRUPT")?;
        // The IPI was received before the sender shut down. Neither result may replace the other.
        pages[0].write(RAX, SHUT);
        let (result, status) = run_vp(file, id, 0);
        result.map_err(|e| format!("RUN_VP of the shutting-down sender: {e}"))?;
        let kind: MessageType = pages[0].read(offset_of!(ControlPage, message.header.kind));
        if status != 0 || kind != MessageType::UNRECOVERABLE_EXCEPTION {
            return Err(format!(
                "sender shutdown: status {status:#x}, message {kind:?}"
            ));
        }
        asleep(&dispatches, 4, "a wake from VP 0's shutdown exit")
    })?;
    stopped(result, status)?;
    drop(pages);
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// A halted VP's thread wakes at the run page's deadline, at which hvdrv arms its timer, as the
/// run page's `armed` tells hv; a deadline beyond the TSC's reach arms nothing. One that has
/// passed, whether the thread slept until then or not, arms nothing either, tells hv 0, and
/// doesn't put the thread to sleep. Setting a VP's TSC wakes the partition's halted VPs, since it
/// moves their deadlines.
pub(crate) fn timer(file: &File) -> Outcome {
    let (id, pages) = stage_b(file)?;
    // For `TIMER`: 20 ms ahead, at the fake hv's 1 GHz.
    pages[0].write(RBX, 20_000_000u64);
    // The VP exits once its deadline has passed, with a halt only if hvdrv then told hv 0.
    for (exits, (command, what)) in (1..).zip([
        (TIMER, "a deadline that passes in the thread's sleep"),
        (PAST, "a deadline that passes before it's armed"),
        (LATE, "a deadline that has passed"),
    ]) {
        pages[0].write(RAX, command);
        let (result, status) = running(file, id, 0, || {
            wait(what, || Ok(vp_stats(file, id, 0)?.vmm_exits == exits))
        })?;
        result.map_err(|e| format!("a run with {what}: {e}"))?;
        let kind: MessageType = pages[0].read(offset_of!(ControlPage, message.header.kind));
        if status != 0 || kind != MessageType::X64_HALT {
            return Err(format!("{what}: status {status:#x}, message {kind:?}"));
        }
    }
    let dispatches = || vp_stats(file, id, 1).map(|stats| stats.dispatches);
    for (ahead, what) in [
        (60_000_000_000, "a minute ahead"),
        (u64::MAX, "beyond the TSC"),
    ] {
        pages[1].write(RAX, TIMER);
        pages[1].write(RBX, ahead);
        let before = dispatches()?;
        let (result, status) = running(file, id, 1, || {
            asleep(&dispatches, before + 1, what)?;
            let (deadline, armed) = (pages[1].read::<u64>(DEADLINE), pages[1].read::<u64>(ARMED));
            if deadline == 0 || armed != deadline {
                return Err(format!("{what}: deadline {deadline:#x}, armed {armed:#x}"));
            }
            // VP 0's TSC wakes VP 1, which halts again.
            set_tsc(file, id, 0)?;
            asleep(
                &dispatches,
                before + 2,
                "a wake from a TSC's SET_VP_REGISTERS",
            )
        })?;
        stopped(result, status).map_err(|e| format!("{what}: {e}"))?;
    }
    drop(pages);
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// Once hvdrv knows the pace of a VP's deadlines, it arms its timer for the next one as each passes,
/// and tells hv so in the run page's `armed`, which the fake hv checks at 20 ticks. The VP then sets
/// no other deadline and halts, so hvdrv's timer for the next one must wake its thread, and only
/// once, since hvdrv expects none after that.
pub(crate) fn pace(file: &File) -> Outcome {
    let (id, pages) = stage_b(file)?;
    pages[0].write(RAX, TICK);
    // 40 ms, at the fake hv's 1 GHz.
    pages[0].write(RBX, 40_000_000u64);
    let (result, status) = running(file, id, 0, || {
        // On a slow machine, hvdrv may get no time to arm its last timer, and an older one that it
        // left in place may come late enough to pass for it. So hvdrv's must come in two tries of ten.
        let mut came = 0;
        for _ in 0..10 {
            wait("a VP's ticks", || Ok(pages[0].read::<u64>(RAX) != TICK))?;
            let rcx: u64 = pages[0].read(RCX);
            if pages[0].read::<u64>(RAX) != HALT {
                let next: u64 = pages[0].read(DEADLINE);
                return Err(format!("a tick: {rcx:#x} armed as {next:#x} was next"));
            }
            thread::sleep(ASLEEP);
            match vp_stats(file, id, 0)?.dispatches - rcx {
                0 => {}
                1 if came == 1 => return Ok(()),
                1 => came = 1,
                wakes => return Err(format!("hvdrv's timer woke a halted VP {wakes} times")),
            }
            pages[0].write(RAX, TICK);
            assert_interrupt(file, id, 0)?;
        }
        Err("hvdrv's timer doesn't come where its `armed` says".into())
    })?;
    stopped(result, status)?;
    drop(pages);
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// `ASSERT_VIRTUAL_INTERRUPT` wakes the halted VPs that its output names, once it succeeds. Only the
/// file's partitions take it, and hv serves it only in stage B.
pub(crate) fn virtual_interrupts(file: &File) -> Outcome {
    let (id, pages) = stage_b(file)?;
    pages[1].write(RAX, HALT);
    let dispatches = || vp_stats(file, id, 1).map(|stats| stats.dispatches);
    let mut vp1 = WakeSet::default();
    vp1.0[0] = 1 << 1;
    let (result, status) = running(file, id, 1, || {
        asleep(&dispatches, 1, "halting")?;
        // VP 0 hasn't run, so it isn't halted: the output names no VP, and VP 1 sleeps on.
        let (result, _, set) = assert_virtual(file, id, InterruptType::FIXED, 0, 0x30);
        result.map_err(|e| format!("an interrupt for VP 0: {e}"))?;
        if set != WakeSet::default() {
            return Err(format!("an interrupt for VP 0: output {set:?}"));
        }
        asleep(&dispatches, 1, "an interrupt for VP 0")?;
        // A call that fails wakes no VP, whatever hv left in its output, which isn't copied out.
        let (result, status, set) = assert_virtual(file, id, InterruptType::FIXED, 1, 15);
        fails(result, EINVAL, "a vector below 16")?;
        if status != Status::INVALID_PARAMETER.0 || set != UNTOUCHED {
            return Err(format!(
                "a vector below 16: status {status:#x}, output {set:?}"
            ));
        }
        asleep(&dispatches, 1, "a failed call")?;
        let (result, _, set) = assert_virtual(file, id, InterruptType::FIXED, 1, 0x30);
        result.map_err(|e| format!("an interrupt for VP 1: {e}"))?;
        if set != vp1 {
            return Err(format!("an interrupt for VP 1: output {set:?}"));
        }
        asleep(&dispatches, 2, "a wake from ASSERT_VIRTUAL_INTERRUPT")?;
        // A broadcast names both VPs, but only the halted one is in the output.
        let broadcast = u32::MAX.into();
        let (result, _, set) = assert_virtual(file, id, InterruptType::NMI, broadcast, 0);
        result.map_err(|e| format!("a broadcast NMI: {e}"))?;
        if set != vp1 {
            return Err(format!("a broadcast NMI: output {set:?}"));
        }
        asleep(&dispatches, 3, "a wake from a broadcast NMI")
    })?;
    stopped(result, status)?;
    drop(pages);
    // hvdrv refuses another file's partition and the root before hv sees them.
    let other = open().map_err(|e| format!("open: {e}"))?;
    for (caller, partition, what) in [
        (&other, id, "another file's partition"),
        (file, PartitionId::ROOT.0, "the root"),
    ] {
        let (result, status, _) = assert_virtual(caller, partition, InterruptType::FIXED, 1, 0x30);
        fails(result, ENOENT, what)?;
        if status != 0 {
            return Err(format!("{what}: status {status:#x}"));
        }
    }
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))?;
    let (result, stage_a, _) = create(file, 0);
    result.map_err(|e| format!("CREATE_PARTITION: {e}"))?;
    let (result, status, _) = assert_virtual(file, stage_a, InterruptType::FIXED, 0, 0x30);
    fails(result, EOPNOTSUPP, "a stage A partition")?;
    if status != Status::FEATURE_UNAVAILABLE.0 {
        return Err(format!("a stage A partition: status {status:#x}"));
    }
    delete(file, stage_a).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// Runs VP `vp` on a thread of its own while `checks` run, then signals the thread until the run
/// ends; returns its result and status.
fn running(
    file: &File,
    partition: u64,
    vp: u32,
    checks: impl FnOnce() -> Outcome,
) -> Result<(io::Result<()>, u16), String> {
    // SAFETY: The handler does nothing.
    unsafe { signal(SIGUSR1, on_signal) };
    let runner = AtomicU64::new(0);
    thread::scope(|scope| {
        let run = scope.spawn(|| {
            // SAFETY: `pthread_self` has no preconditions.
            runner.store(unsafe { pthread_self() }, Ordering::Release);
            run_vp(file, partition, vp)
        });
        let checks = checks();
        // A signal ends a sleep, and then the run. A run that doesn't end would hang the scope.
        let ended = wait("the run's end", || {
            let thread = runner.load(Ordering::Acquire);
            if thread != 0 {
                // SAFETY: The thread exists until it's joined below.
                unsafe { pthread_kill(thread, SIGUSR1) };
            }
            Ok(run.is_finished())
        });
        if ended.is_err() {
            println!("FAIL: a halted VP's run doesn't stop for a signal");
            process::exit(1);
        }
        let ended = run.join().map_err(|_| "the run panicked")?;
        checks.map(|()| ended)
    })
}

/// Checks that a signal ended a halted VP's run.
fn stopped(result: io::Result<()>, status: u16) -> Outcome {
    fails(result, EINTR, "a halted VP's run, stopped by a signal")?;
    if status != 0 {
        return Err(format!("a halted VP's run: status {status:#x}"));
    }
    Ok(())
}

/// Waits until a VP has made `count` dispatches, then checks that it makes no more: its thread
/// sleeps.
fn asleep(dispatches: &impl Fn() -> Result<u64, String>, count: u64, what: &str) -> Outcome {
    wait(what, || Ok(dispatches()? >= count))?;
    thread::sleep(ASLEEP);
    match dispatches()? {
        made if made == count => Ok(()),
        made => Err(format!("{what}: {made} dispatches, not {count}")),
    }
}

/// Asserts a fixed interrupt for VP `vp` with `ASSERT_INTERRUPT`.
fn assert_interrupt(file: &File, partition: u64, vp: u32) -> Outcome {
    let input = AssertInterruptInput {
        partition: PartitionId(partition),
        vp: VpIndex(vp),
        kind: InterruptType::FIXED,
        vector: 0x30,
        reserved: 0,
    };
    let (result, _) = hvcall(file, CallCode::ASSERT_INTERRUPT, &input, &mut ());
    result.map_err(|e| format!("ASSERT_INTERRUPT for VP {vp}: {e}"))
}

/// Asserts an edge-triggered interrupt of type `kind`, at `vector`, for the VPs that physical
/// `destination` names, with `ASSERT_VIRTUAL_INTERRUPT`; returns the result, the call's status, and
/// the output, which holds [`UNTOUCHED`] unless hvdrv copied hv's out.
fn assert_virtual(
    file: &File,
    partition: u64,
    kind: InterruptType,
    destination: u64,
    vector: u32,
) -> (io::Result<()>, u16, WakeSet) {
    let input = AssertVirtualInterruptInput {
        partition: PartitionId(partition),
        control: InterruptControl(kind.0.into()),
        destination,
        vector,
        vtl: 0,
        reserved: [0; 3],
    };
    let mut set = UNTOUCHED;
    let code = CallCode::ASSERT_VIRTUAL_INTERRUPT;
    let (result, status) = hvcall(file, code, &input, &mut set);
    (result, status, set)
}

/// Sets VP `vp`'s TSC with `SET_VP_REGISTERS`.
fn set_tsc(file: &File, partition: u64, vp: u32) -> Outcome {
    // hv reads the fields.
    #[allow(dead_code)]
    #[repr(C)]
    struct Input {
        header: VpRegistersHeader,
        tsc: RegisterAssoc,
    }
    let input = Input {
        header: VpRegistersHeader {
            partition: PartitionId(partition),
            vp: VpIndex(vp),
            count: 1,
        },
        tsc: RegisterAssoc {
            name: RegisterName::TSC,
            reserved: [0; 3],
            value: 0,
        },
    };
    let (result, _) = hvcall(file, CallCode::SET_VP_REGISTERS, &input, &mut ());
    result.map_err(|e| format!("SET_VP_REGISTERS of VP {vp}'s TSC: {e}"))
}
