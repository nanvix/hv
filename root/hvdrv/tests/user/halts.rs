// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Stage B: partitions whose VPs' APICs hv keeps (`FLAG_APIC`), and whose halted VPs' threads
//! sleep in hvdrv until a wake, against the fake hv's stage B VPs: one whose RAX is `HALT` halts
//! at every dispatch, and one whose RAX is `WAKE` wakes the VPs in its RBX's bits.

use std::{
    fs::File,
    io, process,
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::Duration,
};

use crate::{
    EINTR, EINVAL, Outcome, call, fails,
    hv_abi::{
        event::{AssertInterruptInput, InterruptType},
        hypercall::CallCode,
        partition::{CreatePartitionInput, PartitionId},
        vp::VpIndex,
    },
    hvcall::{hvcall, vp_stats},
    partitions::{delete, finalize},
    run::{RAX, SIGUSR1, on_signal, pthread_kill, pthread_self, run_vp, signal, wait},
    uapi,
    vps::{create_vp, run_page},
};

/// The fake hv's RAX for a VP that halts, and for one that wakes the VPs in its RBX's bits.
const HALT: u64 = 0x544c_4148;
const WAKE: u64 = 0x454b_4157;
const RBX: usize = RAX + 3 * size_of::<u64>();
/// How long a halted VP must make no dispatch, as its thread sleeps.
const ASLEEP: Duration = Duration::from_millis(100);

/// Creates a partition with `flags`; returns the result, the partition's ID, and the status.
fn create(file: &File, flags: u64) -> (io::Result<()>, u64, u16) {
    let mut arg = uapi::CreatePartition {
        flags,
        ..Default::default()
    };
    let result = call(file, uapi::CREATE_PARTITION, &mut arg);
    (result, arg.partition, arg.status)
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

/// A halted VP's thread sleeps until a wake: from another VP's interrupted return, whose wake set
/// names it, or after `ASSERT_INTERRUPT` names it. A signal ends its run.
pub(crate) fn wakes(file: &File) -> Outcome {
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
    pages[1].write(RAX, HALT);
    // SAFETY: The handler does nothing.
    unsafe { signal(SIGUSR1, on_signal) };
    let dispatches = || vp_stats(file, id, 1).map(|stats| stats.dispatches);
    let runner = AtomicU64::new(0);
    thread::scope(|scope| {
        let run = scope.spawn(|| {
            // SAFETY: `pthread_self` has no preconditions.
            runner.store(unsafe { pthread_self() }, Ordering::Release);
            run_vp(file, id, 1)
        });
        let checks = asleep(&dispatches, 1, "halting").and_then(|()| {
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
            asleep(&dispatches, 3, "a wake from ASSERT_INTERRUPT")
        });
        // A signal ends the sleep, and then the run. A run that doesn't end would hang the scope.
        let stopped = wait("stopping", || {
            // SAFETY: The thread exists until it's joined below.
            unsafe { pthread_kill(runner.load(Ordering::Acquire), SIGUSR1) };
            Ok(run.is_finished())
        });
        if stopped.is_err() {
            println!("FAIL halt-wakes: a halted VP's run doesn't stop for a signal");
            process::exit(1);
        }
        let (result, status) = run.join().map_err(|_| "the run panicked")?;
        checks?;
        fails(result, EINTR, "a halted VP's run, stopped by a signal")?;
        if status != 0 {
            return Err(format!("a halted VP's run: status {status:#x}"));
        }
        Ok(())
    })?;
    drop(pages);
    delete(file, id).map_err(|e| format!("DELETE_PARTITION: {e}"))
}

/// Waits until VP 1 has made `count` dispatches, then checks that it makes no more: its thread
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
