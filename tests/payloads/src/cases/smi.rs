// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SMIs that software raises by a write to the SMI command port, which the FADT names, with an SMI
//! handler of the payload's own (`handler`) on QEMU's Q35. As on a real chipset, one command
//! reaches every CPU, and the handler can change the registers of any of them, its caller's or
//! another's. Some firmware may take CPU 0's, whoever calls it: Linux has its ACPI work done there,
//! since "On some machines, a software-initiated SMI causes corruption unless the SMI runs on CPU 0"
//! (drivers/acpi/osl.c), and Dell's driver says "SMI requires CPU 0"
//! (drivers/platform/x86/dell/dcdbas.c).
//!
//! A native run is the baseline: a CPU finds whatever the handler changed. Under hv, no command may
//! change another CPU's registers, which are hv's whenever that CPU runs hv (T2, #3123).
//!
//! The case takes SMM over, so it runs alone (the command line's `smi`), and QEMU's firmware must
//! leave SMM alone: its qboot does, and OVMF as `cargo xtask qemu` boots it.

mod fw_cfg;
mod handler;

use core::array;
use core::hint;
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use self::handler::{CARRY, CPUS, RAX, RSP, Registers, Width};
use crate::acpi::{self, Acpi, Cpus};
use crate::cmdline::Env;
use crate::harness::Harness;
use crate::smp::{self, Sequence, Trampoline};
use crate::{apic, time, x86};

/// The FADT's SMI_CMD, PM1a_EVT_BLK, and X_PM1a_EVT_BLK.
const SMI_CMD: usize = 48;
const PM1A_EVT_BLK: usize = 56;
const X_PM1A_EVT_BLK: usize = 148;
/// The ICH9's SMI enables, from the PM1a event block, which is the first of its power-management
/// registers: a write to the command port raises an SMI (APMC_EN), and SMIs are on (GBL_SMI_EN).
const SMI_EN: u16 = 0x30;
const APMC_EN: u32 = 1 << 5;
const GBL_SMI_EN: u32 = 1 << 0;
/// How many commands an AP gives while the BSP watches its own registers.
const COMMANDS: u32 = 100;
/// How long an AP may take to come online, to listen, and to run a call, in microseconds.
const ONLINE_US: u64 = 1_000_000;
const LISTEN_US: u64 = 1_000_000;
const CALL_US: u64 = 60_000_000;

/// The x2APIC IDs of the CPUs, by number: the BSP's, then the APs', in their mailboxes' order.
static IDS: [AtomicU32; CPUS] = [const { AtomicU32::new(0) }; CPUS];
/// What each CPU's last [`answer`] found: its registers after the command, and CF.
static ANSWERS: [[AtomicU64; 17]; CPUS] = [const { [const { AtomicU64::new(0) }; 17] }; CPUS];
/// How many APs are about to give their [`commands`], once the BSP watches.
static READY: AtomicU32 = AtomicU32::new(0);

pub fn run(h: &mut Harness) {
    // SAFETY: the RSDP leads to tables in RAM.
    let Ok(acpi) = (unsafe { Acpi::new(acpi::rsdp(h.boot().rsdp)) }) else {
        h.check("the ACPI tables are valid", false);
        return;
    };
    let (Some(fadt), Some(madt), Ok(())) =
        (acpi.find(b"FACP"), acpi.find(b"APIC"), time::init(&acpi))
    else {
        h.check("the machine has a FADT, a MADT, and a PM timer", false);
        return;
    };
    let port = fadt.get(SMI_CMD..SMI_CMD + 4);
    if port != Some(&u32::from(handler::PORT).to_le_bytes()) {
        h.skip(
            "SMI commands",
            "the FADT doesn't name B2h, so QEMU runs without SMM",
        );
        return;
    }
    let Some(events) = acpi::fixed_port(fadt, PM1A_EVT_BLK, X_PM1A_EVT_BLK) else {
        h.check("the FADT names the PM1a event block", false);
        return;
    };
    let cpus = Cpus::new(madt);
    if !(2..=CPUS).contains(&cpus.ids().len()) {
        h.skip("SMI commands", "the case takes 2 to 4 CPUs");
        return;
    }
    if !listen(h, &cpus) || !take_over(h, events + SMI_EN, cpus.ids().len()) {
        return;
    }
    give(h, cpus.ids().len());
    h.check(
        "every CPU's handler came to each command",
        handler::mailbox().late.load(Ordering::Acquire) == 0,
    );
}

/// Starts the APs, has them listen for calls, and numbers the CPUs.
fn listen(h: &mut Harness, cpus: &Cpus) -> bool {
    let bsp = apic::id();
    IDS[0].store(bsp, Ordering::Relaxed);
    let Some(trampoline) = Trampoline::new(h.env(), h.boot()) else {
        h.check("the AP trampoline gets a page below 1 MiB", false);
        return false;
    };
    for (index, &id) in cpus.ids().iter().filter(|&&id| id != bsp).enumerate() {
        IDS[index + 1].store(id, Ordering::Relaxed);
        trampoline.prepare(index, id);
        let online =
            trampoline.signal(Sequence::Sdm) && smp::reached(index, smp::ONLINE, ONLINE_US);
        smp::park(index);
        let listens = online && smp::listen(index, id, LISTEN_US);
        h.check(format_args!("cpu {id} listens for calls"), listens);
        if !listens {
            return false;
        }
    }
    true
}

/// Puts the handler into SMM on `count` CPUs, whose chipset has its SMI enables in `enables`: turns
/// on the command port's SMI, gives each CPU an SMBASE of its own by a command that reaches it
/// alone, and then has every command reach them all.
fn take_over(h: &mut Harness, enables: u16, count: usize) -> bool {
    // SAFETY: the chipset's SMI enables, whose read changes nothing.
    let enabled = unsafe { x86::inl(enables) };
    // SeaBIOS takes SMM over itself, and leaves this bit set.
    let free = enabled & APMC_EN == 0;
    h.check("the firmware left SMM alone", free);
    let installed = free && handler::install(h.boot(), count);
    h.check("the handler's memory is RAM that nothing uses", installed);
    if !installed {
        return false;
    }
    // SAFETY: from here on, a command raises an SMI, for which the handler is in place.
    unsafe { x86::outl(enables, enabled | APMC_EN | GBL_SMI_EN) };
    for (n, id) in IDS.iter().enumerate().take(count) {
        handler::relocate_next(n);
        let moved = on(n, answer) && handler::relocated();
        let id = id.load(Ordering::Relaxed);
        h.check(
            format_args!("a command on cpu {id} moves its SMBASE"),
            moved,
        );
        if !moved {
            return false;
        }
    }
    let broadcast = fw_cfg::broadcast_smis();
    h.check("QEMU has each command reach every CPU", broadcast);
    broadcast
}

/// Gives the case's commands on `count` CPUs, up to the first after which a handler isn't done: that
/// one may still use the mailbox, and change registers.
fn give(h: &mut Harness, count: usize) {
    // First a handler that changes nothing, as a control: neither the SMIs themselves nor the
    // commands change a register.
    let done = others_registers(h, false)
        && others_registers(h, true)
        && (0..count).all(|n| callers_registers(h, n));
    if done {
        widths(h);
    }
}

/// An AP gives [`COMMANDS`] commands, whose handler changes the BSP's registers alone, or none if
/// not `change`, while the BSP runs CPUID, which exits to hv, over and over. Returns whether the
/// handlers are done.
fn others_registers(h: &mut Harness, change: bool) -> bool {
    let id = IDS[1].load(Ordering::Relaxed);
    let mailbox = handler::mailbox();
    // Bit 0 is the BSP's.
    handler::expect(change.into());
    mailbox.stop.store(0, Ordering::Release);
    READY.store(0, Ordering::Release);
    let runs = handler::runs();
    let mut registers = pattern();
    let posted = smp::post(0, id, commands).is_some();
    let ready = posted && time::wait_for(LISTEN_US, || READY.load(Ordering::Acquire) == 1);
    if ready {
        // SAFETY: the function only runs CPUID, and keeps every register that Rust needs.
        unsafe { handler::smi_watch(&mut registers) };
    } else {
        // If the AP takes the call after all, it gives no command.
        mailbox.stop.store(1, Ordering::Release);
    }
    let ran = posted && smp::join(0, commands, if ready { CALL_US } else { 0 });
    let done = ready && ran && handler::settled();
    let each = handler::runs()
        .iter()
        .zip(runs)
        .all(|(now, before)| *now - before == COMMANDS || (*now, before) == (0, 0));
    if !change {
        h.check(
            format_args!(
                "{COMMANDS} commands from cpu {id}, answered with nothing, change nothing"
            ),
            done && each && registers == pattern(),
        );
        return done;
    }
    h.check(
        format_args!("{COMMANDS} commands from cpu {id} run the handler as often on every CPU"),
        done && each,
    );
    // CPUID leaves these alone: R15 to R8, RDI, RSI, and RBP.
    let changed = |by: u64| {
        (registers.iter().zip(pattern()))
            .take(RSP)
            .all(|(now, was)| *now == was + by)
    };
    match h.env() {
        Env::Native => h.check(
            format_args!("{COMMANDS} commands from cpu {id} change the BSP's registers as often"),
            changed(COMMANDS.into()),
        ),
        Env::Hv => h.check(
            format_args!("{COMMANDS} commands from cpu {id} change none of the BSP's registers"),
            changed(0),
        ),
    }
    done
}

/// CPU `n` gives a command, whose handler changes that CPU's registers alone. Returns whether the
/// handlers are done.
fn callers_registers(h: &mut Harness, n: usize) -> bool {
    let id = IDS[n].load(Ordering::Relaxed);
    handler::expect(1 << n);
    let runs = handler::runs();
    let ran = on(n, answer) && handler::settled();
    h.check(
        format_args!("a command from cpu {id} runs the handler once on every CPU"),
        ran && ran_once(runs),
    );
    let (sent, seen) = (pattern(), handler::seen(n));
    let but_rsp = |f: &dyn Fn(usize) -> bool| (0..16).filter(|&i| i != RSP).all(f);
    let found = |i: usize| ANSWERS[n][i].load(Ordering::Acquire);
    h.check(
        format_args!("the handler finds the registers of cpu {id}, which called it"),
        but_rsp(&|i| seen[i] == sent[i]),
    );
    h.check(
        format_args!("cpu {id} finds the handler's answer in 15 registers and CF"),
        but_rsp(&|i| found(i) == sent[i] + 1) && found(CARRY) == 1,
    );
    ran
}

/// The BSP reads the port, which gives the last command, and gives commands in the other widths.
fn widths(h: &mut Harness) {
    let port = u16::from(handler::PORT);
    // Before the other widths: QEMU takes a doubleword for two commands, whose second one is 0.
    // SAFETY: reading the port changes nothing.
    let reads = unsafe { [x86::inb(port).into(), x86::inw(port).into(), x86::inl(port)] };
    h.check(
        "the port reads the last command, as a byte, a word, and a doubleword",
        reads
            .iter()
            .all(|value: &u32| value & 0xff == handler::COMMAND.into()),
    );
    handler::expect(0);
    let given = |width| {
        let before = handler::runs();
        // SAFETY: the handler is in place, and changes nothing now.
        unsafe { handler::command(width) };
        handler::settled() && ran_once(before)
    };
    h.check(
        "a command as a word, and one as a doubleword, run the handler once on every CPU",
        given(Width::Word) && given(Width::Doubleword),
    );
    // KVM passes the second byte on to the command port, and TCG doesn't: this one only has to get
    // through hv.
    given(Width::Above);
    h.check(
        "a command as the second byte of a word, at the port below, gets through",
        handler::settled(),
    );
}

/// Whether every CPU's handler has come to one command since it had come to `before`.
fn ran_once(before: [u32; CPUS]) -> bool {
    handler::runs()
        .iter()
        .zip(before)
        .all(|(now, before)| *now - before == 1 || (*now, before) == (0, 0))
}

/// What a CPU's registers hold when it gives a command: a value of its own in each, with the
/// command in AL.
fn pattern() -> Registers {
    let mut registers = array::from_fn(|i| 0x5a5a_0000_0000_0000 | (i as u64) << 32 | 0xff00);
    registers[RAX] |= u64::from(handler::COMMAND);
    registers
}

/// Runs `f` on CPU `n`, and returns whether it did.
fn on(n: usize, f: fn()) -> bool {
    if n == 0 {
        f();
        return true;
    }
    smp::call(n - 1, IDS[n].load(Ordering::Relaxed), f, CALL_US)
}

/// Gives a command with [`pattern`] in the CPU's registers, and keeps what it finds in them then.
fn answer() {
    let id = apic::id();
    let mut registers = pattern();
    // SAFETY: the payload's handler takes the command, and changes registers that the function
    // hands back alone.
    let carry = unsafe { handler::smi_command(&mut registers) };
    let mine = IDS
        .iter()
        .position(|each| each.load(Ordering::Relaxed) == id);
    for (slot, value) in mine
        .map_or(&[][..], |n| &ANSWERS[n])
        .iter()
        .zip(registers.into_iter().chain([carry]))
    {
        slot.store(value, Ordering::Release);
    }
}

/// Gives [`COMMANDS`] commands, one after the other, once the BSP watches its registers, and then
/// has the BSP stop. If the BSP doesn't wait for it any more, it gives none.
fn commands() {
    let mailbox = handler::mailbox();
    READY.fetch_add(1, Ordering::Release);
    while mailbox.watching.load(Ordering::Acquire) == 0 {
        if mailbox.stop.load(Ordering::Acquire) != 0 {
            return;
        }
        hint::spin_loop();
    }
    for _ in 0..COMMANDS {
        // SAFETY: as in `answer`.
        unsafe { handler::smi_command(&mut pattern()) };
    }
    mailbox.stop.store(1, Ordering::Release);
}
