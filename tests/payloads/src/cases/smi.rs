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
//! change a register of another CPU, which may run hv just then, nor one that the CPU that gives the
//! command goes on with. So hv makes the access while every CPU's registers are in memory, and the
//! handler finds the command, and nothing else (T2, #3123). hv drops the handler's answer.
//!
//! The case takes SMM over, so it runs alone (the command line's `smi`), and QEMU's firmware must
//! leave SMM alone: its qboot does, and OVMF as `cargo xtask qemu` boots it.

mod child;
mod fw_cfg;
mod handler;

use core::array;
use core::fmt;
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
/// How many commands each AP gives while the BSP watches its own registers.
const COMMANDS: u32 = 100;
/// The ICR's start-up IPI, which a CPU that runs ignores, and its SMI.
const SIPI: u32 = 0b110 << 8;
const SMI: u32 = 0b010 << 8;
/// How long an SMI by an IPI gets to reach a CPU, in microseconds.
const SMI_US: u64 = 100_000;
/// How long an AP may take to come online, to listen, and to run a call, in microseconds.
const ONLINE_US: u64 = 1_000_000;
const LISTEN_US: u64 = 1_000_000;
const CALL_US: u64 = 60_000_000;

/// The x2APIC IDs of the CPUs, by number: the BSP's, then the APs', in their mailboxes' order.
static IDS: [AtomicU32; CPUS] = [const { AtomicU32::new(0) }; CPUS];
/// What each CPU's last [`answer`] found: its registers after the command, and CF.
static ANSWERS: [[AtomicU64; 17]; CPUS] = [const { [const { AtomicU64::new(0) }; 17] }; CPUS];
/// How many APs are about to give their [`commands`], or their [`signals`], once the BSP watches.
static READY: AtomicU32 = AtomicU32::new(0);
/// How many rounds of start-up IPIs [`signals`] has sent while the commands came.
static SIGNALS: AtomicU32 = AtomicU32::new(0);
/// How many APs have yet to give all their [`commands`].
static CALLERS: AtomicU32 = AtomicU32::new(0);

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
    let mut done = others_registers(h, &[1], false) && others_registers(h, &[1], true);
    // Natively, a CPU that has yet to take the first one's SMI takes one SMI for both, and the
    // handlers would wait for each other in vain. hv makes one access at a time.
    if h.env() == Env::Hv && count == CPUS {
        done = done && others_registers(h, &[1, 2], true) && between_kicks(h);
        if done {
            child::run(h);
        }
    }
    if done && (0..count).all(|n| callers_registers(h, n)) {
        widths(h);
        by_ipi(h);
    }
}

/// The CPUs whose registers the handler changes at an AP's commands, by their bits: natively, the
/// BSP's alone, which looks at them. Under hv, no CPU may notice, so every CPU's.
fn changed_cpus(h: &Harness) -> u32 {
    match h.env() {
        Env::Native => 1 << 0,
        Env::Hv => (1 << CPUS) - 1,
    }
}

/// Each of the CPUs `callers`, which are APs, gives [`COMMANDS`] commands at the same time, whose
/// handler changes registers of [`changed_cpus`], or none if not `change`, while the BSP runs CPUID,
/// which exits to hv, over and over. Returns whether the handlers are done.
fn others_registers(h: &mut Harness, callers: &[usize], change: bool) -> bool {
    handler::expect(if change { changed_cpus(h) } else { 0 });
    let runs = handler::runs();
    let (done, registers) = watch(callers, &[]);
    let given = COMMANDS * callers.len() as u32;
    let each = came_to(runs, given);
    let from = Ids(callers);
    if !change {
        h.check(
            format_args!("{given} commands from {from}, answered with nothing, change nothing"),
            done && each && registers == pattern(),
        );
        return done;
    }
    h.check(
        format_args!("{given} commands from {from} run the handler as often on every CPU"),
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
            format_args!("{given} commands from {from} change the BSP's registers as often"),
            changed(given.into()),
        ),
        Env::Hv => {
            h.check(
                format_args!("{given} commands from {from} change none of the BSP's registers"),
                changed(0),
            );
            h.check(
                format_args!("the handler finds the commands of {from}, and nothing else"),
                finds_only_commands(callers),
            );
        }
    }
    done
}

/// CPU 1 gives commands while CPU 2 has hv kick the other CPUs over and over. For each command, hv
/// must have CPU 2 wait too, but not before it has sent a kick that others count on. Returns whether
/// the handlers are done.
fn between_kicks(h: &mut Harness) -> bool {
    handler::expect(changed_cpus(h));
    let runs = handler::runs();
    SIGNALS.store(0, Ordering::Release);
    let (done, registers) = watch(&[1], &[(2, signals)]);
    let rounds = SIGNALS.load(Ordering::Acquire);
    let unchanged = registers == pattern() && finds_only_commands(&[1]);
    h.check(
        format_args!(
            "{COMMANDS} commands get through while hv kicks the CPUs all the time ({rounds} rounds)"
        ),
        done && rounds > 0 && came_to(runs, COMMANDS) && unchanged,
    );
    done
}

/// Has each of the CPUs `callers` give [`COMMANDS`] commands, and those in `beside` run a function
/// of their own, while the BSP runs CPUID with [`pattern`] in its registers. Returns whether all of
/// them ran, and the handlers are done, and what the BSP then finds in its registers.
fn watch(callers: &[usize], beside: &[(usize, fn())]) -> (bool, Registers) {
    let id = |n: usize| IDS[n].load(Ordering::Relaxed);
    let mailbox = handler::mailbox();
    mailbox.stop.store(0, Ordering::Release);
    READY.store(0, Ordering::Release);
    CALLERS.store(callers.len() as u32, Ordering::Release);
    let count = (callers.len() + beside.len()) as u32;
    let calls = || {
        let commands = callers.iter().map(|&n| (n, commands as fn()));
        commands.chain(beside.iter().copied())
    };
    let mut registers = pattern();
    let posted = calls().all(|(n, f)| smp::post(n - 1, id(n), f).is_some());
    let ready = posted && time::wait_for(LISTEN_US, || READY.load(Ordering::Acquire) == count);
    if ready {
        // SAFETY: the function only runs CPUID, and keeps every register that Rust needs.
        unsafe { handler::smi_watch(&mut registers) };
    } else {
        // An AP that takes the call after all gives no command.
        mailbox.stop.store(1, Ordering::Release);
    }
    let us = if ready { CALL_US } else { 0 };
    let ran = posted && calls().all(|(n, f)| smp::join(n - 1, f, us));
    (ready && ran && handler::settled(), registers)
}

/// CPUs, by number, printed by their x2APIC IDs.
struct Ids<'a>(&'a [usize]);

impl fmt::Display for Ids<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for (i, &n) in self.0.iter().enumerate() {
            let and = if i == 0 { "" } else { " and " };
            write!(f, "{and}cpu {}", IDS[n].load(Ordering::Relaxed))?;
        }
        Ok(())
    }
}

/// Whether `f` holds of every general-purpose register but RSP.
fn but_rsp(f: impl Fn(usize) -> bool) -> bool {
    (0..16).filter(|&i| i != RSP).all(f)
}

/// Whether, since [`handler::expect`], the handler has found the command in the registers of the
/// CPUs `callers`, and nothing else in any CPU's but RSP.
fn finds_only_commands(callers: &[usize]) -> bool {
    (0..CPUS).all(|n| {
        let mut only: Registers = [0; 16];
        if callers.contains(&n) {
            only[RAX] = handler::COMMAND.into();
        }
        let seen = handler::seen(n);
        but_rsp(|i| seen[i] == only[i])
    })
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
        ran && came_to(runs, 1),
    );
    let (sent, seen) = (pattern(), handler::seen(n));
    let found = |i: usize| ANSWERS[n][i].load(Ordering::Acquire);
    match h.env() {
        Env::Native => {
            h.check(
                format_args!("the handler finds the registers of cpu {id}, which called it"),
                but_rsp(|i| seen[i] == sent[i]),
            );
            h.check(
                format_args!("cpu {id} finds the handler's answer in 15 registers and CF"),
                but_rsp(|i| found(i) == sent[i] + 1) && found(CARRY) == 1,
            );
        }
        Env::Hv => {
            h.check(
                format_args!("the handler finds the command of cpu {id}, and nothing else"),
                finds_only_commands(&[n]),
            );
            h.check(
                format_args!("cpu {id} finds its registers and CF as they were"),
                but_rsp(|i| found(i) == sent[i]) && found(CARRY) == 0,
            );
        }
    }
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
        handler::settled() && came_to(before, 1)
    };
    let both = given(Width::Word) && given(Width::Doubleword);
    h.check(
        "a command as a word, and one as a doubleword, run the handler once on every CPU",
        both,
    );
    if !both {
        return;
    }
    // KVM passes on what is for the command port, and TCG doesn't: these only have to get through hv.
    given(Width::PortBelow);
    given(Width::TwoBelow);
    // SAFETY: as for the reads above, and nothing decodes the two ports below.
    let _ = unsafe { [x86::inw(port - 1).into(), x86::inl(port - 2)] };
    h.check(
        "commands and reads that begin below the port get through",
        handler::settled(),
    );
}

/// The BSP sends every CPU, itself too, an SMI by an IPI, so that one comes that no command raised.
/// Natively, every CPU's handler runs. hv drops it, since a firmware's handler could take the port's
/// last command for a new one, and change the registers of a CPU that runs hv (T2, #3217).
fn by_ipi(h: &mut Harness) {
    handler::expect(0);
    let before = handler::runs();
    // SAFETY: the handler is in place, and changes nothing now.
    let sent = unsafe { apic::send(0, apic::ALL | SMI) }.is_ok();
    let came = time::wait_for(SMI_US, || handler::runs() != before) && handler::settled();
    match h.env() {
        Env::Native => h.check(
            "an SMI by an IPI to every CPU runs the handler once on each",
            sent && came && came_to(before, 1),
        ),
        Env::Hv => h.check(
            "an SMI by an IPI of the root's reaches no CPU",
            sent && !came && handler::runs() == before,
        ),
    }
}

/// Whether every CPU's handler has come to `given` commands since it had come to `before`.
fn came_to(before: [u32; CPUS], given: u32) -> bool {
    handler::runs()
        .iter()
        .zip(before)
        .all(|(now, before)| *now - before == given || (*now, before) == (0, 0))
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

/// Gives [`COMMANDS`] commands, one after the other, once the BSP watches its registers. The last
/// AP to be done has the BSP stop. If the BSP doesn't wait for it any more, it gives none.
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
    if CALLERS.fetch_sub(1, Ordering::AcqRel) == 1 {
        mailbox.stop.store(1, Ordering::Release);
    }
}

/// Sends the other CPUs start-up IPIs, in rounds, until the BSP stops. The first round comes before
/// the commands. The CPUs run, so they ignore the IPIs, but hv kicks the CPU for each.
fn signals() {
    let mailbox = handler::mailbox();
    let mut ready = false;
    while mailbox.stop.load(Ordering::Acquire) == 0 {
        for n in [0, 1, 3] {
            // SAFETY: a CPU that runs ignores a start-up IPI.
            if unsafe { apic::send(IDS[n].load(Ordering::Relaxed), SIPI) }.is_err() {
                return;
            }
        }
        SIGNALS.fetch_add(mailbox.watching.load(Ordering::Acquire), Ordering::Release);
        if !ready {
            READY.fetch_add(1, Ordering::Release);
            ready = true;
        }
    }
}
