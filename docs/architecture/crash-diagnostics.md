# Crash diagnostics

Plan: §4.3 and §4.7, with details from the `crash-diagnostics` entry in §9.4.

When hv fails, it leaves evidence behind for whoever looks next: a log that survives a warm reboot, a panic
screen on the framebuffer, and its in-memory log, which `hvctl log` streams while the machine is up. A
software watchdog turns a hang inside hv into the same fail-stop, and machine checks outside the root end
there too. Once BootInfo is valid, every fatal path ends the same way: hv stops its other CPUs, reports the
error, the persistent log holds the report, the panic screen shows it, and hv resets the platform. Each step
needs what it writes to.
Before BootInfo is valid, hv trusts neither the region nor the framebuffer, so a failure there reaches only the
serial console and the log ring before the reset ([boot](boot.md#hvs-first-steps)). Without a usable
framebuffer, there's no panic screen, and without the region, which hvloader may fail to claim, the report
doesn't outlive the reset.

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Running
    Running --> Fatal: exception, panic, watchdog, machine check
    Fatal --> Reported: the other CPUs stop, and the report goes to the serial console and both logs
    Reported --> Shown: the panic screen, with a GOP console
    Shown --> [*]: the panic delay, then a platform reset, unless QEMU ends a test run first
    Reported --> [*]: without a GOP console, a platform reset, unless QEMU ends a test run first
    note right of Fatal
        Another fatal error on the reporting CPU
        skips whatever is left, up to the reset
    end note
```

## Stopping the other CPUs

A fatal error may leave hv's invariants broken, so hv fails stop on every CPU, not only on the one that reports
it:

- **The kick.** The reporting CPU first kicks every other CPU that runs hv with an NMI, as the cross-CPU requests do,
  except that it sends the NMI even if a kick is already in flight: that kick's sender may have stopped before it sent
  its own. Each one's NMI handler sees that another CPU stops hv, and stops for good: it marks itself stopped and halts
  inside the handler, where NMIs stay blocked, so only the reset ends it. A fatal error on another CPU while one reports
  stops that CPU the same way. Only an access of the root's to the SMI command port comes before that look
  ([the root partition](root-partition.md#commands-to-the-firmwares-smi-handler)). A CPU that waits for one goes on once
  hv stops, and the CPU that makes it looks right after it.
- **No partition runs again.** A CPU that the kick finds in a partition takes an NMI exit, whose handling stops
  it the same way. Each run loop also checks right before every VM entry, so a CPU that checked just before the
  report began takes the kick's NMI as soon as it enters. The root's run loop and the children's make both checks.
- **The report needs no other CPU.** The reporting CPU takes no lock: its records bypass the log's lock, and it
  takes the log over at once from a record that a stopped CPU left unfinished, since that record never goes
  on. Writing the persistent log back and resetting the platform are its own instructions.
- **Did they stop?** After its report, the reporting CPU waits up to 100 ms (500 ms under a hypervisor) for the
  others to stop, and logs how many did, naming any that didn't: a CPU that blocks NMIs, as one stuck in its NMI
  handler does, can't.
- **Before the x2APIC.** A CPU that fails before it comes online may not have its x2APIC on, so it sends no
  kicks; the others then stop before they would enter a partition.

crash-reboot checks it on main: its panic comes once the APs are online, and after the report every other CPU
has stopped, and answers no kick.

## The report's first line

Every report starts with the same record, `hv: error: fatal error; hv stops`, which the reporting CPU logs once
it has taken the log over, whatever `log` in `hv.toml` says, and before the report's own lines: a panic, an
exception, a machine check, the watchdog, or hv's refusal to start (`hv: error: hv refuses to start: ...`).
The take-over first ends the line of a record that the error cut short, or that a stopped CPU left, so the
record starts a line of its own; crash-reboot panics in the middle of a record to check it. After the take-over's
one-second fallback ([the panic screen](#the-panic-screen)), the late record may still write, so the take-over
ends the line without reading the ring or the region first, which at worst leaves an empty line. The serial
console, which a record writes first and hv can't read back, always gets a line break, so there the report
follows an empty line unless a record was cut short.
No other record starts with `fatal error; hv stops`, and the next boot replays it as `hv: error: previous boot:
fatal error; hv stops`. So a log that holds it, as a record of its own boot, ends in a fatal stop, and the line
after it says why. The bare-metal ladder's runner tells a stop from a hang by it, in the log that a lost boot left
([bare metal](../bare-metal.md)). A failure before BootInfo is valid, such as BootInfo's own refusal, logs it too,
but, like its report, it doesn't reach the region, which hv hasn't adopted yet: it reaches the serial console and
the log ring, or, before hv starts its consoles, as when BootInfo's magic or version is wrong, only the ring.

The exception scenarios, crash-reboot, oneshot, watchdog-hang, and the refusals that platform-locks,
vtd-catch-all, and vtd-queue-stays-on check, all expect it before the report.

## The bytes at RIP

After the registers, an exception's report gives the 16 bytes at RIP, read twice: when the handler takes the
exception, before it stops the other CPUs, and again a moment later, in the report, which says whether they're the
same (#2570). Before the first read's bytes, it gives where hv's page tables mapped RIP for that read, and before the
second's, if the tables map it elsewhere now, where. It logs the first read's lines before it reads again:

```text
hv: error: RIP's physical address 0x1c327fc8, in a 4 KiB page
hv: error: bytes at RIP when taken: 0f 0b c3 cc cc cc cc cc 48 81 ec a8 00 00 00 48
hv: error: bytes at RIP a moment later: 0f 0b c3 cc cc cc cc cc 48 81 ec a8 00 00 00 48 (the same)
```

The handler walks hv's own page tables for RIP with hv-paging's verified index and decode of their entries, and reads
each table through `memory::virt` only where its frame lies in the boot pool, which hv takes its tables from, and
which `memory::virt` reaches at its identity address on the boot loader's tables and through the direct map on hv's
own. It reads the bytes through hv's own mapping of RIP, and only as far as the tables map them; where they don't map
RIP, as after a jump to 0, the report says at which level the walk found no entry, and reads none, and where the walk
reaches a table outside the boot pool, it says at which level (`the walk of RIP ... leaves the boot pool`), and reads
none either. Bytes that differ between the two reads, through the same translation, in a page that nothing writes,
such as hv's read-only text, show that the platform below hv showed hv other bytes for a moment
([testing](../testing.md), "Wrong reads under nested WHPX"). Elsewhere, another CPU may have written them in between,
since the first read comes before hv stops the other CPUs.

A fault while the handler reads them, which a wrong read of hv's own tables could cause, doesn't recur: each CPU
marks the exception whose bytes it reads, and an exception that comes meanwhile skips the reads. hv then stops for the
marked exception and reports it, with the CR2 that the handler read first, and names the exception that cut the first
read short, without reading again; for a machine check, it reports the machine-check registers too. A fault in the
second read, within the report, ends the run after the first read's lines: `stop::fatal` lets the CPU that reports
report once, and its second fatal error goes straight to the end. For a machine check (#MC), the handler reads
neither the bytes nor hv's tables, which the machine check may have come from: another one while it's in progress
shuts the processor down, past any handler. The report says so, and gives the machine-check registers. Nor does it
read them for a double fault (#DF), whose saved RIP is undefined. So the exceptions whose bytes it reads use no IST
stack, and one that comes during the reads can't overwrite their frame.
`exception-ud` checks the bytes of its UD2 (`0f 0b`) in both reads, and `exception-pf` RIP's physical address.

## The persistent log region

The persistent log is a region of RAM, a header page and a log ring of 64 KiB, that keeps hv's log across a
warm reboot.

- **A stable address.** hvloader allocates the region at the same physical address on every boot. It remembers
  the address in a non-volatile UEFI variable that only boot services can reach, so the root can't move it. It
  claims the region first, before it reads `hv.toml` or allocates anything else: hvloader zeroes the pages that
  it allocates, even those it frees at once, such as the buffer that it reads `hv.toml` into, so an earlier
  allocation could clear the previous log. It never clears the region itself. If the address isn't free,
  because the firmware's own allocations moved, hvloader takes a new region and records it, and the previous
  boot's log is lost.
- **Low memory.** A new region goes as low as it fits above 64 MiB. While it boots, before hvloader runs
  again, firmware allocates from the top of memory down, and it may also write to low memory that its memory
  map later lists as free: OVMF decompresses its firmware volumes below 32 MiB. Under OVMF, regions near the
  top of memory and at 23.5 MiB were overwritten by the next boot's firmware, while ones at 32 and 64 MiB kept
  the previous boot's log across warm resets.
- **The variable** holds the region's physical address, under hv's vendor GUID. hvloader uses the address only if
  the variable has exactly the attributes and size that hvloader gives it, and the address names a page other than
  page 0 from which the region ends below the CPU's physical-address limit; otherwise it ignores the variable,
  takes a new region, and saves its address. Without variable storage, or without room in it, the boot goes on,
  and only the next boot's view of this boot's log is lost.
- **hv's memory.** BootInfo hands the region to hv as one of hv's ranges, so validation and the frame table make
  it hv's ([memory](memory.md)): the root's memory map, its EPT, and its VT-d domain leave it out, and it never
  joins the deposit pool, so nothing ever zeroes it.
- **Its format.** The header holds a magic number, a format version, the region's size, the boot's sequence
  number, and a checksum. The ring has the log ring's semantics: it holds the last 64 KiB of the stream of record
  text, and counts every byte written.
- **Writes that reach memory.** Every record that goes to the log ring also goes to the region, and hv writes the
  cache lines that it touched back to memory at once, with `clflush`, which every x86-64 processor has in
  practice, although CPUID may say otherwise (hv then warns, and leaves the lines to the caches). A fence on each
  side orders that on every processor: AMD's order `clflush` with less than Intel's do. So a reset
  that hv doesn't see, such as a platform watchdog, the reset button, or a triple fault, still leaves every
  record logged before it. A record that a fatal error cuts short goes back to memory with the report's start.
- **The next boot.** Once BootInfo is valid, hv checks the region's header. If the header is valid, hv logs the
  last lines of the previous boot's log, within its last 4 KiB, as records marked `previous boot:`, each at the
  level that the previous boot logged it at, so that `log` in `hv.toml` filters them as it filters this boot's:
  they reach the serial console and the log ring, so `hvctl log` shows them too. Lines that already carry the
  mark, the boot before's, aren't logged again. hv then starts the region over for the new boot, numbered one
  past the previous one, and copies the records logged so far.

```mermaid
sequenceDiagram
    participant FW as Firmware
    participant L as hvloader
    participant H as hv
    participant R as Persistent region
    Note over H,R: boot N
    H->>R: every record, written back to memory
    H->>H: fatal error: report, panic screen, reset
    Note over FW,R: warm reset, RAM kept
    FW->>L: boot N + 1
    L->>L: read the UEFI variable: the region's address
    L->>R: claim the same pages, untouched
    L->>H: BootInfo with the region
    H->>R: check the header
    H->>H: log the previous boot's last lines
    H->>R: start over, copy this boot's records
```

hv treats the previous boot's bytes as untrusted data: it checks the header's magic, version, size, and
checksum, bounds what it reads by the ring's size whatever the ring's counter says, and logs only printable
ASCII: it splits the text at line breaks, and verified code turns every other byte that isn't printable ASCII
into `?`, so no line from the region can pass for one of this boot's records.

**Limits.** RAM survives a warm reset, not a power cycle. Firmware that clears memory at reset, as some memory
tests and memory-overwrite requests do, or that reuses the region's pages before hvloader runs, loses the
previous log. A probe on QEMU with OVMF, under WHPX and under TCG, kept every page that the next boot's firmware
and hvloader didn't reuse, and with the region at 64 MiB, each boot after a fatal error logged the previous
boot's report.

Memory encryption loses it too. With Intel's TME on and not bypassed, or with AMD's TSME, the processor makes a new
key at every boot, warm ones included (Intel's TME-MK specification, 336907 rev. 1.4, §4.1 and §4.2.1, "Create a new
TME key (expected cold/warm boot)"; AMD's APM Vol. 2 §7.10, and for TSME its white paper "AMD Memory Encryption",
October 2021), so the previous boot's memory reads as noise. The header then doesn't check out: hvloader finds no log
of hv's in the region, and hv starts it over at boot 0. Only the firmware can turn the encryption off, which the
[bare-metal guide](../bare-metal.md#firmware-settings-with-the-owners-approval) asks for.

## The panic screen

hv draws its text console on the GOP framebuffer until it starts the root; then the framebuffer belongs to the
root ([consoles and logging](consoles-and-logging.md)). On a fatal error, hv takes it back without asking.
The CPU that reports the error first takes the log ring, the GOP console, and the persistent log region over
for good, so that its report always reaches both logs, while other CPUs' records reach only the serial console from
then on. A record on its own CPU that the error interrupted never goes on, so it takes them over from that
record at once. A record on another CPU gets up to a second to end its line; after that, the take-over
happens anyway, and that record then doesn't release them. The report is then best-effort: while hv goes
down, the late record may write the ring and the region while the report does, and the screen while the panic
screen appears, so their lines may interleave there; the serial console still gets the whole report. The
report's records don't draw on the screen, so a graphics device that takes no more stores can't cost any of
them. After them, the CPU clears the screen to red and draws, in white, the end of the log, as much of its
last 4 KiB as fits, whose last records are the report, and a last line that says when the platform resets.
Then it says on the serial console that the screen is shown, for whoever watches it, such as a test that dumps
the screen.

Then it waits the panic delay, so that a person can read the screen, and resets the platform explicitly (§4.3).
The delay is `panic_seconds` in `hv.toml`, 30 seconds by default; 0 resets at once. The TSC times it; before
hv has calibrated the TSC, it assumes the fastest TSC, 10 GHz, so the delay may last longer. In test runs,
which run under a hypervisor, hv first writes QEMU's `isa-debug-exit` port, which ends the run if the VM has that
device, so a test doesn't wait for the delay. A test that exercises the reset itself has hv skip that write: the
warm-reboot test waits and resets, so that the next boot finds the persistent log. Without a GOP console, there's no
screen and no delay. If the reporting CPU hits another fatal error at any point before the reset, hv skips whatever
is left of the report, the screen, and the delay, and goes on to the reset, so the screen may be missing or partial;
a fatal error on another CPU meanwhile only stops that CPU ([above](#stopping-the-other-cpus)). There is no mode
that halts with the screen until a power cycle: the persistent log serves post-mortems.

## Streaming the log

`hvctl log` reads hv's log ring through the `LogRead` hypercall, from the oldest byte that the ring keeps, and
`--follow` keeps reading as hv logs more. It marks where hv overwrote bytes before the reader got to them. After
a warm reboot, the previous boot's last lines come first.

## The watchdog

hv has no performance-counter watchdog. Under nested VMX on WHPX, the processor reports no architectural
performance monitoring, and on bare metal the performance counters belong to the root.

Instead, the watchdog counts on the CPUs themselves:

- **In hv since.** Each CPU stamps the TSC in its per-CPU data when it enters hv to handle a partition's exit, and
  clears the stamp right before it enters the partition again, in the root's run loop and in the children's. Parked
  CPUs, and CPUs waiting to start, such as a root vCPU waiting for its SIPI, have no stamp.
- **Checks.** A CPU in hv checks the others as it handles an exit, at most every 100 ms of its TSC. It times each
  CPU's stamp on its own TSC, from when its checks first saw it, since another
  CPU's TSC may be ahead or behind. If it has seen one's stamp for longer than the threshold, two seconds, it
  sets that CPU's report flag and kicks it with an NMI, as the cross-CPU requests do, so the NMI never reaches
  the root.
- **The report.** The NMI interrupts the hung CPU wherever it is. Its handler consumes the kick flag first, so it
  sees a report flag that came with a kick that found this NMI already in flight. It checks the flag before it
  serves its mailbox, which the hung CPU may hold, and logs how long the CPU has been in hv and where the NMI
  interrupted it (RIP, RSP, and RFLAGS from the processor's frame), then stops hv through the fatal path. If hv
  isn't stopping 100 ms after the kick, because the hung CPU blocks NMIs, the checking CPU stops hv itself.
  Once hv is stopping, checks do nothing and the handler ignores the flag: a CPU that reports a fatal error
  keeps its stamp while it waits to reset, and a second report would cut the first one short.
- **Under a hypervisor,** as in CI, hv's CPUs are vCPUs, which the host may deschedule, in hv as anywhere else,
  and one that the host doesn't run for longer than the threshold looks stuck. No threshold rules that out, so
  when CPUID reports a hypervisor, the threshold and the wait for the report are five times longer: 10 s and
  500 ms. A false stop then takes a host stall of 10 s within the short time that a CPU spends in hv for an exit.
- **One report.** The first CPU that stops hv reports; a fatal error on another CPU meanwhile stops that CPU for
  good, so a checking CPU whose wait ran out can't reset the machine under the hung CPU's report. The report's
  kick stops the checking CPU anyway, wherever it waits.
- **Before calibration,** the TSC can't tell how long a CPU has been in hv, so checks do nothing.

A scenario checks it on main: with a test hook, CPU 1 hangs in hv, with NMIs still enabled, once it's online on
the run's first boot, and the bootstrap processor runs the checks; after 10 s, since QEMU reports a hypervisor, CPU
1's report stops hv, which resets the platform, as on bare metal. On the next boot, nothing hangs, and hv replays the
report.

```mermaid
sequenceDiagram
    participant A as CPU A, stuck in hv
    participant B as CPU B, in hv for an exit
    participant S as Every CPU's "in hv since"
    A->>S: entered hv at t0
    Note over A: never returns to its partition
    B->>S: check: CPU A in hv for more than 2 s
    B->>A: NMI: report
    A->>A: log where it was, then the fatal path
```

**Limit.** The watchdog needs another CPU that enters hv while the hang lasts. A machine whose CPUs are all stuck
in hv, or that has one CPU, isn't covered. How soon a hang is caught depends on how often the other CPUs exit,
and the root's interrupts don't enter hv: external-interrupt exiting is off while the root runs
([the LAPIC contract](root-partition.md#the-lapic-contract)). Under nested VMX, an idle root vCPU exits on every
HLT, so checks are frequent. On bare metal, where the root halts natively, its CPUs enter hv only for intercepted
operations, such as CPUID, the ICR writes that send its IPIs, intercepted MSRs and ports, and hypercalls, so a
quiet machine may check rarely.

## Machine checks

The policy is option A, which the owner confirmed (2026-12-03):

- **In the root,** as on bare metal: the machine-check banks and corrected-error interrupts pass through to the
  root, and a machine check that interrupts the root goes to the root's own handler.
- **In a child or in hv:** children always intercept #MC. hv logs the global machine-check status and every bank
  that holds an error, and stops through the fatal path: persistent log, panic screen, reset.

So a recoverable error that hits a child, or a CPU while it runs hv, takes the machine down. Forwarding recoverable
errors to the root is to be revisited on the bare-metal test machine.

How each case is handled:

- **In hv.** Each CPU sets CR4.MCE once hv's IDT handles #MC, which runs on its own IST stack, where CPUID reports
  machine-check exceptions (CPUID.01H:EDX[7]); without them, hv leaves CR4.MCE clear and logs a warning, and under
  VMX it runs no guests, since a child runs with the bit set (hv-vmx's `Missing::FixedBits`). The exception handler
  reports the frame as for any exception, then the machine-check registers: IA32_MCG_STATUS, the bank count from
  IA32_MCG_CAP, and each bank whose IA32_MCi_STATUS holds an error, with its IA32_MCi_ADDR and IA32_MCi_MISC when the
  status says that they hold values. It reads them only if CPUID reports the machine-check architecture. A scenario
  checks the report: a test hook runs the #MC handler as a machine check would, though no bank holds an error.
- **In a child:** the child's exception bitmap includes #MC.
  hv-virt decodes an exception exit for vector 18, and exit reason 41 ("VM-entry failure due to machine-check
  event"), as a machine-check exit, which goes neither to the child nor to its VMM: the child's run stops hv
  through the fatal path, with the partition and the VP in the report, followed by the machine-check registers. So
  it does where the state that the exit saved fails hv's checks, which is likelier than after any other exit: the
  backend gives such an exit up, and tells the run what it was (`Processor::given_up`, #3184).
  - **The child's CR4.MCE:** where the bit is clear, an Intel CPU shuts down instead of raising #MC (SDM Vol. 3A
    §7.15), and some of AMD's report a shutdown, as for a triple fault (APM Vol. 2 §15.12.18). hv creates each VP with
    the bit clear, and the child can clear it at any time. So hv keeps it set in the CR4 that a child runs with,
    whatever the child writes, and the child reads back its own value
    ([obligations](partitions-and-world-switch.md#state-switch-obligations), #3183).
  - **What's left:** a machine check while the CPU's IA32_MCG_STATUS.MCIP is set shuts the CPU down, whatever CR4.MCE
    says (SDM Vol. 3B §18.3.1.2). The CPU sets MCIP as it raises #MC, and the handler clears it once it's done. hv
    runs no child after a child's machine check, so a child meets this only where the root has left MCIP set, as after
    a machine check of its own.
  - **What tests it:** `child-machine-check` and `svm-child-machine-check`, in which QEMU raises a machine check while
    a child runs with its own bit clear ([testing](../testing.md)). QEMU and KVM decide there what the machine check
    does, by the CR4 that the child runs with, so only a real CPU can show that it exits to hv
    ([bring-up](../bare-metal.md#bring-up)).
- **At a VM entry to the root:** exit reason 41 means that the
  entry failed, so the root didn't run. hv injects #MC into the root, without an error code, so its handler sees it
  as on bare metal, ahead of the event that the failed entry was to inject: an NMI or an interrupt waits, and an
  exception is discarded, as a processor discards one that a machine check outranks (a fault arises again when its
  instruction runs again). A second machine check, before or while that #MC is delivered, shuts the root down, as
  it would a processor.

## Counters

`hvctl stats` reports hv-wide counters through the `Stats` hypercall. Its exits scope counts the VM exits by VMX
basic exit reason, the root's apart from the children's, and under SVM by the reason that VMX gives the same kind of
exit, with the kinds that VMX has none for after the reasons, at index 128 ([ABI](../abi.md#calls)). `hvctl stats
--exits` prints them ([hvctl](../hvctl.md)). Its frames scope counts the frames of hv's frame table by owner, which
`hvctl stats --frames` prints: a frame that a deleted child left mapped would show as `shared`. hv's verified
dispatcher serves both scopes with the counts that its glue gives it.

Each CPU counts its own exits: the root's run loop and DispatchVp's runs count each VM exit as they handle it, at the
index that the backend gives it (`Backend::stats_reason`): VMX's basic exit reason, or under SVM the one that VMX
gives the same kind of exit (hv-vp's `stats::svm_reason`). Only that CPU writes its counts, so counting takes no
locked instruction. The `Stats` call adds the CPUs' counts up without stopping them.

## Trust

The region's header checks and the log ring are verified. The rest is hv wiring in the
[trusted base](../TRUSTED.md): writing cache lines back to memory, taking the framebuffer back, sending the
watchdog's and the fatal path's NMIs, stopping a CPU for good, and hvloader's use of its UEFI variable.

## Design rationale

- **hvloader keeps the address stable,** because it's the only one of hv's components that can claim memory from
  the firmware. A variable rather than a fixed address works whatever memory the firmware uses.
- **Every record is written back at once,** not only at a panic, so a reset that bypasses hv keeps the log.
- **Every CPU fails stop,** not only the one that reports: once hv's invariants may be broken, a partition that
  went on running on another CPU, or entered again, could act on them until the reset.
- **A software watchdog** works under nested VMX, and it leaves the performance counters to the root.
- **Machine checks stop hv outside the root:** the least trusted code, while the root keeps Linux's own handling
  of corrected and recoverable errors.

## Open points

- Bounding the time between watchdog checks on bare metal, for example with the VMX preemption timer on the
  root's CPUs.
- Forwarding recoverable machine checks on the bare-metal test machine.

Related: [consoles and logging](consoles-and-logging.md), [boot](boot.md), [memory](memory.md),
[the hypercall interface](hypercall-interface.md).
