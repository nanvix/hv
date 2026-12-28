# Test payloads

Bare-metal test payloads for hv's root partition, in the style of kvm-unit-tests (docs/PLAN.md
sections 4.3 and 8.2). The same image runs natively, which gives every check a baseline, and as
hv's root, where the `vmx-root-payloads` scenario runs it on every CPU. `vmx-root-payloads-smt`
does the same on four cores of two threads each, where hv parks one thread of each core as an SMT
sibling, and the root sees only the other. `svm-root-payloads` runs it under SVM, where the checks
expect what hv does on AMD's processors when it differs from Intel's: the MSRs that AMD's MSR table
has, a child's SYSCFG, which reads 0 rather than raise #GP, a child's hypercalls with VMMCALL, the
instruction that hv writes in the hypercall page there, the memory messages without a
guest-linear address, which SVM's nested page faults don't report, and a child that sets STAR's
bits 31:0, which AMD's processors take, and that hv runs again, as SetVpRegisters sets them too.

The payload is a static executable for `x86_64-unknown-none`, linked at a fixed virtual address in
the top 2 GiB (`payloads.ld`), that runs from any 2 MiB-aligned physical address; `cargo xtask
build` builds it. QEMU's `-kernel` boots it natively through its Xen PVH note, and hv's root loader
boots its flat image, a bzImage, through the Linux boot protocol. A loader may put that image off
the alignment that it asks for, as OpenVMM does, at 1 MiB: the image then moves itself up to the next
2 MiB-aligned address.

The `smp` case starts every AP that the MADT lists with INIT-SIPI-SIPI, one at a time, through a
trampoline in the highest free page of RAM below the EBDA, and each AP runs every CPU's cases. The
`sipi` case then signals each AP as it halts: a SIPI, which it ignores, an NMI, INIT, a SIPI to
another page, where it records the state that INIT left, and Linux's sequence, with INIT de-assert.
It also sends INIT-SIPI-SIPI to x2APIC IDs that the MADT doesn't list, hv's parked SMT siblings
among them, which must start nothing.
Last, the `ipi` case sends fixed IPIs between every CPU, with each destination mode and shorthand.

The BSP then makes the root's hypercalls (docs/abi.md), under hv only, and only once hv takes
them: until then the hypercall instruction raises #UD, and the cases report a skip. The hypercall
instruction is VMCALL, or VMMCALL on AMD's and Hygon's processors, which the payload picks from
CPUID's vendor as it starts. `src/hypercall.rs` makes the calls with hv-abi's encodings, through one
input and one output page, and `src/child.rs` holds what a case needs to drive a child: the pages
that it shares with hv and the child, a VP's run page, and the calls that map the pages, dispatch
the VP, and complete its port writes. The `partitions` case
creates a child from a page that it deposits in hv's pool, sets and reads the child's properties,
finalizes and deletes it, and withdraws the page again, and checks the calls' failures on the way:
before the deposit, a stage B child fails with INSUFFICIENT_MEMORY too, since hv runs stage B, and
a reserved flag with INVALID_PARAMETER.
Then it fills hv's partition table up to the cap that discovery leaf 4000_0004h reports: one more
child fails with NO_RESOURCES, even with a page in the pool, until a deletion frees a slot.
The `memory` case deposits pages and maps them into a child, 4 KiB and 2 MiB at a time, then
queries, protects, and unmaps them, with the frames and guest pages that hv refuses, and rep calls
that run from a rep start index, as after hv returns early from a long one. Its pages lie in
`.bss`, which it never touches: deposited pages leave the root's reach until it withdraws them.
The `dispatch` case checks what hv refuses before it reads a call's input (control words that name
no call or don't have its form, and pages that are misaligned, the same, or not the root's RAM),
reads hv's log with LogRead to its end, and follows hv's counters and a child's with Stats.
The `encls` case, under hv on Intel's processors, executes ENCLS at two leaves that SGX doesn't
define, which take bits 62 and 63 of the ENCLS-exiting bitmap: where the processor lets hv's VMCS
intercept ENCLS, each exits to hv, which raises #UD. A native #UD, from a processor without SGX1,
looks the same, so the case counts hv's ENCLS exits in Stats' exits scope too, and skips, saying
so, where none comes, as under KVM's nested VMX. The skip's reason says whether ENCLS raised #UD,
as a processor without SGX1 does, or ran past its #UD checks without an exit. hv's boot line
`vmx: every guest's ENCLS ...` on COM1 says whether hv intercepts ENCLS: where it does, on a
processor with SGX1, the case must pass, and a skip there is a regression. A processor that offers
the control without SGX1 raises #UD before the exit, and the case skips with the first reason: hv
hides SGX from the root's CPUID, so the case can't check SGX1 itself.
The `world` case runs a child's VP through DispatchVp. Part of it, `world/own_exits.rs`, has the VP
run the instructions that hv answers itself, and reads from Stats' exits scope whether each one
exited to hv, so that a check of hv can be told from a check of the processor; its table says who
answers each. RDPMC, MONITOR, MWAIT, INVD, and VMXON on Intel's processors or VMRUN on AMD's exit
once, and the VP gets hv's answer: #GP for RDPMC, #UD for the others, and nothing for INVD, which
completes. WHPX's nested VMX forces MONITOR's and MWAIT's exits, so there the two checks show hv's
answer, but not that hv asked for the exits, and their lines say so. WBINVD and PAUSE complete, in
hv or below it, as the platform decides, and the check's line says which. MONITORX and MWAITX, on
AMD's processors, raise #UD, from hv, which counts no exit for them, or from a processor without
them. GETSEC's #UD is the processor's own, without an exit. ENCLS must exit once and raise #UD
wherever the root's exits, which the check tries in the same boot. Elsewhere the processor answers
the VP itself, with #UD or #GP, and the check skips. MONITOR's and MWAIT's checks skip where the two
raise #UD without an exit and the root's CPUID doesn't list MONITOR, as on a processor that lacks
them or whose firmware turned them off.
The `zeroing` case fills pages with a pattern, deposits them into an empty pool, has a child take
some of them for its tables and give them back, and checks that every page it withdraws reads
back as zeros, whether it held a table or hv never used it.
The `isolation` case checks what keeps the partitions apart (`child-tests`): the VP calls refuse
the root, children and VPs that don't exist, and a VP that exists; SetVpRegisters refuses values
that are invalid on their own (a reserved bit, or a feature that the VP's CPUID table doesn't
report) and then sets none of the call's registers; CreateVp refuses run pages that aren't root
RAM that it may use (in hv's pool, above RAM, mapped by a child, another VP's, or one page twice),
and a run page can't be mapped or deposited; a page that one child maps stays out of another; and
after that a new child still gets a VP and a mapping, and hv's pool gives back exactly the
deposited pages.
The `translate_long` case puts a child's idle VP in 4-level paging and has hv translate a page
through a PML4E with bit 8 set: Intel's processors ignore the bit, so the page translates, and
AMD's and Hygon's reserve it, so the walk ends with INVALID_PAGE_TABLE_FLAGS. The payload picks the
expectation from CPUID's vendor, as it does the hypercall instruction. Where the CPUs have
protection keys, the case then gives the VP protection keys, CR4.PKE, and user mode, checks that
user mode can't read the supervisor page it translated before, and checks that a read of a user
page whose key the VP's PKRU disables, which SetVpState gives it, is a privilege violation, and
that the page translates once PKRU allows the key.
The `tsc_offset` case gives a child a TSC_OFFSET far from 0 both ways modulo 2^64, and checks that
its VP's RDTSC returns the host's TSC plus that offset, modulo 2^64, between the root's reads of
the TSC around the dispatch that ran it; a window too wide to tell the offset from 0 fails the
check, and the case prints no counter values.
The `held` case checks how hv treats a stage A VP's CR8 for the interrupts that it holds. The BSP
plays the VMM, and the VP moves CR8 in 64-bit mode. An interrupt that the BSP puts in the run page
while the VP has interrupts off stays in hv while CR8 is above its class or at it, though
interrupts are on, and goes in once the VP's own MOV takes CR8 below it. The BSP then runs the
sequence in which a VMM could take the interrupt for delivered too early: an exit with interrupts
on and CR8 at the class, and then an `STI; HLT` with CR8 below it, after which the VP's next
dispatch must inject it. At CR8 15, an NMI, the VMM's interrupt window, and the pending
interruption go ahead of the interrupt that hv holds back, and it goes in once the BSP lowers CR8
with SetVpRegisters. Last, the BSP reads what hv holds in the two registers of docs/abi.md, "The
held events (stage A)". With zeros written there, as a VMM's INIT does, the VP takes none of it once
it turns interrupts on; and an NMI and two interrupts that the BSP reads, drops, and writes back all
go in.
The `stage_b` case runs a stage B child, whose VPs' APICs hv keeps, and skips, saying so, where
hv's discovery leaf 4000_0002h doesn't report stage B. Its two VPs run code that the case
assembles and copies into the child: VP 0 in 64-bit mode, and VP 1 in real mode from the SIPI
that VP 0 sends it. The case dispatches them as hvdrv's run loop does, and checks that their
APIC accesses and CR8 never exit to the VMM; that INIT, SIPI, and a fixed IPI to a halted VP end
the sender's dispatch with the receiver in its wake set, and reach the receiver at its next
dispatch; that a halt with nothing pending returns HALTED with the timer's deadline in the root's
TSC, and that the timer's vector arrives once it passed, and not before; that GetVpState gives the
`APIC` state as VP 1 set it, and that SetVpState takes it with a vector added to the IRR, which
VP 1 then takes; and that AssertInterrupt and AssertVirtualInterrupt reach a halted VP. Last, an
AP that listens runs VP 1 while it counts, and hv kicks it. VP 0's fixed IPI, AssertInterrupt and
AssertVirtualInterrupt must reach VP 1 in that run, and a TSC offset that SetVpRegisters sets and VP
0's remote TLB flush, which hv serves, must end it, within 10 s, which only a failed check waits
out. As a control, VP 1 must first count on for 10 ms in one run, which shows that the run doesn't
end by itself. hv returns from the flush only once the run ended, so without the kick, it waits
until VP 1 gives up, after 2^37 TSC cycles, unless hv's watchdog stops hv first, as under VT-x on
WHPX. Then VP 0 restarts VP 1 there, as a guest restarts a CPU that isn't parked: it sends an INIT
while VP 1 counts, another once VP 1 halted, two in a row while it counts, and one more once an INIT
had it wait for a SIPI. An INIT that finds VP 1 counting must end that run, after the same control.
Each time, VP 1's next dispatch leaves INIT's values in its registers and its `APIC` state, and
returns HALTED, and VP 0's SIPI then starts VP 1 on the AP, at the page that it names.
Then the case saves and restores an active VP 1 while an INIT and a SIPI wait for its next dispatch:
it reads both from their register (#2806), clears them with a write of VP 1's activity, writes the
register back, and VP 1 must start at the SIPI's page. A SIPI alone must start nothing there.
Then VP 1's timer counts in its one-shot and periodic modes, at the `APIC_FREQUENCY` that the case
gave the child in setup (#2803): VP 1 makes the accesses to its timer's registers that the BSP lists
for it, and halts. A one-shot count must interrupt it once, at the deadline that the run page has. A
periodic one must interrupt it again and again, a whole number of periods apart, and no faster than
hv's floor, which the case skips where each dispatch takes longer than that. No interrupt may come
before it's due, while a late one only makes the case take longer. Each of its interrupts must take
one dispatch where the BSP says that its timer is armed for the count's next end, as hvdrv does, and
one more where it says that none is, which returns before it enters VP 1 (#3063). The current count
must go down, as VP 1 and GetVpState read it. Once SetVpState writes the same state back 1 ms later,
the count must go on from what it had left, and a new TSC offset must leave its end where it is in
the root's TSC. A switch between the two modes must keep the count; an initial count of 0, a switch
to TSC-deadline mode, and an INIT must stop it.
At the end, the BSP sends that AP three events of the root's own while VP 1 counts on it, which hv
owes the AP's root vCPU: an NMI, which must end the run and which the AP takes once; a SIPI, which
must end the run too, and which the AP ignores, since it waits for none; and an INIT, which must stop
VP 1 and have the AP wait for a SIPI. A SIPI then starts the AP again, and VP 1 runs on there, from
where the INIT stopped it.
Last, VP 0 runs on a second AP and sends VP 1 IPIs without end, then the two send each other some, in
turns. hv kicks the receiver's CPU for each, but a hundred of the root's interrupts and its NMI must
still reach that AP, no NMI may come that the root didn't send, and its INIT must still reset it. As
a control, the IPIs go on after each AP took them.
The `dma` case runs only on a machine with QEMU's `edu` device, as in `root-dma-isolation`. It copies
a page of the root's to another by the device's DMA, then deposits the second page and aims a DMA
read and a DMA write at it: VT-d blocks both, and the case finds hv's report of each fault in hv's
log. Once withdrawn, the page takes the device's DMA again.
The `smi` case runs alone, with `smi` on the command line, since it takes system management mode (SMM)
over: on QEMU's Q35, and only where the firmware leaves SMM alone, as QEMU's qboot does, and OVMF
where `cargo xtask qemu` boots it. It gives each CPU an SMI handler of its own, and has QEMU send the SMI of each
write to the SMI command port to every CPU, as a real chipset does. The handlers wait for each other, and then
those of the CPUs that the case names add 1 to 15 of their registers and complement CF, as a firmware's handler
answers in registers. Natively, as `smi-native` runs it, that's what a CPU finds: its answer, when it gives
a command itself, and as many changes as there were commands, when another CPU gives them. As a control, the
case first has the handler change nothing. It also gives commands in the other widths, and reads the port.
Under hv, as `svm-root-smi` and `vmx-root-smi` run it, the handler must find the registers of the CPU that gives
the command, which gets the answer as it does natively. It must find nothing in any other CPU's, and no command
may change one of those, since that CPU may run hv just then (#3123). Commands must get through when two CPUs
give them at once, too, and while hv kicks the CPUs all the time. Last, the case sends every CPU an SMI by an
IPI, which no command raised: natively, it runs the handlers, and under hv, it must reach no CPU (#3217).

The `machine_check` case runs alone too, with `machine-check` on the command line, since hv stops in it: a child's
VP spins with its CR4.MCE clear until QEMU raises a machine check on its CPU (`child-machine-check`).

## As a child's kernel

With `child` on its command line, the payload is the kernel of one of hv's children under OpenVMM, as the
`child-events` scenario runs it, in either stage of the child's local APIC. It then runs the cases of `cases::CHILD`
in place of the root's, which check what the VMM sends its child, and powers the machine off, which ends OpenVMM. It
waits 200 ms before that, since OpenVMM can lose what the child printed last. For each event, the payload prints
`payloads: console: <command>`, with the command of OpenVMM's console that sends it, and waits for it. The scenario's
driver types the command there.

The `vmm_nmi` case takes three NMIs (`nmi`): one in a loop that makes no exit, one halted with interrupts off, and one
halted with interrupts on, with every other source of an interrupt masked. Each must come once, and must interrupt
the loop, or the address after the HLT. The handler of a fourth one asks for a fifth, which must wait for the
handler's IRET.

The `vmm_level` case takes the level-triggered interrupt of OpenVMM's ACPI power button (`shutdown --acpi`), with the
APIC in x2APIC mode and then in xAPIC mode. The button holds its line high until the payload releases it, so each EOI
that reaches OpenVMM's IOAPIC brings the next interrupt, and nothing else does. The payload takes three from one press,
releases the button before the last EOI, after which no other one may come, and then takes one from another press.

With `child=resets` and `child=rounds`, the payload runs a case for a child on two VPs or more instead, for the
`child-snapshots` scenario. In both, an event waits for a CPU that can't take it yet.
- **`vmm_resets`:** the BSP has the first AP spin with its interrupts off, sends it two interrupts, and restarts it with an
  INIT and a SIPI in a row, 20 times. The INIT drops both: the AP must take neither once it turns its interrupts on.
- **`vmm_rounds`:** in each round, an interrupt waits for the BSP, which has its interrupts off, while it restarts all
  the APs at once, through the ICR's shorthand. Each AP must start once, not before its SIPI, and the BSP must take its
  interrupt once, not before it turns interrupts on. The first round that goes wrong ends the case. What comes again
  later fails a later round, but for an INIT alone, which leaves no trace, and an INIT and a SIPI that the next round's
  INIT takes along. The rounds have no end, so that the scenario can save the child at any moment, and the payload
  prints one at most every 100 ms. Something waits a good part of the time, on a slow host too: a round makes few
  exits, as an AP only counts its start and halts, and with more APs than the host has CPUs, their INITs and SIPIs
  queue.

## Command line

| Word | Meaning |
|---|---|
| `env=native` or `env=hv` | Where the payload runs, which sets what each check expects (default `native`) |
| `console=ttyS<n>` | The console, COM1 to COM4 as Linux numbers them, optionally followed by `,` and the UART settings (default `ttyS1`, COM2: under hv, COM1 is hv's) |
| `chain` | Booted through PVH, boot the PVH loader's first module, the payload's own flat image, through the Linux boot protocol, as hv's root loader would, but a page below 18 MiB, off its alignment, instead of running the cases. The payload that boots moves itself up, and runs them |
| `child` | Run a child's cases in place of the root's, and then power off ([above](#as-a-childs-kernel)). `child=resets` or `child=rounds`: run that case for a child on two VPs or more |
| `nested` | With `env=hv`: hv runs under another hypervisor, as in QEMU, where it hides MONITOR and MWAIT from the root |
| `smi` | On QEMU's Q35: run the `smi` case alone, in place of the root's |
| `machine-check` | With `env=hv`: run the `machine_check` case alone, in place of the root's. hv's report ends the run |
| `partitions=<n>` | With `env=hv`: the partition cap, the root's included, that hv.toml gives hv, which hv's limits leaf reports (default 256, hv.toml's) |

The payload ignores every other word.

## Output

Each check prints one line on the console: `PASS: <case>: <check>`, `FAIL: <case>: <check>`, or
`SKIP: <case>: <check> (<why>)` for a check that doesn't apply where the payload runs. An AP's
checks name it after the outcome, by x2APIC ID: `PASS: cpu <n>: <case>: <check>`. Then come
`SUMMARY: <n> passed, <n> failed, <n> skipped`, over every CPU, and `payloads: passed` or
`payloads: failed`.

The run ends through QEMU's isa-debug-exit device: 0x20 when every check passed, 0x21 otherwise
(QEMU then exits with 65 or 67). The codes differ from hv's own, 0x10 and 0x11.

## Running it natively

`cargo xtask qemu payloads-native [--accel tcg]` runs it with 4 CPUs and checks the outcome. By
hand:

```powershell
cargo xtask build
qemu-system-x86_64 -accel whpx -cpu host,-vmx -machine q35 -smp 4 -m 512M `
  -kernel target\x86_64-unknown-none\debug\payloads -append "env=native" `
  -serial file:com1.log -serial file:com2.log -device isa-debug-exit,iobase=0xf4,iosize=0x04 `
  -display none -monitor none -no-reboot -nic none
```

`-accel tcg -cpu max` works too.

`cargo xtask qemu payloads-linux` boots the payload natively through the Linux boot protocol
instead: QEMU passes the payload's flat image as the initrd too, and `chain` has the PVH-booted
payload boot it.

## Adding a case

A case is a module in `src/cases/` with a `run(&mut Harness)` function, listed in
`cases::EVERY_CPU`, which every CPU runs, or in `cases::BSP`. It reports each check with
`Harness::check`, `check_under_hv` (native runs skip it), or `skip`, and asks `Harness::env` for
the expectations that depend on where it runs, and `Harness::bsp` for those that depend on the CPU.
A case that drives a child takes its pages, run page, and calls from `src/child.rs`.