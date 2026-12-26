# Performance

`perf-hardening` (PLAN.md §9.4) measures what hv's exits cost, first with the exit-latency microbenchmarks
below, and later with Linux-child benchmarks against KVM. This page says how they run, and records their results.

## Exit-latency microbenchmarks

Two programs take the measurements:

- **`perf-payload`** (`tests/perf-payload`) is a flat payload that runs in a child partition. It times each
  operation 4096 times, after 256 untimed runs, with the TSC: `LFENCE; RDTSC; LFENCE` before the operation and
  `LFENCE; RDTSC` after it. Every metric includes the timing's own cost, which `tsc` shows.

  | Metric | Operation | Path |
  |---|---|---|
  | `tsc` | None | The timing alone |
  | `cpuid` | CPUID leaf 0 | An exit to hv, which answers from the VP's CPUID table |
  | `pio` | `OUT` to port 0xE0 | An exit to hv, a return from `RUN_VP` to the VMM, which completes the write, and a new `RUN_VP` |
  | `mmio` | A write to guest page 0x3FFF_F000, which no memory backs | As `pio`, through hv's unmapped-GPA exit |

- **`hv-testvmm --bench`** runs the payload as it runs any flat payload, and also completes the writes to port 0xE0
  and to the page at 0x3FFF_F000. It reads the instruction at RIP itself, rather than rely on the bytes in hv's
  memory intercept, and completes only `mov [rdi], eax`, the payload's. It also times each `RUN_VP` that ends in one
  of those exits, from the call to its return, as the root sees it, and reports them as `run-vp-pio` and
  `run-vp-mmio`. A round trip includes the child's run up to its next exit, the payload's own timing among it.

Each result is one line, on the payload's console or on `hv-testvmm`'s output:

```text
perf: <metric> n=<samples> median=<cycles> p99=<cycles> unit=tsc
perf: tsc-frequency hz=<frequency>
```

Both programs take the median as the sorted samples' element n/2 (the upper one for an even n), and the 99th
percentile as their element ⌊99n/100⌋: the nearest rank's, or the one above it when n is a multiple of 100.

A child's TSC runs at the root's rate, so cycles convert to time with the frequency that `hv-testvmm` prints,
which hv's discovery leaves report (hvdrv's `GET_INFO`). To run the benchmarks on a root that hv hosts, with
`hv-tools` installed, build the payload's flat image as `hv-tools` builds `child-payload`'s
(`packaging/rpm/hv-tools/build.sh`), then:

```sh
hv-testvmm --memory-mib 16 --bench perf-payload.bin
```

These runs start `hv-testvmm` by hand, so it keeps its launcher's core-scheduling cookie rather than take one of its
own, as VMMs that `hvctl` starts do: run them with hv's SMT off, its default ([hvctl](hvctl.md#core-scheduling)). With
SMT on, hvdrv creates no partition for them (`EPERM`), unless each has a cookie of its own (`coresched new`).

## Guest-memory benchmark

`hv-testvmm --bench-map <MiB>` runs no payload. It creates a partition, maps that much of its own memory at guest
address 0 with `MAP_GPA`, and unmaps it with `UNMAP_GPA`, 16 times, after faulting the memory in, so that the round
trips cover hvdrv's pins and hv's calls alone. It does that twice, in a partition each: with memory that it asks the
kernel to back with huge pages (`MADV_HUGEPAGE`), which hvdrv maps as large pages wherever it gets them, and with
4 KiB pages (`MADV_NOHUGEPAGE`). hvdrv maps 4 KiB pages as a large page too where their frames happen to be contiguous
from a 2 MiB-aligned one, which pages that fault in one after another often get. So `--bench-map` faults in the even
pages before the odd ones, and, before it maps the 4 KiB pages, checks their frames in `/proc/self/pagemap` (as root,
which `/dev/hv` requires): it fails rather than time a large page as a small one. A partition's first map may need
deposits for its tables, and its unmap leaves them in hv's pool for the later rounds, so that map gets its own line.
It prints, in the format above:

| Metric | Round trip |
|---|---|
| `map-size` | None: the size, as `perf: map-size mib=<MiB>` |
| `map-large-first`, `map-small-first` | The first `MAP_GPA` of each kind, deposits included |
| `map-large`, `map-small` | The other 15 `MAP_GPA` calls |
| `unmap-large`, `unmap-small` | Every `UNMAP_GPA` call |

```sh
hv-testvmm --bench-map 256
```

## Results

Each set of results names its host, whether hv ran nested, and hv's commit. Physical validation is deferred to v2
(owner, 2026-12-18), so every set here is nested, with hv under QEMU/WHPX or under KVM on CI's KVM lane, and the
sets on bare metal, the benchmarks against KVM, and lazy VMCLEAR's physical timings are unmeasured until then (#2053,
#2401, #2397). VMCS option B isn't on `main`: nested, it made exits faster on some hosts and slower on others, so the
owner deferred it to a bare-metal measurement in v2 (2026-12-21, #2084).

**Nested under QEMU/WHPX (2026-12-16).** `cargo xtask qemu child-perf --release` on an Intel server-class host,
nested under QEMU/WHPX, with hv's release build at 771377267 (main). The root's tools came from main's nightly
`linux-artifacts` RPMs, at eba493372, whose `hv-tools` inputs differ from 771377267's only in comments and in
libhv's fake. Three runs passed, each on its own; the table gives the median of their three medians, and the
lowest and highest of them, in TSC cycles:

| Metric | Median, cycles | Runs' medians, cycles |
|---|---|---|
| `tsc` | 58 | 44 to 58 |
| `cpuid` | 2.28 million | 1.87 to 2.36 million |
| `pio` | 5.41 million | 4.85 to 5.52 million |
| `mmio` | 5.41 million | 5.13 to 5.45 million |
| `run-vp-pio` | 5.42 million | 4.85 to 5.59 million |
| `run-vp-mmio` | 5.38 million | 5.15 to 5.46 million |
| `map-large-first` | 296 million | 291 to 309 million |
| `map-large` | 286 million | 274 to 296 million |
| `unmap-large` | 284 million | 279 to 295 million |
| `map-small-first` | 353 million | 342 to 399 million |
| `map-small` | 305 million | 286 to 313 million |
| `unmap-small` | 350 million | 336 to 369 million |

`map-size` was 256 MiB in each run.

- **What it shows.** An exit that hv completes, CPUID, costs about 2.3 million cycles here, and one that goes to
  the VMM and back, port I/O or MMIO, about 2.4 times that. The root's `RUN_VP` round trips match the child's
  `pio` and `mmio` within the runs' spread. Mapping 256 MiB, or unmapping it, costs a few hundred million cycles
  either way, with large pages or 4 KiB ones, and a partition's first map within a sixth of its later ones.
- **What it can't say.** Under QEMU/WHPX, hv runs on nested VMX, whose VMX instructions the hypervisor below it
  handles (see "A child's round trip to the root under nesting" below), so the nesting dominates these numbers:
  they compare hv's exits with one another on this host, not what they cost on hardware. The runs are
  functional ones, on a shared host, and their 99th percentiles are several times their medians.

**A dispatch's MSR switch, nested under QEMU/WHPX (2026-12-17).** `cargo xtask qemu child-perf --release` on an
Intel server-class host, nested under QEMU/WHPX, with hv's release build at bc9bc5746 (main) before #2407's switch
of only the MSRs that differ, and with it after. The root's tools came from main's nightly `linux-artifacts` RPMs,
and `hv-testvmm` ran pinned to one CPU (`taskset -c 1`), which the scenario's driver doesn't do, to cut the spread
between runs. Eight runs before and four after passed, interleaved, each on its own; the table gives the median of
each set's medians, and the lowest and highest of them, in TSC cycles:

| Metric | Before, median | Before, runs' medians | After, median | After, runs' medians |
|---|---|---|---|---|
| `cpuid` | 1.57 million | 1.54 to 1.66 million | 1.57 million | 1.52 to 2.21 million |
| `pio` | 3.70 million | 3.62 to 5.12 million | 3.54 million | 3.46 to 3.69 million |
| `mmio` | 3.67 million | 3.62 to 5.28 million | 3.56 million | 3.50 to 5.06 million |
| `run-vp-pio` | 3.69 million | 3.62 to 5.09 million | 3.55 million | 3.46 to 3.81 million |
| `run-vp-mmio` | 3.66 million | 3.63 to 5.26 million | 3.56 million | 3.50 to 5.05 million |

- **What it shows.** A round trip to the VMM costs about 3% to 4% less, about 0.1 to 0.15 million cycles, and an
  exit that hv completes, which switches nothing, costs the same. Each RDMSR and WRMSR of a switched MSR exits to
  the hypervisor below hv, and here the child's CSTAR, KERNEL_GS_BASE, and IA32_XSS match the root's, so the
  measured switch skipped their writes both ways, and IA32_XSS's read as the VP leaves: 7 of its 28 accesses. The
  merged switch always writes LSTAR and CSTAR, which hold the root's kernel addresses, so that a dispatch's
  duration doesn't depend on them (docs/threat-model.md, "Residual risks"): on this host it skips 5 of the 28, and
  its gain is somewhat smaller than the one shown, which these runs didn't re-measure. A child whose values match
  the root's in more MSRs, such as a Linux child's, saves more. An unverified prototype that switched no MSRs at
  all, which T6 doesn't allow, put the most that the MSRs could save at about 11%.
- **What it can't say.** The host was shared, so some runs' medians are far from the others (the ranges' upper
  ends); the medians of the sets, and the runs whose `cpuid` stayed near 1.55 million, agree.

**A UEFI child's timer ticks, nested under QEMU/WHPX (2026-12-18).** The Azure Linux child under SVM, on the AMD
development host (an AMD host without VT-x, 16 logical CPUs), nested under QEMU/WHPX: `cargo xtask qemu --release` of a
local variant of `child-azurelinux` under SVM, as `svm-child-linux` mirrors `child-linux` (#2157 adds it). hv was main's
760e4876c, which has fast path 5, the MTRRs ([enlightenments](architecture/enlightenments.md#the-mtrrs)), and the root's
RPMs came from #2547's `linux-artifacts`, as main's run 50301773202 builds them, with OpenVMM 0.5.0-11, which opts every
child into it. In the runs with fast path 5 hidden, a local change kept its bit out of hv's discovery leaf, so that
OpenVMM answered the MTRRs from hv's registers, as before #2547. A local count in hv-vp's run, not in the tree either,
tallied the exits of the child's VP 0, by kind and by who completed them, from each injection of the firmware's timer
vector, 40h, to the next: a tick. A tick nests where its injection comes at the same RIP as the last one's, with RSP at
most a page lower. Some runs had a 4-thread Verus job beside QEMU, `cargo xtask verify --crate hv-partition --threads
4`, as #2372's run 9 had a 4-thread build job beside it. Each run's counts cover whole hundreds of ticks, up to the
firmware's hand-off to Linux or its failure:

| Fast path 5 | Beside QEMU | Result | Ticks | Exits | To the VMM | MTRR and SYSCFG reads to the VMM | Longest chain of nested ticks | Hand-off to Linux |
|---|---|---|---|---|---|---|---|---|
| Hidden | Nothing | Passed | 4,000 | 359,772 | 253,051 | 206,895 | 4 | 58.2 s |
| On | Nothing | Passed | 1,700 | 330,108 | 40,188 | 0 | 5 | 31.7 s |
| On | Nothing | Passed | 1,500 | 335,056 | 38,975 | 0 | 3 | 27.9 s |
| Hidden | Verus job | Passed | 4,300 | 365,005 | 255,751 | 208,617 | 23 | 71.1 s |
| Hidden | Verus job | Passed | 5,500 | 370,206 | 258,041 | 210,171 | 15 | 91.0 s |
| On | Verus job | Passed | 2,000 | 337,178 | 39,675 | 0 | 3 | 39.5 s |
| On | Verus job | Failed | 3,500 | 235,159 | 29,783 | 0 | 13 | None |

The hand-off is OpenVMM's clock, from the child's start, when it logs the firmware's diagnostics at
ExitBootServices. The same-day pairs, with fast path 5 on and hidden, are the comparison; the numbers of 2026-12-17,
under "History", are history only.

- **What it shows.**
  - Fast path 5 takes every MTRR and SYSCFG read off the VMM. Without it, about 207,000 to 210,000 of them a boot
    went to OpenVMM; with it, none did, and hv answered about 197,000 to 204,000 in each run that passed. The
    firmware's exits to the VMM fell by about 84%, and it handed off to Linux in about half the time: 28 to 32 s
    against 58 s alone, and 39.5 s against 71.1 and 91.0 s beside the Verus job.
  - The reads come in sweeps of 21 (`IA32_MTRRCAP` three times, `SYSCFG`, `IA32_MTRR_DEF_TYPE`, and the 16 variable
    MTRRs), two to a tick in #2372's count, which made them 42 of a tick's 44 exits to the VMM. With fast path 5, the
    most reads in one tick was a multiple of 42 in each 100 ticks; with it hidden, it was also 105, five sweeps, or
    108. In the first 600 ticks of two runs alone, one with fast path 5 and one without, 90 to 100 of each 100 had at
    least one MTRR or SYSCFG read before the next tick. But a tick can read none: after the first 100 ticks, each
    100's fewest-exit tick in those runs had 9 exits, 3 of them to the VMM, the `IA32_APIC_BASE` read, the EOI and an
    interrupt window; beside the Verus job, it had 8 or 9, the 8 the same without the root's external interrupt. The
    window would go with #2406's synthetic timers, and the EOI with #2405's synthetic EOI MSR if the firmware used it
    rather than the x2APIC one; the `IA32_APIC_BASE` read leaves the VMM only with stage B's own APIC (#2050).
  - Fast path 5 isn't what shortened the ticks' chains since 2026-12-17: with it hidden, they were already short, 4
    deep alone and 15 and 23 beside the Verus job, and with it, 3 to 5 alone and 3 and 13 beside it. #2372's
    overflow, `PAGE FAULT STACK OVERFLOW` on the DXE stack, came in none of these runs, nor in the two below.
  - One run with fast path 5 beside the Verus job failed, on a busier host: the root took 74 s to start the child,
    where it took 17 to 27 s in the others. After chains of up to 13, the child triple-faulted in DXE at 99 s, before
    its firmware's hand-off. Its cause is unknown. Nothing was logged. Its RSP, 0x3F3FF278, is far from the DXE stack
    that #2372's overflow hit (a 128 KiB allocation at 0x41E5000), and about 1 MiB above the stack's end that the
    lane's overflows reached (0x3F300000). Its RIP, 0x4206678, was at the tick's entry stub, on a `sub rsp, 8`, which
    can't fault, followed by `mov qword [rsp], 40h`: not at the firmware's panic `ud2`, where #2372's failures, the
    lane's and #2108's all ended. The same loaded runs also hit #2551's stop, of a kind that the platform below hv is
    shown to cause ([testing](testing.md), "Wrong reads under nested WHPX"). #2108 tracks the triple fault
    (issuecomment-7843890046).
- **Without the count.** Two runs with fast path 5 and the Verus job ran without the count. One passed, with the
  hand-off at 79.2 s, and the root took 51 s to start the child. In the other, hv stopped on one of the root's own
  exits, `Unsupported { reason: 124 }`, while the child's firmware was in DXE: #2551's stop, of a kind that the
  platform below hv, under nested WHPX on a saturated host, is shown to cause ([testing](testing.md), "Wrong reads
  under nested WHPX").
- **History.** History only, from runs that the pairs above replace: on 2026-12-17, at main's 898b2cd97 with OpenVMM
  0.5.0-9, the same count had the firmware hand off at 132 s alone, with chains of up to 65. #2372's run 8, with a
  4-thread build job beside QEMU, reached a chain of 78, and its run 9, beside another, overflowed the stack at about
  80 levels (issuecomment-7800876404). So main's other changes since then, or the host's load that day, made the
  firmware about twice as fast without fast path 5 as it was then.
- **On the KVM lane.** `child-azurelinux` still fails on the lane's Intel jobs with fast path 5. With hv's dev build,
  its firmware's stack overflowed on Xeon Platinum 8573C runners. With its release build, on Xeon 6975P-C runners
  under KVM and a Xeon 6973P-C under Hyper-V, its watchdog fired in DXE, with no overflow logged, where its log ends
  as SynicTimerDxe starts the tick ([ci](ci.md#the-kvm-lane)). There each MTRR read still costs an exit that hv
  completes. Estimated from `child-perf`'s medians for a CPUID exit, which hv completes too, 1.4 to 1.7 ms, a pair of
  sweeps would take about 60 to 70 ms, against a 10 ms tick.
- **What it can't say.** These are one or two runs a case on a shared host, whose other load varies from run to
  run, as the hand-offs beside the Verus job show (39.5 to 91 s). The count logs on hv's serial console every 100
  ticks, which stalls the VP, so its runs' times and chains include those stalls.

**A VPID per VP, nested on the KVM lane (2026-12-19).** hv with a VPID of its own for each child's VP under VMX, and
a dispatch that invalidates it only where the VP's translations on the CPU may not be its own and current (#2398),
on the KVM lane's runners, nested: hv under KVM, itself in a VM. Lane run 50426555337 ran the lane's default lists at
ca295760f, the change on main at 7a135da1c. `child-smoke` now also counts the flushes of VP tags that hv's
dispatches make (on VMX, INVVPIDs), and asserts that the narrowed rule skips the flush on a VP's unchanged return:
the first VP's return to the bootstrap processor, after the second VP's runs there, takes none under VMX, where
v0's shared VPID took one, and the test's dispatches flush 6 times in all, once wherever a VP runs on a CPU where it
didn't run last, so the check fails if the count counts nothing. Lane run 50456108373, nested too, ran that
assertion at cc3ed5188, with `vmx-root-payloads` and `map-stress` on its two Intel jobs and `svm-child-smoke` on its
four AMD jobs.

- **What it shows.** Correctness, nested, and that hv skips the INVVPID on a VP's unchanged return. Run 50456108373's
  two Intel jobs, a Xeon Platinum 8573C runner under Hyper-V and a Xeon 6975P-C runner under KVM, passed
  `child-smoke` with its count, `vmx-root-payloads` and `map-stress`: on both, the first VP's return to the bootstrap
  processor flushed its VP tag 0 times, and the test's dispatches flushed VP tags 6 times. Its four AMD jobs, two
  EPYC 7763 and two EPYC 9V74 runners under Hyper-V, passed `svm-child-smoke`, which logs the same line without
  checking it: under the shared tag, that return flushed the tag once, as v0's rule does, and the test's dispatches 4
  times. Under SVM the bootstrap processor runs the test's four stages alone, and each stage has a new binding, so
  its first dispatch flushes the shared tag; QEMU's TCG skips the third stage, the second VP's #DB delivery loop
  (`delivery_loop`), so it gives 3. Run 50426555337's two Intel jobs passed every VMX scenario and every image
  scenario, among them `child-smoke` (before its count), `vmx-root-payloads`, `map-stress`, and the Linux children's,
  but the non-blocking `child-linux-hv1` on the Xeon 6975P-C, which wasn't up in time there, as
  [ci](ci.md#the-kvm-lane) records for that model. Its four AMD jobs, where children keep the shared tag, passed
  their lists but one non-blocking scenario: `svm-child-azurelinux` passed on the EPYC 9V45 runner and failed on the
  three EPYC 7763 ones with its firmware's DXE stack overflow under hv's dev build, as [ci](ci.md#the-kvm-lane)
  records for those runners.
- **What it can't say.** The count shows only that hv skips an INVVPID, not what that saves nor what the CPUs' TLBs
  keep. KVM's nesting runs all of an L1 vCPU's L2 VPIDs under one VPID of its own (`vpid02`), flushes it whenever
  the L2 VPID changes, and emulates INVVPID by flushing it whole, so a nested run neither saves the invalidations
  nor keeps a VP's translations across other VPs' runs, and the lane's times for the Linux children can't show the
  change. Three physical checks stay unverified until v2 (#2111, #2053): that the narrowed rule is enough on bare
  metal (no stale translation is used), that a CPU keeps a VP's translations while other VPIDs run on it, and what
  skipping the INVVPIDs saves against v0's shared VPID.

**Stage A and stage B, nested under QEMU/WHPX (2026-12-23).** What a child gains where hv keeps its local APICs, in
stage B, rather than OpenVMM, in stage A, for OpenVMM's new default (#2052). The host was an Intel client-class one,
with fast and slow cores, nested under QEMU/WHPX, with hv's release build at 96d128e0b (main) and a root on four vCPUs.
By the roots' own boot times, every run had the slow cores, so these times compare only with each other: a later run on
the fast ones measured round trips about 2.5 times as fast (#2838). The root's RPMs came from #2857's `linux-artifacts`
run 51233245919, hvdrv with its change among them, but for OpenVMM: nanvix/openvmm@7f93c86a3 with the new default
(nanvix/openvmm#207) and two local probes. Local scenarios, which aren't in the tree, started the children in stage A
and in stage B by turns.

Minimal Linux children, on two VPs. Without the HV#1 interface (`--hv`), Linux ticks on its APIC's timer and uses the
xAPIC page; with it, Linux ticks on a synthetic timer and uses the x2APIC's MSRs. Each child timed 2,000 IPIs, 600 round
trips, and 100 sleeps. The table gives the medians, over 20 children in each stage, of each child's median and of its
90th percentile. The first row leaves out one stage A child, whose second CPU was busy with something else, so that most
of its IPIs weren't needed:

| Metric | HV#1 | Stage A | Stage B |
|---|---|---|---|
| An IPI to a CPU that runs, until it's done (`membarrier`) | No | 468 µs, 599 µs | 174 µs, 242 µs |
| | Yes | 264 µs, 359 µs | 127 µs, 156 µs |
| A round trip between threads on two CPUs, both asleep between the messages | No | 918 µs, 1,182 µs | 415 µs, 522 µs |
| | Yes | 498 µs, 684 µs | 320 µs, 396 µs |
| How late a 20 ms sleep ends | No | 785 µs, 1,057 µs | 431 µs, 539 µs |
| | Yes | 706 µs, 893 µs | 681 µs, 1,454 µs |
| From `hvctl start` to the child's init | No | 1.51 s | 1.24 s |
| | Yes | 1.02 s | 1.04 s |

What a tick of the child's 100 Hz clock costs, from `hvctl stats --exits` over 10 s, as the median of two children in
each stage. The root makes a hypercall to dispatch the VP again after each exit that hv doesn't complete, and one for
each interrupt that OpenVMM raises in stage B. The idle child has one VP and keeps its tick (`nohz=off`); its row in
stage A is one child's:

| Child | HV#1 | Child's exits, stage A | Stage B | Root's hypercalls, stage A | Stage B |
|---|---|---|---|---|---|
| One CPU busy, the other idle | No | 4.44 | 4.42 | 4.44 | 3.21 |
| | Yes | 4.15 | 4.16 | 4.15 | 4.11 |
| Idle | No | 3.15 | 3.14 | 3.15 | 2.14 |

The Azure Linux child, through UEFI on two VPs, with its disk and NIC on VMBus. Two children in each stage made three
passes. The root's caches were dropped before each child, so its first pass read the disk cold. The table gives the
medians of the later passes, with the lowest and the highest:

| Metric | Stage A | Stage B |
|---|---|---|
| Reading 128 MiB from the disk, 1 MiB at a time | 99 ms (97 to 383) | 82 ms (79 to 116) |
| 1,000 reads of 4 KiB from the disk | 591 ms (384 to 642) | 446 ms (265 to 815) |
| 32 MiB from the root | 49 ms (44 to 63) | 49 ms (47 to 54) |
| 32 MiB to the root | 79 ms (65 to 185) | 85 ms (67 to 141) |
| 200 round trips with the root | 203 ms (144 to 234) | 170 ms (138 to 260) |

- **What it shows.** hv completes a stage B child's accesses to its APIC, all of which go to OpenVMM in stage A.
  - Without the HV#1 interface, an IPI takes 0.37 times as long, and a tick costs the root about one hypercall less,
    since hv completes the EOI. The write of the next deadline still returned to hvdrv, which arms a timer for it (until
    #3063, below), and an IPI to a CPU that runs still ended that CPU's run (until #2950, below).
  - With the interface, an IPI takes 0.48 times as long, but a tick costs the root as many hypercalls as before. hv
    completes the EOI there too, but OpenVMM keeps the synthetic timers, and raises their interrupts with a hypercall.
  - Disk and network are as fast in both stages, within the passes' spread.
- **What may be slower.** The tail of a sleep with the HV#1 interface. With 20 children in each stage, that may be
  chance: a permutation test of the table's medians gives p = 0.04, but one of the means gives 0.21, and one of the
  ranks 0.25. If it isn't chance, the likely cause, by reading, is the synthetic timers again: a halted stage B VP's
  thread sleeps in hvdrv, and a signal has to end that sleep before OpenVMM can raise the timer's interrupt.
- **What it can't say.** What the stages cost on hardware (#2053): here, nesting makes each exit cost far more. In
  either stage, IPIs to a running CPU took 2 ms or more at times, 0.7% of them in stage A and 0.4% in stage B. They came
  in bursts that hit neighbouring children of both stages, so they're the host's noise.
- **On the KVM lane's Xeon 6975P-C runners, a child starts much sooner in stage B.** In the nightly of 2026-12-23 (lane
  run 51334073774), the child on two VPs without the HV#1 interface reached its init after 44, 38, and 47 s in stage B
  (`child-linux-smp`), and after 120, 102, and 368 s in stage A (`child-linux-smp-stagea`), on the same three runners.
  The 368 s are #2715's slowdown, which this child has shown only in stage A. In the rehearsal of the new default, lane
  run 51261001543, it took 50 s in stage B and 70 s in stage A, on one such runner. The lane doesn't measure, so take
  these as single runs, with hv's dev build.

**An IPI to a CPU that runs, without a return to the root, nested (2026-12-24).** hv kicks a CPU that runs a stage B
VP to give it an interrupt. Until #2950, the kick ended the VP's run: hv returned to the root, hvdrv dispatched the
VP again, and only then did hv inject the interrupt. Now hv enters the VP again itself. It returns to the root at a
second kick's exit in a row (#3015), and still where a kick comes between its plan and the entry, which that kick holds
back ([vLAPIC](architecture/vlapic.md#ipis-and-kicks)).

One local build of hv, from #3015's ca74b5c6a, had three rules for that, which its children got by turns: hv returns
at each kick's exit, as before; it goes on after each one, up to the bound of 64 exits; or it returns at the second
one in a row, as it does now. The host, the packages and the timing program were those of the set above, nested
under QEMU/WHPX, with hv's release build. 72 minimal Linux children ran in two boots. By the roots' own boot times,
these had the fast cores, so compare the three rules only with each other. The table gives the medians, over 12
children each, of each child's median and of its 90th percentile. In the last two rows, hv timed the kicked CPU
itself:

| Metric | HV#1 | Returns at each one | Goes on after each | Returns at the second, as now |
|---|---|---|---|---|
| An IPI to a CPU that runs, until it's done (`membarrier`) | No | 70 µs, 74 µs | 43 µs, 50 µs | 43 µs, 50 µs |
| | Yes | 50 µs, 52 µs | 23 µs, 27 µs | 23 µs, 24 µs |
| A round trip between threads on two CPUs, both asleep between the messages | No | 161 µs, 176 µs | 160 µs, 171 µs | 160 µs, 171 µs |
| | Yes | 119 µs, 129 µs | 122 µs, 131 µs | 120 µs, 128 µs |
| How late a 20 ms sleep ends | No | 185 µs, 258 µs | 184 µs, 261 µs | 183 µs, 260 µs |
| | Yes | 303 µs, 412 µs | 300 µs, 437 µs | 305 µs, 362 µs |
| From the kick's exit to the VP's next entry | No | 27 µs, 28 µs | 1.0 µs, 1.0 µs | 1.0 µs, 1.0 µs |
| | Yes | 27 µs, 28 µs | 1.0 µs, 1.0 µs | 1.0 µs, 1.0 µs |

The price is the root's, where a VP gets kicks without a pause. In the root payloads' `stage_b` case, one VP sends
IPIs to another one, which counts in a loop of its own between them. Meanwhile, the root sends the second VP's CPU
100 interrupts, one after the other. An NMI goes before an interrupt, so if a kick and one of these wait for the
same entry, the interrupt waits for the next one. Two lane runs, 51565638186 on Intel and 51572497260 on AMD, booted
hv with each rule by turns on the same runners, 12 times each, with hv's dev build: e5967626e (main), a01785e3c
(#2950), and ca74b5c6a. The table gives the slowest of the 100 interrupts, as the median over all storms, with the
lowest and the highest:

| Runners | Returns at each one | Goes on after each | Returns at the second, as now |
|---|---|---|---|
| Xeon 6975P-C, three runners, 36 storms | 4.0 ms (3.8 to 5.5) | 9.0 ms (3.8 to 58.4) | 6.8 ms (3.8 to 7.1) |
| Xeon 6973P-C, one runner, 12 storms | 4.2 ms (3.4 to 6.2) | 5.5 ms (3.5 to 12.3) | 5.6 ms (3.4 to 6.5) |
| EPYC 7763, three runners, 36 storms | 0.7 ms (0.5 to 0.9) | 1.0 ms (0.6 to 2.8) | 1.0 ms (0.6 to 1.2) |
| EPYC 9V45, three runners, 36 storms | 0.5 ms (0.3 to 0.8) | 0.8 ms (0.4 to 2.8) | 0.6 ms (0.4 to 1.8) |
| EPYC 9V74, two runners, 24 storms | 0.6 ms (0.4 to 0.7) | 0.8 ms (0.5 to 1.1) | 0.6 ms (0.5 to 0.9) |

- **What it shows.**
  - An IPI to a CPU that runs takes 39% less time without the HV#1 interface, and 53% less with it. The limit makes
    no difference: where hv goes on after each kick, a second one came in a row in 1% of a child's kicks (the median),
    and in 4.5% at most. On the same host's slow cores, a prototype without the limit had saved 45% and 60%, over 80
    children (2026-12-23).
  - A CPU that sleeps gains nothing, as the round trips and the sleeps show: nobody kicks it, since the interrupt
    wakes the VP's thread in the root.
  - The limit is there for the storm. Without it, one of the root's interrupts waited for 58.4 ms, through dozens of
    kicks' exits. With it, none in the table took longer than 7.1 ms.
  - In the storm, the kicked VP takes more of the IPIs: on average 10.1% on Intel, and 3.0% with a return at each
    kick's exit. On AMD, it's 5.9% against 1.6%, but the storms there differ widely, and it took less than 1% in 17
    of 96 storms (27 with a return at each one). The limit takes nothing from that gain: without it, it's 10.2% and
    4.5%.
  - But its own code gets no further. For each IPI sent, its loop made 135 to 1,176 steps, against 136 to 1,222. So
    a VP can still keep another VP of its child from most of its running, by IPIs alone.
- **On other runners,** and in two later runs with the limit (51655674403, main's 99c0aeccb with #2950, and
  51737719657, main's f228cb879 with it), the slowest interrupt took 5.5 ms on a Xeon Platinum 8573C and 11.1 ms on a
  Xeon Platinum 8370C. On a Xeon 6973P-C it took 6.9 ms, on one EPYC 9V45 2.4 ms, and in a third run with the limit
  (51568912355) 1.8 ms on an EPYC 7763, all more than in the table. In the lane's earlier runs, without the limit, it
  took up to 9.2 ms on the 8573C (4.6 ms with a return at each kick's exit), and up to 20.4 ms on the 8370C (11.0 ms).
  On the 8370C without SMT, the kicked VP took less than 2% of the IPIs in four of nine storms, one of them with the
  limit, and at most 13% (3% with a return at each kick's exit). With SMT, in four storms before the limit, it took 1%
  to 2%, and its loop made 11 to 56 steps for each IPI.
- **What it can't say.** What any of this costs on hardware (#2053), where an exit costs far less. The lane
  validates rather than measures (PLAN §7.6), and each of these slowest interrupts is a single sample. It also can't
  say what several senders cost. If they kick one VP at once, every second kick in a row returns to the root, as
  each one did before. #2405 has to look at that again, since kicks will often be in a row once an EOI doesn't exit
  any more.

## Known costs

**A child's start under nested virtualization (suspected; fix 2 measured on the KVM lane).** Starting a Linux
child took about 15 seconds before its kernel loaded, and mapping 1 GiB of guest RAM about 30 seconds, under nested
virtualization. A reading of the code suggests where the time goes:

- `MapGpaPages` waits for no CPU. Its tables come from hv's pool, which hvdrv's deposits fill, and each deposit
  takes frames from the root: hv removes them from the root's EPT, and every CPU that runs the root must flush its
  translations and acknowledge (PLAN §4.5) before the call returns. That round costs an NMI to every other root CPU
  and an INVEPT on each.
- hv bounds a rep call's time per execution (PLAN §4.8: about 50 µs), and each execution ends with its own round. A
  deposit's rep updates the root's EPT and IOMMU tables, which a hypervisor below hv may trap, so an execution may
  complete few reps: a child's start would then take about one round per deposited frame, a few hundred in all.

On the KVM lane's Intel runners now, the minimal child's VM, its 256 MiB of RAM mapped, is built 0.37 to 0.62 s
after its VMM starts, and its kernel's first line comes 2.7 to 4.6 s after its service starts (below), so there the
start's deposits and their rounds come within that build.

The fixes, in order:

1. A rep call's bound of 1 ms when hv runs under a hypervisor, and about 50 µs on bare metal (`hypercall-core`,
   #679 and #749).
2. INVEPT of the flushed partition's EPT alone, rather than of every context (`world-switch`). Done (#2375): on the
   KVM lane's Intel runners, a child's start didn't change beyond the noise (below).
3. Deferred until measured: a deposit's root round that waits for its call's last execution, with the deposited
   frames unused until then.

**Measurement plan.** On an Intel host with VT-x, before and after each fix, with hv nested under a hypervisor and
on bare metal (the bare-metal runs are deferred to v2, #2053):

- A child's start: the time from the VMM's start to the child kernel's first console line, and each `MAP_GPA`'s
  duration (`strace -T -e trace=ioctl` on the VMM).
- The rounds per start: `hvctl stats --exits` before and after the start. The root's VMCALL exits against the
  VMM's `MAP_GPA` and hvdrv's deposit calls give the executions per call, and `hvctl stats` the frames deposited.
- One round's cost: `--bench-map`'s `map-large-first` against `map-large`, the same map once hv's pool holds its
  tables, divided by the rounds between the two.

**Fix 2 on the KVM lane (measured, 2026-12-15).** The lane's Intel runners run hv nested under KVM, itself in a VM:
[ci](ci.md) names the hypervisor below the other runner models, and the 8370C runners' jobs name Microsoft Hyper-V.
There, child-linux's minimal child was timed from the root's log:

- T0 is `minimal: Starting hv-partition@minimal.service`.
- T1 is the child's first console line, at the first `minimal: [`, which can follow the root's shell prompt on its
  line.
- T2 is `minimal: HV_MINIMAL_SHELL_READY`.

"Before" comes from main's nightly lane runs before #2375, which run the whole lane. "After" comes from #2375's own
whole-lane run, at a8d708528, whose code runs as dfd7384da's, and from runs of child-linux alone on main at #2375's
merge (dfd7384da). Each run counts every attempt whose child-linux passed, a re-run job's first attempt included.
T1−T0 and T2−T0, in seconds, per job, with each job's run:

| Runner's CPU | Before fix 2, whole lane | After, whole lane | After, child-linux alone |
|---|---|---|---|
| Xeon 6975P-C | 3.82, 37.39 (49417709454) | 3.75, 35.86 (49547559001) | 3.98, 30.64 and 3.80, 32.77 (49599085049) |
| Xeon Platinum 8573C | 3.09, 24.11 (48385006020); 2.91, 16.69 and 3.09, 22.32 (48888015100); 2.77, 17.02 and 3.10, 21.90 (49025563115); 3.02, 18.88 (49158556412); 2.81, 17.67 (49417709454) | 2.74, 18.13 (49547559001) | 3.36, 24.69 (49599085049); 2.80, 17.53 (49599184540) |
| Xeon 6973P-C | 3.27, 26.13 (49025563115); 3.41, 22.65 (49417709454) | none | 3.21, 24.93 (49599184540) |
| Xeon Platinum 8370C | 4.57, 45.26 (49158556412); 3.91, 58.80 (49417709454) | none | none |

- **No gain beyond the noise.** On the 8573C, with seven jobs before and three after, the ranges overlap: T1−T0 2.8
  to 3.1 s before and 2.7 to 3.4 s after, and T2−T0 16.7 to 24.1 s before and 17.5 to 24.7 s after. On the
  6975P-C, the whole-lane job after, 3.75 and 35.86 s, is close to the one before, 3.82 and 37.39 s. Runs of
  child-linux alone may finish faster than whole-lane ones, so like-for-like comparisons take whole-lane runs: the
  6975P-C's lower T2−T0 alone, 30.6 and 32.8 s, needn't be fix 2's. The 6973P-C's one job after is in line with its
  two before.
- **What that says.** Fix 2 didn't shorten a child's start beyond the noise. On these runners, the start's flush
  rounds come with the mapping of the child's RAM as the VMM builds the VM, which OpenVMM's log puts 0.37 to 0.62 s
  after its start in every job here, and most of the start is the child's own boot under nesting. So the lane can't
  size INVEPT's share of a round, nor what fix 3, a deposit's one round per call, would save. Fix 3 stays deferred
  until a measurement isolates the rounds' cost, such as each round's own time, on bare metal or on a host whose
  exits are slow.
- **What else changed.** Between the last run before (e806d96c3) and dfd7384da, main's other merges touch only what
  HV#1 children use, OpenVMM's new pin among them, and child-linux's driver, which only gained child-linux-hv1. None
  is on the minimal child's path.
- **What it can't say.** The lane validates rather than measures (PLAN §7.6): its runners vary from run to run, and
  a few jobs per model show only large effects. The plan's runs on bare metal, deferred to v2 (#2053), and its
  measures per call, remain.
- **History.** Lane trial 47647149539, on an 8573C runner before fix 2, had T1−T0 3.31 s and T2−T0 26.32 s. #2060's
  3.6 s for it took the first line that starts with `minimal: [`, the child's second. The 33 s that "Under nesting"
  gives below is the driver's span in the same run, from its "started minimal" to its "minimal is up, and powered
  off", which adds the child's power-off and the driver's polls.

**A child's round trip to the root under nesting (counted, 2026-12-06).**
- **What an exit costs.** hv-vmx's `run` writes every VMCS field at each entry, 103 of them, or 104 where the
  processor lets guests run XSAVES (the XSS-exiting bitmap), and one more where it allows ENCLS exiting (the
  ENCLS-exiting bitmap, #2400, and in a child's since #3194), and the entry trampoline writes HOST_RSP too. It
  reads the exit's 9 fields and the whole guest state's 56 after it. So an exit that hv completes costs 169 to 171
  VMCS accesses. Options A and B, which would skip some of them, aren't in v0 (PLAN's "VMCS writes").
- **What a round trip costs.** An exit that goes to the root and back costs about 340: two such runs, 338 to 342,
  and the child's VMCLEAR as it parks, the root's VMPTRLD, and the child's VMCLEAR and VMPTRLD as it's loaded
  again. It also costs two entries and the XCR0 and MSR switches (`world::dispatch`'s `Host::enter` and `leave`),
  which write LSTAR and CSTAR always and the other registers only where their values differ (#2407, measured above).
  That covers an external interrupt as well as an exit for the VMM.
- **Why the child's run ends at each external interrupt.** Every external interrupt is the root's, since hv's own
  signals are NMIs.
- **Under nesting.** Under a hypervisor without VMCS shadowing, each of those accesses traps. On the KVM lane's
  runners (KVM nested in a VM), a minimal Linux child's VP took about 250 external interrupts a second, each a
  round trip, and the child wasn't up after 300 seconds (lane trial 47619492533). At 100 Hz rather than
  x86_64_defconfig's 1000 (#1934), the child has a tenth of the ticks to take, each a kick from its VMM and exits:
  the minimal child was up 33 s after its start, and child-linux-smp's child 71 s after its own, on an Intel runner
  (lane trial 47647149539).
- **What the lane is for.** It validates and doesn't measure (PLAN §7.6), and the cuts to the round trip wait for
  v2 (PLAN's "VMCS writes").
- **Future work, outside v0.** Where hv runs under KVM or Hyper-V, the enlightened VMCS that they offer a nested
  hypervisor would make VMREAD and VMWRITE memory accesses.

**A stage B VP's timer tick (fixed in hvdrv, measured 2026-12-21).** When the guest's TSC reaches a stage
B VP's deadline, hvdrv's timer ends the VP's run, and hv reports the deadline as passed (1), since it expires the
timer only in the next dispatch's hold. hvdrv used to arm its timer there, in the past, and tell hv so in `armed`:
the next dispatch expired the timer and entered the VP, which then exited at once for that timer's interrupt, one
entry and one exit more per tick. hvdrv now arms nothing for a deadline that has passed, and reports `armed` as 0, so
that the next dispatch expires the timer, and enters the VP with the tick, or returns first if the deadline is set
again then, without the extra round (#2104). A halted VP's thread doesn't sleep for such a deadline either.

- **What's checked.** hvdrv's test against its fake hv checks that a deadline that has passed reaches hv's next
  dispatch as `armed` 0, and that a halted VP's thread doesn't sleep for it.
- **How it was measured.** On an Intel server-class host, nested under QEMU/WHPX, with the root's images from
  main's linux-artifacts at release 14, and the old hvdrv rebuilt from the same tree with #2488's change undone. The
  child was the minimal one, with 1 VP, in stage B and without `--hv`, so that Linux ticks on hv's TSC-deadline
  timer rather than on Hyper-V's synthetic timers. OpenVMM started its APIC in x2APIC mode (`--x2apic on`), and the
  kernel's `noapic` kept it there, since Linux leaves x2APIC on without interrupt remapping when it skips the
  IO-APIC's setup. `idle=poll nohz=off` kept its tick periodic, at 100 Hz (`lapic-deadline`). Over a 60 s window,
  `hvctl stats --exits` before and after, against the child's local timer interrupts (`LOC`) over the same window;
  three runs of each hvdrv, taking turns. The harness isn't in the tree.

| Per child tick | Old hvdrv | hvdrv after #2488 |
| --- | --- | --- |
| Child's external-interrupt exits | 2.31, 2.44, 2.41 | 1.93, 1.96, 1.78 |
| Child's exits in all | 4.62, 4.86, 4.61 | 4.10, 4.13, 3.92 |
| Root's VMCALL exits (hvdrv's dispatches among them) | 3.44, 3.59, 3.56 | 3.06, 3.11, 2.92 |
| Child's WRMSR exits (the deadline and the EOI) | 1.99, 1.99, 2.01 | 1.99, 2.00, 2.00 |
| Child's ticks per second | 92.2, 87.5, 97.5 | 96.9, 98.3, 99.6 |

- **What that says.** With hvdrv after #2488, the child takes about half an external-interrupt exit fewer per tick,
  2.39 to 1.89 on average, and the root half a VMCALL fewer, 3.53 to 3.03, and the child 0.64 fewer exits in all.
  That net reduction is consistent with the fix. The guest's WRMSRs, two per tick, are the same in both. The child
  kept closer to its 100 Hz with the new hvdrv.
- **What it can't say.** hv's counters count exits by reason, not interrupts by source. So they can't say on which
  ticks the old hvdrv's extra round happened, nor which of the root's interrupts make up the external-interrupt
  exits beyond hvdrv's timer for each next deadline. The VP's thread moves between the root's CPUs, whose
  interrupt load varies. These are three runs of each on one host under nesting; bare metal is deferred to v2
  (#2053).

**A halted stage B VP's timer tick (fixed in hvdrv, measured 2026-12-23).** While a stage B VP is halted, its thread
sleeps, and hvdrv's timer, armed at the VP's deadline, wakes it. hvdrv used to arm that timer again before it
dispatched the VP, at the deadline that had just passed: the VP exited for the timer's interrupt before the guest ran an
instruction, one dispatch, one entry and one exit more per tick. hvdrv now arms nothing for a deadline that has passed
by the time it arms its timer, as for one that hv reports as passed (above), so that round is gone (#2832).

- **What's checked.** hvdrv's test against its fake hv checks that the next dispatch finds `armed` 0 after a deadline
  that passes while the VP's thread sleeps, and that the thread doesn't sleep for one that passes before hvdrv can arm
  its timer.
- **How it was measured.** On the KVM lane (run 51227456697), nested, with hv under KVM on two AMD runners and one
  Intel runner, the root's images from main's linux-artifacts, and hvdrv built from the same tree with and without the
  change. The child was the minimal one, with 1 VP, in stage B and without `--hv`, so that Linux ticks on hv's
  TSC-deadline timer (`lapic-deadline`). `nohz=off` kept its tick at 100 Hz while it idled for two minutes, so its VP
  halts between ticks. Over a 40 s window of them, `hvctl stats --exits` before and after, against the child's ticks in
  it, from the rate of its local timer interrupts (`LOC`) over the two minutes; three runs of each hvdrv per runner,
  taking turns. The harness isn't in the tree.

| Per child tick | AMD, before | AMD, after | Intel, before | Intel, after |
| --- | --- | --- | --- | --- |
| Child's external-interrupt exits | 1.00 in each run | 0.00 to 0.01 | 1.19, 1.49, 1.96 | 0.32, 0.36, 0.30 |
| Child's exits in all | 4.14 to 4.15 | 3.14 to 3.16 | 4.07, 4.47, 5.03 | 3.33, 3.38, 3.32 |
| Root's VMCALL exits (hvdrv's dispatches among them) | 3.14 to 3.15 | 2.14 to 2.16 | 2.42, 2.91, 3.97 | 1.98, 2.12, 2.16 |
| Child's HLT exits | 1.00 in each run | 0.99 to 1.00 | 0.16, 0.29, 0.80 | 0.57, 0.65, 0.79 |
| Child's ticks per second | 100 in each run | 100 in each run | 83.8, 70.9, 52.1 | 98.5, 94.3, 93.2 |

- **What that says.** On the AMD runners, each tick of an idle child costs one exit and one VMCALL less, just what the
  change removes. Of the child's exits that remain, three are its halt, its next deadline, and its EOI. On the Intel
  runner, the child fell behind its 100 Hz with the old hvdrv, and so halted less often than it ticked. It comes closer
  now, with 0.7 to 1.7 exits fewer per tick.
- **What it can't say.** The Intel runner's runs vary, and it's the only one of its kind here. hv's counters count exits
  by reason, not interrupts by source, so why two of its three pairs save more than one exit per tick is open. Bare
  metal is deferred to v2 (#2053).

**A stage B VP's next deadline (expected by hvdrv, measured 2026-12-24).** Once a VP's deadline had passed, hvdrv had
no timer armed until hv told it the next one. So hv returned once more for each tick, so that hvdrv could arm it: before
it entered the VP where a periodic count goes on by itself, and in the other modes as soon as the guest set its next
deadline. hvdrv now expects the next deadline of a VP that ticks at a steady pace, and arms its timer for it as the last
one passes, so that return is gone (#3063, [hvdrv](hvdrv.md#the-devhv-interface)).

- **What's checked.** hvdrv's host tests check when it expects a deadline, and which one (`beat.rs`). Its test against
  its fake hv checks that hvdrv says, at 20 ticks of a running VP, that its timer is armed for the next one. The VP then
  stops its own timer and halts, and hvdrv's must wake its thread, once.
- **How it was measured.** On the KVM lane (runs 51644721184, 51658319846, and 51671870040), nested, with hv under KVM
  on six runners of five models. A test build of hvdrv expected deadlines in half of the turns, of 8 s each and in an
  order that evens out drifts, so both ways ran within the same boot, over three boots in each mode on each runner. The
  child had 1 VP in stage B without `--hv`, and ticked at 100 Hz (`nohz=off`), on hv's TSC-deadline timer or on its
  periodic one. While busy, it read the TSC in a loop, and the time that it lost, over its ticks, is a tick's cost.
  While idle, that's the CPU time of its service, over its ticks. The gain compares the turns within each boot, and its
  95% range is from a bootstrap over them, so it doesn't say how boots differ. hvdrv armed its timer 2 µs before a
  deadline in the first two runs, and 1 µs before it in the last one, as it does now: at least 99.97% of the deadlines
  that kept the pace were within that. The harness isn't in the tree.

| A tick's cost, before and after | TSC-deadline, busy | TSC-deadline, idle | Periodic, busy | Periodic, idle |
| --- | --- | --- | --- | --- |
| Xeon 6975P-C | 10.9 → 9.3 ms, 14% (8 to 20) | 11.3 → 10.1 ms, 9% (4 to 14) | 9.4 → 8.5 ms, 9% (4 to 15) | 9.9 → 7.4 ms, 26% (20 to 32) |
| Xeon Platinum 8573C | 7.5 → 6.8 ms, 9% (6 to 12) | 5.8 → 4.5 ms, 22% (19 to 25) | 6.3 → 5.4 ms, 13% (9 to 17) | 5.1 → 3.8 ms, 26% (23 to 28) |
| EPYC 7763 | 2.09 → 1.79 ms, 15% (14 to 16) | 1.59 → 1.26 ms, 21% (16 to 26) | 1.88 → 1.60 ms, 15% (13 to 17) | 1.27 → 0.95 ms, 26% (22 to 29) |
| EPYC 9V74 | 1.60 → 1.38 ms, 14% (13 to 15) | 0.98 → 0.75 ms, 24% (23 to 25) | 1.50 → 1.26 ms, 16% (14 to 18) | 0.93 → 0.68 ms, 27% (26 to 28) |
| EPYC 9V74, 1 µs | 1.60 → 1.38 ms, 14% (13 to 15) | 1.06 → 0.83 ms, 22% (21 to 23) | 1.47 → 1.23 ms, 17% (14 to 19) | 0.92 → 0.68 ms, 28% (25 to 30) |
| Xeon Platinum 8370C, 1 µs | 6.0 → 5.2 ms, 14% (10 to 19) | 5.1 → 4.0 ms, 22% (16 to 27) | 5.4 → 4.4 ms, 18% (16 to 21) | 4.1 → 3.2 ms, 21% (17 to 26) |

- **What that says.** The root's VMCALLs that no exit of the child's explains went from about 1 for each tick to 0 in
  periodic mode, and to at most 0.22 in TSC-deadline mode. A busy child kept more of its CPU for itself in TSC-deadline
  mode: 14% in place of 3% on the 6975P-C, 32% in place of 25% on the 8573C, 48% in place of 40% on the 8370C, and 2 to
  3 points more on the EPYCs. On average, no child got fewer ticks.
- **Where it costs more.** The root's own tick comes at 100 Hz too, and moves slowly against the child's. Where it fell
  into the return that's gone now, that return took it in. Now the child exits for it, which costs more. So on the first
  two Xeons, there are stretches of up to three minutes in which a tick costs more with a deadline expected than
  without: in 19 of the 6975P-C's 95 turns, by up to 2.8 ms against the turns next to them, each with fewer ticks for
  the child, and in 3 of the 8573C's 91, by 0.8 ms. In each of them, the child exits for more of the root's interrupts
  than next to them, by 0.3 to 1.2 for each tick. One of three TSC-deadline boots on the 6975P-C lost 11% while idle.
  None of the EPYCs' turns in these runs cost more. On the 8370C, the two ticks moved against each other some 20 times
  as fast: 4 of 96 turns cost more, by up to 0.8 ms, and no boot got fewer ticks.
- **What it can't say.** What it saves on bare metal, where a tick costs microseconds (deferred to v2, #2053). By a
  simulation that takes 0.5 µs for each entry and each exit of the child, 0.7 µs for each of the root's, and 2 µs for
  the interrupt of the root's timer, it's about 8% of a busy child's tick there, some 1 µs.

**A child's halts (by design, unmeasured).** hv forces HLT exiting for children on every platform, so that a child's
VP never halts in its control block. In stage A, each HLT ends the dispatch: hv completes it, and the VMM gets
`X64_HALT`. The VMM then parks the VP until its user-mode APIC has an interrupt that the VP can take, and dispatches it
again. So each halt of an idle child is a round trip to the VMM, and each wake-up costs the VMM's scan and kick. In
stage B, OpenVMM's default, the VMM doesn't see the halt: the VP's thread sleeps in `hvdrv`
([vLAPIC](architecture/vlapic.md#halts-and-wakes)). Under nested VMX, HLT exiting was forced anyway, so only bare metal
changes. To measure, on an Intel host on bare metal, which is deferred to v2 (#2053), with an idle Linux child: in stage
A, the `X64_HALT` messages that its VMM gets per second, and in each stage, the CPU time of the VMM's VP threads.
