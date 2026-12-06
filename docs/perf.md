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

None yet: the first baseline needs hv to run children, on an Intel host with VT-x, nested under a hypervisor or
on bare metal. Each set of results names its host, whether hv ran nested, and hv's commit.

## Known costs

**A child's start under nested virtualization (suspected, unmeasured).** Starting a Linux child took about 15
seconds before its kernel loaded, and mapping 1 GiB of guest RAM about 30 seconds, under nested virtualization. A
reading of the code suggests where the time goes:

- `MapGpaPages` waits for no CPU. Its tables come from hv's pool, which hvdrv's deposits fill, and each deposit
  takes frames from the root: hv removes them from the root's EPT, and every CPU that runs the root must flush its
  translations and acknowledge (PLAN §4.5) before the call returns. That round costs an NMI to every other root CPU
  and an INVEPT on each.
- hv bounds a rep call's time per execution (PLAN §4.8: about 50 µs), and each execution ends with its own round. A
  deposit's rep updates the root's EPT and IOMMU tables, which a hypervisor below hv may trap, so an execution may
  complete few reps: a child's start would then take about one round per deposited frame, a few hundred in all.

The fixes, in order:

1. A rep call's bound of 1 ms when hv runs under a hypervisor, and about 50 µs on bare metal (`hypercall-core`,
   #679 and #749).
2. INVEPT of the flushed partition's EPT alone, rather than of every context (`world-switch`).
3. Deferred until measured: a deposit's root round that waits for its call's last execution, with the deposited
   frames unused until then.

**Measurement plan.** On an Intel host with VT-x, before and after each fix, with hv nested under a hypervisor and
on bare metal:

- A child's start: the time from the VMM's start to the child kernel's first console line, and each `MAP_GPA`'s
  duration (`strace -T -e trace=ioctl` on the VMM).
- The rounds per start: `hvctl stats --exits` before and after the start. The root's VMCALL exits against the
  VMM's `MAP_GPA` and hvdrv's deposit calls give the executions per call, and `hvctl stats` the frames deposited.
- One round's cost: `--bench-map`'s `map-large-first` against `map-large`, the same map once hv's pool holds its
  tables, divided by the rounds between the two.

**A child's round trip to the root under nesting (counted, 2026-12-06).**
- **What an exit costs.** hv-vmx's `run` writes every VMCS field at each entry, 103 of them, or 104 where the
  processor lets guests run XSAVES (the XSS-exiting bitmap), and the entry trampoline writes HOST_RSP too. It
  reads the exit's 9 fields and the whole guest state's 56 after it, until option B's skips and option A land
  (PLAN's "VMCS writes"). So an exit that hv completes costs 169 or 170 VMCS accesses.
- **What a round trip costs.** An exit that goes to the root and back costs about 340: two such runs, 338 to 340,
  and the child's VMCLEAR as it parks, the root's VMPTRLD, and the child's VMCLEAR and VMPTRLD as it's loaded
  again. It also costs two entries and the XCR0 and MSR switches (`world::dispatch`'s `Host::enter` and `leave`).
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
  the owner (PLAN's "VMCS writes").
- **Future work, outside v0.** Where hv runs under KVM or Hyper-V, the enlightened VMCS that they offer a nested
  hypervisor would make VMREAD and VMWRITE memory accesses.

**A child's halts (by design, unmeasured).** hv forces HLT exiting for children on every platform, so that a child's
VP never halts in its control block. Each HLT ends the dispatch: hv completes it, and the VMM gets `X64_HALT`. The
VMM then parks the VP until its user-mode APIC has an interrupt that the VP can take, and dispatches it again. So
each halt of an idle child is a round trip to the VMM, and each wake-up costs the VMM's scan and kick. Under nested
VMX, HLT exiting was forced anyway, so only bare metal changes. To measure, on an Intel host on bare metal, with an
idle Linux child: the `X64_HALT` messages that its VMM gets per second, and the CPU time of the VMM's VP threads.
