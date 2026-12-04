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
- One round's cost: the time of a `MAP_GPA` whose tables need deposits, against the same `MAP_GPA` once hv's pool
  holds the tables, divided by the rounds between the two.
