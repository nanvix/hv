# hvdrv

`hvdrv` is hv's driver in the root partition's kernel (PLAN.md §4.9), and the only caller of hv: a VMCALL from
root user mode raises #UD. It finds hv through hv's CPUID discovery leaves, and under hv it registers `/dev/hv`,
through which the root's VMMs create and run child partitions. `/dev/hv` answers every ioctl of the interface below.
This page describes how it's built, packaged, and loaded; [the ABI](abi.md) describes the hypercalls that it makes,
and [root-side software](architecture/root-software.md) its place in the root.

## Building

`hvdrv` is an out-of-tree Rust-for-Linux module, built against `kernel-hv-devel` (owner decision, 2026-12-02; the
[Rust-for-Linux notes](r4l-notes.md) compare the options):

- Its crate root is `root/hvdrv/hvdrv_main.rs`, and `root/hvdrv/Kbuild` makes it the `hvdrv` module. It builds with
  the kernel's own Rust toolchain (`rust-kernel` in `tools/versions.toml`), because the kernel's compiled crates load
  only in the compiler that built them.
- It includes `hv-abi`'s crate root as a module, through `#[path]` and in edition 2021, so hv and `hvdrv` share one
  definition of the ABI.
- Its C code only wraps the kernel functions that are macros or inlines in C, which Rust can't call.
- The kernel crate's registration of a misc device leaves its file operations without an owner, so the module could
  be unloaded while `/dev/hv` is open. hvdrv registers the device with a copy of those operations that names the
  module as their owner, so each open file holds a reference to the module, as for a C driver.
- Modules that don't use the kernel crate, such as discovery, have host unit tests: `host_tests.rs` gathers them,
  with `hv-abi`'s own tests, and the kernel's compiler builds them in edition 2021.

`cargo xtask rpms` builds the `hvdrv-kmod` package after `kernel-hv`, in the build container (`docker/README.md`).
The build fails on a formatting difference, on any compiler warning or lint of the kernel's clippy configuration,
on a failed host test, and if [the test build](#testing) doesn't build. CI's Linux-artifact job runs it when
`root/hvdrv` or the packaging changes, when `crates/hv-abi` changes and the job has `kernel-hv` cached, and nightly.

## Packaging and loading

`hvdrv-kmod` installs, for one `kernel-hv` release:

- the module, as `/lib/modules/<release>/extra/hvdrv.ko`. The package requires that release, and the version of
  every kernel symbol that the module uses, so a new `kernel-hv` needs a new `hvdrv-kmod`; `cargo xtask rpms` always
  builds both;
- `/usr/lib/modules-load.d/hvdrv.conf`, so the module loads at every boot, and `hvdrv` decides there whether hv runs;
- a udev rule for `/dev/hv`: root's only (mode 0600), as the kernel creates it, and with a systemd device unit,
  `dev-hv.device`, that services can wait for.

The root disk installs it. The module isn't signed yet (owner decision, 2026-12-02), so it loads with the kernel's
taint for an unsigned out-of-tree module; it gets signed together with `kernel-hv`, before any boot with Secure Boot.
The root disk runs without SELinux: its command line has `selinux=0`, and `minimal-os` has no SELinux policy. So
`hvdrv-kmod` has no SELinux policy module; a root image that enforced SELinux would need one for `/dev/hv`.

The root disk also installs `hvdrv-kmod-tests`, which holds the user-space test of [the test build](#testing),
`/usr/libexec/hvdrv/hvdrv-test`, for the run-loop stress test against hv.

## Discovery

When it loads, `hvdrv` reads hv's discovery leaves ([the ABI](abi.md#discovery)): it checks the vendor leaf's
signature and that hv's leaves reach the last one that it reads, and it needs the root's privileges to cover every
call class. Under hv, it logs what the leaves report, such as the following, and registers `/dev/hv`:

```text
hvdrv: found hv: ABI v0, features 0x0, up to <n> VPs a partition, <n>-bit guest addresses, TSC at <n> Hz
```

Otherwise, it says why it didn't find hv, and stays loaded without creating `/dev/hv`. That's the case when the root
disk boots without hv, through its own ESP or in plain QEMU, where the vendor leaf holds the signature of the
hypervisor underneath, if any:

```text
hvdrv: hv isn't running, so there's no /dev/hv: the hypervisor signature is "Microsoft Hv"
```

hv starts before the root, so it can't appear later.

hvdrv makes every hypercall with VMCALL, or with VMMCALL on AMD's and Hygon's processors, where VMCALL raises #UD
([the ABI](abi.md#calling-convention)). It chooses the instruction once, when it loads, from the processor's vendor in
CPUID's leaf 0; Linux prefers VMMCALL on the same vendors.

## hv-ctl

Under hv, `hvdrv` also registers a PCI driver, named `hvdrv`, for [hv-ctl](architecture/hv-ctl.md), the virtual
function through which hv interrupts the root; without hv, it registers none, and the device doesn't exist. The
driver matches hv-abi's `hvctl::VENDOR_ID` and `hvctl::DEVICE_ID`, which the module's alias carries, so udev would
load `hvdrv` for the device too. 6.18's Rust PCI bindings can't match the class in the same entry, so the probe
checks `hvctl::CLASS` and `hvctl::REVISION`, and refuses a device that differs, with an error that gives both.

The probe enables the device's memory decoding, without which hv doesn't decode BAR0, sets Bus Master Enable, without
which hv keeps every message pending, and maps BAR0 where it sits, claiming it as `hvdrv` in `/proc/iomem`. It logs:

```text
hvdrv ffff:00:00.0: hv-ctl: BAR0 at <address>, memory decoding and bus mastering on
```

Then the probe allocates the device's MSI-X vectors, one for each possible CPU, up to the entries that the device
has (hv gives it one for each CPU that the root's MADT lists), and warns if it has fewer. Linux doesn't manage them:
6.18's Rust PCI bindings have no `alloc_irq_vectors`, so `hvdrv` calls `pci_alloc_irq_vectors` through
`kernel::bindings`, with `PCI_IRQ_MSIX` alone, and frees them with `pci_free_irq_vectors`
([R4L notes](r4l-notes.md)). It aims entry k at CPU k with `irq_set_affinity`, then requests its interrupt, as
`hvdrv`, which unmasks the entry, so its first message already goes to CPU k. A failed aim only warns: the entry still
works, wherever Linux points it. When CPU k goes offline, Linux moves its vector to another CPU, and leaves it there
when CPU k comes back; the vectors don't set `IRQF_NOBALANCING`, which `irqbalance`, absent from the root's image,
would honour. Entry k's handler wakes every halted VP whose thread went to sleep on CPU k
([`/dev/hv`](#the-devhv-interface)), on whichever CPU it runs: hv writes neither k nor a `woken` flag into the run
page yet, so the handler wakes them all, and a VP with nothing new costs only a dispatch. Then the probe logs:

```text
hvdrv ffff:00:00.0: hv-ctl: <N> MSI-X vectors, entry k aimed at CPU k
```

Unbinding unmaps BAR0, frees the interrupts, then the vectors, and disables the device, which turns bus mastering off,
so that hv keeps any message pending; Linux's `pci_disable_device` leaves memory decoding on. A probe that fails at
any step undoes the steps before it in the same order, so the vectors are freed only once no handler is left. The
[root-azurelinux scenario](../tests/scenarios/root-azurelinux.toml) checks that `hvdrv` drives hv-ctl, with BAR0
claimed, both bits set in the Command register, and entry k's vector aimed at CPU k; then that unbinding leaves no
interrupt, vector, or claim of BAR0, and Bus Master Enable clear, and that binding again sets it all up again. The
[hvctl-raise scenario](../tests/scenarios/hvctl-raise.toml) checks that the messages arrive: hv, built with
`test-hvctl`, raises every entry before the root boots, and each message waits, masked, until `hvdrv` unmasks its
entry, and then interrupts CPU k, as `/proc/interrupts` counts.

## The `/dev/hv` interface

> **Status: decided by the owner (2026-12-02).** Later versions add ioctls without changing these, and `HVCALLS`
> can grow with hv's additive ABI changes.

The `hvdrv-uapi` crate (`root/hvdrv/uapi`) defines the interface in plain Rust, as `hv-abi` defines hv's: hvdrv
includes it through `#[path]`, and `libhv` depends on it. Its fields that carry hv's values use `hv-abi`'s encodings.

**Files own partitions.** `/dev/hv` is root's only: its mode is 0600, and opening it needs `CAP_SYS_ADMIN`. An open
file manages only the partitions that it created, which it names by hv's partition IDs, and their VPs; another file's
partitions don't exist for it (`ENOENT`). When the file closes, after its last descriptor and its last mapping of a
run page go, hvdrv tears its partitions down. A VMM opens `/dev/hv` once, and its VP threads share the file;
`hvctl` opens its own to read hv's log and counters. A file's ioctls can run concurrently, but a VP runs on one thread
at a time.

| ioctl | Argument | Effect | hv's calls |
|---|---|---|---|
| `GET_INFO` | `Info` | The interface's version, and what hv's discovery leaves report: its ABI version, the features that hvdrv serves too (stage B's `APIC` and `APIC_FREQUENCY`, `HELD_EVENTS`, and `LATCHED_INIT_SIPI` at most), the most VPs a partition can have, the guest-address width, the most partitions that hv holds with the root's included (`max_partitions`; 0 from an hv that doesn't report it), and the TSC's frequency | None |
| `GET_INFO_EX` | `InfoEx` | From version 1: what the discovery leaves report beyond `Info`: the enlightenment fast paths that hv has (`fast_paths`, hv-abi's `FastPaths`; 0 from an hv whose leaves end before theirs) | None |
| `CREATE_PARTITION` | `CreatePartition` | Creates a child, in setup, in stage B with hv-abi's `FLAG_APIC` when `GET_INFO`'s features have `APIC`; beyond hv's partition cap, fails with `ENOSPC`, and while any core has two threads online, with `EPERM` unless the calling thread has a core-scheduling cookie that no other partition has, and Linux pairs each core's threads | `CreatePartition` |
| `DELETE_PARTITION` | A partition ID | Tears one of the file's partitions down, as closing the file does | `UnmapGpaPages`, `DeleteVp`, `DeletePartition`, `WithdrawMemory` |
| `FINALIZE_PARTITION` | `Partition` | Ends the partition's setup | `FinalizePartition` |
| `MAP_GPA` | `MapGpa` | Pins memory of the caller's, and maps it into the partition | `MapGpaPages` |
| `UNMAP_GPA` | `UnmapGpa` | Unmaps the mappings inside a range, and unpins their memory | `UnmapGpaPages` |
| `CREATE_VP` | `CreateVp` | Creates a VP and its run page, and returns the run page's `mmap` offset | `CreateVp` |
| `DELETE_VP` | `Vp` | Deletes a VP that isn't running | `DeleteVp` |
| `RUN_VP` | `Vp` | Runs the VP until it exits to the VMM, or `immediate_exit` or a signal stops it; while any core has two threads online, only on a thread with the partition's cookie, and only if Linux pairs each core's threads (`EPERM`) | `DispatchVp` |
| `GET_VP_STATE`, `SET_VP_STATE` | `VpState` | Copies a VP's state, such as its XSAVE state, from or to the caller's buffer | `GetVpState`, `SetVpState` |
| `HVCALL` | `Hvcall` | Makes a hypercall from a short list, with an input that the caller encodes | One of `HVCALLS` |

Every argument is a `repr(C)` struct whose size the ioctl number encodes (type `0xB9`, which Linux's registry leaves
unused). An input's reserved fields must be zero, or the ioctl fails with `EINVAL`, and they're zero on output; an
argument that's only output, as `GET_INFO`'s and `GET_INFO_EX`'s are, isn't read. A later version of the interface
adds ioctls, and `GET_INFO` reports the version. Version 1 is additive: it adds `GET_INFO_EX`, since a field added to
`Info` would change `GET_INFO`'s number, and `GET_INFO` and every other ioctl of version 0 stay as they are. A caller
that finds version 0 treats `InfoEx` as zeros.

**Deposits are hvdrv's.** When a call needs metadata and hv's pool is short (`INSUFFICIENT_MEMORY`), hvdrv deposits
pages from its own allocator, which it never maps for DMA, and calls again from the first rep that didn't complete.
It deposits 64 pages at a time, which the VMM's memory cgroup pays for. A deposit that fails with
`INSUFFICIENT_MEMORY` fails the ioctl with `ENOMEM` instead, and so does a call that is still where it was after 4
deposits in a row: hv's ABI doesn't promise that deposits end a call's `INSUFFICIENT_MEMORY`, and more deposits would
only fill its pool. hv's pool is shared by all the partitions, and hv picks the frames that it gives back, so hvdrv
accounts for its deposits globally: it tracks every page that it deposited, and how many it deposited for each
partition. A teardown withdraws up to that many, and stops early when hv has no free pool frame left
(`NO_RESOURCES`), because other partitions' metadata holds them; hvdrv keeps tracking the rest, which later
teardowns withdraw along with their own, and it withdraws everything left when it unloads. It zeroes each page that
it withdraws before it frees it, since the page may hold a child's state.

**Memory.** `MAP_GPA` pins the caller's memory with `FOLL_LONGTERM`: for writing if the guest's rights include
writing, and for reading alone otherwise. Memory for a writable mapping must be anonymous, memfd, or hugetlbfs memory
that the caller may write: Linux refuses to pin a shared mapping of a regular file for writing for the long term. A
mapping without write rights, such as one of RAM that a child's chipset makes read-only, takes only memory that the
caller could make writable itself, so a child reads only memory that its VMM could write (owner decision, 2026-12-03):
private anonymous memory, or shmem that the caller maps shared, memfds included, through a mapping that may still
become writable. So a memfd's read-only mapping made after a write seal (`F_SEAL_WRITE`, `F_SEAL_FUTURE_WRITE`) fails
(`EFAULT`), since it can't become writable, and so does memory sealed with `mseal`, or a mapping of a regular file or
of hugetlbfs. hvdrv checks a batch's mappings and pins its pages under one hold of the caller's mmap lock, so no
remapping comes between the check and the pin. Linux unshares copy-on-write memory before it pins it for reading for
the long term, so the guest still sees what the caller writes there later. hvdrv maps the memory with batched
`MapGpaPages` calls, as a large page wherever 2 MiB of the guest range, at a 2 MiB-aligned guest address, has
physically contiguous and 2 MiB-aligned memory behind it (aligning the memory and the guest range to 2 MiB, and
backing them with huge pages, makes that so), and 4 KiB pages elsewhere. Between batches, hvdrv lets other work run on
its CPU, as a kernel that only preempts voluntarily needs, and a fatal signal stops a long `MAP_GPA` (`EINTR`). A
batch of large pages is a single one, which covers about as many guest pages as a batch of 4 KiB pages: hv's work in a
call grows with the guest pages it covers, and the CPU can't reschedule until the call returns. A mapping can't
overlap another (`EEXIST`).
A `MAP_GPA` that fails leaves nothing of its
range mapped or pinned: hvdrv unmaps what its earlier batches mapped, which can't fail, and unpins the memory. So the
caller can retry the same call. `UNMAP_GPA` takes a range that covers whole mappings, and holes, as OpenVMM unmaps:
it unmaps each mapping inside the range, its aligned 2 MiB pieces as large pages, which clears them however they're
mapped, and only its unaligned ends 4 KiB at a time. A mapping that sticks out of the range fails the
call (`EINVAL`) before it changes anything. Unmapping returns after hv's acknowledged shootdown, and hvdrv unpins the
memory then. There's no ioctl to protect or query pages: OpenVMM changes rights by mapping again, and a query would
show host frame numbers.

**VPs and the run loop.** `CREATE_VP` allocates the VP's run page, the two pages that hv's `CreateVp` registers, and
returns an offset at which the VMM maps it: `mmap(NULL, RUN_PAGE_SIZE, PROT_READ | PROT_WRITE, MAP_SHARED, fd,
run_page_offset)`. Each run page has its own offset in the file, and a `CREATE_VP` that can't write the offset back
deletes its VP again; until `CREATE_VP` returns, the VP is busy as if a thread ran it (`EBUSY`). A mapping must be
shared and cover the whole run
page (`EINVAL`). The mapping can't be executable, it isn't inherited across `fork`, and it keeps the pages after the
VP is deleted. `DELETE_VP` fails with `EBUSY` while a thread runs the VP. `RUN_VP` runs the
VP on the calling thread with PLAN §4.4's protocol: with preemption and then interrupts disabled, it checks
`immediate_exit`, pending signals, and rescheduling, marks the CPU as running a child, and dispatches the VP. When hv
returns, it re-enables interrupts, which takes the interrupt that ended the run, and preemption. It returns 0 when an
exit needs the VMM, with the message in the run page, and `EINTR` for `immediate_exit` or a pending signal; never
`ERESTARTSYS`, so `SA_RESTART` doesn't restart a run. hv's `interrupted` outcome, which includes its own time bounds,
loops without returning. hvdrv handles the pending work between dispatches with interrupts enabled, as KVM does:
signals end the run, and rescheduling and the return-to-user work run in place. A VP runs on one thread at a time: a
second `RUN_VP` fails with `EBUSY`. hvdrv never clears `immediate_exit`; the VMM clears it before its next run. A CPU
can't go offline while it's marked: its CPU hotplug callback refuses, though the disabled interrupts already keep the
hotplug thread off a CPU that runs a child. In a stage B partition, hv keeps the VPs' APICs, and a dispatch of a VP
with nothing to take returns `halted` ([hv's ABI](abi.md#stage-b-hvs-apic-for-children)). hvdrv then puts the thread to
sleep, interruptibly, until a wake or a signal, and goes around the loop, whose checks end the run for a signal or
`immediate_exit`. As with KVM's `immediate_exit`, setting it doesn't wake a sleeping thread, so a VMM's kick signals the
thread too ([the run loop](abi.md#the-run-loop)). A wake comes from another VP's `interrupted` dispatch or a shutdown
exit that superseded it, for the VPs in its run page's wake set, before redispatch or return to the VMM;
from a successful `ASSERT_INTERRUPT`, for the VP that it names;
from a successful `ASSERT_VIRTUAL_INTERRUPT`, for the VPs in the wake set that hv writes to its output;
from a successful `SET_VP_REGISTERS` that sets a VP's TSC, which moves every deadline of the partition, for all its VPs;
from [hv-ctl](#hv-ctl)'s entry k, for every VP whose thread went to sleep on CPU k, since the thread joins CPU k's
sleepers before it checks its wake flag and leaves them once it's awake;
and from the VP's timer. hvdrv reads the run page's deadline as each dispatch returns, and arms a per-VP hrtimer there,
on the CPU that dispatches the VP: it moves the timer to that CPU before each dispatch, and arms it again there once the
CPU has gone offline, when Linux moved it, so the timer's interrupt ends the VP's run, or wakes its sleeping thread, and
it tells hv where the timer is armed, in the run page's `armed`, as hv's ABI asks. A deadline beyond the TSC's reach
(all ones) arms nothing, and hvdrv arms at most 2^40 ns ahead, then again when that passes. A deadline that has passed
arms nothing either, whether hv reports it so (1) or it passes before hvdrv arms the timer again, as the one that
wakes a halted VP's thread does: hv's next dispatch expires the timer before it would enter the VP, so a timer that
fired at once would only cost the VP an entry and an exit. A halted VP's thread doesn't sleep for it. For the same
reason, hvdrv waits out a deadline that's at most 2 µs away, with interrupts off. It then tells hv 0, so hv returns once
more for the next deadline, when a periodic count goes on or the guest sets one. A VP that ticks is spared that return.
Once three of its deadlines have come equally far apart, hvdrv arms its timer for the next one as each passes, 1 µs
before it, and tells hv that (`beat.rs`). It does so only with at least half a period left, since hv may keep a periodic
count's next interrupt back for its floor. If hvdrv guesses wrong, that costs time, but no tick: hv still returns for a
deadline before the timer, and a timer that fires before the deadline finds nothing due
([performance](perf.md#known-costs) has what it saves). hvdrv reads the wake set
once for each return, and wakes only the partition's VPs, since the VMM can write the run page too. A VP's wake flag,
which hvdrv clears as a dispatch begins and checks once the thread is marked as sleeping, keeps a wake from getting
lost; a spurious one costs a dispatch. While its thread sleeps, the VP still counts as running (`EBUSY`). An hvdrv that
doesn't serve stage B leaves `APIC`, `APIC_FREQUENCY`, and `LATCHED_INIT_SIPI` out of `GET_INFO`'s features, and
refuses the flag (`EINVAL`), so its VMMs keep stage A; so does this one under an hv that reports no TSC frequency, which
the timer needs.
`GET_VP_STATE` and
`SET_VP_STATE` copy the state through pages that hvdrv lends hv, up to 509 of them, and need a VP that no thread runs
(`EBUSY`). A get reports the state's size in `size`, even when the buffer is too small for it (`ENOSPC`,
`INSUFFICIENT_BUFFER`), so an empty buffer asks for the size. hvdrv checks the buffer to the byte, though hv checks only
the pages that it gets: a set first asks hv for the state's size, so a buffer that ends inside the state's last page
fails (`ENOSPC`) instead of setting zeros.

**SMT siblings.** With hv's SMT on, both threads of a core run root vCPUs, and so may run two partitions' VPs, which
then share the core's caches, buffers, and branch predictors. Linux's core scheduling runs only threads with the same
cookie on a core's threads at once ([hvctl](hvctl.md#core-scheduling)), so hvdrv ties each partition to one. While any
core has two threads online, `CREATE_PARTITION` fails with `EPERM`, before it asks hv for anything, unless the calling
thread has a cookie that no other partition has, of any file. The cookie is then the partition's until the partition
goes. `RUN_VP` checks that the calling thread has the partition's cookie, with interrupts disabled, right before each
dispatch, and ends with `EPERM` otherwise, also once another thread changes the cookie (`PR_SCHED_CORE`). The threads
that a partition's creator starts inherit its cookie. A partition that was created without one, while no core had two
threads online, runs until a core has.

hvdrv compares cookies as Linux does, by number, and Linux gives a number again once no thread has it. A partition can
outlive its number's last thread: its creator took another cookie, or another process holds its file. It keeps the
number then, so the number's new threads can't create another partition, and no two partitions ever run under one
cookie: a reused number can refuse a VMM a partition, but never let two partitions share a core. So a process with
several partitions creates each under a cookie of its own, and keeps a thread with each one's cookie.

hvdrv finds out whether any core has two threads online by the CPUs' x2APIC IDs, above the bits that CPUID gives for a
core's threads: as it loads, as a CPU comes online, before the CPU runs user tasks, and before `CREATE_PARTITION`
refuses a partition, since CPUs may have gone offline. As a CPU comes online, hvdrv also interrupts every other CPU,
which ends the dispatches that began while it was offline. It logs each change, with two CPUs that share a core. The
kernel's `sched_smt_active()` wouldn't do, since Linux turns it on only once two threads are in each other's sibling
masks. With hv's SMT off, hv shows the root one thread per core, and none of this applies.

Core scheduling goes by the same sibling masks, and Linux builds those from more than the topology that CPUID gives.
It leaves two threads of a core out of each other's masks (`thread_siblings_list`) where the firmware's SRAT puts them
on different NUMA nodes, or, on processors with AMD's TOPOEXT, where their node or last-level-cache IDs differ, and
runs threads with different cookies on them at once. So while two online threads of a core aren't in each other's
masks, `CREATE_PARTITION` and `RUN_VP` fail with `EPERM` whatever cookie the thread has, for every partition, also for
VPs that already run, and hvdrv logs an error that names the two CPUs. With one of the two offline, partitions run
again once a `CREATE_PARTITION` has looked at the CPUs, as above.

**`HVCALL`** makes one of the simple calls in `HVCALLS`: those whose inputs hold no root frames, and whose effects
hvdrv doesn't track (properties, registers, translation, interrupts, CPUID, MSR, and hypercall policies, the log, and
counters).
hvdrv copies the caller's input into its own input page, zeroes the rest of the page, checks that the partition that
the input names first is one of the file's (the reads of properties and counters may also name the root), makes the
call, and copies the start of its output page back. The calls that need an idle VP (registers, translation, and
CPUID) claim the VP that the input names next, as `RUN_VP` does: it must be the partition's (`ENOENT`), and they fail
with `EBUSY` while a thread runs it. `ASSERT_INTERRUPT` works on a running VP too, and in stage B it wakes a halted
one. `ASSERT_VIRTUAL_INTERRUPT`, which hv serves only in stage B, names no VP: hv resolves its destination among the
partition's VPs, whatever their states. After it succeeds, hvdrv wakes the halted VPs that took the interrupt, which
hv names in the wake set at the start of its output: hvdrv reads its own output page before it copies the output
back. The calls that pass root frames,
or that hvdrv must track (deposits, maps, VPs and their state, dispatch, and partition lifetimes), have their own
ioctls, and hv's `QueryGpaPages` and `ProtectGpaPages` aren't available.

**Errors.** An ioctl that makes hypercalls writes the status of the one that failed to its argument's `status`, and
zero otherwise, so the errno is only a summary. `DELETE_PARTITION` is the exception: once the partition is out of the
file's reach, the teardown runs when the file's last call that uses the partition returns, so it can finish after
the ioctl does. A teardown can fail only if hv breaks its ABI; hvdrv then logs the failure, and keeps whatever hv
might still use (pinned memory, run pages, deposits) instead of freeing it. hvdrv zeroes `status` first. For an
argument with no other output, it writes back only a failed call's status: the status then reaches a caller whose
argument is partly in read-only memory, and a call that took effect doesn't fail for it. The errnos:

| errno | Cause |
|---|---|
| `EPERM` | `open` without `CAP_SYS_ADMIN`; while any core has two threads online, `CREATE_PARTITION` on a thread without a core-scheduling cookie, or with another partition's, `RUN_VP` on a thread without the partition's, and both while Linux doesn't pair a core's threads |
| `ENOTTY` | An unknown ioctl, including a known one with another size |
| `EINVAL` | A malformed argument (a reserved field, alignment, a size), a call outside `HVCALLS`, or `INVALID_PARAMETER`, `UNKNOWN_PROPERTY`, `PROPERTY_VALUE_OUT_OF_RANGE`, `INVALID_VP_INDEX`, `INVALID_REGISTER_VALUE`, `UNKNOWN_REGISTER_NAME`, and the CPUID validation errors |
| `ENOENT` | A partition or VP that isn't the file's, or `INVALID_PARTITION_ID` |
| `EEXIST` | A mapping that overlaps another, or `OBJECT_IN_USE` |
| `EBUSY` | `INVALID_PARTITION_STATE` or `INVALID_VP_STATE`: the partition's phase, or a VP that's running or shut down |
| `ENOMEM` | No kernel memory, a deposit that hv refused, or a call that deposits don't help (`INSUFFICIENT_MEMORY`) |
| `EFAULT` | A bad user pointer, memory that Linux can't pin, or memory that a mapping without write rights can't take |
| `EACCES` | `ACCESS_DENIED` |
| `EINTR` | `RUN_VP` stopped by `immediate_exit` or a signal; a long `MAP_GPA` stopped by a fatal signal |
| `ENOSPC` | A state buffer that's too small (`INSUFFICIENT_BUFFER`), or a partition beyond hv's partition cap (`NO_RESOURCES`) |
| `EOPNOTSUPP` | `FEATURE_UNAVAILABLE`, or a call code that hv doesn't know |
| `EIO` | Any other status: a call that hv answered in a way that its ABI doesn't allow |

## Testing

- **Host unit tests** cover the modules that don't use the kernel crate (above), in every `hvdrv-kmod` build.
- **Without hv:** hvdrv reaches hv only through its `cpu` module, which its test build (`--cfg hvdrv_fake`)
  replaces with a fake hv, `tests/fake_hv.rs`. Its discovery leaves describe an hv v0 that offers stage B, and it
  answers hvdrv's hypercalls as hv's ABI says, with small fixed capacities; its stage B VPs halt, wake others, set a
  deadline, or tick, as the test asks through their RAX. So hvdrv registers `/dev/hv` on a root without hv, and
  the user-space test, `tests/user/`, drives its ioctls. `tests/build.sh` builds both with the kernel's
  toolchain, and every `hvdrv-kmod` build runs it, so they keep building.
  `tests/check.sh` runs them on the root disk, as root: it checks that the installed hvdrv finds no hv, swaps in the
  test build, runs the user-space test with 4 huge pages reserved, the cookies' cases below if the root has SMT
  siblings online, and then the stress test below against the fake hv for 10 seconds (`HVDRV_STRESS_SECONDS`), checks
  that root without `CAP_SYS_ADMIN` can't open `/dev/hv` and that an open file keeps the module loaded, fails on any
  kernel warning or hvdrv error, and loads the installed hvdrv again.
- **The cookies' cases** (`hvdrv-test cookies [--fake]`, `tests/user/cookies.rs`) cover what hvdrv does about SMT
  siblings (above), on a root that has them online, such as QEMU's `-smp 4,cores=2,threads=2`, against hv, or the fake
  hv. hvdrv must refuse a partition to a thread without a cookie, and to one with another partition's, also where Linux
  has given that partition's number again, and take the cookie once that partition is gone; run a VP on a thread with
  the partition's cookie until another thread changes it, and not on one without a cookie, or with another; and, with
  the siblings offline, run a partition without a cookie until they come back. The last case takes the siblings offline
  and back. `hvdrv-test unpaired [--fake]` has the case for a root where Linux doesn't pair one core's threads, such as
  QEMU's with a `-numa cpu` option for each thread that puts two of a core on different nodes: a thread with a cookie
  gets no partition, and with one of the two CPUs offline, it gets one that runs until the CPU is back. Against hv, the
  `children-smt-on` and `svm-children-smt-on` scenarios run the first cases, and `svm-smt-split` the last
  ([testing](testing.md)).
- **The run-loop stress test** (`hvdrv-test stress [--fake] [--no-hotplug] [--pin] [seconds]`, `tests/user/stress.rs`)
  runs a VP on each CPU of its affinity mask, each on its own thread, for 60 seconds or `seconds`, while signals hit
  the threads every millisecond, migrations move them between those CPUs every 2 ms, timers interrupt each of them
  every 50 µs, and CPU hotplug takes each but the first offline and back in turn. `--no-hotplug` leaves hotplug out,
  and `--pin` keeps VP `i`'s thread on the `i`th CPU, or brings it back there after hotplug, instead of migrating the
  threads, so with both no VP changes CPUs. Every run must end for a signal or `immediate_exit`, signals must stop
  every VP's runs before the end, every thread must stop within 10 seconds of the end, every VP must keep
  dispatching, every hotplug operation must succeed, and the partition must tear down whole, leaving hv's pool no
  larger than it found it. With `--fake`, its VPs spin in the fake hv; without it, they spin in hv on a `jmp $` at
  the reset vector, so physical interrupts and hv's bounds end their dispatches. That run, on a root that hv hosts,
  with the installed hvdrv and no kernel warning, is the stress test that `hvdrv-module`'s done-when asks for.
  The `hvdrv-stress` scenario runs it for 30 seconds on four CPUs, with the root image's `hvdrv-test`
  (`hvdrv-kmod-tests`): `cargo xtask qemu hvdrv-stress`, after `cargo xtask rpms` and `images`. Its driver fails the
  run on a failed test, and on a warning, bug, oops, or stack dump that the kernel logs, or an error that hvdrv logs,
  while the test runs.

To run the tests without hv, boot the root disk in QEMU ([Linux images](linux-images.md#booting-the-images-in-qemu)),
then:

```powershell
docker run --rm -v ${PWD}:/src:ro -v ${PWD}\target\images\rpms:/rpms:ro -v ${PWD}\target\hvdrv-test:/out `
  hv-build:<hash> bash -c 'dnf5 -y install /rpms/kernel-hv-devel-[0-9]*.rpm &&
    bash /src/root/hvdrv/tests/build.sh /usr/src/kernels/$(cat /src/target/images/root-boot/release) /out'
scp -P 2222 target\hvdrv-test\hvdrv.ko target\hvdrv-test\hvdrv-test target\hvdrv-test\check.sh root@127.0.0.1:
ssh -p 2222 root@127.0.0.1 'chmod +x hvdrv-test && bash check.sh'
```
