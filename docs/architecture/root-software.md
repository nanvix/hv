# Root-side software

Plan: §4.9, with details from the `azurelinux-images`, `r4l-module-spike`, `hvdrv-module`, `libhv-hvctl`, and
`openvmm-virt-hv` entries in §9.4.

Everything in the root partition is trusted by the children but not verified. This page describes the components,
how they fit together, and how they're deployed.

## Components

```mermaid
flowchart TB
    subgraph US["Root user space"]
        CTL["hvctl"]
        SD["systemd: one service per partition"]
        subgraph VMMP["OpenVMM process, one per child"]
            VH["virt_hv backend"]
            DM["Device models, firmware, x86emu, hv1, user-mode APIC"]
        end
        TV["hv-testvmm"]
        LIB["libhv"]
    end
    subgraph KS["Root kernel: kernel-hv"]
        DRV["hvdrv"]
        NAT["Native drivers"]
    end
    HV["hv"]
    CTL -- "partition manifests" --> SD
    SD -- "starts and supervises" --> VMMP
    CTL --> LIB
    VH --> LIB
    TV --> LIB
    DM -- "files, block devices, network" --> NAT
    LIB -- "/dev/hv" --> DRV
    DRV -- "hypercalls" --> HV
```

| Component | Responsibility |
|---|---|
| `kernel-hv` | The Azure Linux 4 kernel (6.18 LTS), rebuilt from Azure Linux's own source package with a configuration overlay (Rust support enabled, plus drivers for the QEMU devices and the bare-metal test machine) and one small patch, bound for upstream, that lets a locked x2APIC without interrupt remapping fall back to physical destination mode ([root partition](root-partition.md#the-lapic-contract)). It tracks Azure Linux's monthly kernel updates. Its packages are named `kernel-hv`, so they install next to stock kernels, and stock kernel updates never replace them. Its development package also carries the kernel's compiled Rust crates and generated bindings, which out-of-tree Rust modules build against |
| `hvdrv` | An out-of-tree Rust-for-Linux module, licensed Dual MIT/GPL, and the only caller of hv: a VMCALL from root user mode gets #UD. It finds hv through CPUID and exposes `/dev/hv`, which is root-only; each open file manages only the partitions it created ([below](#the-devhv-interface)). It pins child memory and batches map calls; owns the deposit allocator; runs the VP run loop, including signals and rescheduling ([world switch](partitions-and-world-switch.md#the-run-loop)). It loads at boot. Its reference page covers how it's built, packaged, loaded, and how it finds hv ([hvdrv](../hvdrv.md)) |
| `libhv` | A safe Rust API over `/dev/hv`, for `hvctl`, `hv-testvmm`, and `virt_hv`. Its errors carry `hvdrv`'s error number and, when a hypercall failed, hv's exact status. Only its `/dev/hv` backend needs `hvdrv`: behind the same seam, an in-memory fake of `hvdrv` and hv serves the tests of `libhv` and the tools, so they run without hv |
| `hvctl` | The management CLI: list, create, start, stop, pause, resume, destroy, console, log, and stats. It keeps one manifest per partition ([hvctl](../hvctl.md)), and systemd runs each partition's VMM as a supervised service ([below](#partitions-as-services)) |
| OpenVMM with `virt_hv` | One VMM process per child. `virt_hv` implements OpenVMM's virtualization-backend interface over `libhv`, modeled on its KVM and MSHV backends. The rest of OpenVMM provides device models (including VMBus), UEFI firmware (`mu_msvm`), instruction emulation (`x86emu`), the Hyper-V emulator (`hv1`), and the user-mode APIC |
| `hv-testvmm` | A tiny VMM for bring-up tests: it runs a flat payload on one VP in 64-bit mode, prints what the payload writes to a debug port, and exits with the status that the payload writes to another. The `child-payload` scenario runs one through `hvctl`'s whole lifecycle |

## Toolchains and the shared ABI

Three Rust toolchains are involved:
- the root kernel's own (1.94.1, matching `kernel-hv`), which `hvdrv` must use;
- the Verus toolchain (1.100.0), for hv, hvloader, and the root's user-space tools;
- OpenVMM's own, for the VMM: upstream's pin (now 1.97.1), adopted again at each sync with upstream.

The ABI crate is shared across all three, so it's kept compatible with all of them
([hypercall interface](hypercall-interface.md#the-abi-crate)). `/dev/hv`'s definition, the `hvdrv-uapi` crate, is
shared the same way: `hvdrv` compiles it into the module, as it does the ABI crate, and `libhv` builds on it.
`libhv` is shared by the tools and `virt_hv`, so it builds with both of their toolchains.

## The `/dev/hv` interface

The owner decided its shape on 2026-12-02. `hvdrv`'s reference page specifies each operation
([hvdrv](../hvdrv.md#the-devhv-interface)), and `hvdrv-uapi` defines them for `hvdrv` and `libhv` alike.

```mermaid
flowchart LR
    VMM["A VMM process<br/>and its threads"]
    F["Its one open file on /dev/hv:<br/>its partitions, named by hv's IDs,<br/>their VPs and run pages,<br/>and the memory pinned for them"]
    TY["Typed operations, for whatever owns<br/>kernel resources or root frames:<br/>hvdrv pins and maps memory,<br/>deposits, and runs VPs"]
    PT["One pass-through, for value-only calls<br/>encoded with the ABI crate:<br/>hvdrv checks its allowlist,<br/>and that a child it names is the file's"]
    HV["hv validates every value"]
    VMM --> F
    F --> TY --> HV
    F --> PT --> HV
```

- **One file per VMM.** A VMM opens `/dev/hv` once, and its threads share the file. The file owns what the VMM
  creates through it: its partitions, which it names by hv's partition identifiers, their VPs and run pages, and the
  memory pinned for them. Another file's partitions don't exist for it. When the file closes, `hvdrv` tears its
  partitions down ([teardown](hypercall-interface.md#tearing-down-a-child)), so a VMM that dies leaves no partition,
  VP, or pinned memory behind. `hvctl` opens a file of its own to read hv's log and its hv-wide counters. A child's
  own counters stay readable only through its VMM's file, so in v0 `hvctl stats` shows hv's alone (orchestrator,
  2026-12-02).
- **Deposits are `hvdrv`'s, not a file's.** hv's pool serves every partition, and hv picks the frames that a
  withdrawal returns, so `hvdrv` accounts for its deposits globally. A teardown withdraws as many pages as it
  deposited for the partition while hv has free pool frames; what other partitions' metadata still holds, later
  teardowns withdraw, and `hvdrv` withdraws everything left when it unloads.
- **Typed operations for what `hvdrv` owns.** Everything that owns kernel resources or root frames has its own
  operation: a partition's lifecycle, mapping and unmapping guest memory, VPs with their run pages, a VP's state,
  running a VP, and discovery. `hvdrv` makes the hypercalls for them: it pins the VMM's memory and batches the map
  calls, deposits pool pages when hv runs short, and runs the VP run loop.
- **One pass-through for values.** The calls whose inputs hold only values share one operation: properties,
  registers, the CPUID and MSR policy, interrupt assertion, the log, and the counters, for example. The VMM encodes
  the input with the ABI crate. `hvdrv` checks that the call is on its allowlist and that a child that it names is
  one of the file's; the log, and reads of the root's properties and counters, name none, which is how `hvctl`
  reads them. hv validates every value. So a value-only call that a later ABI version adds needs an allowlist
  entry, not a new operation.
- **No root frame comes from user space.** Only `hvdrv` names root frames: those of memory that it pinned for the
  caller's own range, or of its own deposit allocator. The allowlist holds no call whose input names one. hv checks
  that a frame is root RAM, but it can't tell one root process's memory from another's, or from memory that the root
  kernel still uses; a VMM that could name frames could map them into its child or deposit them into hv's pool.
- **Results.** An operation that makes hypercalls reports the exact status of the one that failed, besides its
  error number. Deleting a partition is the exception: its teardown can finish after the operation returns, so
  `hvdrv` logs a failure there instead, and keeps whatever hv might still use. Running a VP returns to the VMM at an
  exit for it, and stops early, as an interrupted system call, on a signal or `immediate_exit`. hv's `interrupted`
  outcome, including its bounds, loops inside `hvdrv`.

## OpenVMM on hv

```mermaid
flowchart LR
    subgraph VMMP["OpenVMM process, for one child"]
        VPT["VP threads, one per VP:<br/>dispatch loops in virt_hv"]
        DEV["Device models and VMBus"]
        APIC["User-mode APIC, in stage A"]
        HV1["hv1: the Hyper-V interface"]
        GM["Guest memory: the VMM's<br/>own mappings of child RAM"]
    end
    DRV["hvdrv"]
    HV["hv"]
    RAM[("Child RAM: root memory,<br/>pinned and mapped into the child")]
    VPT -- "DispatchVp, through libhv" --> DRV --> HV
    DEV -- "interrupts" --> APIC
    APIC -- "events to inject" --> VPT
    VPT -- "forwarded VMCALLs and synthetic MSRs" --> HV1
    DEV --> GM
    GM --- RAM
    HV -- "the child's EPT" --> RAM
```

- **Threads:** each VP has its own VMM thread, which runs the VP's dispatch loop and handles its exits. Linux may
  move the thread to another CPU between dispatches. Device threads reach a VP through its APIC and a kick
  ([run cancellation](exits-and-interrupts.md#run-cancellation)).
- **CPUID:** the VMM builds each VP's CPUID from what hv supports, its own settings, and the VP's APIC ID, and pushes
  it per VP. hv refuses features it can't isolate, but the leaves from `0x4000_0000` belong to the VMM, and `hv1`
  puts the Hyper-V interface there.
- **The Hyper-V interface:** `hv1` handles the VMCALLs and synthetic MSRs that hv forwards, including VMBus's
  messages and events. For reference time, hv reports the TSC frequency and applies one TSC offset per partition,
  which the VMM sets as a partition property or by writing any of its VPs' TSC registers, as in Hyper-V. So the VMM
  can give children a TSC-based reference page instead of a clock MSR that exits on every read.
- **Guest memory:** the VMM reaches child RAM through its own mappings of the memory it allocated, which `hvdrv`
  pins and hv maps into the child. Device models and the emulator access guest memory without hv. Child RAM stays in
  the root's VT-d domain in v0, so root devices can DMA into it too, and I/O can be zero-copy. So that `hvdrv` can pin
  it long-term for writing, the VMM allocates it as anonymous, memfd, or hugetlbfs memory, shared or not, but never
  as a shared mapping of a regular file, which Linux doesn't pin that way. It aligns child RAM to 2 MiB in both its
  own address space and the child's, so `hvdrv` can map each 2 MiB-contiguous range as a large page; transparent or
  explicit huge pages provide such ranges.
- **Build:** OpenVMM builds in the pinned Azure Linux 4 container with its own toolchain, the distribution's `protoc`,
  and the system OpenSSL, and it ships as the `openvmm-hv` package. At run time, it needs OpenSSL 3, zlib, and
  `libgcc_s` besides glibc, all from the root image.
- **Code:** `virt_hv` lands on the fork's `hv/main` through reviewed PRs (`openvmm-virt-hv`, M5). The spike's
  skeleton stays on the `hv/virt-hv-spike` branch as a reference.

## Partitions as services

`hvctl` runs each partition's VMM as a systemd service, so a partition lives exactly as long as its VMM's process:

```mermaid
sequenceDiagram
    participant O as Operator
    participant C as hvctl
    participant S as systemd
    participant V as The partition's VMM
    participant D as hvdrv
    O->>C: create, from a manifest, then start
    C->>S: start the partition's service
    S->>V: hvctl checks the manifest, pins itself<br/>to the manifest's CPUs, and becomes the VMM
    V->>D: open /dev/hv, then create the partition, map its memory,<br/>create its VPs, and finalize it
    loop until the guest stops, or the service does
        V->>D: run each VP, from a thread of its own
    end
    O->>C: stop
    C->>S: stop the service
    S->>V: SIGTERM
    Note over V,D: the VMM exits, its file closes,<br/>and hvdrv tears the partition down
```

- **Supervision:** systemd starts a partition at boot if its manifest says so, and the guest's console, which the VMM
  writes to the service's output, goes to the journal, where `hvctl console` reads it.
- **Pause** freezes the service's processes. A frozen VP thread's run returns from `hvdrv`, as on a signal, so the
  VP stays off every CPU until the thread thaws.
- **No hv, no partitions:** the services depend on `/dev/hv`'s device, which exists only once `hvdrv` has found hv. A
  partition doesn't start without hv, and stops if `hvdrv` unloads.

## Deployment

```mermaid
flowchart LR
    subgraph BOOT["hv boot medium: an ESP"]
        L["hvloader"]
        H["hv"]
        K["kernel-hv and its initramfs"]
        C["Boot configuration"]
    end
    subgraph DISK["Root disk: Azure Linux 4"]
        P["Packages: kernel-hv, hvdrv-kmod, hv-tools, openvmm-hv"]
        M["Partition manifests and child images"]
        E["Its own ESP, for boots without hv"]
    end
    L --> H
    L --> K
    L -- "reads" --> C
    K -- "mounts the root filesystem" --> DISK
    DISK -. "kernel and initramfs extracted at build time" .-> K
```

- **Root disk:** Azure Linux 4 with the `kernel-hv`, `hvdrv-kmod`, `hv-tools` (`hvctl` and `hv-testvmm`), and
  `openvmm-hv` packages. Its kernel command line sets `nmi_watchdog=0`, the consoles, `mem_sleep_default=s2idle`,
  and optionally `isolcpus` and `nohz_full`. It has serial and SSH logins and the systemd units, and it keeps its
  own ESP with Azure Linux's normal boot path, for recovery boots without hv. It's a GPT disk with that ESP and an
  ext4 root filesystem. hv boots the disk's kernel and initramfs with the disk's own command line, which names the
  root filesystem by partition UUID. The root's console is COM2, because hv owns COM1, and its initramfs is
  generic, so the same disk boots under QEMU and on the test machine. `hvdrv` loads at every boot and creates
  `/dev/hv` only under hv, so the disk boots cleanly without hv too. SELinux is off on the disk, so `hvdrv-kmod`
  needs no SELinux policy.
- **hv boot medium:** an ESP with hvloader, hv, the `kernel-hv` kernel and initramfs, and the boot configuration.
  In QEMU it's a separate disk; on bare metal, a USB stick holds this ESP plus the root partition.
- **Children:** a minimal direct-boot kernel and initramfs for fast tests; Azure Linux 4 guest images, which boot
  through UEFI (`mu_msvm`) and VMBus, with drivers Azure Linux already ships; Windows Server 2025 later (M7). The
  minimal child's kernel comes from the same pinned source as `kernel-hv`, with a small configuration of its own;
  its init reports the kernel and the online CPUs, then prints a shell marker that tests wait for. The Azure Linux
  child is built like the root disk, but keeps the distribution kernel, and its console is its own COM1.
- **Build:** all Linux-side artifacts are built in a pinned Azure Linux 4 container, and the images by the Azure
  Linux Image Customizer ([build and test](build-and-test.md)).

The OpenVMM fork is the public `nanvix/openvmm`, with hv's work on `hv/...` branches; hv pins it as a submodule.
Upstreaming `virt_hv` will be decided later.

## Design rationale

- **OpenVMM with `virt_hv`** (PLAN.md §2.2), rather than a Cloud Hypervisor backend, a new VMM on rust-vmm crates,
  or compatibility with the Microsoft Hypervisor's ABI: OpenVMM brings UEFI firmware, VMBus devices, and support
  for Windows' in-box drivers.
- **One VMM process per child:** a VMM failure is contained in its process and affects only its child.
- **An out-of-tree Rust-for-Linux module** (owner decision, 2026-12-02, after `r4l-module-spike`;
  [Rust-for-Linux notes](../r4l-notes.md)) keeps the kernel side in Rust, shares the ABI crate, and builds against
  `kernel-hv`'s development package without rebuilding the kernel. A small C file inside the module wraps the kernel
  functions that are macros or inline in C, which the kernel's Rust doesn't wrap. An in-tree build inside
  `kernel-hv` and an all-C driver were rejected. The module stays unsigned until it's signed together with
  `kernel-hv`, before any boot with Secure Boot.
- **One file per VMM, typed operations where `hvdrv` owns something, and one pass-through for values** (owner
  decision, 2026-12-02), rather than a typed operation for every call, as KVM has, or a descriptor per partition or
  VP. `hvdrv` implements only what needs the kernel, and a value-only call reaches hv without an `hvdrv` operation
  of its own. Per-object descriptors would need anonymous inodes, which the kernel's Rust in 6.18 doesn't wrap.
- **A stock Azure Linux root**, packaged as RPMs, can be serviced with standard tools. Its kernel differs from Azure
  Linux's by a configuration overlay and one small patch for the root's x2APIC, which is bound for upstream, so the
  delta stays small (owner decision, 2026-12-02, which relaxed a configuration-only delta for that patch alone).

## Open points

- How OpenVMM's build gets `libhv` from hv's tree (`openvmm-virt-hv`).

Related: [hypercall interface](hypercall-interface.md), [build and test](build-and-test.md),
[threat model](../threat-model.md).
