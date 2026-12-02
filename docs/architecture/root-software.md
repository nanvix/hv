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
| `kernel-hv` | The Azure Linux 4 kernel (6.18 LTS), rebuilt from Azure Linux's own source package with a configuration overlay: Rust support enabled, plus drivers for the QEMU devices and the bare-metal test machine. It tracks Azure Linux's monthly kernel updates. Its packages are named `kernel-hv`, so they install next to stock kernels, and stock kernel updates never replace them. Its development package also carries the kernel's compiled Rust crates and generated bindings, which out-of-tree Rust modules build against |
| `hvdrv` | An out-of-tree Rust-for-Linux module, licensed Dual MIT/GPL, and the only caller of hv: a VMCALL from root user mode gets #UD. It finds hv through CPUID and exposes `/dev/hv`, which is root-only; each open file manages only the partitions it created. It pins child memory and batches map calls; owns the deposit allocator; runs the VP run loop, including signals and rescheduling ([world switch](partitions-and-world-switch.md#the-run-loop)). It loads at boot |
| `libhv` | A safe Rust API over `/dev/hv`, for the tools and the VMM backend |
| `hvctl` | The management CLI: list, create, start, stop, pause, resume, destroy, console, log, and stats. It reads one manifest per partition, and systemd runs one supervised VMM service per partition |
| OpenVMM with `virt_hv` | One VMM process per child. `virt_hv` implements OpenVMM's virtualization-backend interface over `libhv`, modeled on its KVM and MSHV backends. The rest of OpenVMM provides device models (including VMBus), UEFI firmware (`mu_msvm`), instruction emulation (`x86emu`), the Hyper-V emulator (`hv1`), and the user-mode APIC |
| `hv-testvmm` | A tiny VMM for early bring-up tests: it loads flat test payloads that print through a port-I/O console |

## Toolchains and the shared ABI

`hvdrv` must be built with the root kernel's own Rust toolchain (1.94.1, matching `kernel-hv`), while hv and the
root's user-space tools use the Verus toolchain (1.100.0). The ABI crate is the only code shared across that line,
so it's kept compatible with both ([hypercall interface](hypercall-interface.md#the-abi-crate)).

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

- **Root disk:** Azure Linux 4 with the `kernel-hv`, `hvdrv-kmod`, `hv-tools` (`libhv`, `hvctl`, `hv-testvmm`), and
  `openvmm-hv` packages. Its kernel command line sets `nmi_watchdog=0`, the consoles, `mem_sleep_default=s2idle`,
  and optionally `isolcpus` and `nohz_full`. It has serial and SSH logins and the systemd units, and it keeps its
  own ESP with Azure Linux's normal boot path, for recovery boots without hv. It's a GPT disk with that ESP and an
  ext4 root filesystem. hv boots the disk's kernel and initramfs with the disk's own command line, which names the
  root filesystem by partition UUID. The root's console is COM2, because hv owns COM1, and its initramfs is
  generic, so the same disk boots under QEMU and on the test machine.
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
- **A Rust-for-Linux module** keeps the kernel side in Rust and lets it share the ABI crate. If an out-of-tree Rust
  module doesn't work, the fallbacks are an in-tree build inside `kernel-hv` or a thin C shim.
- **A stock Azure Linux root** with a configuration-only kernel delta, packaged as RPMs, can be serviced with
  standard tools.

## Open points

- Out-of-tree module, in-tree build, or C shim (`r4l-module-spike`).
- The manifest format (`libhv-hvctl`), and the SELinux policy, if SELinux is enforcing (`hvdrv-module`).

Related: [hypercall interface](hypercall-interface.md), [build and test](build-and-test.md),
[threat model](../threat-model.md).
