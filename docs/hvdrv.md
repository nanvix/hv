# hvdrv

`hvdrv` is hv's driver in the root partition's kernel (PLAN.md §4.9), and the only caller of hv: a VMCALL from
root user mode raises #UD. It finds hv through hv's CPUID discovery leaves, and under hv it's to expose `/dev/hv`,
through which the root's VMMs create and run child partitions. So far it only discovers hv: `/dev/hv` comes with the
next steps of `hvdrv-module`. This page describes how it's built, packaged, and loaded; [the ABI](abi.md) describes
the hypercalls that it makes, and [root-side software](architecture/root-software.md) its place in the root.

## Building

`hvdrv` is an out-of-tree Rust-for-Linux module, built against `kernel-hv-devel` (owner decision, 2026-12-02; the
[Rust-for-Linux notes](r4l-notes.md) compare the options):

- Its crate root is `root/hvdrv/hvdrv_main.rs`, and `root/hvdrv/Kbuild` makes it the `hvdrv` module. It builds with
  the kernel's own Rust toolchain (`rust-kernel` in `tools/versions.toml`), because the kernel's compiled crates load
  only in the compiler that built them.
- It includes `hv-abi`'s crate root as a module, through `#[path]` and in edition 2021, so hv and `hvdrv` share one
  definition of the ABI.
- Its C code only wraps the kernel functions that are macros or inlines in C, which Rust can't call.
- Modules that don't use the kernel crate, such as discovery, have host unit tests: `host_tests.rs` gathers them,
  with `hv-abi`'s own tests, and the kernel's compiler builds them in edition 2021.

`cargo xtask rpms` builds the `hvdrv-kmod` package after `kernel-hv`, in the build container (`docker/README.md`).
The build fails on a formatting difference, on any compiler warning or lint of the kernel's clippy configuration,
and on a failed host test. CI's Linux-artifact job runs it when `root/hvdrv` or the packaging changes, when
`crates/hv-abi` changes and the job has `kernel-hv` cached, and nightly.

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

## Discovery

When it loads, `hvdrv` reads hv's discovery leaves ([the ABI](abi.md#discovery)): it checks the vendor leaf's
signature and that hv's leaves reach the last one that it reads, and it needs the root's privileges to cover every
call class. Under hv, it logs what the leaves report, such as:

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
