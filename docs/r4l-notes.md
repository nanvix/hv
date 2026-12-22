# Rust-for-Linux notes (`r4l-module-spike`)

Results of `r4l-module-spike` (docs/PLAN.md §4.9, §7.3, §9.4, and the Rust-for-Linux risk in §10).
The question: can hvdrv be a Rust-for-Linux module built out of tree against `kernel-hv-devel`, and
what does the kernel's Rust lack for it? The spike is `root/hvdrv-spike`, a throwaway module that
`hvdrv-module` replaces: a root-only misc device (`/dev/hv-spike`), an `mmap`ed run page, pinned
user memory, and a VMCALL stub on hv-abi, with a user-space round-trip test (#533, #534, #535).
On 2026-12-02 the owner decided, as the spike recommended, that hvdrv is an out-of-tree Rust module
with a small C file inside it, and that it stays unsigned for now (the decision is below).

Everything below was checked on `kernel-hv` 6.18.64-1.1.hv.azl4 (Rust 1.94.1, bindgen 0.72.1), built
by `cargo xtask rpms`, with the root disk from `cargo xtask images` booted in plain QEMU 11.2.0-rc0
on WHPX (no hv).

## Results

- **The module builds out of tree.** `kernel-hv-devel` carries what an out-of-tree Rust module
  needs: `rust/*.rmeta`, the proc-macro libraries, and the generated bindings. In the build
  container, `make -C /usr/src/kernels/<release> M=<src> MO=<out> modules` builds it in about 2 s
  with warnings as errors (`KRUSTFLAGS=-Dwarnings`), and `CLIPPY=1` lints it with the kernel's
  clippy lints. `MO=` keeps the source tree read-only. Inside the repository,
  `RUSTUP_TOOLCHAIN=system` keeps `rust-toolchain.toml` from selecting 1.100.0: the module must use
  the kernel's own rustc, because the kernel's `.rmeta` files load only in the rustc that built them.
  `MODVERSIONS` works for Rust through `gendwarfksyms`; module BTF is skipped, because `-devel` has
  no `vmlinux`.
- **It loads, and every piece works** on the root disk: `/dev/hv-spike` is a character device,
  `0600 root:root`; the run page round-trips through `mmap`; every kind of memory pins, and every
  pin is released by `UNPIN` and by closing the device; the VMCALL stub works. `dmesg` shows only
  the taints for an out-of-tree and an unsigned module.
- **hv-abi builds in the kernel.** The module includes hv-abi's crate root as a module through
  `#[path]`, with edition 2021 and the kernel's flags, warning-free with
  `#[allow(dead_code, unreachable_pub, unused_attributes)]`: without them, the kernel's lints report
  314 `unreachable_pub` (or, as a `pub mod`, 180 `missing_docs`), dead code, and the meaningless
  `#![no_std]` of a non-root module. The kernel's clippy lints find nothing in hv-abi.
  hv-abi's tests pass under the kernel's rustc (editions 2021 and 2024) and under 1.100.0, and so
  do those of the open hv-abi PRs (#471, #472, #475) under the kernel's rustc.
- **The user-space interface can be shared like hv-abi.** `uapi.rs` is plain Rust that the module
  and the test (1.100.0, std) both include; compile-time checks tie its ioctl numbers to the
  kernel's `_IOC` encodings.
- **A Rust module can carry C.** The module links a small C object (`hv_spike_shim.c`) with the
  Rust crate, as 6.18's Rust Binder does with its own C helpers; it builds and loads out of tree.
- **VMCALL works from Rust.** `asm!` issues it (objtool accepts the object), with hv-abi's control
  word in `RCX` and its result in `RAX`; on AMD's CPUs, where VMCALL raises #UD, the stub uses
  VMMCALL, as hv's SVM backend (M8) will. QEMU on WHPX runs the root under Hyper-V, which uses the
  same calling convention, so the stub calls Hyper-V when hv's signature is absent: the probe call
  (fast, call code 0, invalid in both ABIs) returns `INVALID_HYPERCALL_CODE` (0x2).

## API gaps in the 6.18 kernel crate

| hvdrv needs | 6.18's Rust | The spike's workaround |
|---|---|---|
| `pin_user_pages_fast`, `unpin_user_pages_dirty_lock`, `FOLL_*` | Not wrapped | `kernel::bindings`: raw `struct page` pointers, unpinned in `Drop` |
| `page_to_pfn`, `page_folio`, `folio_order` | Not wrapped; macros or inline in C, with no helper | C shim |
| `preempt_disable`/`enable`, `local_irq_save`/`restore` (the run loop, PLAN §4.4) | Not wrapped; macros or inline, with no helper | C shim |
| `need_resched`, per-CPU variables (the run loop's "in child" state) | Not wrapped (`Task::signal_pending` is, and `cpus_read_lock` is reachable through bindings) | Not needed yet: C shim, or a CPU-indexed array with preemption off |
| `capable(CAP_SYS_ADMIN)` | Not wrapped | `kernel::bindings::capable` |
| A VMA's offset (`vm_pgoff`); `vm_operations` (fault, close) | No accessor; no `vm_ops` | Raw field read in `mmap`; map every page at `mmap` time with `vm_insert_page` (`VmaNew::set_mixedmap`) |
| Word accesses to pages shared with user space (`READ_ONCE` on `immediate_exit`) | `Page` has copies only, no mapped pointer | `kmap_local_page` through bindings, and volatile accesses |
| C functions that take kernel structs, in our own `extern` blocks | `improper_ctypes` fires (an empty `struct lockdep_map`) | `#[allow(improper_ctypes)]`, as `kernel::bindings` does |
| A VMCALL that survives #UD (exception table) | No `_ASM_EXTABLE` for `asm!` | None needed: hvdrv calls hv only after discovery finds its signature |
| MSI-X vectors (stage B's hv-ctl device, M6) | `request_irq` by vector, no `pci_alloc_irq_vectors` (6.19 adds `alloc_irq_vectors`); no `irq_set_affinity` | `kernel::bindings`: `pci_msix_vec_count`, `pci_alloc_irq_vectors`, `pci_free_irq_vectors`, `irq_set_affinity` ([hvdrv](hvdrv.md#hv-ctl)); `hvdrv` moves to `alloc_irq_vectors` once kernel-hv reaches a kernel that has it |

The misc device itself (`MiscDevice`: `open`, `release`, `mmap`, `ioctl`, `read_iter`,
`write_iter`, `show_fdinfo`), user copies (`UserSlice`), `ioctl` encodings, mutexes, and page
allocation are all in the kernel crate.

## Large pages for `MapGpaPages`

`MapGpaPages`' large-page flag needs 2 MiB-contiguous, 2 MiB-aligned root frames. The spike pinned
4 MiB at a 2 MiB-aligned address of each kind of memory, with `FOLL_LONGTERM`, and counted the 2 MiB
chunks whose frames are contiguous and aligned (out of 2):

| Memory | shmem THP `never` (Azure Linux's default) | shmem THP `advise` | Folio order |
|---|---|---|---|
| Anonymous, `MADV_NOHUGEPAGE` | 0 | 0 | 0 |
| Anonymous, `MADV_HUGEPAGE` (THP is `madvise`) | 2 | 2 | 9 |
| memfd, `MADV_HUGEPAGE` | 0 | 2 | 0 (`never`), 9 (`advise`) |
| hugetlb 2 MiB, `MAP_HUGETLB` | 2 | 2 | 9 |
| memfd, `MFD_HUGETLB` 2 MiB | 2 | 2 | 9 |

- `pin_user_pages` returns whole 2 MiB folios from THP and from hugetlbfs, and `FOLL_LONGTERM` keeps
  them here: the root has no CMA area (`kernel-hv`'s configuration has `CMA_SIZE_MBYTES=0`) and no
  movable zone, so long-term pins migrate nothing. Where memory is movable, `FOLL_LONGTERM`
  migrates the pages first, and they may lose their large pages.
- Shared memory (memfd) gets THP only when the root allows it
  (`/sys/kernel/mm/transparent_hugepage/shmem_enabled` set to `advise` or above); hugetlb always, if
  pages are reserved (`vm.nr_hugepages`). THP can fail under fragmentation; hugetlb can't, once
  reserved.
- hvdrv should check contiguity and alignment of the pinned frames, as the spike does, rather than
  folio orders. A large-page entry of `MapGpaPages` also needs a 2 MiB-aligned guest address, and
  the whole 2 MiB inside the one map call's range, because a large page is one whole mapping that
  unmaps without splitting (`docs/openvmm-integration.md`). hvdrv uses one for each 2 MiB chunk that
  meets all three, and 4 KiB entries otherwise. `openvmm-virt-hv` must align guest RAM to 2 MiB, in
  the VMM's address space and in the guest's, and back it with THP-eligible or hugetlb memory;
  which kind OpenVMM allocates on Linux is still to be checked there.
- Guest RAM can't be a shared mapping of a regular file: `FOLL_LONGTERM` with `FOLL_WRITE` refuses
  it (`EFAULT`, checked on ext4), as the kernel refuses every shared file mapping that needs dirty
  tracking. Anonymous memory, memfd, and hugetlbfs pin; a private file mapping pins too, as
  anonymous copies.

## Other findings

- **Module signing.** `kernel-hv` signs its own modules at build time, with a key that the build
  generates and no package ships, so hvdrv is unsigned. Without Secure Boot it loads with a taint;
  with Secure Boot, the kernel's lockdown (`CONFIG_LOCK_DOWN_IN_EFI_SECURE_BOOT`) refuses unsigned
  modules. hv boots the root directly, without UEFI, so no lockdown applies under hv. **Decided**
  (owner, 2026-12-02): hvdrv stays unsigned for now, because QEMU and the test machine run without
  Secure Boot, and `hvdrv-kmod` is signed together with `kernel-hv` in a later todo, before any
  bare-metal boot with Secure Boot. The ways to do it: a key that both builds keep (through
  `CONFIG_MODULE_SIG_KEY` and `CONFIG_SYSTEM_TRUSTED_KEYS`), or one enrolled as a machine owner key.
- **Preemption.** `kernel-hv` is `PREEMPT_VOLUNTARY` without `PREEMPT_COUNT`, so `preempt_disable`
  is only a compiler barrier there; the run loop's real guard is disabling interrupts.
- **Kernel ABI.** Like any out-of-tree module, hvdrv must be rebuilt for each `kernel-hv` release
  (`vermagic`, `modversions`), and the kernel crate's APIs change between kernel versions: Azure
  Linux follows 6.18 LTS, so they stay put until the next LTS.

## Decision: an out-of-tree Rust module with a C file inside it

The owner decided on 2026-12-02 (PLAN §4.9, §7.3, §10), as the spike recommended: **hvdrv is an
out-of-tree Rust-for-Linux module** built against `kernel-hv-devel` and packaged as `hvdrv-kmod`,
with a small C file inside it that only wraps kernel functions that are macros or inline in C. It
shares hv-abi through `#[path]`, and it needs no change to `kernel-hv`, which stays a configuration
overlay plus one upstream-bound patch for the root's IOAPIC (PLAN §4.3). An in-tree build
and an all-C hvdrv were rejected. If a later `kernel-hv-devel` stopped carrying usable Rust
artifacts, or hvdrv needed a kernel symbol that isn't exported to modules, the build would go back
to the owner. Module signing waits ("Module signing", above).

The options that the decision weighed:

1. **An out-of-tree Rust module with a small C shim inside it** (chosen; what the spike does).
   hvdrv is a Rust crate built against `kernel-hv-devel` as `hvdrv-kmod`; a C file in the same
   module wraps the kernel APIs that are macros or inline (preemption and interrupt control,
   `need_resched`, `page_to_pfn`, folio queries, per-CPU state), with no logic of its own.
   - For: works today; shares hv-abi through `#[path]` with the kernel's rustc; builds in seconds,
     without rebuilding the kernel; it adds nothing to `kernel-hv`'s delta (PLAN §10); the
     logic (ioctl decoding, pinned-page ownership, partition bookkeeping, the run loop) stays in
     Rust.
   - Against: pinning goes through raw bindings (`unsafe`, owned by a small wrapper); the module
     tracks the kernel crate's API at each kernel series; signing needs a key (above).
2. **An in-tree build inside `kernel-hv`** (not chosen): a source patch that adds hvdrv to the
   kernel tree, built by `kernel-hv`'s rpmbuild.
   - For: hvdrv can add its helpers to `rust/helpers/` instead of a shim; it's signed with the
     kernel's key; no `vermagic` drift.
   - Against: every hvdrv change rebuilds `kernel-hv` (about 1 h 40 min at 5 CPUs); a source patch
     to carry across Azure Linux's monthly kernel updates; hv-abi copied into the kernel tree at
     build time. Its helpers are C too.
3. **A C shim** (not chosen), in one of two forms:
   - **hvdrv in C**, as Linux's `mshv_root` does the same job for Microsoft's hypervisor.
     For: the kernel's complete C APIs; `mshv_root` as a model. Against: drops Rust from the kernel
     side; hv-abi must be mirrored in a C header that can drift (PLAN §4.8 shares one crate).
   - **A separate C module that exports the helpers to a Rust hvdrv.** It keeps hvdrv's logic in
     Rust and hv-abi through `#[path]`, as option 1 does. Against: a second module, with exported
     symbols, a load-order dependency, and its own packaging and signing, for what a C file inside
     hvdrv does in option 1.

Option 1 has no blocker: every gap above has a small, contained workaround, and the C stays a few
wrappers.

## Follow-ups

- `hvdrv-module`: start from `root/hvdrv-spike` (layout, `#[path]` include, C shim, build), and
  package `hvdrv-kmod` in `packaging/rpm`, unsigned for now.
- Module signing: sign `hvdrv-kmod` together with `kernel-hv`, in a later todo, before any
  bare-metal boot with Secure Boot.
- CI (a plan item): run hv-abi's tests under the kernel's rustc (1.94.1) with edition 2021 in the
  build container, in the Linux-artifact workflow (`linux-artifacts.yml`), whose build image
  already has that toolchain, so that hv-abi changes can't break the in-kernel build unnoticed. The
  workflow's path filter then also needs `crates/hv-abi/**`. Once that workflow builds `kernel-hv`,
  `build.sh`'s module build can run there too.
- `openvmm-virt-hv`: guest RAM must be anonymous, memfd, or hugetlbfs memory, 2 MiB-aligned in the
  VMM's and the guest's address spaces, with THP or hugetlb pages for large-page maps (above).

## Reproducing

```powershell
# The kernel-hv repository: cargo xtask rpms (target\images\rpms). Then, in the build container:
docker run --rm -v ${PWD}:/src:ro -v ${PWD}\target\images\rpms:/rpms:ro -v ${PWD}\target\spike:/out `
  hv-build:<hash> bash /src/root/hvdrv-spike/build.sh
```

Boot the root disk as `docs/linux-images.md` shows, copy `target\spike\hv_spike.ko`,
`target\spike\hv-spike-test`, and `root\hvdrv-spike\check.sh` to the root over SSH, and run
`bash check.sh` there as root.
