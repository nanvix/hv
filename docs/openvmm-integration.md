# OpenVMM integration

How OpenVMM runs child partitions on hv through a new `virt_hv` backend, and what that requires
from hv. These are the findings of `openvmm-backend-spike` (PLAN §9.4) and the input to
`hv-abi-v0`. Requirements are stated at the semantic level, except for the formats that the owner
fixed (the TLFS layouts in §2, the calling convention in §6); `hv-abi-v0` fixes the encodings in
`docs/abi.md`.

OpenVMM paths below are relative to the OpenVMM tree at the pinned upstream commit (§1).

## 1. The fork

| Item | Value |
|---|---|
| Fork | [`nanvix/openvmm`](https://github.com/nanvix/openvmm) (public), branch `hv/main` |
| Upstream base | `microsoft/openvmm` `main` at `0f1f0f08d3010e83a1e102f59b67dc032dde3088` (2026-12-01) |
| Submodule | `third_party/openvmm` in hv, pinned to a commit on `hv/main` |
| Pins | `[openvmm]` in `tools/versions.toml`: the submodule commit, the upstream base, OpenVMM's toolchain, and the mu_msvm firmware release |
| Package | `openvmm-hv`, the root's OpenVMM and UEFI firmware (`packaging/rpm/openvmm-hv`) |

`hv/main` starts at the upstream commit, not at `nanvix/openvmm`'s `main`. That `main` has diverged
from upstream (319 commits ahead and 339 behind; merge base from 2026-10-16) and carries
Nanvix's microVM, snapshot, and time-ABI work, which changes the `virt` traits that `virt_hv`
implements. hv needs none of it, and an upstream base keeps `hv/main` equal to "upstream plus hv's
commits", which is what a future upstreaming proposal needs.

**Working in the fork:**
- hv's work happens on `hv/<topic>` branches, through pull requests against `hv/main` that the
  owner reviews and merges with merge commits. Nothing in hv's work touches `nanvix/openvmm`'s
  `main` or other branches.
- Where it can, hv's code goes in new crates (`vm/libhv` while it's a stub, then hv's `root/libhv`;
  `vmm_core/virt_hv`) plus small registration hunks in `openvmm/hypervisor_resources`,
  `openvmm/openvmm_hypervisors`, `openvmm/openvmm_resources`, and `openvmm/openvmm`'s features, so
  that upstream syncs seldom conflict. As of 2026-12-23, the fork also changes some of OpenVMM's
  shared code, where they may: the user-mode APIC (`vmm_core/virt_support_apic`), the SynIC
  (`vm/hv1/hv1_emulator`), the saved state (`vmm_core/virt`), and the partitions' memory map
  (`vmm_core/virt/src/generic/partition_memory_map.rs`, and `openvmm/membacking`, which uses it),
  with a few lines in each of the other backends. With the registration, that's about 30 files.
- New Rust files carry the Nanvix copyright header (`Copyright(c) The Maintainers of Nanvix.` and
  `Licensed under the MIT License.`), which OpenVMM's `xtask fmt` license check leaves alone. New
  `Cargo.toml` files carry Microsoft's header, because that check requires it in every manifest
  (owner decision, 2026-12-01).
- Upstream's pull-request workflows run only for `main` and `release/*`, so pull requests against
  `hv/main` don't start OpenVMM's CI. hv's CI builds the submodule (the fork is public, so the
  checkout needs no token). GitHub doesn't run the fork's own workflows either, so hv's
  `virt-hv.yml` checks `virt_hv` at a pull request's head on demand (`docs/ci.md`), and the pull
  request links the run.

**Syncing with upstream:**
- Never rewrite `hv/main`: hv commits reference its commits through the submodule, so a rewrite
  would orphan old pins. Syncs are merges.
- A sync is a pull request from `hv/sync-<date>` that merges an upstream commit into `hv/main`,
  fixes `virt_hv` for any `virt` trait changes, and builds OpenVMM in hv's build image. The
  matching hv pull request bumps the submodule and the `[openvmm]` pins: the commit, the upstream
  base, and, if upstream moved them, the toolchain and mu_msvm (flowey's `MU_MSVM`, with its asset's
  SHA-256). It also increments `rpm-release`, as any change to `openvmm-hv` does, so that the RPM's
  version increases.
- A `virt_hv` pull request that lands on `hv/main` gets an hv pull request that bumps the
  submodule, `[openvmm] commit`, and `rpm-release`, so that `openvmm-hv` builds it. `cargo xtask rpms`
  builds only a clean submodule at the pinned commit; `cargo xtask openvmm` builds any checkout.
- Sync monthly, and also when hv needs an upstream fix. Each sync also adopts upstream's Rust
  toolchain (§3).

## 2. How OpenVMM drives a backend

A backend implements the `virt` traits (`vmm_core/virt/src/generic.rs`,
`vmm_core/virt/src/x86/`). OpenVMM selects it through a probe and a resource resolver, and its
worker then drives the traits in this order:

| Step | Trait (method) | What `virt_hv` does | hv mechanism |
|---|---|---|---|
| 1 | `Hypervisor::new_partition` | Rejects isolation and VTL2; reads the CPUID that hv supports; creates the partition | `GetSupportedCpuid`, `CreatePartition` |
| 2 | `ProtoPartition::build` | Merges hv's CPUID, the VMM's overrides, and the topology leaves; derives `PartitionCapabilities`; pushes each VP's CPUID; creates the VPs and their run pages, and in stage B sets each VP's `InitialApicId` and, where the topology enables x2APIC at reset, its `ApicBase`; finalizes | `SetVpCpuid`, `CreateVp`, `SetVpRegisters`, `FinalizePartition` |
| 3 | `PartitionMemoryMap::map_range` / `unmap_range` | Maps the VMM's guest-RAM mappings into the child | hvdrv pins; `MapGpaPages`, `UnmapGpaPages` |
| 4 | `BindProcessor::bind` | Runs on the VP's own thread; installs the kick signal handler | none |
| 5 | `Processor::run_vp` | The dispatch loop: APIC scan, event injection, dispatch, exit handling | `DispatchVp`, the run page |
| 6 | `Partition::request_yield`, `X86Partition`, `IoApicRouting`, `request_msi` | Kicks a VP; routes interrupts into the user-mode APIC, or in stage B, into hv's | a signal to the VP's thread; in stage B, `AssertVirtualInterrupt` |
| 7 | `AccessVpState`, `AccessVmState` | Save, restore, reset, INIT, the debugger | `Get/SetVpRegisters`, `Get/SetVpState` |
| 8 | `Hv1` | Reference time and the synic, for VMBus | forwarded VMCALLs and synthetic MSRs |

`openvmm/openvmm_core/src/partition.rs` (`HvlitePartition`) is the full set of bounds a backend's
partition must meet: `Partition + X86Partition + PartitionMemoryMapper + PartitionAccessState`,
plus `Inspect + Send + Sync`.

### What `virt_hv` borrows from each backend

| Concern | `virt_kvm` | `virt_mshv` | `virt_whp` (user-mode APIC mode) | `virt_hv` |
|---|---|---|---|---|
| Run call | `KVM_RUN` on a `kvm_run` page | `MSHV_RUN_VP`, returns a TLFS message | `WHvRunVirtualProcessor` | `DispatchVp` through hvdrv, with a run page |
| Exit format | `kvm_run` union | TLFS `HV_MESSAGE` | WHP exit context | TLFS `HV_MESSAGE` in the run page |
| Registers on exit | `KVM_GET_REGS` | register page with dirty bits | `WHvGetVirtualProcessorRegisters` | register page with dirty bits |
| Kick | `SIGRTMIN` and `immediate_exit` | `SIGRTMIN` only | `WHvCancelRunVirtualProcessor` | `SIGRTMIN` and `immediate_exit` |
| Local APIC | in the kernel | in the hypervisor | `virt_support_apic` in the VMM | `virt_support_apic` in the VMM, then hv's vLAPIC |
| HV#1 interface | in the kernel | in the hypervisor | `hv1_emulator` in the VMM | `hv1_emulator` in the VMM, then fast paths in hv |
| VP state | KVM ioctls | TLFS register names | WHP register names | TLFS register names |

So `virt_hv` takes the run page and the kick from `virt_kvm`, the message and register-page
formats from `virt_mshv`, and the user-mode APIC and HV#1 emulation from `virt_whp`. hv's exit
messages, register page, and register names use the TLFS layouts (owner decision, 2026-12-01),
so `virt_hv` reuses `virt_mshv`'s exit decoding and `virt`'s `HvRegisterState` conversions
unchanged. Only the formats are shared: hv's call codes and semantics are its own, and hv doesn't
implement the Microsoft Hypervisor's ABI (PLAN §2.2).

### The skeleton

The spike's skeleton is on the fork's
[`hv/virt-hv-spike`](https://github.com/nanvix/openvmm/tree/hv/virt-hv-spike) branch: a `libhv`
stub (`vm/libhv`) with the API that this document proposes, a `virt_hv` crate
(`vmm_core/virt_hv`), and the registration hunks (an `openvmm` feature `virt_hv`, and a probe and
resource named `hv`). OpenVMM builds with it for `x86_64-unknown-linux-gnu` in an Azure Linux 4
container (§3), so `virt_hv` meets `openvmm_core`'s backend bounds, and `openvmm --hypervisor hv`
selects it (and fails cleanly without `/dev/hv`). It's spike code, and it stays on that branch as
a reference (owner decision, 2026-12-01): `openvmm-virt-hv` (M5) rebuilds `virt_hv` on hv's real
`libhv` and lands it on `hv/main` in reviewed pull requests.

## 3. Build requirements

| Requirement | At the pinned commit |
|---|---|
| Rust | 1.97.1, pinned in `flowey/flowey_lib_hvlite/src/cfg_rustup_version.rs` (OpenVMM has no `rust-toolchain.toml`); workspace `rust-version` 1.97, edition 2024 |
| Packages (Azure Linux 4) | `gcc`, `glibc-devel`, `binutils`, `kernel-headers`, `openssl-devel`, `pkgconf-pkg-config`, `protobuf-compiler`, `protobuf-devel`, `perl`, `make`, `git` |
| `protoc` | Needed by every `virt` crate (`pci_core` pulls in `tdisp_proto`), and `mesh_rpc` also needs the well-known types from `protobuf-devel`. `.cargo/config.toml` points `PROTOC` at `.packages/`, which `cargo xflowey restore-packages` fills; set `PROTOC=/usr/bin/protoc` to use the distribution's 3.19.6 instead |
| OpenSSL | The system one: `OPENSSL_NO_VENDOR=1`, as upstream's distribution build does (`flowey/flowey_lib_hvlite/src/_jobs/check_distro_build.rs`) |
| Target | `x86_64-unknown-linux-gnu` (glibc 2.42 on Azure Linux 4) |

hv's build image (`docker/Dockerfile`) has `protobuf-compiler`, `protobuf-devel`, and OpenVMM's
toolchain, with `PROTOC` and `OPENSSL_NO_VENDOR` set as above. `cargo xtask rpms` builds the
`openvmm-hv` RPM there. It installs `/usr/bin/openvmm`, which `hvctl` starts, and mu_msvm's UEFI
firmware as `/usr/share/openvmm/MSVM.fd`, the path that UEFI children's manifests name. OpenVMM
builds with its default features and `virt_hv`: under hv, the root has no `/dev/kvm` or
`/dev/mshv`, so the other backends' probes just fail. `cargo xtask openvmm` builds only the binary,
the same way (`docker/README.md`). Both check first that the submodule is at the pinned commit.

The spike built in a container of `mcr.microsoft.com/azurelinux/core:4-2026113001` with rustup,
named volumes for `CARGO_HOME`, `RUSTUP_HOME`, and the target directory, and `-j 8`. A cold
build of `openvmm` took about six minutes:

```sh
export PROTOC=/usr/bin/protoc OPENSSL_NO_VENDOR=1
cargo +1.97.1 build -j 8 --target x86_64-unknown-linux-gnu -p virt_hv
cargo +1.97.1 build -j 8 --target x86_64-unknown-linux-gnu -p openvmm \
  --no-default-features --features virt_hv,virt_kvm
```

## 4. Threads, dispatch, and kicks

**OpenVMM's threading model:**
- Each VP has its own OS thread, `vp-<index>` (`openvmm/openvmm_core/src/worker/dispatch.rs`). The
  thread calls `BindProcessor::bind`, then runs `Processor::run_vp` under `block_on_vp`, a
  single-threaded executor (`vmm_core/src/partition_unit/vp_set.rs`).
- `run_vp` is async, but it blocks the thread while the VP runs. Port I/O and MMIO exits are
  handled inline on the VP thread through `CpuIo`, and a device may make the VP await.
- `block_on_vp` wraps the task's waker in a `VpWaker`: waking it calls
  `Partition::request_yield(vp)` and then wakes the executor. Every wakeup of a VP's task
  (an interrupt, a timer, a stop or state request) therefore also kicks the VP.
- The thread may move between physical CPUs between dispatches. hv's VMCS migration
  (PLAN §4.4) covers this, and hv's run-owner state machine rejects a second concurrent dispatch.

**The kick contract.** `request_yield(vp)` may be called from any thread at any time. Afterwards,
the VP's current dispatch must end soon, and if the VP isn't dispatching, its next dispatch must
return without running the guest. `virt_hv` uses `virt_kvm`'s protocol (`vm/kvm/src/lib.rs`):

1. The kicker first sets the state that the VP loop checks (the yield flag, the APIC's IRR), then
   sends `SIGRTMIN` to the VP thread (unless it is the VP thread).
2. The signal handler runs on the VP thread, in user space, and reads a thread-local dispatch
   state:
   - not dispatching: it records the kick, and the next dispatch sets `immediate_exit` itself
     before it calls hvdrv;
   - run page published (step 3) but hvdrv not entered yet: it sets `immediate_exit`, and hvdrv
     returns `-EINTR` without `DispatchVp`;
   - inside hvdrv: the handler can't run until the thread returns to user space. The pending
     signal ends the dispatch instead (hvdrv returns `-EINTR`), and the `immediate_exit` that
     the handler then sets is cleared before the next dispatch.
3. The VP thread clears `immediate_exit` before it publishes the run page to the handler. A kick
   lost to that clear is still seen through the state set in step 1.

`virt_mshv` has no `immediate_exit`, so it can lose a kick that arrives just before
`MSHV_RUN_VP`. hv's run page must have the flag.

```mermaid
sequenceDiagram
    participant D as Device thread
    participant V as VP thread
    participant K as hvdrv
    participant H as hv
    D->>D: set IRR or yield flag
    D->>V: SIGRTMIN
    alt VP thread is inside hvdrv
        opt the child is running
            Note over K,H: the signal's IPI forces a child exit
            H-->>K: interrupted
        end
        K-->>V: -EINTR, since a signal is pending
        V->>V: handler sets immediate_exit, cleared before the next dispatch
    else run page published, hvdrv not entered yet
        V->>V: handler sets immediate_exit
        V->>K: dispatch
        K-->>V: -EINTR without DispatchVp
    else VP thread is not dispatching
        V->>V: handler records the kick
        V->>K: dispatch with immediate_exit set
        K-->>V: -EINTR without DispatchVp
    end
    V->>V: scan the APIC, inject, dispatch again
```

**What hvdrv must do** (the run loop of PLAN §4.4):
- With preemption and interrupts disabled, right before `DispatchVp`: return `-EINTR` if
  `immediate_exit` is set or a signal is pending, and reschedule if `need_resched` is set.
- A signal that arrives while the child runs makes Linux send a reschedule IPI to that CPU. The
  IPI is a physical interrupt, so the child exits, and hvdrv sees the signal once it re-enables
  interrupts.
- Return `-EINTR`, never `-ERESTARTSYS`, so that `SA_RESTART` doesn't restart the dispatch.
- After an "interrupted" return, which carries nothing for the VMM (a physical interrupt, or one of
  hv's bounds on a dispatch; `docs/abi.md`, "Calls"), loop without returning to user space.

hv itself doesn't read `immediate_exit` and needs no kick hypercall. `DispatchVp` returns either
an exit for the VMM (with the exit message in the run page) or "interrupted", for hvdrv.

## 5. Interrupts, HLT, and VP startup

In stage A (PLAN §4.6), the local APIC is OpenVMM's user-mode one (`vmm_core/virt_support_apic`),
as in `virt_whp`'s user-mode APIC mode. hv keeps no APIC state for children: it injects the
events that the VMM selects.

**Cross-thread interrupt assertion** needs no hypercall:
- Devices raise interrupts through `Partition::request_msi`, `IoApicRouting::assert_irq` (IOAPIC
  routes), and `X86Partition::pulse_lint` (LINT0 for the PIC's ExtINT, LINT1 for NMIs). The synic
  raises SINTs, and guest IPIs come from ICR writes, which reach the sender's VP thread.
- `LocalApicSet::request_interrupt` sets the target's IRR bits with atomics and, on the first
  pending transition, calls `wake(vp)`. `virt_hv`'s `wake` sets the VP's scan flag and wakes the
  VP's task, whose `VpWaker` kicks the VP (§4).
- Before each dispatch, the VP thread scans its APIC (`LocalApic::scan`, which also runs the APIC
  timer against `VmTimeAccess`) and gets INIT, SIPI, NMI, ExtINT, or a fixed vector to deliver.

**Injection:**
- The VMM decides whether the VP can take the event from the register page, without a
  hypercall. For an interrupt: `RFLAGS.IF`, the STI and MOV SS interrupt shadow, a pending
  interruption, a pending event, and CR8 against the vector's priority class. For an NMI: NMI
  blocking, the interrupt shadow, a pending interruption, and a pending event, as `virt_whp`'s
  `inject_nmi` checks.
- If it can, the VMM puts the event in the run page and then acknowledges it in the APIC (IRR to
  ISR): one event per dispatch. If it can't, it sets `request_interrupt_window`, with the waiting
  interrupt's priority class (0 for ExtINT), or `request_nmi_window`, and hv exits with an
  interruption-deliverable message once the VP can take the event (§7).
- A fixed interrupt, such as the synthetic timer's tick, that only `RFLAGS.IF` or the interrupt
  shadow holds back goes in the run page too, rather than wait for the window's exit, and the APIC
  acknowledges it (nanvix/openvmm#193, with tests in nanvix/openvmm#200). hv holds it and injects it
  once the VP can take it, without an exit. The VMM posts only while nothing is in service, CR8 is
  below the vector's class, no interrupt is posted yet, and the VP isn't halted. In stage A, hv holds
  a fixed interrupt back while CR8 is at or above its class, which the guest may have raised since
  the post (#2701). So the VMM forgets the post at an exit with `IF = 1`, no shadow, and CR8 below the
  class (nanvix/openvmm#204), or once the guest's EOI ends it, and at INIT or a restore. A posted
  interrupt keeps an `STI; HLT` from halting the VP if CR8 is below its class.
- hv says which events it holds, in the held events' registers (§6). The VMM writes zeros to them
  at INIT and at a restore, so that the VP takes no event from before. A save gives the events back
  to the APIC: an interrupt is requested there again (ISR to IRR), and an NMI is pending again. The
  PIC's interrupt has no place in the saved state, so a save fails while hv holds one. It also fails
  while hv has an event for the VP's very next entry (the pending interruption, exception, or debug
  exception). At a HLT, the VMM reads the registers, if it gave hv an event since they last read as
  zero, and dispatches the VP again if it can take one (nanvix/openvmm#213).
- hv takes the event when the dispatch starts and zeroes the field, making the event pending as
  `AssertInterrupt` would, so the VMM can write the next one once the dispatch returns. hv
  re-checks the event against the live guest state before it injects it, because VM entry fails
  otherwise: an external interrupt needs `RFLAGS.IF = 1` and no STI or MOV SS blocking, and an
  NMI needs no STI or MOV SS blocking (a processor may require the former) and, with virtual
  NMIs, no NMI blocking (SDM 325462-092US, Vol. 3C §29.3.1.4 and §29.3.1.5). If the event isn't
  deliverable, hv keeps it pending, opens the window, and injects it when the window opens,
  without an exit. In stage A, an interrupt also waits, without a window, until CR8 is below its
  class. hv also re-injects, on its own, an event whose delivery an exit interrupted
  (IDT-vectoring information), and reports it as the register page's pending interruption.
- The TPR doesn't mask ExtINT. The VMM asks the PIC for the vector
  (`CpuIo::acknowledge_pic_interrupt`) only when the VP can take it. In stage A, hv takes the
  injection for a fixed interrupt, so a vector that CR8 would hold back goes in as the pending
  interruption instead (nanvix/openvmm#204), once the VMM has checked what
  [the ABI](abi.md#the-run-page) lists.
- EOIs reach the user-mode APIC as xAPIC MMIO or x2APIC MSR exits, and it forwards level-triggered
  EOIs to the IOAPIC (`CpuIo::handle_eoi`). hv needs no EOI-exit bitmap in stage A.
- The APIC page at `0xFEE00000` is unmapped in the child, so its accesses arrive as memory
  intercepts, which the instruction emulator hands to the APIC. hv forwards `IA32_APIC_BASE` and
  the x2APIC MSRs (`0x800`–`0x8FF`). The APIC reads and writes the TPR as CR8: from the register
  page, and through `SetVpRegisters`.
- The user-mode APIC has no TSC-deadline mode, so `virt_hv` hides the feature in CPUID.
- The user-mode APIC's timer counts at 200 MHz, so where the root's CPUID leaf 15h gives the core
  crystal clock's rate, `virt_hv` gives the child a leaf 15h with a 200 MHz crystal and a ratio
  that keeps hv's TSC rate, and zeros where the root's gives the ratio alone. Linux takes that
  crystal as its APIC timer's rate. Stage B has the same rate and the same leaf (below).

**HLT wakeup:**
- hv completes HLT (it advances RIP and clears STI blocking) and exits with a halt message. The
  VMM marks the VP halted and doesn't dispatch it: `run_vp` stays pending until the APIC has work
  or a timer (APIC or synic) expires, and the wakeup from §4 makes it poll again.
- The VMM runs the VP on instead if hv delivers an event at its next entry: one that hv holds
  (above), or a debug exception, such as the single step over the HLT (nanvix/openvmm#211).
- `VpWaker` also signals the parked thread, so the first dispatch after a wakeup returns
  `-EINTR` once. That spurious round trip is the price of reusing `vmm_core`'s waker, as with
  `virt_kvm`.
- The VMM owns the halted and wait-for-SIPI states, so it reports them in `Activity::mp_state`
  when the VP state is saved, as `virt_whp` does.

**INIT and SIPI** arrive as APIC work too. On INIT, the VMM resets the VP with
`virt::vp::x86_init` (registers through `SetVpRegisters`) and keeps the VP undispatched in
wait-for-SIPI. On SIPI, it sets CS to the start-up page (base `vector << 12`) and RIP to 0 in the
register page, and dispatches the VP in real mode. hv needs unrestricted guest for this, but no
wait-for-SIPI activity state for children. APs start in wait-for-SIPI.

**Stage B** (`vlapic-hv`) moves the APIC into hv. Device threads then assert interrupts with a
hypercall from any thread, hv delivers them (posted interrupts, or an IPI to the CPU that runs
the VP), halted VPs wait in hvdrv instead of the VMM, the APIC exits stop, and the APIC state
moves into `GetVpState`. hv applies INIT and SIPI itself, and holds a VP that waits for a SIPI. But
it creates every VP active, so `virt_hv` puts each AP in startup suspend during setup
(nanvix/openvmm#202): otherwise the APs would run from their reset vectors at once (#2692).
hv's APIC timer counts at the partition's `APIC_FREQUENCY` in its one-shot and periodic modes, so
`virt_hv` sets that to the user-mode APIC's 200 MHz before it creates the first VP
(nanvix/openvmm#217). `virt_hv` picks the stage with a partition creation flag.

## 6. Hypercalls

These are the root-only calls that `virt_hv` needs, through `libhv` and hvdrv (PLAN §4.8 lists
the v0 set). Inputs and outputs are semantic; `hv-abi-v0` defines the call codes, the status
codes, and the input and output layouts.

**Calling convention** (owner decision, 2026-12-01): hvdrv issues `VMCALL` in the TLFS style, or
`VMMCALL` on AMD's and Hygon's processors, where `VMCALL` raises #UD (`docs/abi.md`); this
document's `VMCALL` means either.
- RCX holds the control word: the call code in bits 15:0, the fast flag in bit 16, the rep count
  in bits 43:32, and the rep start index in bits 59:48.
- RDX and R8 hold the GPAs of the input and output pages, or a fast call's input data.
- RAX returns the status and the number of reps completed.
- A rep call (marked "rep" below) processes a list of elements and is time-bounded. When its time
  is up, hv returns to the root without advancing RIP and with the rep start index in RCX updated.
  Pending interrupts then reach the root, which executes the same `VMCALL` again, and the call
  resumes where it stopped. hvdrv sees a single call.
- Only the conventions come from the TLFS: call codes and semantics are hv's own (§2).

**Discovery** needs no call: the root reads hv's CPUID leaves `4000_0000h` to `4000_0005h`
(`docs/abi.md`, "Discovery"). They give the ABI version, the features (stage B's APIC, its timer's
frequency, the held events' registers, and the latched INIT and SIPI's register), the call classes,
the most VPs a partition can have, the width of a child's guest-physical addresses, and the TSC
frequency, which `Hypervisor::new_partition` and reference time (§9) use.

**Partitions:**

| Call | Inputs | Outputs | Used by |
|---|---|---|---|
| `GetSupportedCpuid` | (leaf, subleaf) queries, at most 256 | one result per query: what hv can virtualize for a child, EAX–EDX | `Hypervisor::new_partition` |
| `CreatePartition` | flags (zero; stage B adds the APIC choice, §5) | partition ID | `Hypervisor::new_partition` |
| `SetPartitionProperty`, `GetPartitionProperty` | partition, property (`TSC_OFFSET`, or stage B's `APIC_FREQUENCY`), and the value to set | the value, for the get | `ProtoPartition::build`, reference time (§9) |
| `SetVpCpuid` | partition, VP index, CPUID entries, at most 127 | none | `ProtoPartition::build` |
| `FinalizePartition` | partition | none | `ProtoPartition::build` |
| `DeletePartition` | an empty partition: no mapped guest pages and no VPs | none | dropping the partition, last |

- `GetSupportedCpuid` plays the role of `KVM_GET_SUPPORTED_CPUID`. hv leaves out VMX, PT, LBR,
  the PMU, and every feature whose state it doesn't switch (PLAN §4.4).
- CPUID is set per VP because leaf 1 (EBX bits 31:24) and leaves 0Bh and 1Fh (EDX) carry the VP's
  APIC ID; `virt_kvm` patches those fields per VP in user mode, and `virt_hv` does the same.
- `SetVpCpuid` fails on a feature that `GetSupportedCpuid` didn't report, so the policy can't
  expose state that hv doesn't isolate. The hypervisor leaves, `4000_0000h`–`4FFF_FFFFh`, are the
  exception: for a child they belong to the VMM, which puts the HV#1 leaves there (§9). hv's own
  discovery leaves are visible to the root only.
- `FinalizePartition` freezes the properties, the CPUID policy, and the VP set. `DispatchVp`
  fails before it.
- `DeletePartition` deletes only an empty partition, so every call does bounded work and hv has
  no "deleting" state (owner decision, 2026-12-02). hvdrv tears a child down first:
  `UnmapGpaPages` over its pinned ranges, which returns after the acked shootdown, `DeleteVp` for
  each VP, then `DeletePartition`, and then `WithdrawMemory` for the pool frames that the child's
  metadata freed.
- Calls that need hv metadata pages fail with an out-of-memory status. hvdrv then deposits pages
  and retries from the first rep that didn't complete, so deposits and withdrawals stay invisible
  to OpenVMM.

**Guest memory:**

| Call | Inputs | Outputs | Used by |
|---|---|---|---|
| `MapGpaPages` | partition, start GPA, access (read, write, execute), the large-page flag, and one root page frame per rep: without the flag, the frame that the rep's 4 KiB GPA maps to; with it, the first of 512 contiguous frames, 2 MiB-aligned, that the rep's 2 MiB GPA range maps to | none | `PartitionMemoryMap::map_range` |
| `UnmapGpaPages` | partition, start GPA, the large-page flag, and the rep count: without the flag, each rep unmaps one 4 KiB page; with it, each rep clears one aligned 2 MiB range, however it was mapped, and skips it if nothing is mapped there | none | `PartitionMemoryMap::unmap_range` |

With the large-page flag, both calls count reps in 2 MiB pages, and the start GPA (and, for a
map, each rep's root frame) must be 2 MiB-aligned: a misaligned large page fails with
`INVALID_PARAMETER` (#471).

- `map_range` passes a VMM virtual range. hvdrv pins it (`pin_user_pages` with `FOLL_LONGTERM`)
  and passes the frames, and hv checks that each one is root-owned RAM (PLAN §4.5). A mapping
  that overlaps an existing one fails. Where the pinned memory is 2 MiB contiguous and the GPA
  2 MiB-aligned, hvdrv uses large-page entries (owner decision, 2026-12-02); elsewhere, 4 KiB ones.
- `UnmapGpaPages` returns only after the acked TLB shootdown (T4); hvdrv unpins afterwards.
  OpenVMM's `unmap_range` may cover zero, one, or many earlier mappings, each wholly inside the
  range, and must not fail. So `UnmapGpaPages` skips pages that aren't mapped, and hv must not
  need memory to unmap. With the large-page flag, each unmap rep clears one aligned 2 MiB range,
  whether a large mapping, 4 KiB mappings, or a mix covers it, so every rep, and every point
  where a time-bounded call continues, falls on a 2 MiB boundary. hvdrv unmaps every 2 MiB-aligned
  2 MiB part of the range with the flag, and only the unaligned ends 4 KiB at a time. A large
  mapping lies inside one earlier `MapGpaPages` range, which `unmap_range` covers wholly, so those
  4 KiB reps never reach one, and hv never splits a large mapping; a 4 KiB rep that did would fail
  with `INVALID_PARAMETER` (#471).
- OpenVMM changes access rights by unmapping and mapping again (RAM that the chipset makes read-only, such as the
  i440BX's PAM ranges), so it needs no `ProtectGpaPages`. OpenVMM's ROMs are device
  memory, which `virt_hv` refuses, so they never reach this path.

**VPs:**

| Call | Inputs | Outputs | Used by |
|---|---|---|---|
| `CreateVp` | partition, VP index, the frames of the VP's run page | none | `ProtoPartition::build` |
| `DeleteVp` | partition, VP index | none | dropping the partition |
| `DispatchVp` | partition, VP index (fast call from hvdrv, on the current CPU) | exit for the VMM, or interrupted | `Processor::run_vp` |
| `GetVpRegisters` | partition, VP index, a count of register names (at most 256) | 128-bit values | `AccessVpState`, INIT |
| `SetVpRegisters` | partition, VP index, a count of names and values (at most 127) | none | `AccessVpState`, INIT, the TPR; in stage B, `ProtoPartition::build` for `InitialApicId` and `ApicBase` |
| `GetVpState` | partition, VP index, state type, buffer | the state | `AccessVpState::xsave`; `apic` in stage B |
| `SetVpState` | partition, VP index, state type, the state | none | `AccessVpState::set_xsave`; `set_apic` in stage B |
| `TranslateGva` | partition, VP index, GVA, checks (read, write, execute; privilege) | result code, GPA | optional (§10) |
| `AssertInterrupt` | partition, VP index, a fixed vector (16 to 255) or an NMI | none | stage B, from any thread, which also needs an MSI's or IOAPIC route's destination, delivery, and trigger mode; stage A injects through the run page (§7) |

- The run page (§7) is two root pages that hvdrv pins and the VMM maps. It stays registered until
  `DeleteVp`.
- Register names use the TLFS numbering (`HV_REGISTER_NAME`), so `virt`'s `HvRegisterState`
  conversions (`vmm_core/virt/src/x86/vp.rs`) work unchanged, as in `virt_mshv`.
- `Get/SetVpRegisters` aren't rep calls: one page holds all of their names or values.
  `SetVpRegisters` checks each value on its own (reserved bits and the CPUID policy) and sets all
  of the registers or none. The VM-entry checks that tie registers together, such as STI blocking
  against `RFLAGS.IF`, wait for `DispatchVp`, which fails without entering the VP if they don't
  hold: `virt`'s `restore_all` sets `Registers` before `Activity`, so the state can be
  inconsistent between two calls.
- hv's VP state is authoritative, and the register page is a cache of it, whose dirty bits mark
  the VMM's changes (§7 says how each VP call treats them).
- State types: `XSAVE` (1), the compacted format of the features that the VP's CPUID enables,
  sized from CPUID leaf 0Dh as `virt` computes it (`XsaveCapabilities::compact_len`); `APIC` (2),
  in stage B (§10).

**Register names** that `virt`'s state elements use:

| State element | Registers |
|---|---|
| `Registers` | RAX–R15, RIP, RFLAGS, CR0, CR2, CR3, CR4, CR8, EFER, CS, DS, ES, FS, GS, SS, TR, LDTR, GDTR, IDTR |
| `Activity` | pending interruption, interrupt state, pending event; `virt_hv` fills in the internal activity state (`mp_state`) itself, because the VMM owns the halted and wait-for-SIPI states (§5) |
| `DebugRegisters` | DR0–DR3, DR6, DR7 |
| `Xcr0`, `Xss`, `Pat`, `Tsc`, `TscAux` | XFEM (XCR0), IA32_XSS, PAT, TSC, TSC_AUX; `TscDeadline` isn't present, because `virt_hv` hides TSC-deadline mode (§5) |
| `Mtrrs` | the default type, the 11 fixed-range MTRRs, and 8 variable base and mask pairs |
| `VirtualMsrs` | KERNEL_GS_BASE, SYSENTER_CS/ESP/EIP, STAR, LSTAR, CSTAR, SFMASK |
| `Cet`, `CetSs` | S_CET; SSP and the interrupt SSP table address |
| Stage B | the APIC base |

In stage A, two registers of hv's own (`HELD_EVENTS0` and `HELD_EVENTS1`, feature bit 1) hold the
events that hv keeps for the VP. `virt_hv` uses them for its APIC and for a HLT (§5). In stage B,
another one (`LATCHED_INIT_SIPI`, feature bit 3) holds the INIT and the SIPI that wait for the VP's
next dispatch. `virt_hv` saves and restores it with `Activity` (§10).

hv-side VP state that has neither a register name nor a state type stays internal (VMCS-only
fields, the run-owner state). OpenVMM doesn't use `LogRead`, `Stats`, `QueryGpaPages`, or
`ProtectGpaPages`.

## 7. The run page

Each VP has a run page: two root pages that hvdrv pins and registers with `CreateVp`, and that the
VMM maps from the VP's file descriptor. hv accesses them through its mapping of root memory. The
run page is untrusted input: when a call that takes a field starts (a dispatch, or a call that sets
VP state), hv copies the field into its own memory exactly once and validates it there, and it
writes its outputs when the call or the dispatch ends.

As the owner decided (§2), the exit message and the register page use the TLFS layouts, so
`virt_hv` decodes them with `hvdef`'s types, as `virt_mshv` does. `hv-abi` defines the same
layouts itself, without dependencies (PLAN §4.8).

**Page 0, control:**

| Field | Written by | Read by | Meaning |
|---|---|---|---|
| Exit message (256 bytes) | hv, when it exits to the VMM | VMM | The TLFS `HV_MESSAGE` layout: a 16-byte header and a 240-byte payload (§8) |
| Injection (8 bytes) | VMM; hv zeroes it when it takes the event, as the dispatch starts | hv | An external interrupt (vector 16 to 255) or an NMI, in the TLFS pending-interruption format (`HvX64PendingInterruptionRegister`: pending, type `HV_X64_PENDING_INTERRUPT` or `HV_X64_PENDING_NMI`, vector), as `virt_whp` injects ExtINT; hv takes it as `AssertInterrupt` would (§5) |
| `immediate_exit` (1 byte) | VMM, at any time (the kick signal handler) | hvdrv | Return `-EINTR` instead of dispatching (§4) |
| Interrupt-window request (1 byte) | VMM | hv | 0 or 1. 1: exit with an interruption-deliverable message once the VP can take an external interrupt of the class in the interrupt priority |
| NMI-window request (1 byte) | VMM | hv | The same for NMIs |
| Interrupt priority (1 byte) | VMM | hv | The waiting interrupt's priority class, its vector's high 4 bits, as the TLFS deliverability notification's `InterruptPriority`: the window opens once `RFLAGS.IF = 1`, with no interrupt shadow, no pending interruption or event, and CR8 below the class. An event that hv holds back for CR8 doesn't count. Class 0 skips the CR8 check: ExtINT, which the TPR doesn't mask. hv watches CR8 writes for this |

The rest of the page is reserved: the VMM leaves it zero, and hv doesn't read it. A window request
above 1, a class above 15, or a malformed injection fails `DispatchVp` with `INVALID_PARAMETER`.
Exceptions that the instruction emulator raises (`#GP`, `#UD`, `#PF` with its address) go through
`SetVpRegisters` with `PendingEvent0` only, because ABI v0 has no pending event 1: an exception
event fits in the first register (the vector, the error code, and the `#PF` address as its
parameter), and `virt_mshv`'s `inject_pending_event` writes zero to `PendingEvent1` for it. So the
injection field only carries interrupts and NMIs.

**Page 1, registers:** the TLFS `HV_X64_REGISTER_PAGE` layout (`HvX64RegisterPage` in
`vm/hv1/hvdef/src/lib.rs`), which `virt_mshv` already consumes.

| Fields | hv writes on every exit | The VMM may change |
|---|---|---|
| Version, valid flag | yes | no |
| RAX–R15 in architectural order | yes | yes, with the general-purpose dirty bit |
| RIP | yes | yes, with the instruction-pointer dirty bit |
| RFLAGS | yes | yes, with the flags dirty bit |
| XMM0–XMM5 | yes | yes, with the XMM dirty bit |
| ES, CS, SS, DS, FS, GS | yes | yes, with the segments dirty bit |
| CR0, CR3, CR4, CR8, EFER, DR7 | yes | no: use `SetVpRegisters` |
| Pending interruption, interrupt state, emulation hints | yes | no |

- The dirty fields are values that the VMM set but hv hasn't taken yet:
  - the reads (`GetVpRegisters`, `GetVpState`, `TranslateGva`) see them in place of hv's copy,
    without validating them or clearing their bits;
  - `SetVpRegisters`, `SetVpState`, and `DispatchVp` set them too, before the call's own values,
    which win. They validate them as `SetVpRegisters` would, and clear the bits on success;
  - a reserved dirty bit fails every one of these calls with `INVALID_PARAMETER`.
- hv rewrites the page at every exit and whenever a call changes the VP's state, so a later dirty
  bit can't bring back a value that a call replaced: after INIT's `SetVpRegisters`, the segments
  that SIPI dirties sit next to the reset ones.
- The page has no pending-event field. The VMM sets pending events only through `SetVpRegisters`
  (the emulator's exceptions, above), and hv delivers them at the next entry, so the VMM knows
  whether one is pending from what it set since the last dispatch.
- The page holds what the VMM needs to complete most exits without a hypercall: the instruction
  emulator's general registers and segments, the paging state for its GVA walks (§10), the
  injection readiness inputs (§5), and the registers of the hypercall ABI, including XMM0–XMM5 for
  fast hypercalls. An instruction that uses XMM6–XMM15 reaches them through `Get/SetVpRegisters`,
  as `virt_mshv`'s emulator support does, and so do the exceptions that the emulator raises (page 0,
  above).
- Only the VP's thread touches the run page, and only between dispatches, except for
  `immediate_exit`.

## 8. Exit messages

**Handled in hv** (PLAN §4.6), never forwarded:
- CPUID (from the VP's CPUID policy), XSETBV, CR accesses, and the MSRs that hv owns;
- external interrupts, the preemption timer, and the interrupt windows that hv opens for its own
  (re-)injections;
- VMX instructions, and MONITOR and MWAIT, whose exits hv forces on for every child and which
  the child's CPUID hides: hv injects `#UD`;
- `#AC` and `#DB`, which hv always intercepts, whatever the VMM configures, and reflects into the
  child. Without the intercept, a child that makes delivering one of them raise it again hangs
  the CPU in a loop with no exit (CVE-2015-5307, CVE-2015-8104); KVM intercepts both for the
  same reason.

**Forwarded to the VMM** as TLFS messages. Every intercept message starts with the TLFS intercept
header: the VP index, the instruction length and CR8, the access type, the execution state (CPL,
`CR0.PE`, `CR0.AM`, `EFER.LMA`, an interrupted event delivery, the interrupt shadow), CS, RIP,
and RFLAGS. The invalid-VP-state message is the exception: it has no intercept header.

| Exit | Message type | Payload | VMM action | Completion through the register page |
|---|---|---|---|---|
| Port I/O | `X64IoPortIntercept` (`8001_0000h`) | port, access size, string and REP flags, RAX, DS, ES, RCX, RSI, RDI, and no instruction bytes yet (the count is 0) | `emulate_io`, or the instruction emulator for string forms; then `CpuIo::read_io` or `write_io` | RAX for `IN`, and RIP past the instruction once it completes; for string forms, the emulator's register updates, which leave RIP on an unfinished `REP` |
| MMIO, or under SVM an address that the processor refuses, whatever the VMM mapped there | `UnmappedGpa` (`8000_0000h`), or `GpaIntercept` (`8000_0001h`) when the access right is missing | access type (read, write, execute), the GVA with its `gva_valid` and `gva_gpa_valid` flags, GPA, and no instruction bytes yet (the count is 0), so the emulator fetches the instruction at RIP | `virt_support_x86emu::emulate::emulate`, which calls `CpuIo::read_mmio` or `write_mmio`, or the APIC | the registers that the instruction changes |
| MSR | `MsrIntercept` (`8001_0001h`) | MSR number, RDX, RAX | the user-mode APIC, `hv1_emulator`, or `#GP` | RAX and RDX for `RDMSR`, and RIP past the instruction, unless the access raises `#GP`, which leaves RIP on it |
| VMCALL | `HypercallIntercept` (`8000_0050h`) | RAX, RBX, RCX, RDX, R8, RSI, RDI, XMM0–XMM5 | the `hv1_hypercall` dispatcher (§9) | the dispatcher's register updates: the result and outputs, and RIP past `VMCALL` unless the call is to run again |
| HLT | `X64Halt` (`8001_0007h`) | none | §5 | none: hv completed HLT |
| Interrupt or NMI window | `X64InterruptionDeliverable` (`8001_0008h`) | whether an interrupt or an NMI can be delivered | §5 | none |
| Triple fault | `UnrecoverableException` (`8000_0021h`) | none | `VpHaltReason::TripleFault`: OpenVMM resets or stops the VM | none |
| Invalid VP state | `InvalidVpRegisterValue` (`8000_0020h`) | `HvInvalidVpRegisterMessage`: the VP index and a reserved 32-bit field (8 bytes) | a fatal error | none |

- For I/O, MSR, and VMCALL intercepts, RIP and the instruction length identify the instruction,
  and the VMM moves RIP past it only when the instruction completes: not when it raises a fault,
  not when a `REP` string operation stops early, and not when a hypercall is to run again.
- A completed instruction also ends the STI or MOV SS interrupt shadow that it ran in: when the
  RIP dirty bit is set, hv clears both blocking bits before the next entry, so in `sti; out; cli`
  a pending interrupt arrives before `cli`. Without the RIP dirty bit, hv keeps them.
- For memory intercepts, hv is to fetch the instruction bytes with its verified guest page-table
  walker. It doesn't yet, so the count is 0 and the emulator fetches the instruction at RIP itself,
  as it does when a fetch stops early. The message carries the GVA and GPA, and their flags follow
  the VMX exit qualification: `gva_valid` when the guest-linear address is valid (bit 7), and
  `gva_gpa_valid` when the access was to that address's translation (bit 8) rather than to a
  paging-structure entry during the walk. Only with both does the emulator seed its translation
  cache from them and skip its own walk, as `virt_mshv`'s `initial_gva_translation` does.
- An intercept caused by event delivery (the interruption-pending execution-state bit) can't be
  emulated; OpenVMM treats it as a fatal error.
- Debug exits for OpenVMM's debugger (`Processor::set_debug_state`) aren't in v0: `virt_hv`
  reports the debugger as unsupported.

## 9. The HV#1 interface

In stage A the VMM emulates the Hyper-V interface, as `virt_whp` does when it doesn't offload it:

- hv forwards every VMCALL from a child and the synthetic MSRs (`4000_0000h` and up) to the VMM.
  hv's own calls (§6) use the same TLFS convention, but only the root makes them.
  `hv1_emulator` (`vm/hv1/hv1_emulator`) implements the guest OS ID, the hypercall page, the VP
  index, the reference counter, the reference TSC page, the TSC frequency MSR, the VP assist page
  (with lazy EOI), and the SynIC MSRs and synthetic timers. The hypercall page it writes contains a
  `VMCALL` stub, which is why hv must forward VMCALL. The stub is `VMMCALL` for a child whose CPUID
  names AMD or Hygon as its vendor, and `virt_hv` gives each child the root's vendor.
- `hv1_hypercall` dispatches the hypercalls the VMM implements: `HvPostMessage` and
  `HvSignalEvent` for VMBus, plus `HvGetVpIndexFromApicId` and `HvRetargetDeviceInterrupt`. Its
  `X64RegisterIo` implements the calling convention over the register page: the control in RCX,
  the input and output GPAs in RDX and R8, fast calls in RDX, R8, and XMM0–XMM5, the 32-bit
  forms when `EFER.LMA` is clear, and RIP past `VMCALL`. Input and output pages go through
  `GuestMemory`. The header's CPL lets the VMM refuse calls from user mode, as the TLFS requires.
- The VMM builds the HV#1 CPUID leaves (`hv1_emulator::cpuid::make_hv_cpuid_leaves`) and pushes
  them with the rest of the child's CPUID (§6). It advertises only what it emulates.
- SynIC: VMBus posts messages through `virt::synic::Synic::post_message` into per-VP message
  queues. The VP thread writes them into the guest's SIMP slots (through `GuestMemory`) and raises
  the SINT through the user-mode APIC (`LocalApicSet::synic_interrupt`); EOM is an MSR write.
  In v0, `virt_hv` offers no monitor pages (`Synic::monitor_support` is `None`), so `vmbus_server`
  turns monitored notifications off for every channel, and guests signal the host with
  `HvSignalEvent`.
- Reference time: a valid reference TSC page needs guest time that follows the guest TSC, which is
  the host TSC plus a per-partition offset. In hv-abi, that offset is the partition's `TSC_OFFSET`
  property, which the VMM may set with `SetPartitionProperty` during setup and read with
  `GetPartitionProperty`; the `Tsc` state element is the guest TSC's value (the TLFS TSC
  register), not the offset. Writing any VP's TSC register also sets the partition's offset, at
  any time, as in Hyper-V (owner decision, 2026-12-02): all VPs share it, so `virt_hv` reads the
  offset again after every `Tsc` write or restore. With the offset and the TSC frequency (hv's
  CPUID leaf `4000_0005h`, §6), `virt_hv` derives reference time from `RDTSC` in user mode, and
  `hv1_emulator` publishes a TSC-backed page. Without it, guests fall back to the reference
  counter MSR, which exits on every read.

In M7 (`hyperv-enlightenments`), forwarding comes first, and the VMM doesn't recommend the flush and
IPI hypercalls, so guests use IPIs (owner decision, 2026-12-03). Then hv adds verified fast paths,
each one opted into per partition at setup: the VP index, the reference TSC page, the APIC MSRs,
synthetic timers, the SynIC, the VP assist page, and the flush and IPI hypercalls. Their state then
moves into `GetVpState`, as in `virt_mshv` ([enlightenments](architecture/enlightenments.md)).
`virt_hv` opts a child with `--hv` into the hypercall page, the remote flush, the VP index, and
reference time wherever hv has them, and recommends the flush hypercalls only there. It opts every
child, with `--hv` or without, into the MTRRs, fast path 5, wherever hv has it
([OpenVMM](architecture/openvmm.md#the-hyper-v-interface)).

## 10. Guest memory, GVA translation, and APIC state

**Guest memory.** OpenVMM's `GuestMemory` (`vm/vmcore/guestmem`) reaches child RAM through the
VMM's own mappings: the pages that hvdrv pins and hv maps (PLAN §4.5), except for a read-only
range that hv maps from a snapshot copy (below). Devices, the loader, and the emulator access
guest RAM without hv. So that both views stay coherent, hv maps child RAM
write-back in the EPT, with the child's PAT in effect (IPAT clear), as `docs/abi.md` and
`docs/architecture/virtualization-interface.md` specify. A child that maps RAM uncacheable or
write-combining then aliases the VMM's write-back mapping, which stays coherent only on CPUs with
self-snoop (CPUID.01H:EDX.SS, bit 27). So `ept-manager` must check self-snoop: on a CPU without
it, hv sets IPAT, as both documents say and KVM does by default, and every access is write-back.
RAM is mapped before the guest runs, so `virt_hv` reports no memory-fault resolution, and the
pages stay lockable for the overlay pages of `hv1_emulator`. MMIO is any GPA that isn't mapped;
the chipset's read-only RAM is mapped read-only. `virt_hv` has hv map a
read-only range in place, which works when hvdrv can pin it for reading alone and no other mapping
holds its frames; if that map fails, for any reason, it maps a snapshot copy instead, while
`GuestMemory` keeps reading the source. So that the two agree, the VMM leaves a read-only range's
source unchanged while it's mapped. OpenVMM's ROMs are device memory, which `virt_hv` refuses.

**GVA translation.** The instruction emulator translates GVAs through
`EmulatorSupport::translate_gva` (`vmm_core/virt_support_x86emu/src/emulate.rs`).
- For non-nested guests, `virt_mshv` and `virt_whp` implement it in user mode with
  `emulate_translate_gva`: a page-table walk over `GuestMemory`, with CR0, CR3, CR4, EFER, RFLAGS,
  and SS from the register page, that also sets the accessed and dirty bits. `virt_hv` does the
  same, so emulation needs no hypercall. `virt_kvm` doesn't walk: KVM emulates the MMIO
  instruction in the kernel and hands OpenVMM a decoded `KVM_EXIT_MMIO`.
- When the memory intercept says that its GPA is the GVA's translation (`gva_gpa_valid`, §8), the
  GVA and GPA seed the emulator's translation cache, so most emulations don't walk at all.
- `TranslateGva` stays in ABI v0 for the debugger and as a differential-testing oracle for hv's
  verified walker (`guest-pt-walker`). In v0 it only reads (owner decision, 2026-12-02): bit 4 of
  its TLFS control flags (`set_page_table_bits` in `hvdef`'s `TranslateGvaControlFlagsX64`), which
  would set the accessed and dirty bits, is reserved, so it isn't one of the checks in §6, and a
  call with it set fails with `INVALID_PARAMETER`. So it can't replace the user-mode walk, which
  sets those bits as the emulated access would, but it shows where the two disagree.

**APIC state transfer.**
- Stage A: the VMM owns the APIC. `AccessVpState::apic` and `set_apic` save and restore the
  user-mode APIC (`virt::x86::vp::Apic`: the APIC base, the 64 registers, the auto-EOI bits),
  and the VMM also holds NMI pending, halted, and wait-for-SIPI. hv holds no APIC state, only the
  events that the VMM gave it, which a save gives back to the APIC (§5). The registers include the
  timer's current count, from which the timer counts on after a restore (nanvix/openvmm#206).
  Before a save, the VP takes the INIT, the SIPI, and the NMI that wait in its APIC, and a restored
  VP 0 asks the PIC for its interrupt, which the state doesn't hold (nanvix/openvmm#209).
- Stage B: hv owns the APIC. `GetVpState` and `SetVpState` with the `APIC` type (2) transfer the
  xAPIC register page format (64 registers at a 16-byte stride, `vp::ApicRegisters::as_page`),
  which is also the VMX virtual-APIC page layout, plus the NMI-pending state. The APIC base is a
  register, and it's restored first because it selects the APIC mode, as in `virt_mshv`. The
  timer's current count is what's left of it when hv gives the state, and a restore goes on from
  there, at the same `APIC_FREQUENCY`. The INIT and the SIPI that wait for the VP are in a register
  of their own, and go last: a write of the activity or of the `APIC` state clears them, so
  `virt_hv` puts them back after each (nanvix/openvmm#214). `virt`'s `Activity` carries them. The
  backends for KVM, WHP, and MSHV refuse to restore a state that has either.

## 11. Summary for hv-abi-v0

What OpenVMM needs from hv:
1. Exit messages and a register page in the TLFS layouts, and TLFS register names for
   `Get/SetVpRegisters` (owner decision, §2).
2. A two-page run page per VP, with `immediate_exit`, interrupt and NMI injection, and window
   requests.
3. A dispatch in hvdrv that returns `-EINTR` on `immediate_exit` or a pending signal, and loops
   when hv returns with nothing for the VMM: after a physical interrupt, or at one of hv's bounds.
4. Per-VP CPUID, limited to `GetSupportedCpuid`, with the hypervisor leaves owned by the VMM for
   children.
5. Unmapping that never fails for whole mappings and returns after the acked shootdown.
6. Injection that hv validates at entry, re-injection of interrupted events by hv, and windows
   on request.
7. In stage A, forwarding of APIC MMIO, `IA32_APIC_BASE`, the x2APIC MSRs, the synthetic MSRs,
   VMCALL, and HLT; in stage B, hv's vLAPIC and `AssertInterrupt`.
8. The TSC frequency (leaf `4000_0005h`) and the partition's TSC offset (`TSC_OFFSET`), for
   reference time.

The calling convention is fixed as well (owner decision, §6): the TLFS control word, with
time-bounded rep calls that continue when the root executes the same `VMCALL` again.

Costs to expect in stage A: an IPI takes an MSR exit on the sender and a kick to the target; a
wakeup from HLT costs one cancelled dispatch; every exit copies about 400 bytes of registers into
the register page. `vlapic-hv` and the M7 fast paths remove the first two.
