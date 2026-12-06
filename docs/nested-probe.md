# Nested VMX probe (M0 hard gate)

Results of `nested-vmx-probe` (docs/PLAN.md §7.4, §7.5, §9.4). The question: do nested VT-x and VT-d
under QEMU/WHPX give hv (L1) and its partitions (L2) what M2 needs, and what must M2 work around?
The probe is throwaway reference code on the branch
[`probe/nested-vmx`](https://github.com/nanvix/hv/tree/probe/nested-vmx), commit
[`58a9c8a`](https://github.com/nanvix/hv/commit/58a9c8ac7cec06a6e9af9aacfbd6cb174373bbf1), in
`tests/probes/vmx-probe`. It's a UEFI app that runs every check on every CPU through EFI MP Services
before ExitBootServices, and logs raw values to COM1. Its AMD counterpart, nested SVM under QEMU TCG for
hosted CI, is [nested-svm-probe.md](nested-svm-probe.md).

## Decision: go for M2

Everything hv needs to virtualize the root and run children either works under nesting or has a
fallback that the plan already sketches. The bare-metal Linux KVM runner of §7.5 isn't needed.
The owner confirmed the decision on 2026-12-01. Required fallbacks for nested (QEMU/WHPX) runs:

1. **QEMU 11.2.** QEMU 11.1.0 can't boot OVMF while CPUID shows VMX (finding 1). `-cpu host,-vmx`
   works around this but clears CPUID.1:ECX.VMX. Use the 11.2 build that
   [#138](https://github.com/nanvix/hv/pull/138) pins for M2's VMX work. With 11.1.0, hv's VMX
   discovery would need a dev-only override that accepts a readable IA32_VMX_BASIC when the CPUID
   bit is clear.
2. **No VMX preemption timer.** Pin-based control bit 6 can't be set. Bound guest time with the
   LAPIC timer and external-interrupt exits. Stage-B vLAPIC timers (§4.6) need a path that doesn't
   use the preemption timer.
3. **No wait-for-SIPI, and INIT doesn't exit.** IA32_VMX_MISC[8] is 0, VM entry with activity state 3
   fails, and an INIT IPI to a CPU that runs L2 is dropped without a VM exit. hv must park APs in
   hv, intercept the root's ICR writes, and emulate INIT/SIPI itself, re-INIT included. The owner
   made that the design on every platform: INIT and SIPI for the root's CPUs are hv's own signals,
   and hv never uses the wait-for-SIPI state. Only the x2APIC ICR (MSR 0x830) is intercepted: hv
   switches every LAPIC to x2APIC mode before it starts the root and presents the x2APIC as locked,
   so the root can't go back to xAPIC mode, and hv traps no xAPIC MMIO
   ([root partition](architecture/root-partition.md#the-lapic-contract)). The owner decided both on
   2026-12-01, and the probe shows that L2's x2APIC MSR accesses pass through under nesting.
4. **HLT, MWAIT, and MONITOR exiting are forced on.** Every root HLT exits. Hide MONITOR/MWAIT from
   the root's CPUID under nesting. IA32_VMX_MISC[6] enumerates the HLT activity state, but WHPX fails
   every VM entry in it (exit 33, invalid guest state, qualification 0), as root-smoke found with
   real-mode guests whose IF was 0 and 1. So under nesting, hv-vmx offers no HLT activity state
   (`Caps::halt_state`), hv resumes a halted vCPU as active, past its HLT, and the guest retries the
   HLT.
5. **No APIC virtualization.** These are all missing: virtualize APIC accesses, APIC-register
   virtualization, virtual-interrupt delivery, virtualize x2APIC mode, and posted interrupts. Also
   missing: VMCS shadowing, PML, VMFUNC, EPT-#VE, PAUSE-loop exiting, the monitor trap flag, and
   WBINVD exiting. TPR shadow and PAUSE exiting are available. The stage-B vLAPIC and the
   performance work need non-APICv paths, and WBINVD can't be intercepted.
6. **An L1 triple fault hangs QEMU.** 11.1.0 and 11.2 both pause the VM with "WHPX: Unexpected VP
   exit code 4", even with `-no-reboot`. hv's panic path must reset the platform explicitly (port
   0xcf9) or write `isa-debug-exit`, and xtask must keep its timeouts.
7. **Smaller constraints:**
   - there are no CR3-target values;
   - EPT paging structures must be write-back (UC isn't offered);
   - size XSAVE areas from CPUID.(0xD,0).ECX, because 11.1.0 reports a static EBX (§4.4);
   - reload the GDTR and IDTR limits after VM exits, which return them as 0xffff. This is
     architectural, and it broke the probe's AP runs until fixed;
   - QEMU's VT-d has a single fault-recording register (CAP.NFR = 0), and it drops new faults
     while that record is pending, so hv's fault handler sees one fault at a time;
   - QEMU's VT-d reports version 1.0, with read and write draining on request (CAP.DRD and DWD),
     and needs no write-buffer flushing (CAP.RWBF = 0). hv refuses to start unless VT-d drains and
     RWBF = 0 (owner decision). Settled: hv accepts a unit older than version 2 that drains on
     request, and always requests the drain, so QEMU's unit passes
     ([boot](architecture/boot.md#vt-d-first)). The hardware model behind the check
     ([#123](https://github.com/nanvix/hv/pull/123)), which assumed version 2 or later (where VT-d
     always drains), gains the drain hints in [#251](https://github.com/nanvix/hv/pull/251);
   - there's no interrupt remapping under WHPX, which has no split irqchip, so the runs use
     `intremap=off`;
   - VT-d reports that its page walks don't snoop the CPU caches (ECAP.C = 0), so hv must flush its
     root, context, and second-level table writes from the CPU caches before VT-d uses them.

   The raw VT-d registers are [below](#raw-vt-d-registers).
8. **No child on the BSP while the root uses the 8259 PIC.** With `noapic`, the root's legacy
   interrupts reach the BSP, which is vCPU 0 under QEMU, from the 8259 as ExtINT. QEMU injects those
   into vCPU 0 itself: after an interrupt-window exit it sets the VP's pending event
   (`WHvRegisterPendingEvent`, ExtINT). If the injection lands while vCPU 0 runs a child, an L2 with
   RFLAGS.IF = 0 and external-interrupt exiting, Hyper-V takes the child's exit and then fails the
   VP: QEMU pauses the VM with "WHPX: Unexpected VP exit code 5"
   (`WHvRunVpExitReasonInvalidVpRegisterValue`), with vCPU 0 at hv's VM-exit entry.
   - While vCPU 0 runs the root's vCPU instead, the root takes the injected ExtINT as it would on
     bare metal, so runs without children never see the failure. hvdrv's run-loop stress test
     ([#673](https://github.com/nanvix/hv/pull/673)) with DispatchVp
     ([#774](https://github.com/nanvix/hv/pull/774)) on 4 vCPUs failed within seconds. It passed for
     120 s with no children on vCPU 0, or with the root's PIC-routed serial console quiet.
   - Nested runs that run children boot the root with its I/O APIC in use: `kernel-hv` from its
     `.hv1` release on ([#695](https://github.com/nanvix/hv/pull/695),
     [#697](https://github.com/nanvix/hv/pull/697)), without `noapic`. There, QEMU hands the root's
     interrupts to Hyper-V's in-kernel APIC (`WHvRequestInterrupt`) instead of writing the VP's
     pending event. With such a root on 4 vCPUs, the same stress test passed for 120 s without CPU
     hotplug and for 600 s with it (6.06M dispatches), with no exit code 5. A quiet console on a
     `noapic` root makes the failure rare but doesn't remove it.
   - Bare metal is unaffected: there, an ExtINT during a child's run is an ordinary
     external-interrupt exit, and it stays pending for the root.
9. **An interrupt for a vCPU that runs the root waits for the vCPU's next exit.** hv runs the root
   without external-interrupt exiting (docs/PLAN.md §4.3: the root takes its interrupts directly).
   Under WHPX, an interrupt for a vCPU that is running the root reaches the root only when the vCPU
   next passes through hv. A busy root vCPU, or one in an exit-free loop such as `idle=poll`'s, can
   then miss its IPIs and its own LAPIC timer for tens of seconds. Linux reports soft lockups in
   `smp_call_function_many_cond` on the CPUs that wait for its IPIs, and an RCU stall ("timer
   wakeup didn't happen ... cpu=N") for its timer. With the default HLT idle loop it's rare, since
   every HLT exits.
   - hv's mitigation, under a hypervisor other than KVM, is PAUSE exiting for the root. Linux's busy loops
     spin on PAUSE (`cpu_relax()`): `idle=poll`'s loop, the csd waits, and spinlocks. So each spin
     passes through hv, and the vCPU's held interrupts arrive on the way back. WHPX offers no
     PAUSE-loop exiting (fallback 5), which would exit only on long spins, so every PAUSE exits. With
     `idle=poll`, root-azurelinux passed 15 of 15 runs with it, with no soft lockups or RCU stalls.
     Without it, all 8 runs stalled, for tens of seconds or for good, and 5 failed (2026-12-03). A
     kick of each forwarded IPI's target ([#834](https://github.com/nanvix/hv/pull/834)) made no
     measurable difference: all 5 runs with only the kick stalled. Linux skips the IPI to a CPU that
     polls for work, and no kick reaches a vCPU's own timer.
   - Under KVM (CPUID 4000_0000H's "KVMKVMKVM"), which delivers an interrupt for a running vCPU at
     once, hv leaves the root's PAUSE exiting off (orchestrator, 2026-12-06). There each PAUSE exit
     costs a world switch whose VMCS accesses all trap, about 1.5 ms on the KVM lane's runners, and
     a busy root spends much of its time in them. The lane's trial, root-azurelinux with `idle=poll`
     and 90 s of module loads and cache drops for their IPIs, checked the change: none of 20 runs on
     two Intel runners logged a soft lockup, an RCU stall, or a csd report (2026-12-06). A
     hypervisor that hv doesn't know keeps the exits.
   - A root vCPU in a loop with neither PAUSE nor an exit, such as a compute-bound user process,
     still gets its interrupts only at its next exit.
   - Bare metal is unaffected. The full fix would be external-interrupt exiting, with hv injecting
     each vector, under a hypervisor. That would change the root's interrupt model, so it's out of
     scope unless WHPX root runs become unreliable: more than 1 failing root-azurelinux run in 10
     (orchestrator, 2026-12-02).

## Setup

| | |
|---|---|
| Host | Windows 11 with Hyper-V on an Intel Alder Lake (hybrid) laptop; WHP reports `NestedVirtSupport=1` |
| QEMU 11.1.0 | `qemu-w64-setup-20260811.exe`, `v11.1.0-12130-ge470268ff4` |
| QEMU 11.2 | `qemu-w64-setup-20261201.exe`, version 11.1.90 (`v11.2.0-rc0-12131-gc96bb3027c-dirty`); see finding 2 |
| Firmware | the edk2 OVMF that ships with each QEMU build |
| Machine | q35, 4 vCPUs, 2 GiB, `intel-iommu`, and QEMU's `edu` device as the DMA source |

```powershell
qemu-system-x86_64.exe -accel whpx -machine q35 -cpu host -smp 4 -m 2G `
  -drive if=pflash,format=raw,readonly=on,file=<qemu>\share\edk2-x86_64-code.fd `
  -drive if=pflash,format=raw,file=<run>\ovmf-vars.fd `
  -device intel-iommu,intremap=off -device edu,dma_mask=0xffffffffffffffff `
  -drive if=none,id=esp,format=raw,readonly=on,file=fat:<run>\esp `
  -device nvme,serial=hvesp,drive=esp -nic none -serial file:<run>\serial.log `
  -device isa-debug-exit,iobase=0xf4,iosize=0x04 -display none -no-reboot
```

- `ovmf-vars.fd` is a per-run copy of `edk2-i386-vars.fd`, and `-device intel-iommu` comes before
  the PCI devices.
- **`-cpu host`**: `host` and `max` behave the same, so use `host`. On 11.1.0, use `host,-vmx`.
- Leave `kernel-irqchip` at its default. With `kernel-irqchip=off`, QEMU doesn't enable nesting and
  IA32_VMX_BASIC raises #GP. `ssd=off` changes nothing the probe can see.
- `edu` is only for the DMA checks; its `dma_mask` lets it reach all of RAM. `-nic none` keeps
  firmware network DMA out of the VT-d checks.
- To rerun: `tests/probes/vmx-probe/run.ps1 -QemuDir <the 11.2 install> [-Mode all|reset-…]`. The
  script defaults to the 11.1.0 install with `-Cpu host`, which hangs in OVMF (finding 1), so pass
  `-Cpu 'host,-vmx'` on 11.1.0 (quoted: unquoted, PowerShell passes `host -vmx`).

## Results

Results are the same on all four vCPUs and on both QEMU builds, unless the table says otherwise.

| # | Item | Result | Evidence |
|---|---|---|---|
| – | Nested support | PASS | VMX MSRs read back on every CPU; IA32_FEATURE_CONTROL = 0x5 (locked, VMX outside SMX) |
| 1 | VMXON | PASS | on every CPU, after applying the CR0/CR4 fixed bits |
| 2 | VM entry with EPT and unrestricted guest | PASS | A 64-bit L2 with EPT and VPID takes CPUID, HLT, and VMCALL exits. So does a real-mode L2 (CR0 = 0x30) running from a page below 1 MiB. EPT-violation exits report the GPA and the qualification |
| 3 | INVEPT, INVVPID | PASS | Every advertised type succeeds: INVEPT single and all; INVVPID individual-address, single, all, and single-retaining-globals. L2 can read stale data until the invalidation (seen after the EPT remap and the first guest-PTE change) and always reads fresh data after it |
| 4 | External-interrupt and NMI exits | PASS | A LAPIC-timer interrupt while L2 runs exits with the vector (ack-on-exit) or stays pending for L1's IDT (no ack). NMIs exit, both an L2 self-NMI and an NMI IPI from another CPU. Interrupt-window exits work, and an injected external interrupt and NMI both reach L2 |
| 5 | VMX preemption timer | FAIL | not offered: pin-based bit 6 is never allowed |
| 6 | Wait-for-SIPI | FAIL | IA32_VMX_MISC[8] = 0, and entry with activity state 3 fails (exit 33, invalid guest state). An INIT IPI to a CPU in L2 causes no exit, and the CPU keeps running after VMXOFF, so the INIT was dropped |
| 7 | MSR and I/O bitmaps | PASS | Exactly the intercepted MSRs exit (low and high ranges, reads and writes); MSRs outside the bitmap ranges always exit. Ports in bitmaps A and B exit. COM1 passed through to L2 prints, then exits once hidden |
| 8 | `intel-iommu` | PASS | DMAR is present: one DRHD at 0xfed90000 with explicit device scopes, no INCLUDE_PCI_ALL. The VT-d 1.0 registers read back ([raw values](#raw-vt-d-registers)). Stretch goal: with an empty root table, an `edu` DMA is blocked and logs fault reason 1 with source ID 00:02.0. Through a 4-level second-level table the DMA lands on the remapped page, and an unmapped IOVA faults with reason 5 |
| 9 | Guest reset | PASS, caveats | An L2 triple fault gives L1 exit 2. A platform reset (0xcf9 from L1 or L2, or 0xfe to port 0x64) ends QEMU with code 0 under `-no-reboot`. Without it, 11.1.0 hangs on the reboot, and 11.2 reboots with all 4 CPUs. An L1 triple fault pauses the VM on both |
| 10 | L2 on ≥ 2 vCPUs | PASS | The BSP and 3 APs meet at a barrier inside L2 and update a shared counter (non-blocking StartupAllAPs) |
| + | VMCS migration | PASS | VMCLEAR on the BSP mid-run, then VMPTRLD and VMLAUNCH on an AP: L2 continues with its registers and stack |
| + | L2 use of the L1 LAPIC | PASS | Through the identity EPT and the MSR bitmap: xAPIC MMIO reads and ICR writes (a self-IPI gives an external-interrupt exit), and the x2APIC MSRs 0x802 and 0x830 |
| + | CPUID.(0xD,0).EBX follows XCR0 | 11.2 only | 576 for both XCR0 = 0x3 and 0x7 on 11.1.0; 576, then 832, on 11.2 |

## Findings

1. **QEMU 11.1.0 can't boot OVMF while CPUID shows VMX.**
   - QEMU publishes the fw_cfg file `etc/msr_feature_control` (value 0x5), and OVMF's PlatformPei
     writes it to IA32_FEATURE_CONTROL on every CPU.
   - Hyper-V raises #GP because the MSR is already locked, and PEI hangs.
   - Upstream fixed this in `32452bac6d` (2026-08-12), which is in 11.2.
   - On 11.1.0, only `-cpu host,-vmx` boots, and nested VMX still works with the CPUID bit hidden.
2. **The 20261201 installer is incomplete.**
   - `SDL2.dll` is sdl2-compat, but `SDL3.dll` isn't included, so QEMU exits with 0xC0000142.
   - `libspice-server-1.dll` imports `libssl-3-x64.dll` and `libcrypto-3-x64.dll`, which aren't
     shipped.
   - The firmware descriptors name `share\edk2-i386-vars.fd`, which is missing.

   The probe ran this build with those four files copied from the 11.1.0 install. dev-env-setup
   pins it the same way, as version 11.1.90 under `%LOCALAPPDATA%\hv\tools\qemu\`
   ([#138](https://github.com/nanvix/hv/pull/138)), and the probe gives the same results there.
   Move to a complete installer once one is published.
3. **Hyper-V supplies the VMX capabilities**, so they're identical on both QEMU builds.
   - Nesting needs QEMU's in-kernel APIC; QEMU's CPU model only controls the CPUID bit.
   - L1 also sees Hyper-V's enlightenment leaves ("Microsoft Hv", up to leaf 0x4000000A), including
     enlightened VMCS version 1, the optional speedup in §7.5.
   - Unknown MSRs read as 0 instead of raising #GP (QEMU's `ignore-unknown-msr`).
4. **The hybrid topology is hidden.** CPUID.7.0:EDX[15] and leaf 0x1A read 0, so under QEMU all
   vCPUs look the same. P-core/E-core normalization (§3.3) can only be tested on bare metal.

## Raw VMX capability MSRs

The values are identical on all CPUs and on both builds. "Allowed 1" lists the controls that may
be set; "required" lists the bits beyond the architectural default-1 bits that must be set.

| MSR | Value | Notes |
|---|---|---|
| 0x03a IA32_FEATURE_CONTROL | `0x0000000000000005` | locked, VMXON outside SMX |
| 0x480 IA32_VMX_BASIC | `0x01d8100000000001` | revision 1, 4 KiB VMCS, WB, INS/OUTS exit information, TRUE controls |
| 0x481 IA32_VMX_PINBASED_CTLS | `0x0000003f00000016` | allowed 1: external-interrupt exiting, NMI exiting, virtual NMIs |
| 0x482 IA32_VMX_PROCBASED_CTLS | `0xf7f9fffe2401e5f2` | |
| 0x483 IA32_VMX_EXIT_CTLS | `0x103fffff00036fff` | |
| 0x484 IA32_VMX_ENTRY_CTLS | `0x0010f3ff000011ff` | |
| 0x485 IA32_VMX_MISC | `0x0000000000000060` | EFER.LMA stored on exit; HLT activity state only; 0 CR3 targets |
| 0x486 IA32_VMX_CR0_FIXED0 | `0x0000000080000021` | PE, NE, PG |
| 0x487 IA32_VMX_CR0_FIXED1 | `0x00000000ffffffff` | |
| 0x488 IA32_VMX_CR4_FIXED0 | `0x0000000000002000` | VMXE |
| 0x489 IA32_VMX_CR4_FIXED1 | `0x0000000000b72fff` | no LA57, SMXE, or PKE |
| 0x48a IA32_VMX_VMCS_ENUM | `0x000000000000002a` | highest index 0x15 |
| 0x48b IA32_VMX_PROCBASED_CTLS2 | `0x065018ae00000000` | allowed 1: EPT, descriptor-table exiting, RDTSCP, VPID, unrestricted guest, RDRAND exiting, INVPCID, XSAVES, MBEC, TSC scaling, user wait/pause |
| 0x48c IA32_VMX_EPT_VPID_CAP | `0x00000f0106f34041` | execute-only, 4-level, WB, 2 MiB and 1 GiB pages, A/D bits, advanced exit info, INVEPT single and all, INVVPID with all four types |
| 0x48d IA32_VMX_TRUE_PINBASED_CTLS | `0x0000003f00000016` | |
| 0x48e IA32_VMX_TRUE_PROCBASED_CTLS | `0xf7f9fffe240065f2` | required: HLT, MWAIT, and MONITOR exiting; allowed 1: everything but MTF and tertiary controls |
| 0x48f IA32_VMX_TRUE_EXIT_CTLS | `0x103fffff00036ffb` | allowed 1: save debug controls, host address-space size, load PERF_GLOBAL_CTRL, acknowledge interrupt on exit, save/load PAT and EFER, load CET |
| 0x490 IA32_VMX_TRUE_ENTRY_CTLS | `0x0010f3ff000011fb` | allowed 1: load debug controls, IA-32e mode guest, load PERF_GLOBAL_CTRL, PAT, EFER, and CET |
| 0x491 IA32_VMX_VMFUNC | `0x0000000000000000` | |
| 0x492 IA32_VMX_PROCBASED_CTLS3 | #GP | no tertiary controls |
| 0x493 IA32_VMX_EXIT_CTLS2 | `0x0000000000000000` | |

## Raw VT-d registers

The registers of the single DRHD, at 0xfed90000, before the DMA checks. They're identical on both
builds.

| Register | Value | Notes |
|---|---|---|
| 0x000 VER | `0x00000010` | version 1.0 |
| 0x008 CAP | `0x80d2008c222f0606` | 16-bit domain IDs (ND = 6); no write-buffer flushing (RWBF = 0) and no caching mode (CM = 0); 3- and 4-level tables (SAGAW = 0x6); MGAW 48 bits; one fault-recording register (NFR = 0), at 0x220 (FRO); 2 MiB and 1 GiB pages; page-selective invalidation (PSI), with MAMV = 18; read and write draining (DRD, DWD) |
| 0x010 ECAP | `0x0000000000000f42` | page walks don't snoop the CPU caches (C = 0); queued invalidation (QI); pass-through (PT); no device TLBs, interrupt remapping, extended interrupt mode, or snoop control; IOTLB registers at 0xf0 (IRO) |
| 0x01c GSTS, 0x034 FSTS | `0x00000000`, `0x00000000` | translation off, no fault pending |

While the blocked-DMA check's fault is recorded, QEMU drops the device's next fault ("New fault
is not recorded due to compression of faults").

## Appendix: raw CPUID (VMX-relevant leaves)

Values from the 11.2 build with `-cpu host`. With `host,-vmx` on 11.1.0, leaf 1 ECX bit 5 (VMX) is
clear, and leaf 0x4000_0003 reads EBX = `00008000`, EDX = `000e4130`. Leaf 0x4000_0002 (the host
hypervisor build) and the brand-string leaves are left out. Leaves 0x6, 0x14, 0x16, and 0x1A read 0.

| Leaf.sub | EAX | EBX | ECX | EDX | Notes |
|---|---|---|---|---|---|
| 0x0 | `0000001c` | `756e6547` | `6c65746e` | `49656e69` | GenuineIntel, max leaf 0x1c |
| 0x1 | `000906a3` | `00040800` | `f7fa3223` | `1f8bfbff` | VMX, x2APIC, hypervisor |
| 0x7.0 | `00000002` | `219c27ab` | `184007a4` | `ac104410` | no hybrid bit (EDX[15]) |
| 0x7.1 | `00000810` | `00000000` | `00000000` | `00000000` | |
| 0x7.2 | `00000000` | `00000000` | `00000000` | `00000001` | |
| 0xb.0 | `00000000` | `00000001` | `00000100` | `00000000` | SMT level: 1 thread |
| 0xb.1 | `00000002` | `00000004` | `00000201` | `00000000` | core level: 4 vCPUs |
| 0xd.0 | `00000007` | `00000240` | `00000340` | `00000000` | XCR0 x87/SSE/AVX; EBX tracks XCR0 on 11.2 |
| 0xd.1 | `0000000f` | `00000240` | `00001800` | `00000000` | XSAVES; IA32_XSS CET_U/CET_S |
| 0xd.2 | `00000100` | `00000240` | `00000000` | `00000000` | AVX state |
| 0xd.b | `00000010` | `00000000` | `00000000` | `00000000` | CET_U state |
| 0xd.c | `00000018` | `00000000` | `00000000` | `00000000` | CET_S state |
| 0x4000_0000 | `4000000a` | `7263694d` | `666f736f` | `76482074` | "Microsoft Hv" |
| 0x4000_0001 | `31237648` | `00000000` | `00000000` | `00000000` | "Hv#1" |
| 0x4000_0003 | `00000e7f` | `00088000` | `00000002` | `000ec130` | partition privileges and features |
| 0x4000_0004 | `00020624` | `00000000` | `0000002e` | `00000000` | recommendations |
| 0x4000_0005 | `00000400` | `00000800` | `00000e88` | `00000000` | limits |
| 0x4000_0006 | `0000000f` | `00000000` | `00000000` | `00000000` | hardware features in use |
| 0x4000_000a | `000e0101` | `00000001` | `00000000` | `00000000` | nested features: enlightened VMCS 1.0 |
| 0x8000_0001 | `000906a3` | `00000000` | `00000121` | `2c100800` | |
| 0x8000_0008 | `00003028` | `00000000` | `00000000` | `00000000` | 40 physical, 48 linear address bits |