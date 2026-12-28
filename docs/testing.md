# Testing

How hv is tested: the test layers, the QEMU scenarios, fixtures, and fuzzing. It follows PLAN.md §8. The
architecture of the build and test system (the nesting levels, the scenario framework, and CI) is on the
[build and test](architecture/build-and-test.md) page.

## Test layers

| Layer | What it covers | Where it runs |
|---|---|---|
| Verification | Every verified crate passes Verus within its rlimit budget, and the trusted base doesn't grow without review | CI, every PR; locally with `cargo xtask verify` |
| Unit and property tests | The pure-logic crates, on the host | CI, every PR; locally with `cargo xtask test` |
| Fuzzing | ACPI parsing, ABI decoding, the guest page-table walker, and hypercall input handling; later the guest-visible surfaces | Nightly in CI (`fuzz.yml`), and locally with `cargo xtask fuzz` |
| Differential tests | The guest page-table walker against a reference model; Hyper-V fast paths in hv against the forwarded path | With the unit tests |
| Root test payloads | Bare-metal payloads booted as the root instead of Linux, in the style of kvm-unit-tests | QEMU scenarios |
| QEMU scenarios | End-to-end behavior under QEMU | On a development host under WHPX, with `cargo xtask qemu <name>`: those that need VT-x on an Intel development host, and the SVM scenarios under nested SVM on an AMD host without VT-x; the scenarios that don't need VT-x also run in CI under TCG |
| Stress tests | The `hvdrv` run loop under interrupt storms, reschedule IPIs, signals, and CPU hotplug; map and unmap while VP threads migrate | QEMU scenarios |
| Bare metal | Bring-up on the bare-metal test machine ([bare-metal.md](bare-metal.md)) | Manually, with the owner's approval. Deferred to v2 (owner, 2026-12-18): every physical check is unverified until then, tracked by an issue labeled `deferred: v2` (#2053) |

Every QEMU result names where hv ran, nested under QEMU/WHPX, under KVM on CI's KVM lane, or under TCG; none stands
in for a physical check.

`cargo xtask lint` runs clippy, `verusfmt --check`, and, when everything is in scope, actionlint on the workflows.
`cargo xtask trust-report` lists every `external_body`, `assume_specification`, `#[verifier::external]` item, and
external type specification, plus any `assume` or `admit`, to compare against [TRUSTED.md](TRUSTED.md).

## QEMU scenarios

Each scenario is defined in `tests/scenarios/<name>.toml`: the QEMU arguments, the serial markers to expect, a
timeout, and the expected exit code. `cargo xtask qemu <name>` builds the ESP image, attaches the root disk, runs
QEMU (with WHPX, or with TCG for a scenario that doesn't need VT-x), captures both serial ports (hv on COM1, the
root on COM2), and maps the result to pass or fail. A test ends a run by writing a value to the `isa-debug-exit`
port, and QEMU exits with `(value << 1) | 1`. Hooks that make hv itself fail on purpose, such as an invalid-opcode
fault or a page fault in hv, are cargo features that scenarios enable and normal builds leave off.

CI runs the scenarios that don't need VT-x on hosted runners under TCG, starting with `boot-smoke`; KVM there hangs
OVMF too often to rely on (`docs/ci.md`). TCG also runs SVM with nested paging, so M8's SVM scenarios, starting with
`svm-probe`, run in CI too. The scenarios that need VT-x run under WHPX on an Intel development host, because
there's no self-hosted runner: a PR that affects one runs it there and reports the result under "How verified", or
says that the run is still owed.

**SVM on TCG.** Unlike VT-x, TCG emulates AMD's SVM with nested paging (`-cpu max,+svm,+npt`, beside the flags below),
so hosted runners run the SVM backend's scenarios (M8). Its probe passed on CI's QEMU
([nested-svm-probe.md](nested-svm-probe.md)). TCG doesn't save the next RIP and has no decode assists, flush by ASID,
or vNMI; as the owner decided, the backend does without them everywhere, so its scenarios run there. TCG's `max` model
is AMD's, with SVM and nested paging even without the flags, so hv, which picks its backend by the CPU's vendor, takes
SVM in every TCG scenario: those with a placeholder kernel, such as `boot-smoke`, build the root's NPT and then run no
root. Its CPUID lists none of the fixes against speculation that hv looks for, so xtask has it list them
([scenarios](../tests/scenarios/README.md)): TCG never speculates, so nothing is missing. TCG also flushes its TLB on
every VMRUN, so a missing TLB invalidation shows only on AMD hardware: a manual run on an AMD machine checks the
backend's TLB behavior, which is deferred to v2 and unverified until then (#2073). TCG has neither XSAVEC nor
XSAVES, without which hv runs no child through DispatchVp, so the SVM scenarios that do (`svm-root-payloads`,
`svm-root-dma-isolation`, `svm-child-payload`, `svm-child-linux`, `svm-child-linux-hv1`, and `svm-child-azurelinux`)
run under WHPX on an AMD host.

**Runs without the fixes against speculation.** hv refuses to start on a CPU that's known to lack a fix that it needs
([speculation mitigations](architecture/partitions-and-world-switch.md#speculation-mitigations)), and the hypervisor
below hv hides the fixes on most of the KVM lane's runners, and under WHPX on an AMD host. There, xtask sets the
development-only `unsafe_missing_microcode` in the scenario's hv.toml, and says so, and hv warns
([scenarios](../tests/scenarios/README.md)). Such a run shows nothing of the refusal, which two scenarios prove, in CI
under TCG: `missing-microcode` and `missing-microcode-cpu1`, where hv must refuse without the setting. The other runs
under TCG, and those whose CPU lists the fixes, on the lane's Xeon 6975P-C runners and under WHPX on an Intel host,
show that hv starts without it.

**Nested SVM under WHPX.** WHPX's nested SVM never completes the root's own write of its x2APIC's TPR (MSR 808h),
which Linux makes once as each CPU starts (`setup_local_APIC()`): the vCPU stays on the WRMSR, and no exit reaches
hv, not even for an NMI that QEMU's monitor sends. KVM's nested SVM completes it, as the KVM lane's AMD jobs showed.
So under another hypervisor but KVM, hv makes the root's TPR writes for it under SVM, on the same CPU
([root partition](architecture/root-partition.md#intercepts)), and a Linux root boots under SVM with hv's production
build there too (`svm-root-azurelinux`). The root's native TPR reads under WHPX return a TPR of WHPX's own, which
hv's writes don't reach; Linux reads its TPR only to write it. On bare metal the root writes its TPR natively.

**Wrong reads under nested WHPX.** In the nested WHPX setup, on an AMD host whose CPUs are saturated, the platform
below hv (QEMU's WHPX accelerator, Hyper-V's nested SVM, or the host; which one isn't established) can show hv a
page's contents as other bytes for a moment, zeros among them, and the right ones a moment later through the same
translation ([#2551](https://github.com/nanvix/hv/issues/2551)). It's a known failure of the test platform, and its
signature is a transient read: the same bytes, read twice a moment apart through the same, unchanged translation,
once wrong and once right. A stop shows it in one of two ways:
- hv stops with an unsupported root exit, `exit Unsupported { reason: <code> }` for an instruction exit, such as 124
  (an MSR exit) or 129 (VMMCALL), whose record (`the run gave up: the exit pipeline refused the exit; N bytes at RIP
  ...`) shows bytes that aren't the root's instruction there, or none, and whose next line, hv's fetch of the same
  bytes a moment later through the same walk and port (`the bytes at RIP a moment later: ... (they differ)`), gives
  the root's instruction, as #2551's probe showed. hv fetches them again only in 64-bit mode, and compares them only
  where the run fetched them for the exit; it logs the port's reason where the port refuses the second fetch. For
  each of the two fetches, it also logs RIP's guest-physical address, whether the translation denies the fetch, and
  the fetch's own reads, in order, page-table entries included (`the run's fetch: ...; its reads: ...` and `the
  re-read: ...`). So the log shows whether both went through the same translation, the same addresses and
  page-table words, and other words only at RIP, and a word that changed within one fetch shows as two words at one
  address;
- hv takes an exception at code that can't raise it, such as a #UD at a valid instruction or a page fault from
  executing zeros, and the bytes at RIP, which hv's report reads when it takes the exception and again a moment later
  through the same mapping, in a page that nothing writes, such as hv's read-only text, differ (`bytes at RIP a moment
  later: ... (they differ)`, with no second line on RIP's mapping; [#2570](https://github.com/nanvix/hv/issues/2570)).

Bytes that aren't the instruction, or an exception at valid code, aren't the signature on their own. A stop whose log
gives the fetch port's reason for refusing a read doesn't count as the platform's; nor does one whose bytes a write
could explain: the root may rewrite an instruction between its exit and the fetch
([stability](architecture/svm-events-and-paging.md#instruction-lengths-and-operands-without-next-rip)), as Linux's
`text_poke` does, and hv's other CPUs run until hv stops them, after the exception's first read. A regression in
hv's fetch would look the same too. Without a transient read, the stop is unclassified: it's run again on a quieter
host, and investigated as a possible bug in hv. With one, the run breaks the platform assumption that all of hv's
guarantees rest on, so hv's behavior in it isn't defined, and it counts as evidence neither way: it's the platform's,
and it's run again on a quieter host. #2551's loaded runs of `svm-child-azurelinux` caught it twice, both with other
agents' builds and Verus jobs beside the scenario's own. Once hv logged what the rule needs (#2578, #2585), 10 more
loaded runs on 2026-12-19, with the host's CPUs at 76 to 99%, below the earlier runs' steady 100%, had no stop at all.
Four earlier stops, from before those logs, stay unclassified but consistent with the platform; #2589 keeps them, and
classifies the next such stop if one recurs. #2590 seeks a reproducer without hv, for the layer below it, with the
probe that the `wrong-reads` scenario runs.

**QEMU's AMD IOMMU.** Since QEMU 10.2, `amd-iommu` translates an emulated device's DMA only with `dma-remap=on`, which
xtask sets, and only once software has invalidated the device's device table entry (INVALIDATE_DEVTAB_ENTRY), which an
INVALIDATE_IOMMU_ALL doesn't do there. `tests/probes/amdvi-devtab/repro.py` shows it without hv, over QEMU's qtest
protocol ([#2329](https://github.com/nanvix/hv/issues/2329)). Earlier QEMUs have no `dma-remap`, so every scenario
with an AMD IOMMU needs 10.2 or later. hv needs no such invalidation on hardware, where the INVALIDATE_IOMMU_ALL of its
bring-up covers every entry, so it sends one only with test-dma, for edu (`hooks::dma::remap`, hv-iommu's
`AmdVi::invalidate_entry`). The translation then needs a QEMU that walks hv's large pages. QEMU 10.2.0 to 10.2.3,
11.0.0, and 11.0.1 walk an entry that maps a 2 MiB page with Next Level 0, as hv's identity domain writes them, as a
4 KiB page, and one that maps a 1 GiB page as a 2 MiB page, so a DMA into the large page reaches its first 4 KiB or
2 MiB, without a fault, until QEMU commit 786550e2d3 (in 10.2.4, 11.0.2, and 11.1).
There, the dma case's first copy fails whenever the payloads' layout leaves its pages in a 2 MiB page that no earlier
deposit has split. So xtask refuses a scenario with an AMD IOMMU and test-dma on those QEMUs, among them Ubuntu
26.04's 10.2.1, which the KVM lane's Intel jobs run; its AMD jobs run 11.2 ([CI](ci.md#the-amd-jobs-qemu)). QEMU's
event log also differs from 48882's in ways that hv's log shows but that aren't hv's:
- its IO_PAGE_FAULT sets I (bit 51), so hv reports the request as an interrupt request, and it puts the access's
  read or write permission in bits 48 and 49, where 48882 has GN and NX;
- before 11.2 (commit 4adfb431c0), it builds the mask of an event's address field with a shift by 64, which C leaves
  undefined: Ubuntu 26.04's 10.2.1 writes every event's address as 0, so hv's lines there read
  `IO_PAGE_FAULT at 0x0`;
- it names the device by its devfn alone, which is its DeviceID only on bus 0;
- it sets EventOverflow only with EventIntEn, which hv leaves clear, so hv never reports an overflow there.

**Stale translations in map-stress.** When map-stress's payload reads a page's sentinel after the page's unmap (a
stale translation, T4), it probes the read before it fails: it flags the sentinel's round, so that hv-testvmm keeps
the page unmapped if that round still has it unmapped, rereads the page for about half a millisecond, after INVLPG
and after a CR3 reload, and reports the read. If the round still has the page, hv-testvmm then unmaps and maps back a
page of its own, in another of hv's tables, from the VP's thread, which stays on its CPU, so that hv flushes that CPU
for the unmap (INVEPT under VMX) before the VP runs again, and the payload reads the page once more. The driver
fails with the payload's verdict, which says only which of two things happened. A translation that outlived hv's
flush on the VP's CPU, whose read still finds the same sentinel, means that the flush didn't take there ("hv's EPT
invalidation glue", [TRUSTED.md](TRUSTED.md)), or that the processor or the hypervisor below kept the translation;
the verdict can't tell those apart. One that's gone after the flush outlived the page's unmap on that CPU, and was
dropped by then: by hv's flush, by the processor, which may drop a cached translation at any time, or, nested, by
the hypervisor below. It points to hv's shootdown at the page's unmap having missed that CPU, but doesn't show it.
The verdict is `unchecked` if the VMM doesn't answer reports, as an hv-testvmm older than the probe doesn't, or if
the round had mapped the page again by the report. On the KVM lane, stale reads come only on Xeon Platinum 8573C
runners, whose KVM runs under Hyper-V (each job's summary names the hypervisor below the runner): about one run in
30 there, none in 48 on Xeon 6973P-C runners, which run under Hyper-V too, and none in over 250 on runners whose KVM
runs under KVM, with the same hv ([#2317](https://github.com/nanvix/hv/issues/2317)). There, a trace of KVM's MMU
through a read that outlived hv's flush shows the stack below hv keeping the translation: hv's writes to an EPT
table that KVM had just started to shadow didn't fault into KVM for 78 ms, so KVM didn't resync its shadow at hv's
INVEPTs. A KVM selftest without hv, `tests/probes/kvm-stale-ept`, reproduces it on hosted runners, through
`kvm-ept-repro.yml` ([CI](ci.md#the-kvm-ept-reproducer)), for a report upstream (#2322). It builds among the KVM
selftests of a kernel tree from v7.0 on, whose nested-TDP library it uses: copied to
`tools/testing/selftests/kvm/x86/`, after `make headers`, by
`make -C tools/testing/selftests/kvm TEST_GEN_PROGS_x86=x86/nested_ept_stale_test`. Its L1 clears
an entry of an EPT table that KVM has just started to shadow and runs INVEPT, and its L2 still reads the page in
every round but each VM's first, or nearly, on all 8 jobs under Hyper-V, on Xeon Platinum 8573C and 8370C and Xeon
6973P-C runners, and in no round on the 8 jobs on 6975P-C runners, under KVM
(runs [50519059789](https://github.com/nanvix/hv/actions/runs/50519059789),
[50522183825](https://github.com/nanvix/hv/actions/runs/50522183825), and
[50523063564](https://github.com/nanvix/hv/actions/runs/50523063564)). The selftest points to KVM's remote TLB
flush on Hyper-V, which covers only the EPT root that each vCPU loaded last, L2's while the vCPU runs L2: the
table's write protection then doesn't reach L1's root, so L1's write to the table doesn't fault into KVM. With a
second vCPU parked in L1 (`-p`), whose root the flush then covers too, no round is stale.

The same stale translations show up as writes. hv-testvmm checks an unmapped page for writes before it puts the
page's contents back, and fails the stress if a word changed: the payload wrote to the page after its unmap returned,
through a translation that outlived the unmap. The driver then fails with a line that names a stale write, and says
no more: the write has no probe, so the line doesn't show whether hv's flush missed the translation, on the VP's CPU
or through a shootdown that missed another CPU, or whether the processor or the hypervisor below kept it. The KVM
lane's run [49070515776](https://github.com/nanvix/hv/actions/runs/49070515776) `lane (1)`, on an 8573C runner
under Hyper-V, failed this way before the driver named it:

```
hv-test: map-stress: FAIL: the stress failed: map-payload: reading and writing 16 pages that the VMM unmaps and maps again|map-payload: stopped after 109248 writes|hv-testvmm: round 0: word 0 of the window's page 0 changed after its unmap returned
```

The driver now fails such a run with `hv-test: map-stress: FAIL: round 0: word 0 of the window's page 0 changed after
its unmap returned: a stale write, through a translation that outlived the page's unmap, ...`: the write side of the
stale reads above, on the same kind of runner. isolation-probes runs the same stress in its other partition, and
root-reboot-children, whose first boot child-tests-stick runs too, in both of its children. So either form can fail
them too, with the payload's or hv-testvmm's last lines rather than a named verdict: isolation-probes' run
[49417709454](https://github.com/nanvix/hv/actions/runs/49417709454) `lane (3)`, on an 8573C runner, failed on a read
that outlived hv's flush on the VP's CPU. Counted across map-stress and isolation-probes, in both forms, every stale
translation on the lane so far came on an 8573C runner. Such a run still fails, since a stale translation would let a
child reach a page that its unmap gave away. The same stress on a VT-x machine without nesting, where neither form may
ever show up, is deferred to v2, and unverified until then ([#2111](https://github.com/nanvix/hv/issues/2111)).

**root-smoke's failures.** Before root-smoke's guest, which svm-root-smoke and amdvi-boot run too, ends the run with
0x21, the CPU that found a failed check writes a line to COM2, the root's console, which a run keeps as `root.log`
and whose tail xtask prints when a scenario fails, as the KVM lane's artifact keeps it:
`root-smoke: check 0xCC failed on APIC ID 0xAA`, where `AA` is that CPU's initial APIC ID (CPUID leaf 1's EBX[31:24],
which the root sees as the processor reports it) and `CC` names the check. Only the first CPU to fail writes one,
since QEMU ends the run at the first write to isa-debug-exit
([#2193](https://github.com/nanvix/hv/issues/2193)). The hiding checks, which amdvi-boot adds, write lines of
their own.
On the KVM lane's Xeon Platinum 8573C runners, check 0x33 has failed from below hv ([CI](ci.md#the-kvm-lane)).

| Code | Check that failed |
|---|---|
| 0x10 | An AP's x2APIC ID is 256 or more, past the guest's bitmap of IDs |
| 0x20 | CPUID leaf 1 shows the hypervisor or VMX |
| 0x21 | CPUID leaf 8000_0001h shows SVM, on AMD's and Hygon's processors |
| 0x22 | hv's discovery leaf lacks its signature |
| 0x23 | The variable-range MTRR reads back other than as written |
| 0x24 | IA32_MTRR_DEF_TYPE, read while the MTRRs are off, reads back other than as written |
| 0x25 | CR0, after the LMSW that sets PE, isn't PE, MP, and TS |
| 0x26 | A second LMSW cleared PE |
| 0x27 | CPUID leaf 8000_0008h shows more than 48 physical-address bits, on AMD's and Hygon's processors |
| 0x30 | An AP's EBX isn't 0 after INIT |
| 0x31 | An AP's EDX after INIT isn't CPUID leaf 1's EAX |
| 0x32 | An AP's CR2 isn't 0 after INIT |
| 0x33 | An AP's DR0 to DR3 aren't 0 after INIT |
| 0x34 | An AP's DR6 isn't its INIT value |
| 0x35 | An AP's DR7 isn't its INIT value |
| 0x40 | IA32_EFER reads SVME set (T3's checks, under SVM only, as 0x41 to 0x49) |
| 0x41 | IA32_XAPIC_DISABLE_STATUS doesn't show the x2APIC locked |
| 0x42 | An access up to IA32_APIC_BASE's read, that read included, raised #GP |
| 0x43 | IA32_APIC_BASE took a write that leaves x2APIC mode |
| 0x44 | TSC_RATIO's read didn't raise #GP |
| 0x45 | TSC_RATIO's write didn't raise #GP |
| 0x46 | SYSCFG's write wasn't dropped |
| 0x47 | HWCR's write wasn't dropped |
| 0x48 | Something before the SVM instructions raised #UD |
| 0x49 | The SVM instructions, VMMCALL aside, didn't each raise #UD |

| Scenario | Introduced by | Passes when |
|---|---|---|
| `boot-smoke` | `uefi-loader`, `hv-early` | hvloader starts hv; hv prints its banner and a BootInfo summary, then exits with the success code. It warns of what QEMU's firmware leaves open, the chipset's switch for SMIs among it (#3123) |
| `smi-switch-locked` | `root-policies` | As `boot-smoke`, but hv's test-smi-lock hook sets the lock of QEMU's chipset, as firmware does, before hv tries to move the switch for SMIs: it stays, and hv says that it's locked (#3123). In CI under TCG |
| `oneshot` | `baremetal-laptop` | hvloader follows the one-shot (`\EFI\hv\oneshot`, [bare metal](bare-metal.md)): it reads and deletes it, and boots hv with the variant's `hv.toml`, whose panic delay hv then shows; hv panics on purpose (`test-crash`) and resets, and the next boot, with the one-shot gone, boots hv with `\EFI\hv\hv.toml`, which replays the previous boot's report and logs that configuration's command line. That file's `[ladder]` has hvloader make each boot's directory in HVRESULTS, `boot\0000` and then `boot\0001`, pass its number to hv as `hv.bm.seq=`, and keep its `hvloader.log` there; the second boot's directory also gets `prevlog.bin`, the region with the first boot's log. Each boot's directory gets `bootinfo.bin`, the record of what hv got, with QEMU's DMAR and its VT-d unit's registers, the CPUID leaves that hv reads, and the MSR and host-bridge readings of its VMX discovery, its lock check, and the MTRRs, whose BootInfo xtask checks against the record's memory map and command line. In CI under TCG |
| `oneshot-fallback` | `baremetal-laptop` | The one-shot names a variant without an `hv.toml`: hvloader deletes it, logs the failure, and boots hv with `\EFI\hv\hv.toml` instead of returning to the firmware, with the boot's directory in HVRESULTS, as in `oneshot`. In CI under TCG |
| `oneshot-fresh` | `baremetal-laptop` | QEMU's loader devices write a persistent log region header that checks out, the region's boot 41, on every reset. The one-shot `hv crash fresh` has hvloader copy the region to `prevlog.bin` and then clear the header, so hv starts the region over at boot 0 and panics on purpose (`test-crash`); the next boot, without `fresh`, copies the rewritten header again, and hv goes on from boot 41 to boot 42 and ends the run. In CI under TCG |
| `native` | `baremetal-laptop` | The one-shot chooses `native`, so hvloader starts the root's kernel itself, without hv: a stand-in for Linux's EFI stub (`efi-stub`, through `[esp.apps]`) prints the command line from its load options, with `hv.bm.stage=native` and `hv.bm.seq=0000` added, and the initramfs that it reads through LoadFile2 on Linux's initrd device path, then exits. hvloader keeps its log in HVRESULTS first, and `bootinfo.bin`, with the memory map as it is right before the start, QEMU's DMAR, and the CPUID leaves that hv reads. In CI under TCG |
| `ladder` | `baremetal-laptop` | `\EFI\hv\hv.toml` has `[ladder]` without `default`, so the default stage is native. The one-shot names a variant without an `hv.toml`, so hvloader boots the default, which fails too, for want of the root's kernel: hvloader keeps its log in HVRESULTS, and powers the machine off rather than return to the firmware. In CI under TCG |
| `watchdog-reset` | `baremetal-laptop` | `[ladder]`'s default stage is native, with a watchdog of 6 seconds. hvloader arms QEMU's ICH9 TCO right before it starts the stand-in for Linux's stub, which hangs on the boot whose directory is `0000` (`efi-stub.hang=0000`), and the TCO's second timeout resets the machine. The next boot's hvloader finds TCO2_STS's SECOND_TO_STS and logs the second timeout, which reset the machine since hvloader had cleared NO_REBOOT, keeps the TCO's status in `bootinfo.bin`'s section 11, and arms it again; the stub then ends the run. In CI under TCG |
| `svm-probe` | `svm-backend` | The nested-SVM probe (`tests/probes/svm-probe`), booted directly with `-kernel` on a CPU with SVM and nested paging (`svm = true`), runs a guest under SVM: CPUID, HLT, I/O, nested-page-fault, and CR3-write exits; VMRUN's consistency checks; a guest outside long mode, with paging off and with 32-bit paging, and INFO lines on whether VMRUN runs it with CR3's bit 32, the physical-address width's bit, or bit 63 set ([nested-svm-probe.md](nested-svm-probe.md#cr3-outside-long-mode)); nested remaps with TLB_CONTROL and ASIDs, and INVLPGA; VMLOAD and VMSAVE; CLGI and STGI; the INTR and VINTR intercepts and V_IRQ; EXITINTINFO; and TSC_OFFSET. Each is checked, then it exits with 0x10. In CI under TCG; on the development host under WHPX, on an AMD host |
| `wrong-reads` | `svm-backend` | The probe for the wrong reads under nested WHPX (`tests/probes/whpx-wrong-reads`, #2590), booted directly with `-kernel` on a CPU with SVM and nested paging (`svm = true`), for 10 seconds: every CPU runs an L2 under SVM with nested paging. Both check L1's text against a copy, and data pages that hold their own addresses, which L2 reads where the NPT puts them, and L1 through its own walk of the NPT, whose entries it checks too. Under TCG nothing reads wrong, so it exits with 0x10. In CI under TCG; its `run.ps1` runs it for longer, under WHPX on an AMD host |
| `smp-smoke` | `smp-bringup` | All `-smp N` CPUs come online in hv; a mailbox + NMI-kick round trip works on every CPU |
| `too-many-cpus` | `root-policies` | On 65 CPUs, one more than hv runs on, hv refuses to start as soon as it has read the MADT, since the root could run code of its own on a processor outside hv (#3107). It says how many processors there are too many, and exits with 0x11. In CI under TCG, and not on the KVM lane: with 65 vCPUs, KVM on a Xeon 6975P-C runner failed VM entries (`hardware error 0x7`) before hv started, in each of three boots ([run 51675053560](https://github.com/nanvix/hv/actions/runs/51675053560), `lane (1)`) |
| `firmware-loop` | `root-policies` | The firmware leaves the processors that it started in a loop, in reserved memory, which the root and its devices can write (#3107). hv's test-firmware-loop hook writes a program over the loop, as they could: the three other processors run it until hv's INIT, before the IOMMUs come up, and none does after it, or hv stops with 0x11. Then hv starts them as usual. It takes TCG, whose processors go on from MWAIT by themselves. In CI |
| `smp-smoke-smt-on` | `perf-hardening` | As `smp-smoke`, on four cores of two threads each with `hv.toml`'s `smt` set: every thread gets the root role, and hv warns that isolation between a core's threads rests on the root's core scheduling. Under TCG locally, and on the KVM lane's Intel jobs |
| `smp-smoke-smt-no-level` | `perf-hardening` | `hv.toml`'s `smt` on a CPU whose CPUID gives no SMT level (QEMU's maximum basic leaf at 0x0A): hv warns that SMT stays off, only the bootstrap processor runs a root vCPU, and the other seven CPUs park after coming online, as without `smt`; each answers an NMI kick. Under TCG locally, and on the KVM lane's Intel jobs |
| `svm-smoke` | `svm-backend` | hv boots on four CPUs with SVM and nested paging (`svm = true`), without VT-x: every CPU enables SVM, comes online, and answers an NMI kick, and hv, with no root to run, exits with 0x10. Under TCG, the CPUs have 52-bit physical addresses, as AMD's EPYC 9004 series has them, and hv ends its frame table at the 48 bits that the root's NPT maps (#2901). The SVM backend's later stages add their lines as they land. In CI under TCG; on the development host under WHPX, on an AMD host |
| `vendor-refusal` | `svm-backend` | hv picks the root's backend by the processor's vendor (#2143): on TCG's CPU given the vendor "CentaurHauls", which keeps its SVM and nested paging, every CPU enables SVM, but hv names the vendor, runs no root, and exits with 0x10, as in `boot-smoke`. hv applies Intel's rules to that vendor, by which the CPU lacks every fix against speculation, so `hv.toml` sets `unsafe_missing_microcode`. Under TCG |
| `missing-microcode` | `perf-hardening` | On two CPUs of QEMU's plain `max` model, whose CPUID lists none of the fixes against speculation that hv needs, hv refuses to start (#2794): once both are online, it stops with an error for each that names what it lacks, and exits with 0x11, before any guest runs. As each CPU starts, it also warns that its LFENCE isn't dispatch-serializing, since TCG drops hv's write of DE_CFG's LFENCE_SERIALIZE. In CI under TCG |
| `missing-microcode-allowed` | `perf-hardening` | As `missing-microcode`, with the development-only `unsafe_missing_microcode` in `hv.toml`: hv warns of the setting and of what each CPU lacks, then exits with 0x10, as in `boot-smoke`. In CI under TCG |
| `missing-microcode-cpu1` | `perf-hardening` | As `missing-microcode`, with a fix missing on CPU 1 alone, so hv must look at every CPU, not only at the bootstrap processor: CPU 0 lists the fixes, and CPU 1 does too, but has Zen 5's family and model, which TSA affects, and doesn't say that its VERW clears what TSA reads. hv names CPU 1, and exits with 0x11. In CI under TCG |
| `svm-guest` | `svm-backend` | As in `svm-smoke`, then every CPU runs a trivial real-mode guest through the VMRUN trampoline (`test-svm`), on nested page tables that map only its code page: gated once, kicked by its own CPU once, which makes it exit with an NMI before its first instruction, then run to its CPUID and to its VMMCALL, with every mitigation that the CPU supports, after the CPU's mitigations are settled. Where the CPU takes a guest IA32_SPEC_CTRL other than hv's, the guest reads the value that its entry loaded, writes another, which its exit saves while hv gets its own back, and reads that one after its next entry. TCG's MSR takes no write, so CI doesn't run that check; WHPX's CPU doesn't list the MSR and doesn't keep its values, so there a round of those runs that lost values to 0 goes again, and the test reports WHPX's losses as its limit ([SVM backend](architecture/svm-backend.md#scenarios-and-ci)). In CI under TCG; on the development host under WHPX, on an AMD host |
| `svm-root-smoke-wide` | `svm-backend` | `svm-root-smoke`, `root-smoke`'s guest as the root under SVM, on CPUs with 52-bit physical addresses (`kvm-cpu-flags`): hv says that it uses the 48 bits that the root's NPT maps, and the root's CPUID shows no more (check 0x27). KVM runs only, on AMD's CPUs: under TCG, its guest's MTRR writes, each of which retypes that whole NPT, take too long |
| `amdvi-boot` | `vtd-iommu` | On q35 with QEMU's AMD IOMMU (`iommu = "amd"`), on two CPUs with SVM, hv picks AMD-Vi from the IVRS, checks the IOMMU's PCI function through the configuration ports and its ECAM page, takes its read-only capability block, which stays unlocked, with `unsafe_unlocked_platform`'s warning, and brings the IOMMU up with the root identity domain, which hides the function from the root. With test-root, on a CPU whose vendor picks SVM, hv's root test guest then runs as the root over the domain, as in svm-root-smoke, and checks that it can't reach the function: no function on bus 0 has an IOMMU's class through the ports or ECAM, and the function reads all ones through the ports, in every doubleword, with CONFIG_ADDRESS reading back as written, in each byte and word of CONFIG_DATA at its first register, and in AMD's extended form of CONFIG_ADDRESS, and through its ECAM page, before and after the guest writes it through the ports, among those writes a value for its command register that hv picks to differ from the register's. The guest says so on COM2, then writes the function's command register through its ECAM page, which faults: before hv's fatal path ends the run with 0x11, as for any root failure, a test-root-only hook in hv reads the command register back itself, and the scenario checks that it holds its value from before the root ran, so that a build that forwarded the root's port writes fails. In CI under TCG |
| `vmx-root-payloads` | `root-test-payloads` | Every payload test passes on all CPUs: CPUID, MSR, port I/O, exceptions, NMI, MTRR writes, INIT/SIPI including re-INIT. The world case's child reaches its VMM with a GPA_INTERCEPT of the right access type: a write for its store to a page that it may only read, and an execute for its fetch from a page that it may read and write, but not execute. The same child runs the instructions that hv answers itself: RDPMC, MONITOR, MWAIT, INVD, and VMXON each exit to hv once, by hv's own count, and get hv's answer, and so does ENCLS wherever the root's exits (elsewhere its check skips), while GETSEC gets the processor's #UD without an exit, and WBINVD and PAUSE complete, with an exit only where the platform below hv forces one; WHPX's nested VMX forces MONITOR's and MWAIT's exits, so there those two checks show hv's answer, but not that hv asked for the exits (#3000). It also sets and clears its CR4.MCE, which hv completes, and it and its VMM read back what each of them wrote (#3183). The held case's stage A child takes an interrupt that hv holds only once its CR8 is below the interrupt's class: right after the MOV that lowers it, and after an `STI; HLT`, at the next dispatch (#2701). It takes none of the events that its VMM dropped in hv, and all of those that the VMM restored (#2700). The encls case passes only where the processor has SGX1 and lets hv intercept ENCLS, and skips elsewhere, as under KVM's nested VMX. The stage_b case runs a stage B child, whose VPs' APICs hv keeps: its MSRs, CR8, timer, halts, IPIs, INIT, and SIPI, and the VP calls for its state. It runs one of the child's two VPs on another of the root's CPUs too. There, the VP must take the other VP's fixed IPI, AssertInterrupt's interrupt and AssertVirtualInterrupt's in the run that it's in (#2892), and hv must end that run for a new TSC offset, the other VP's remote TLB flush, and an INIT; there, an INIT also finds the VP halted, two INITs in a row find it running, and a second INIT finds it waiting for a SIPI, and each time the VP waits for a SIPI with INIT's values, and the SIPI starts it on that CPU. An INIT and a SIPI that wait for a VP's next dispatch also come back through their register, as a VMM restores them, and start the VP (#2806). A VP's timer also counts in its one-shot and periodic modes, at the frequency that the VMM set: its interrupts come when the counts end, a periodic count's take one dispatch each if the root's timer is armed for its next end by then (#3063), a period that's too short gets hv's floor, the VP and the VMM read the current count as it goes down, the count goes on from what it had left once the VMM writes back the state that it saved, and a switch of modes, an initial count of 0, and an INIT keep or stop the count as they should (#2803). The root's own NMI, SIPI, and INIT must reach a CPU that runs a VP too: each ends the VP's run, and the CPU takes the NMI once, ignores the SIPI, and after the INIT starts again at a SIPI's page, where the VP runs on (#2892). The root's interrupts, its NMI, and its INIT must also reach such a CPU while hv kicks it without end, for the IPIs that the child's other VP sends from a third CPU, and the interrupts and the NMI also while the two VPs send each other such IPIs in turns |
| `vmx-root-payloads-smt` | `root-test-payloads` | The same on four cores of two threads each, where hv parks one thread of each core and the root runs on the other |
| `vmx-root-payloads-smt-on` | `perf-hardening` | The same with `hv.toml`'s `smt` set: every thread runs a root vCPU, the root's MADT lists all eight, and every CPU runs the payloads' checks. On the KVM lane's Intel jobs |
| `vmx-root-payloads-no-spec-ctrl` | `root-test-payloads` | The same on CPUs that hide IA32_SPEC_CTRL (`kvm-cpu-flags`), where hv leaves the MSR alone and says so. KVM runs only, on Intel's CPUs |
| `svm-root-payloads` | `svm-backend` | As `vmx-root-payloads`, with the root under SVM in hv's default build, which picks SVM on AMD's processors, and AMD's expectations where they differ: IA32_MISC_ENABLE and IA32_BIOS_UPDT_TRIG are Intel's, so they raise #GP, while hv drops the writes to AMD's microcode loader; IA32_DEBUGCTL takes BTF alone; SVM's nested page faults give the memory messages no guest-linear address; TranslateGva's walk through a PML4E with bit 8 set, which AMD's processors reserve, fails with INVALID_PAGE_TABLE_FLAGS, where Intel's ignore the bit; the `child_mtrr` case's child reads SYSCFG as 0, where under VMX its read raises #GP; and the `hypercall_page` case's VP calls hv with VMMCALL, the instruction that hv writes in its hypercall page there, rather than VMCALL. The world case's checks pass too, through DispatchVp over `hv-svm`, those that only SVM runs among them: its VP sets STAR's bits 31:0 and runs again, and SetVpRegisters sets them too, where under VMX it refuses them and the VP's own WRMSR raises #GP, but under KVM's nested VMX, which takes them. Its VP also runs on two CPUs in turn, a fetch from a page without the execute right reaches the VMM, and the SYSCALL MSRs that the VP writes read back, SFMASK included, as under VMX. VMRUN exits to hv in VMXON's place, GETSEC's check skips, and MONITORX and MWAITX raise #UD, whose exits hv doesn't count. Under WHPX on an AMD host, and on the KVM lane's AMD jobs ([CI](ci.md#the-kvm-lane)) |
| `svm-root-payloads-smt-on` | `perf-hardening` | As `vmx-root-payloads-smt-on`, with the root under SVM, and a child's VP that runs through DispatchVp on two CPUs in turn. On the KVM lane's AMD jobs; untested under WHPX on an AMD host, where nobody has run it yet; not under TCG, which has neither XSAVEC nor XSAVES |
| `child-machine-check` | `crash-diagnostics` | A machine check while a child runs stops hv with a report, whatever the child's own CR4.MCE (#3183). The root is the test payloads' image, with `machine-check`: its child's VP spins on CPU 0 with the bit clear, as hv creates each VP, and QEMU's monitor raises a machine check there (`[monitor]`). hv names the VP and its partition, reports the bank that holds the error, with its address and its MISC register, and exits with 0x11. Were the bit clear where the child runs, QEMU would reset the machine, and hv would say nothing. KVM runs only (`kvm-only`), on the KVM lane's Intel jobs. It shows what hv does with a machine check, and not that a real processor raises one there ([bring-up](bare-metal.md#bring-up)) |
| `svm-child-machine-check` | `crash-diagnostics` | As `child-machine-check`, with the root under SVM in hv's default build. On the KVM lane's AMD jobs |
| `smi-native` | `root-policies` | The root test payloads' `smi` case without hv, for its baseline: on QEMU's Q35, the payload puts an SMI handler of its own into SMM on each of four CPUs, and has each write to the FADT's SMI command port reach them all, as on a real chipset. The handler changes 15 registers and CF of the CPU that wrote, or of another one, and that CPU finds what it changed. An SMI by an IPI, which no command raised, runs it, too (#3217). QEMU's qboot boots it, since SeaBIOS takes SMM over itself. In CI under TCG |
| `svm-root-smi` | `root-policies` | The same case as hv's root, under SVM: the handler, which QEMU runs on all four CPUs for each command, finds the registers of the CPU that gives it, and nothing in any other CPU's, since hv has every CPU's registers in memory meanwhile (#3123). CPU 1 gives 100 commands whose handler changes every CPU's registers, while CPU 0 goes in and out of hv, then CPUs 1 and 2 at once, then CPU 1 again while CPU 2 has hv kick the others over and over, and none of the registers of the root's CPU 0 changes. Then each CPU gives one whose handler changes its own, and finds the handler's answer there, as natively. An SMI IPI of the root's reaches no CPU, since hv drops it (#3217). It needs QEMU's SMM, which WHPX doesn't have. In CI under TCG, and on the KVM lane's AMD jobs |
| `vmx-root-smi` | `root-policies` | `svm-root-smi`'s twin under VMX, on the KVM lane's Intel jobs |
| `svm-root-smi-stop` | `root-policies` | hv's stop while its CPUs wait for the firmware's SMI handler (#3123). The payloads of `svm-root-smi` give the handler a command, and hv's test-smi-stop hook raises #UD on CPU 3, which hv holds for it, a millisecond before the command. hv's exception handler, which needs its registers, runs only once the SMI is over, and then hv stops with the failure status. In CI under TCG |
| `root-azurelinux` | `linux-direct-boot`, `root-linux-boot` | Azure Linux 4 boots from its NVMe disk, on q35 with `intel-iommu`, to `multi-user.target` with no failed unit, and a script from hv's ESP finds: every CPU online; no DMAR and no ACPI table with a bad checksum; hv-ctl driven by `hvdrv`, with PCIe on its bridge, and ASPM, under Linux's control; the virtio and e1000e NICs getting DHCP addresses, the virtio disk reading; hv's pool reserved, and three quarters of the free RAM writable; each CPU taken offline and brought back. From M4 on, `hvdrv` also loads |
| `svm-root-azurelinux` | `svm-backend` | As `root-azurelinux`, with the root under SVM in hv's default build: Azure Linux 4 boots to `multi-user.target` on four CPUs, and the same script's checks pass. Under WHPX on an AMD host, where hv makes the root's TPR writes (above); and on the KVM lane's AMD jobs ([CI](ci.md#the-kvm-lane)) |
| `hvctl-raise` | `vlapic-hv` | As `root-azurelinux`, with hv built with `test-hvctl`, which raises each of hv-ctl's MSI-X entries once when it installs the device: each message waits, masked, until `hvdrv` aims entry k at CPU k and unmasks it, and the script finds each entry's interrupt counted on its CPU in `/proc/interrupts`. Under WHPX, and on the KVM lane's Intel jobs |
| `root-dma-isolation` | `root-linux-boot` | A device DMA aimed at an hv frame is blocked and reported by hv's VT-d fault handler |
| `svm-root-dma-isolation` | `svm-backend` | As `root-dma-isolation`, with the root under SVM, over QEMU's AMD IOMMU (`iommu = "amd"`), and test-dma's invalidation of edu's device table entry (below): edu copies the root's pages by DMA, and a DMA read and a DMA write of a page in hv's pool fault. The IOMMU logs IO_PAGE_FAULTs in its event log, which hv reports in its log (`AMD-Vi IOMMU 0: IO_PAGE_FAULT at … by 0x0020: …`, edu in slot 4, since the IOMMU's function and the ESP's disk take slots 2 and 3), and the payloads' dma case finds them there. Under WHPX on an AMD host, as `svm-root-payloads`. It needs a QEMU whose AMD IOMMU walks hv's large pages (below), and xtask refuses it on any other, such as Ubuntu's 10.2.1, so the KVM lane's AMD jobs run it under their own QEMU, 11.2 ([CI](ci.md#the-amd-jobs-qemu)) |
| `root-poweroff` | `root-linux-boot` | The Azure Linux root boots to `multi-user.target`, then powers off: Linux enters S5, which hv lets through, and QEMU exits by itself |
| `root-reboot` | `root-linux-boot` | The Azure Linux root boots to `multi-user.target`, then reboots: the machine resets, the firmware boots hv again, and the root boots to `multi-user.target` a second time |
| `root-triple-fault` | `root-linux-boot` | The Azure Linux root boots to `multi-user.target`, then reboots by triple-faulting (`reboot=t`): hv logs the triple fault and takes its fatal path, which resets the platform, and under QEMU ends the run with 0x11 |
| `child-payload` | `libhv-hvctl` | `hvctl` runs a flat test payload through `hv-testvmm`; it prints and exits cleanly |
| `svm-child-payload` | `svm-backend` | As `child-payload`, with the root under SVM in hv's default build: `hvdrv` makes the root's hypercalls with VMMCALL, and DispatchVp runs the child's VP over `hv-svm`. Under WHPX on an AMD host |
| `image-minimal` | `linux-child` | The minimal child's image boots under plain QEMU, without hv, on 2 CPUs: its init sees both online, prints its shell marker, and powers off |
| `child-linux` | `linux-child` | A minimal Linux child boots to its shell marker through OpenVMM, and powers off. In the root, a driver from hv's ESP starts it with `hvctl`, whose service runs OpenVMM with hv's backend, and relays its console to the root's COM2. The child names no stage, so it runs in stage B, OpenVMM's default, where hv keeps its local APIC: the driver fails the run at once unless hv reports stage B (bit 0 of its features leaf), and passes only once OpenVMM says that the partition runs in it. Linux keeps the APIC in xAPIC mode, and reaches it through the xAPIC page, whose aligned MOVs hv serves (#2066): the TPR, the LVT timer, and each EOI among them, but no IPI, which this child doesn't send. It ticks on the APIC's TSC-deadline timer: the child sleeps 5 s on it (`hv_minimal.hold`), which the driver times on the root's clock, and its init then finds `lapic-deadline` as its clockevent device, and its APIC in xAPIC mode (`hv_minimal.stageb`, [Linux images](linux-images.md)). A child whose accesses to the page don't reach hv's local APIC loses its tick once Linux moves it there, so it's never up. The driver also fails the run if OpenVMM logs that it dropped one of the accesses to the page that hv leaves to it |
| `svm-child-linux` | `svm-backend` | As `child-linux`, with the Azure Linux root under SVM in hv's default build: OpenVMM's hv backend runs the minimal child's VP through DispatchVp over `hv-svm`, and the accesses to the xAPIC page are nested page faults, which hv serves too. Under WHPX on an AMD host, and on the KVM lane's AMD jobs (#2688) |
| `child-linux-smp` | `linux-child` | As `child-linux`, on two VPs, each of which ticks on its own APIC's timer: the minimal child brings both of its CPUs online. The INIT and the SIPIs that start the second one, and the CPUs' IPIs to each other, go through the ICR of the xAPIC page. Its init then takes the second CPU offline and online again (`hv_minimal.hotplug`, [Linux images](linux-images.md)), so that it takes an INIT and SIPIs after it ran too. hv creates every VP active, so OpenVMM must have it hold the second VP until its SIPI (#2692): the driver fails the run if OpenVMM logs that VP's fetch from its reset vector, since the child may come up all the same |
| `svm-child-linux-smp` | `vlapic-hv` | As `child-linux-smp`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`. Under WHPX on an AMD host, and on the KVM lane's AMD jobs (#2688) |
| `child-linux-apic-timer` | `vlapic-hv` | Two minimal Linux children tick on their APIC timers' one-shot and periodic modes at once, in stage B, where hv counts at the frequency that OpenVMM gives each partition (#2803). Neither uses TSC-deadline mode, which `child-linux` covers. One has two CPUs that tick in one-shot mode, and takes the second one offline and online again, as in `child-linux-smp`, so that its timer starts again after an INIT. The other has one CPU, which ticks 100 times a second in periodic mode, idle or not. Each sleeps 5 s on its timer, which the driver times on the root's clock. Its init checks that the APIC's timer is each CPU's clockevent device, in the mode that the child is there for, that it ended the sleep in time, by the child's own clock or by the ticks that came meanwhile, that it gives each busy CPU the ticks that Linux programmed, and that it counts at about 200 MHz (`hv_minimal.timer`, [Linux images](linux-images.md)). Without interrupts from it, Linux falls back to the PIT, and the check fails. On the KVM lane's Intel jobs |
| `svm-child-linux-apic-timer` | `vlapic-hv` | As `child-linux-apic-timer`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`. On the KVM lane's AMD jobs (#2803) |
| `child-linux-hv1` | `hyperv-enlightenments` | As `child-linux-smp`, with OpenVMM's HV#1 interface (`--hv`), which takes hv's VP index, reference time, and remote TLB flush where hv's discovery reports them: the minimal child's init (`hv_minimal.hv1`, [Linux images](linux-images.md)) finds each CPU's VP index to be its number, the TSC's frequency not 0, and the synthetic timers as its clockevent device, sleeps on the TSC and on the reference TSC page with the reference counter agreeing and the synthetic timers interrupting, reports its clocksources and what a read of the counter, of the VP index, and of an MSR that the VMM answers costs, and finds no unstable or skewed clock over the run; and the kernel reports that it flushes remote TLBs by hypercall, which hv serves. With the interface, Linux runs its APICs in x2APIC mode, whose MSRs hv serves in stage B: the INIT and the SIPIs that start the second CPU, and the CPUs' IPIs to each other, are writes of the ICR. The init takes the second CPU offline and online again, as in `child-linux-smp`, and finds both APICs in x2APIC mode, and a TSC-deadline timer on each CPU. Linux ticks on the synthetic timers, whose interrupts reach hv's local APICs through AssertInterrupt, so it never arms that timer, which `child-linux` covers |
| `svm-child-linux-hv1` | `hyperv-enlightenments` | As `child-linux-hv1`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`: SVM's MSR permission map lets the x2APIC MSRs exit to hv. Under WHPX on an AMD host, and on the KVM lane's AMD jobs (#2678) |
| `child-linux-concurrent` | `linux-child` | Three minimal children run at once, each from its own `hvctl` manifest, until `hvctl stop` stops them: one in stage A, with its local APIC in its OpenVMM, beside two in stage B, whose local APICs hv keeps (#2052). Each one's console reaches the root's after its partition's name, and names that child alone |
| `child-azurelinux` | `linux-child` | An Azure Linux 4 child boots via UEFI + VMBus to `multi-user.target`, from the root's second disk, which holds `cargo xtask images`' `child.raw`; `hvctl stop` stops it. `child-linux`'s driver runs it. `hvctl` boots the child with `--x2apic on`, and OpenVMM's backend starts hv's local APICs in x2APIC mode from that topology (nanvix/openvmm#199, #2686), so the firmware's APIC accesses are x2APIC MSRs, which stay in hv, and so are the kernel's: OpenVMM gives a UEFI boot the HV#1 interface by default, with which Linux keeps x2APIC mode. The SynIC's interrupts, VMBus's among them, reach hv's local APICs through AssertInterrupt, and the child's kernel reports its TSC-deadline timer. The child has two VPs (#2052): the firmware runs on the first, and the kernel starts the second, whose APIC waits for its SIPI in x2APIC mode from the start, as no other stage B child's does. The kernel must say that both CPUs are online, and OpenVMM mustn't log that the second ran before its SIPI |
| `svm-child-azurelinux` | `svm-backend` | As `child-azurelinux`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`: an HV#1 child under SVM, in stage B and on two VPs too. The child's kernel also reports that it flushes remote TLBs by hypercall, which OpenVMM recommends only where hv keeps the child's hypercall page, which holds VMMCALL under SVM. VMBus's HvPostMessage and storvsc's HvSignalEvent then go through that page to hv, which forwards them to OpenVMM, as it forwards the SynIC's synthetic MSRs, which lie outside SVM's MSR permission map, so that every access to them exits. The child makes no VMMCALL that the TLFS refuses: `svm-root-payloads`' `hypercall_page` case checks hv's #UD for one. The driver also checks that the child's Linux clears what TSA reads if and only if the root's does, unless TSA doesn't affect the processor ([SVM backend](architecture/svm-backend.md#leaf-8000_0021h-in-a-child)). Under WHPX on an AMD host; and on the KVM lane's AMD jobs, non-blocking because with hv's dev build, its firmware's DXE stack overflows where the firmware runs too slowly ([CI](ci.md#the-kvm-lane), #2108) |
| `child-azurelinux-xapic` | `vlapic-hv` | As `child-azurelinux`, with the child's APICs in xAPIC mode: its manifest passes `--x2apic off`, where `hvctl` gives every other UEFI child `--x2apic on` ([hvctl](hvctl.md)). So the firmware and the kernel reach hv's local APICs through the xAPIC page, and the kernel starts the second VP through the page's ICR. hv serves the page's aligned 4-byte MOVs, and leaves every other access to OpenVMM. The firmware reads two registers with an `AND`, which OpenVMM answers from hv's APIC (nanvix/openvmm#208, #2883): the driver fails the run if OpenVMM logs that it dropped an access to the page, or if the child's kernel speaks of x2APIC mode. On the KVM lane only when a dispatch names it, as `child-azurelinux` (#2918) |
| `svm-child-azurelinux-xapic` | `vlapic-hv` | As `child-azurelinux-xapic`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-azurelinux`, whose line about the remote TLB flush it checks too: the accesses to the xAPIC page are nested page faults. Under WHPX on an AMD host, and on the KVM lane's AMD jobs, non-blocking for the same reason as `svm-child-azurelinux` (#2108, #2918) |
| `child-linux-smp-stagea` | `vlapic-hv` | As `child-linux-smp`, in stage A, whatever OpenVMM's default is: the child's manifest asks for it (`hv:stage=a`, [hvctl](hvctl.md)), and the driver fails the run unless OpenVMM says that its backend keeps stage A, rather than that stage B wasn't there. OpenVMM's own local APICs take the child's accesses to the xAPIC page, the INIT, the SIPIs and the IPIs of its CPUs among them, and run its timer, and hv injects each interrupt that OpenVMM gives it, or waits for the window in which the VP can take it. The child sleeps 5 s on that timer, which the driver times on the root's clock, and its init takes its second CPU offline and online again, as in `child-linux-smp` (#2052). On the KVM lane's Intel jobs, non-blocking (#2715) |
| `svm-child-linux-smp-stagea` | `vlapic-hv` | As `child-linux-smp-stagea`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`. Under WHPX on an AMD host, and on the KVM lane's AMD jobs (#2052) |
| `child-linux-hv1-stagea` | `vlapic-hv` | As `child-linux-hv1`, in stage A, as `child-linux-smp-stagea` asks for it and checks it. With the HV#1 interface, Linux runs its APICs in x2APIC mode, so OpenVMM's local APICs take its accesses as MSR exits, and the synthetic timers' interrupts too. The init takes the second CPU offline and online again before `child-linux-hv1`'s checks. On the KVM lane only when a dispatch names it, since an Intel job's time limit has no room for it (#2052) |
| `svm-child-linux-hv1-stagea` | `vlapic-hv` | As `child-linux-hv1-stagea`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux-hv1`. Under WHPX on an AMD host, and on the KVM lane's AMD jobs (#2052) |
| `child-azurelinux-stagea` | `vlapic-hv` | As `child-azurelinux`, on one VP and in stage A, whatever OpenVMM's default is, as `child-linux-smp-stagea` asks for it and checks it: OpenVMM's local APIC takes the firmware's and the kernel's x2APIC accesses as MSR exits, and the SynIC's interrupts, VMBus's among them, which hv then injects. On the KVM lane only when a dispatch names it, as `child-azurelinux` (#2052) |
| `svm-child-azurelinux-stagea` | `vlapic-hv` | As `child-azurelinux-stagea`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-azurelinux`, whose line about the remote TLB flush it checks too (#2052). Under WHPX on an AMD host, and on the KVM lane's AMD jobs, non-blocking as that one is (#2108) |
| `children-4x` | `child-tests` | Four children run a workload to completion at once, each from its own `hvctl` manifest: four minimal children, each of which boots, waits 5 s (`hv_minimal.hold`), so that the four overlap however fast they boot, finds its CPU online, prints its shell marker, and powers off, with no `hvctl stop`. By the root's journal, with each line taken whole, every one's kernel starts before any one is up, and each one's console reaches the root's after its partition's name, and names that child alone. `hv.toml`'s partition cap, 5 (`[root] partitions`), admits the four and the root (`partitions_max` in `hvctl stats`), and hv holds as many children afterwards as before. `child-linux`'s driver runs it |
| `children-smt-on` | `perf-hardening` | Two minimal children run at once, as in `child-linux-concurrent`, on two cores of two threads each with `hv.toml`'s `smt` set (`[root] smt`): the root runs on the SMT siblings (`/sys/devices/system/cpu/smt/active`), and util-linux's `coresched` reads one core-scheduling cookie from all of each VMM's threads, its VP threads among them, which hvctl gave it, and different cookies from the two VMMs: the cookies' assignment, not how the siblings run ([hvctl](hvctl.md#core-scheduling)). Before the children start, hvdrv creates no partition for `hv-testvmm`, which the driver starts by hand, `hvdrv-test cookies` passes ([hvdrv](hvdrv.md#testing)), and `hvctl exec` with its `prctl` refused fails, and starts no VMM. On the KVM lane's Intel jobs |
| `svm-children-smt-on` | `perf-hardening` | As `children-smt-on`, with the root under SVM, whose VPs run through DispatchVp over `hv-svm`. On the KVM lane's AMD jobs. Untested under WHPX on an AMD host, where it may stop at `the root has no SMT siblings online`: on AMD, Linux doesn't pair a core's threads where CPUID gives each an L3 cache of its own, as a virtual CPU's may |
| `svm-smt-split` | `perf-hardening` | The root under SVM on the same four threads, but with an SRAT that puts one core's two threads on different NUMA nodes, so that Linux doesn't pair them ([hvdrv](hvdrv.md#the-devhv-interface)): `hvdrv-test unpaired` gets no partition, even on a thread with a core-scheduling cookie, and with one of the two CPUs offline, it gets one, whose VP runs until the CPU is back. On the KVM lane's AMD jobs. Untested under WHPX on an AMD host, where it may stop at `Linux pairs no core's threads`: on AMD, Linux doesn't pair a core's threads where CPUID gives each an L3 cache of its own, as a virtual CPU's may |
| `child-events` | `child-tests` | OpenVMM's NMIs reach its child, and the child's EOIs of a level-triggered interrupt reach OpenVMM, end to end, in either stage. Two children run at once through `hvctl`, one in stage A and one in stage B, as their manifests say, whatever OpenVMM's default is. OpenVMM boots both from the root test payloads' image (`tests/payloads`, `child`), not Linux, so nothing but the NMI can end the child's wait for it. The payload asks for each event on its console, and the driver types the command that sends it at OpenVMM's ([hvctl](hvctl.md#the-vmms-command-lines)). Each NMI must reach the child once: in a loop without an exit, halted with interrupts off, and halted with interrupts on. The address that each of these three interrupted shows that the child waited there. One that comes in the child's NMI handler must wait for its IRET. The level-triggered interrupt is that of OpenVMM's power button, whose line stays high until the child releases it, so each interrupt after the first shows that the EOI before it reached OpenVMM's IOAPIC: from an MSR in x2APIC mode, and from the APIC's page in xAPIC mode. A Linux child can't show it: it masks the IOAPIC's entry while it handles an ACPI event's interrupt, and any write of the entry readies the IOAPIC for the next one, even after an EOI that was lost. On the KVM lane's Intel jobs (#2805) |
| `svm-child-events` | `child-tests` | As `child-events`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`. On the KVM lane's AMD jobs (#2805) |
| `child-linux-snapshot` | `child-tests` | Running Linux children survive a snapshot: OpenVMM saves each child (`save-snapshot`) and ends, and a new OpenVMM restores it (`--restore-snapshot`), in the stage that saved it. Two children run at once through `hvctl`: the minimal child's kernel on two VPs in stage B, and on one in stage A. Each counts its seconds in lines on its console, with its uptime. After its restore, a child must soon go on with its next line. Its clock must have stood still while it was saved, and for the nine seconds that it counts next, it must agree with the root's clock. A line needs the timer of a local APIC, and then work on each of the child's CPUs, so in the stage B child, the CPU that the program isn't on must take an IPI. On the KVM lane's Intel jobs (#2980) |
| `svm-child-linux-snapshot` | `child-tests` | As `child-linux-snapshot`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`. On the KVM lane's AMD jobs (#2980) |
| `child-snapshots` | `child-tests` | What waits for a child's CPU survives a snapshot. OpenVMM saves bare-metal children at random moments and restores them, at least 10 in each stage. Each one, the root test payloads' image (`tests/payloads`, `child=rounds`), has 16 VPs, more than the root has CPUs, and restarts its other 15 CPUs at once, over and over, while an interrupt waits for the first one. In each round, each of the 15 must start once, not before its SIPI, and the first one must take its interrupt once, not before it can ([what it can't see](../tests/payloads/README.md#as-a-childs-kernel)). By OpenVMM's log, something must have waited for a CPU in at least one of the saves in each stage: in stage B an INIT or a SIPI that hv held (#2806), and in stage A the interrupt, in hv or on its way there (#2700). After its restore, a child must go on with its rounds. Before that, a child in each stage checks that an INIT drops the interrupts that wait for a CPU (`child=resets`). On the KVM lane's Intel jobs (#2980) |
| `svm-child-snapshots` | `child-tests` | As `child-snapshots`, with the Azure Linux root under SVM in hv's default build, as in `svm-child-linux`. On the KVM lane's AMD jobs (#2980) |
| `lifecycle-churn` | `child-tests` | A flat test partition, `hv-testvmm` running `child-payload`, goes through 20 create, start, stop, and destroy cycles with `hvctl`, half stopped once the payload ticks and half run to its exit; after each, hv holds as many children as before the first (`hvctl stats`), and its frame census is back where it was, class by class, so that no frame leaked or stayed shared with the destroyed child (`hvctl stats --frames`). The driver runs from hv's ESP, as `child-linux`'s does, and so does the payload, built from the tree (`[esp.payloads]`) |
| `child-restart` | `child-tests` | `hvctl` restarts a partition when its guest resets, where its manifest asks ([hvctl](hvctl.md#restarts)). Two flat test partitions run `reset-payload` under `hv-testvmm`: the payload resets its machine at once through port 0xCF9, so that `hv-testvmm` exits with status 3. One, with `on_reset = "restart"` and `max_restarts = 2`, runs three times and fails at its restart limit, as `failed (status 3, restart limit) (restarted 2 times)`, and runs three times more after `hvctl start`, and a stop while it waits to restart leaves it stopped, with its start limit spent, which `hvctl start` clears (its manifest enables it, so that systemd keeps the limit); the other, with the default `on_reset = "stop"`, fails with status 3 after one run. `hvctl` writes the first one's drop-in and removes it with the partition, and hv holds as many children as before once both are gone. The driver and the payload come from hv's ESP |
| `map-stress` | `child-tests` | A flat test partition, `hv-testvmm` running `map-payload` under its map stress (`--map-stress`), reads and writes a window of 16 guest pages while another thread unmaps them one at a time and maps them back, 256 times, and the VP's thread moves to the next CPU at each exit for an unmapped page: no write reaches a page once its unmap has returned (`hv-testvmm` fills the page with a sentinel and checks it before it maps the page back) and no read does (the payload checks for the sentinel, and probes a read that finds it: [stale translations](#qemu-scenarios)), and `hv-testvmm`'s summary shows all 256 rounds, exits for an unmapped page, and more than one CPU. The driver and the payload come from hv's ESP |
| `hvdrv-stress` | `hvdrv-module` | hvdrv's run-loop stress test (`hvdrv-test stress`, from the root image's `hvdrv-kmod-tests`) runs against hv with the installed hvdrv for 30 seconds: a VP on each of the root's four CPUs, spinning in hv, while signals, migrations, timer interrupts, and CPU hotplug cut its dispatches short. Every VP keeps dispatching, every hotplug operation succeeds, the partition tears down whole, and the kernel logs no warning, bug, oops, or stack dump, nor hvdrv an error, meanwhile. The driver comes from hv's ESP |
| `isolation-negative` | `child-tests` | Cross-partition probes, malformed hypercalls, and invalid VP state are refused, and hv stays healthy. So far the root test payloads' `isolation` case, which `vmx-root-payloads` runs: the VP calls' refusals of partitions, VPs, and run pages that they may not name, SetVpRegisters' refusals of values that are invalid on their own, which set none of a call's registers, a page that one child maps kept from another, and a new child that still gets a VP and a mapping afterwards; and `isolation-probes`, below, a child's probes of addresses that another child maps in its own partition |
| `isolation-probes` | `child-tests` | A flat test partition, `hv-testvmm` running `probe-payload` under its GPA probes (`--probe`), reads and writes the guest-physical addresses from 16 MiB, above its memory, to 1 GiB, while another runs `map-payload` under the map stress, with its memory and window at some of those addresses in its own partition: every access exits to the VMM, which answers it, so none reaches memory (T1, T10), and the other partition keeps running. The driver and the payloads come from hv's ESP |
| `child-triple-fault` | `child-tests` | A flat test partition triple-faults on purpose (`fault-payload`: an empty IDT, then UD2) while another one, `hv-testvmm` running `child-payload`, runs: hv stops the faulty VP, and its VMM reports the triple fault and ends, while the other child ticks on to its exit, the root runs on, and hv holds as many children as before once both are gone. The driver and both payloads come from hv's ESP |
| `root-reboot-children` | `child-tests` | The root reboots at once, with no service stopped, while two flat test partitions, `hv-testvmm` running `map-payload` under its map stress, run: the firmware boots hv again, which replays the first boot's last lines from its persistent log region (`hvctl log` shows them) and holds no child, and a new child, `child-payload`, runs to its exit. The driver runs from hv's ESP on each boot, and tells the second by a mark on the root disk. The bare-metal stick runs it too, as a test that asks its runner to reboot and run it again ([bare metal](bare-metal.md#tests)); its run on the test machine is deferred to v2, and unverified until then (#2071) |
| `child-tests-stick` | `child-tests` | The bare-metal stick's child tests run as its runner runs them ([bare metal](bare-metal.md#tests)): `child-test.sh` under each test's name, with the runner's environment, from a tree on hv's ESP as `hv-tools-tests` lays it out. A failing driver exits with status 1 and its reason last, and never writes port 0xf4; `child-test.sh` refuses a native boot; `child-triple-fault` passes over a stale partition of its own and leaves none; `map-stress`, stopped with SIGTERM while its child runs, leaves no partition but its child's output; and `root-reboot-children`'s first run asks to run again, with status 75, and leaves both of its children running |
| `child-perf` | `perf-hardening` | The exit-latency microbenchmarks (`perf-payload` under `hv-testvmm --bench`) and the guest-memory benchmark (`hv-testvmm --bench-map 256`) run, and every `perf:` line reaches the root's console, with the medians of the exits in nanoseconds; the numbers go to [performance](perf.md), and only a benchmark that fails fails the run. The driver and the payload come from hv's ESP |
| `windows-server` | `windows-child` | A Windows Server 2025 child reaches login (checked via EMS/SAC on serial); run manually or on a schedule. So far, a child boots from the image that `tools\new-windows-image.ps1` installs ([Windows images](windows-images.md)), which the scenario's `[local-disk]` gives the root, until SAC starts on its COM1; `hvctl stop` stops it. The child asks for stage A, OpenVMM's local APICs, whatever OpenVMM's default is, since nobody has run Windows in stage B yet (#2052). `child-linux`'s driver runs it, and fails the run if the partition restarts, which it does on a reset (`on_reset`). Without the image, xtask skips the scenario, so it's in no CI list. It needs VT-x, as the other child scenarios do. The install and the first boot under hv are deferred to v2 (owner, 2026-12-18; #2069), so it hasn't run |

## Fixtures

- **ACPI tables** from QEMU's q35 machine with `intel-iommu`, and from real hardware: the bare-metal test machine
  once it's available, which is deferred to v2 (#2053), and the development host's tables captured on Windows with
  ACPICA's `acpidump`, which needs administrator rights and may not show DMAR while Hyper-V runs.
- **Memory maps** from QEMU and from real hardware, for the frame ownership tests.
- Fixtures from real hardware identify the machine: OEM IDs, model strings, serial numbers. The repository is
  public, so a real-hardware fixture is committed only after scrubbing: identifying strings replaced, and checksums
  fixed. Raw dumps stay local and are never committed. A fixture or test from the bare-metal test machine also uses
  made-up IDs in place of the machine's own, such as its CPU signature and host bridge IDs, which reveal its
  generation ([bare metal](bare-metal.md#machine-record)).
- Fixtures are small binary files, marked binary in `.gitattributes`. Disk images and ISOs are never committed.

## Fuzzing

- `cargo-fuzz` targets cover ACPI parsing, ABI decoding, the guest page-table walker, and hypercall input handling.
- `fuzz/` holds the targets, as a workspace of its own outside the production crates. `cargo xtask fuzz <target>`
  builds and runs one in the build container on any host, `--list` lists them, and `--tmin` minimizes an input
  that failed (docker/README.md). `walker` compares hv-guest's translation and fetch with the reference model of its
  differential tests. `acpi-<table>` runs hv-acpi's parser of each table that hv reads, seeded with the tables of
  the QEMU fixtures. `hypercalls` runs hv-partition's partition, memory, and pool calls, as the root's VMCALLs reach
  them, over doubles of hv-partition's ports. `vmcall` starts from the root's VMCALL instead: its registers and input
  page, through hv-hypercall's dispatcher, over the same table and doubles, the VP, translation, event, and policy
  calls included. Both run the table on a platform with stage B or one without it, as each input picks, whichever
  hv's own is: they cover CreatePartition's stage B flag, which a platform without stage B refuses, and a stage B
  child's calls. For a stage B child's AssertVirtualInterrupt, `vmcall` scripts the double of the interrupt ports
  with the answer that the input picks, within what hv-vp's scan could give for the child's VPs: any set of them
  wakes, and the destination names none of them only if none wakes, and always for a child without VPs.
  `root` runs hv-partition's root policies (CPUID, CR0 and CR4, the exits that hv decides, XSETBV, the
  MSRs, with the shadow MTRRs, and port I/O) on what the root does and what its CPU reports, and checks what
  root-partition.md says the root may see and do; its seeds are the policy tests' cases and CPUID fixtures.
- `fuzz.yml` runs every target in `fuzz/` nightly, sharing 20 minutes, a minute each at least, and on demand; no
  pull request runs them ([CI](ci.md)).
- `fuzz/` depends on the crates that it fuzzes, so a change to their interfaces must keep its targets building, and a
  change to their dependencies changes `fuzz/Cargo.lock`: `cargo xtask lint` and `test` update it locally. CI checks
  `fuzz/` with `--locked`: until the update is committed, `lint` and `test` there leave `fuzz/` out, run the rest,
  and fail with the fix, `cargo update --workspace --manifest-path fuzz/Cargo.toml`. Since the container reads the
  checkout without writing to it, `cargo xtask fuzz` runs that update first, or in CI asks for it.
- hv-partition's port doubles (`crates/hv-partition/doubles/`) are the targets' too: its host tests and `fuzz/` compile
  the same files, so a port change that updates them keeps both building. The doubles name hv-partition as
  `hv_partition`, use only its public items, and import every other name themselves, never through `super`, so what
  builds in one builds in the other. The doubles of the root's identity maps keep their failures and what they hid in
  shared switches and sets, which a test or a fuzz run turns on and off and reads while the partition table owns the
  maps.
- `root-exits` runs the root's exits through hv-vp's handler (`hv_vp::root::handle`) on hv-virt's mock control
  block (`crates/hv-virt/tests/mock/`), as hv-vp's tests of children do, so it asserts the trait's preconditions too.
  It checks what the handler does with the root policies' answers against the SDM's instructions: the registers that
  it writes, the instruction that it completes or faults, what it asks of the CPU, and that no other register
  changes. Its seeds are hv-vp's tests.
- `child-call` runs hv-vp's decoding of a child's TLFS hypercall and its result value (`hv_vp::child::call`) on
  the registers, input page, and word count that the fuzzer picks, against an independent reading of the TLFS's
  calling convention and of `hv1_hypercall`'s input checks: both forms, a fast call's words, and the input page's
  room and alignment, in that order. Verus proves the decoding against hv-spec's; this checks both against the
  convention, which the run follows for fast path 1's flush calls.
- `amdvi-ivrs` runs hv-iommu's take of the IVRS (`hv_iommu::amdvi::ivrs::take`) on the fuzzer's tables, and checks
  each DeviceID's SysMgt against an independent model of Linux's parse of the device entries, and each range that hv
  refuses against the model's first. Its seeds are hv-iommu's tests and the QEMU fixtures' IVRS.
- The ACPI parsers must run for at least an hour without findings (`acpi-parse`).
- `perf-hardening` adds fuzzing of the guest-visible surfaces.
- Every finding becomes a regression test next to the unit tests.

## Windows guest images

The owner supplies a Windows Server 2025 evaluation ISO; it's never committed. The shortcut is to install it in a
local Hyper-V Gen2 VM: OpenVMM uses the same UEFI firmware (`mu_msvm`) and the same VMBus devices, so the installed
disk boots under OpenVMM. Convert the disk to raw or VHD1, and enable EMS/SAC on the serial port for headless checks.

## Rules

- Every todo adds or updates the tests and scenarios its change affects ("Done when" in PLAN.md §9.4).
- Unit tests live in `foo/tests.rs`, integration and property tests in `<crate>/tests/`, scenarios in
  `tests/scenarios/`, payloads in `tests/payloads/`, and throwaway probes in `tests/probes/`.
