# Nested SVM probe under QEMU TCG

Results of `svm-probe` (docs/PLAN.md §7.6, and §9.4's `svm-backend`). The question: does QEMU's software emulator,
TCG, with `+svm,+npt`, give a hypervisor (L1) what hv's SVM backend needs to run its partitions (L2), so that the
hosted CI runners, which run QEMU under TCG ([ci.md](ci.md)), can run SVM scenarios? The probe is throwaway code in
`tests/probes/svm-probe`: a bare-metal ELF that QEMU's `-kernel` boots through the Verus spike probe's PVH entry,
whose linker script and COM1 output it reuses. It runs on one CPU, prints a line per check on COM1, and ends the run
through `isa-debug-exit`: QEMU exits with 33 when every check passed, 35 otherwise.

## Verdict

**Hosted CI can run SVM scenarios under TCG, if hv's SVM backend works without the SVM features that TCG lacks.**

- Everything that a backend needs to run a partition works: VMRUN with nested paging; the CPUID, HLT, I/O, CR, and
  exception intercepts with their exit information; event injection and EXITINTINFO; the INTR and VINTR intercepts
  and virtual interrupts; CLGI and STGI; VMLOAD and VMSAVE; TSC_OFFSET; and VMRUN's consistency checks. Every check
  passed on three QEMU builds, CI's among them, with the same values.
- TCG offers three SVM features: nested paging, VGIF, and the VMCB address check (CPUID 8000_000Ah EDX = 1001_0001h).
  For the others, QEMU warns "TCG doesn't support requested feature" and leaves them out. Recent AMD processors report
  most of them, so a backend that requires one can't run under TCG. To run there, it must do without:
  1. **next-RIP saving** (NRIPS): it advances RIP past an intercepted instruction itself, to EXITINFO2 for IN and
     OUT, and by the instruction's length otherwise, which it must decode, since prefixes can lengthen even CPUID;
  2. **decode assists**: for MMIO emulation, it fetches the instruction bytes of a nested page fault through L2's page
     tables, and it decodes a MOV to or from a CR itself;
  3. **flush by ASID**: it invalidates with TLB_CONTROL 1 or INVLPGA;
  4. **vNMI, TSC scaling, AVIC, and VMCB clean bits**: it tracks NMI blocking through the IRET intercept, keeps
     TSC_OFFSET alone, and lets every VMRUN reload the whole VMCB.

  Those fallbacks would run only under TCG, unless hv also uses them on hardware, so they'd be tested only in CI.
  **The owner's decision (2026-12-03):** hv's SVM backend does without next-RIP saving, decode assists, flush by
  ASID, and vNMI, on hardware too, through the fallbacks above. One code path then runs everywhere, and CI runs the
  backend's SVM scenarios under TCG.
- TCG flushes its TLB on every VMRUN, whatever the ASID and TLB_CONTROL. CI under TCG therefore can't catch a missing
  TLB invalidation; those bugs show only on AMD hardware, so a manual run on an AMD machine checks the backend's TLB
  behavior.
- An exit's round trip costs about 14 to 36 µs under TCG on the development host: 40,000 to 104,000 TSC ticks for a
  CPUID exit, over 100,000 of them. TCG's TSC runs at about the host's 2.9 GHz (the checks' ticks against the run's
  wall-clock time), and the spread follows the host's load.

## Setup

| | |
|---|---|
| Host | Windows 11 with Hyper-V on an Intel Alder Lake laptop. TCG emulates an AMD CPU whatever the host's |
| QEMU | 11.1.90 (`v11.2.0-rc0-12131-gc96bb3027c-dirty`), the pin in `tools/versions.toml`; 11.1.0 (`v11.1.0-12130-ge470268ff4`); and CI's, Ubuntu 26.04's 10.2.1 (`1:10.2.1+ds-1ubuntu3.3`), in an `ubuntu:26.04` container |
| CPU | `-cpu max,+svm,+npt`: TCG's `max` model is an `AuthenticAMD` CPU |
| Machine | q35, 1 vCPU, 256 MiB |

```powershell
qemu-system-x86_64.exe -accel tcg -machine q35 -cpu max,+svm,+npt -smp 1 -m 256M `
  -kernel tests\probes\svm-probe\target\x86_64-unknown-none\debug\svm-probe `
  -serial file:serial.log -device isa-debug-exit,iobase=0xf4,iosize=0x04 `
  -display none -monitor none -nic none -no-reboot
```

- To rerun: `tests/probes/svm-probe/run.ps1` builds the probe and runs it on the pinned QEMU, or on the one in
  `-QemuDir`.
- With CI's QEMU: mount the probe's `target\x86_64-unknown-none\debug` at `/probe` in an `ubuntu:26.04` container,
  install `qemu-system-x86`, and run the command above with `-kernel /probe/svm-probe -serial stdio`.

## How the probe works

- L1 enables EFER.SVME, points VM_HSAVE_PA at a page, and sets up one VMCB per check: a 64-bit L2 at CPL 0 on L1's
  page tables, GDT, and control registers, with ASID 1, nested paging, and intercepts for CPUID, HLT, every I/O port,
  shutdown, VMRUN, VMMCALL, #UD, #DF, #GP, and #PF.
- The nested tables map the first GiB to itself in 2 MiB pages, user-accessible since nested paging treats every
  access as a user access, but for a hole at 3FE0_0000h. They map 2 MiB at 128 MiB in 4 KiB pages, which the TLB
  checks remap.
- L2 runs short snippets that end in HLT. The probe's VMRUN wrapper keeps only RAX and RSP of L2's registers, which the
  VMCB holds, so a snippet sets the registers that it needs after an exit that L1 resumes.
- For VMRUN outside long mode, L2 runs in 32-bit protected mode instead, from a CPUID that exits: with paging off and
  EFER.LME set, and with 32-bit paging on a page directory that maps the first GiB in 4 MiB pages. Each of these runs
  flushes every translation at VMRUN (TLB_CONTROL 1), so that none reaches the CPUID through an earlier run's
  translation ([below](#cr3-outside-long-mode)).
- L1 masks the 8259 PICs and LINT0, so that only its self-IPIs, on vector 40h, interrupt it.

## Results

The results are the same on all three QEMU builds.

| # | Item | Result | Evidence |
|---|---|---|---|
| 1 | SVM | PASS | CPUID 8000_0001h ECX[2] is set and VM_CR is 0 (SVMDIS clear). EFER reads 1500h with SVME set |
| 2 | CPUID 8000_000Ah | info | EAX = 1 (revision 1), EBX = 10h (16 ASIDs), EDX = 1001_0001h: NP, VGIF, and SvmeAddrChk |
| 3 | CPUID and HLT exits | PASS | Exits 72h and 78h, with RIP at the instruction and EXITINFO1/2 = 0 |
| 4 | I/O exits | PASS | `OUT 80h, AL`: exit 7Bh, EXITINFO1 = 80_0010h (port 80h, 8 bits, OUT), EXITINFO2 = the next RIP. `IN AL, DX`: EXITINFO1 = 80_0011h. Resuming at EXITINFO2 runs the next instruction. The address-size and segment fields read 0 |
| 5 | Nested page fault | PASS | A read in the hole: exit 400h, EXITINFO1 = 1_0000_0004h (the final translation, a user read, not present), EXITINFO2 = the guest-physical address |
| 6 | Next RIP | not offered | NRIPS is clear, and nRIP stays 0 after CPUID, HLT, and OUT |
| 7 | Decode assists | not offered | The nested page fault fetched 0 instruction bytes. A MOV to CR3 exits (13h) with EXITINFO1 = 0: no GPR |
| 8 | EXITINTINFO | PASS | An external interrupt through EVENTINJ, with L2's IDT in the hole, exits 400h at the IDT entry's address with EXITINTINFO = 8000_0031h. After a delivered virtual interrupt, EXITINTINFO reads 330h with its valid bit clear, so a backend must test bit 31 |
| 9 | Consistency checks | PASS | VMRUN exits with VMEXIT_INVALID (-1) for ASID 0, the VMRUN intercept clear, EFER.SVME clear, and CR0.NW without CR0.CD. The save area's RIP then holds another value, so a backend must rewrite a refused VMCB's state |
| 10 | ASIDs and TLB_CONTROL | PASS | A nested-table remap reaches L2 at the next VMRUN even with the same ASID and TLB_CONTROL 0: TCG flushes its TLB on every VMRUN. TLB_CONTROL 1 and a new ASID see the remap too, and INVLPGA runs. Flush by ASID isn't offered |
| 11 | VMLOAD, VMSAVE | PASS | VMLOAD loads KernelGsBase and LSTAR, and VMSAVE stores KernelGsBase. VMLOAD sign-extends a non-canonical KernelGsBase from bit 56: 1111_2222_3333_4444h loads as FF11_2222_3333_4444h |
| 12 | CLGI, STGI | PASS | With GIF clear and RFLAGS.IF set, a self-IPI waits for STGI |
| 13 | INTR intercept | PASS | With V_INTR_MASKING and L1's RFLAGS.IF set, a pending self-IPI exits L2 at once (60h), and L1 takes it after STGI |
| 14 | Virtual interrupts | PASS | A V_IRQ request for vector 30h at priority Fh exits on the VINTR intercept (64h) after L2's STI and its shadow. Without the intercept, L2's IDT handler gets vector 30h, and V_IRQ clears |
| 15 | TSC offset | PASS | With TSC_OFFSET = 2^40, L2's RDTSC lies between L1's before and after VMRUN, plus the offset |
| 16 | TSC scaling | not offered | TscRateMsr is clear |
| 17 | Exit cost | info | 40,000 to 104,000 TSC ticks for a CPUID exit's round trip, over 100,000 of them |

## CR3 outside long mode

hv-hwspec's model of VMRUN's checks reads the APM's "Any MBZ bit of CR3 is set" (Vol. 2 §15.5.1) conservatively
outside long mode, where CR3 holds 32 bits (§5.2.1): there, it refuses a CR3 that sets any of bits 63:32. So hv's
entry checks refuse the root's step out of long mode that clears CR0.PG while CR3 still holds page tables at or above
4 GiB, and the APM doesn't say whether VMRUN refuses that state (#2563). The probe runs L2 in 32-bit protected mode,
from a CPUID that exits, with paging off and EFER.LME set, as right after that step, and then with 32-bit paging. Each
runs first with a CR3 below 4 GiB, which every environment below ran to its CPUID (a check), and then with bit 32,
the first bit at or above the physical-address width that CPUID reports, and bit 63 set in turn. An INFO line reports
each of those with its exit: refused (VMEXIT_INVALID), ran L2 to its CPUID (the CPUID exit at the CPUID's address),
or exited before the CPUID. An environment's answer is its own emulation of VMRUN's checks, not the processor's:

| Environment | Kind | Bit 32 | The width's bit | Bit 63 | Evidence |
|---|---|---|---|---|---|
| QEMU's TCG: 11.1.90, the pin, and CI's, Ubuntu 26.04's 10.2.1 | Emulated | Runs L2 to its CPUID | Refused (bit 40) | Refused | A local run; CI's `svm-probe` step prints the lines |
| KVM's nested SVM, on the KVM lane's AMD runners | Nested | Runs L2 to its CPUID | Refused (bit 48) | Refused | KVM lane run [50413317689](https://github.com/nanvix/hv/actions/runs/50413317689), its five AMD jobs |
| Hyper-V's nested SVM, under WHPX on an AMD host | Nested | Refused | Refused (bit 40) | Refused | A local run |
| AMD's processors | Hardware | Unverified until v2's physical runs | | | |

Each environment answered the same in both modes, and no run exited before its CPUID. Where VMRUN ran L2 with 32-bit
paging and bit 32 set, what the run to the CPUID shows differs by environment:
- under TCG, that its walk used CR3's bits 31:12, as QEMU's 32-bit walk does
  ([`excp_helper.c`](https://github.com/qemu/qemu/blob/v11.2.0/target/i386/tcg/system/excp_helper.c#L313));
- on the lane, only that KVM accepted the state: KVM's own VMRUN runs under Azure's hypervisor, for which Ubuntu's
  Azure kernels first clear a guest's CR3 bits from 32 up to below the width (below), so the run doesn't show how KVM
  or a processor would walk such a CR3.

The emulations' sources say as much:
- QEMU's `helper_vmrun` refuses a CR3 that sets a bit at or above the width if `env->efer & MSR_EFER_LMA`, a test that
  comes before it loads the guest's EFER, and so reads L1's, which a 64-bit hypervisor has set: TCG makes that check
  in every guest mode, and none below the width
  ([v11.2.0](https://github.com/qemu/qemu/blob/v11.2.0/target/i386/tcg/system/svm_helper.c#L317-L320); 10.2.1's is
  the same).
- KVM's checks of the guest's state test CR3 only with EFER.LME and CR0.PG set
  ([v7.3](https://github.com/torvalds/linux/blob/v7.3/arch/x86/kvm/svm/nested.c#L457-L460)), but loading it refuses
  a bit at or above the guest's width in every mode
  ([`nested_svm_load_cr3`](https://github.com/torvalds/linux/blob/v7.3/arch/x86/kvm/svm/nested.c#L714-L718)), which
  KVM's VMRUN reports as VMEXIT_INVALID.
- Hyper-V's refusal is known upstream as "an overly strict CR3 VMCB check done by Hyper-V"
  ([KVM RFC](https://lore.kernel.org/kvm/20240319163456.133942-1-vkuznets@redhat.com/)), though the RFC's example CR3
  also sets PCID bits; the WHPX run above isolates bit 32. Ubuntu's Azure kernels work around it: before KVM's own
  VMRUN, they clear the bits of a guest's CR3 from 32 to below the width outside long mode
  ([LP #2106673](https://bugs.launchpad.net/bugs/2106673)).
