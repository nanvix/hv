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
