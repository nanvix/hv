# ACPI fixtures

The ACPI tables that QEMU 11.1.0 (`q35`) and its bundled OVMF build, one directory per machine
configuration. Each `<SIGNATURE>.dat` file holds one table exactly as the firmware installed it: the
RSDP, the RSDT, the XSDT, and every table that the XSDT lists. `addresses.txt` gives the physical
address of each, one `<SIGNATURE> <address>` line per table, so tests can lay the tables out as the
firmware did and follow the addresses between them. The DSDT and FACS aren't captured: tests that
follow the FADT's addresses to them put stand-ins there.

| Directory | QEMU options | What it covers |
|---|---|---|
| `q35` | `-accel whpx -machine q35 -smp 4 -m 2G` | FADT, HPET, MCFG; a MADT with 4 local APICs; no DMAR |
| `q35-amd-iommu` | `q35` plus `-device amd-iommu` | An IVRS that describes one IOMMU twice, in a type 10h and a type 11h IVHD |
| `q35-iommu` | `q35` plus `-device intel-iommu,intremap=off` | A DMAR with one DRHD, an I/O APIC scope, and 5 PCI endpoint scopes |
| `q35-iommu-ir-ats` | `-accel tcg -machine q35,kernel-irqchip=split -smp 2 -m 1G -device intel-iommu,intremap=on,device-iotlb=on,eim=off` | A DMAR with `INTR_REMAP` set and an ATSR |
| `q35-smp1` | `-accel whpx -machine q35 -smp 1 -m 1G` | A MADT with 1 local APIC |
| `q35-smp2-max8` | `-accel whpx -machine q35 -smp 2,maxcpus=8 -m 1G` | A MADT with 8 local APICs, 2 of them enabled |
| `q35-numa` | `q35` plus two NUMA nodes (below) | An SRAT and a SLIT |

`q35-numa` adds `-object memory-backend-ram,id=m0,size=1G -object memory-backend-ram,id=m1,size=1G
-numa node,nodeid=0,cpus=0-1,memdev=m0 -numa node,nodeid=1,cpus=2-3,memdev=m1
-numa dist,src=0,dst=1,val=20`.

Interrupt remapping needs `kernel-irqchip=split`, which WHPX doesn't support, so
`q35-iommu-ir-ats` runs on TCG. The tables don't depend on the accelerator. QEMU doesn't build RMRRs,
so unit tests cover those.

## How they were captured

`capture.py` (Python 3, standard library only) boots OVMF to its built-in UEFI shell, with the serial
console on a local TCP socket. It runs the shell's `dmem` command to print the EFI system table, takes
the RSDP address from its "ACPI 2.0 Table" line, and then dumps the RSDP, the RSDT, the XSDT, and
every table they list with `dmem <address> <length>`. Each table goes to `<out>\<SIGNATURE>.dat`, and
its physical address to `<out>\addresses.txt`. A table file that an earlier capture left in `<out>` is
removed if this machine has no such table, so the directory holds exactly one machine's tables. QEMU
runs with `-nic none -display none`, the read-only `share\edk2-x86_64-code.fd`, and a scratch copy of
`share\edk2-i386-vars.fd`. For example, from this directory:

```powershell
python capture.py --qemu-dir "$env:LOCALAPPDATA\hv\tools\qemu\11.1.0" --out q35-iommu -- `
  -accel whpx -machine q35 -smp 4 -m 2G -device intel-iommu,intremap=off
```

The captures use QEMU's default CPU model: with `-cpu host` under WHPX, OVMF faults (`#GP`) when it
writes `IA32_FEATURE_CONTROL`.
