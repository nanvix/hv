# Memory-map fixtures

The UEFI memory maps of QEMU's `q35` machine with OVMF, as the UEFI shell's `memmap -sfo` prints them:
one `MemoryMap` record per descriptor, with its type, first and last byte address, pages, and
attributes (in hex), in the firmware's order, which isn't sorted. `../fixtures.rs` classifies the
descriptors into hv-mm's regions as `RegionKind` documents, takes 16 MiB of hv memory from the largest
RAM region, and checks the frame table, the boot steps, and the pool on every map, the pool in each
RAM region larger than 16 pages, RAM above 4 GiB included.

| File | QEMU options | What it covers |
|---|---|---|
| `q35-512m.txt` | `-accel whpx -machine q35 -m 512M` | RAM well below the 32-bit PCI hole |
| `q35-2g.txt` | `-accel whpx -machine q35 -m 2G` | 2 GiB of RAM, all below 4 GiB |
| `q35-4g.txt` | `-accel whpx -machine q35 -m 4G` | 2 GiB below 4 GiB and 2 GiB from 4 GiB up, listed before the MMIO below 4 GiB |
| `q35-512m-iommu.txt`, `q35-2g-iommu.txt`, `q35-4g-iommu.txt` | the same, plus `-device intel-iommu,intremap=off` | The same maps: the IOMMU's registers (at 0xfed90000, which its DMAR gives) aren't in the memory map, so hv claims them |
| `q35-512m-tcg.txt` | `-accel tcg -machine q35 -cpu max -m 512M`, as CI boots hv | The `max` CPU model is AMD's under TCG, so the map ends with the HyperTransport hole that QEMU reserves for AMD CPUs, 0xfd00000000–0xffffffffff, just below the 40-bit limit: it takes no codes in the table |

q35 keeps all RAM below 4 GiB up to 2.75 GiB; from there on, it splits RAM at 2 GiB. Every map leaves out
the legacy range 0xa0000–0xfffff, marks the PCIe configuration window (0xe0000000, 256 MiB) `Reserved`,
and marks the flash (0xffc00000, 4 MiB) `MemoryMappedIO`.

## How they were captured

`capture.py` (Python 3, standard library only) boots OVMF to its built-in UEFI shell, with the serial
console on a local TCP socket. It runs `memmap -sfo`, writes the records without the terminal's escape
sequences, and powers the machine off with `reset -s`. QEMU runs with `-nic none -display none`, the
read-only `share\edk2-x86_64-code.fd`, and a scratch copy of `share\edk2-i386-vars.fd`. For example,
from this directory:

```powershell
python capture.py --qemu-dir "$env:LOCALAPPDATA\hv\tools\qemu\11.1.0" --out q35-2g-iommu.txt -- `
  -accel whpx -machine q35 -m 2G -device intel-iommu,intremap=off
```

The captures use QEMU 11.1.0 and its bundled OVMF: without a boot device, the OVMF of the 11.2.0-rc0
build stops in its boot manager instead of starting the shell. They use QEMU's default CPU model, except
the TCG map, which uses `max` as CI does; under TCG, the shell takes longer to start (`--timeout 600`).
The boot-services ranges are the shell's allocations, where hv's maps hold hvloader's instead; the RAM,
reserved, and MMIO ranges are the machine's.
