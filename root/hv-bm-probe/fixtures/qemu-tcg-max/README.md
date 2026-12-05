# QEMU's `-cpu max` under TCG

`cpu0.txt` is CPU 0's CPUID as the probe recorded it (`cpuid/cpu0.txt`) on a native boot of the
bare-metal stick under QEMU 11.1's q35, with TCG, `-cpu max`, and `-smp 4,sockets=1,cores=2,threads=2`.
TCG's CPU is QEMU's own ("QEMU TCG CPU version 2.5+"), so its leaves say nothing about the host that ran
QEMU.

QEMU's four CPUs differ only in their APIC IDs: leaf 01H's EBX[31:24], leaf 0BH's EDX, and leaf
8000001EH. The tests derive CPUs 1 to 3 from CPU 0 by setting the first two, which hv reads
(`testing::qemu_cpus`).
