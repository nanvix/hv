# kernel-hv patches

`kernel-hv` is the pinned Azure Linux kernel with hv's configuration overlay (`../kernel-hv.config`) and the
patches here, nothing else. The owner allowed one source patch, the one below, as the only exception to a
configuration-only `kernel-hv` (2026-12-02). `../build.sh` applies every `*.patch` here, in name order, through
the spec's hook for local patches (`linux-kernel-test.patch`), and the build stops if one doesn't apply. A new or
changed patch bumps `release` in `../build.sh`.

Each patch is in `git format-patch` form, made against the kernel of the pinned source RPM (`azurelinux.kernel-srpm`
in `tools/versions.toml`), and bound for upstream Linux. Drop a patch once the pinned kernel carries it. The patches
are changes to Linux, under Linux's license, GPL-2.0-only.

| Patch | Why | Upstream |
|---|---|---|
| `0001-x86-apic-Keep-a-locked-x2APIC-usable-without-interru.patch` | hv's root has a locked x2APIC, no interrupt remapping, and no hypervisor bit in CPUID, so Linux hits the `BUG_ON()` in `setup_IO_APIC()` | Not sent yet |

The owner sends each patch upstream:
1. Apply it to a mainline tree with `git am`.
2. Add a `Signed-off-by`.
3. Check it with `scripts/checkpatch.pl`.
4. Send it to the addresses that `scripts/get_maintainer.pl` lists.
