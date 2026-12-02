# Linux setup-header fixtures

Each `.bin` file is the setup header of a real bzImage: the bytes from offset `0x1f1` to the end
of the header, `0x202` plus the jump offset at `0x201` (`0x26c` for these kernels). That's all that
`hv_boot::linux::header::parse` reads. The rest of the image, the kernel's GPL-licensed setup and
protected-mode code, stays out of the repository. `tests/linux_header.rs` rebuilds an image of the
real length around each header.

| File | Kernel | Image length | vmlinuz SHA-256 |
|---|---|---|---|
| `azl4-6.18.64-1.1.bin` | Azure Linux 4, `kernel-core-6.18.64-1.1.azl4.x86_64` | 16403304 | `cf39c504b9e358356d4315361fee77b3addbd27e8c925c4221592e995e8a5a3e` |
| `azl4-hv-6.18.64-1.1.bin` | `kernel-hv-core-6.18.64-1.1.hv.azl4.x86_64`, built by `azurelinux-images` from the same source with hv's config overlay | 16525560 | `c7aa7707bb1d72fcc10ffc09872eed82ea7ddbefb178444e495fface7606c1f2` |
| `azl3-6.6.162.1-1.bin` | Azure Linux 3.0, `kernel-6.6.162.1-1.azl3.x86_64` | 15260008 | `d5ed175d110e6fc7108801866f126ecfbe532fedc6eb5e47855299293cc4f1b2` |

The `kernel-hv` build isn't reproducible bit for bit, so another build of it has a different hash
and slightly different sizes.

To capture a header, extract the vmlinuz from its package and cut the header out of it. For the
Azure Linux 4 kernel, from the repository root:

```sh
docker run --rm -v "$PWD/crates/hv-boot/tests/fixtures/linux:/out" \
  mcr.microsoft.com/azurelinux/core:4-2026113001 sh -c '
    cd /tmp && dnf -q -y install cpio && dnf -q download kernel-core-6.18.64-1.1.azl4 &&
    rpm2cpio kernel-core-*.rpm | cpio -idm --quiet "./lib/modules/*/vmlinuz" &&
    dd if=$(echo lib/modules/*/vmlinuz) of=/out/azl4-6.18.64-1.1.bin bs=1 skip=497 count=123'
```

`skip=497` is `0x1f1`, and `count=123` is `0x26c - 0x1f1`, the header length that these kernels
declare. The Azure Linux 3.0 kernel comes from `mcr.microsoft.com/azurelinux/base/core:3.0` with
`tdnf install --downloadonly kernel`, at `/boot/vmlinuz-6.6.162.1-1.azl3`.
