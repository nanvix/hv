# hv

hv is an x86-64 type-1 hypervisor written in Rust and verified with
[Verus](https://github.com/verus-lang/verus). It boots through UEFI on bare metal and under QEMU, runs a
privileged Azure Linux 4 root partition, and isolates the child partitions that the root creates and manages:
Linux first, then Windows Server 2025.

- Plan and status: [docs/PLAN.md](docs/PLAN.md)
- Architecture: [docs/architecture/](docs/architecture/)
- Development setup (Windows): [docs/dev-setup.md](docs/dev-setup.md)

OpenVMM, the VMM that runs hv's children, is the `third_party/openvmm` submodule: clone with
`git clone --recurse-submodules`, or run `git submodule update --init` in an existing clone.

## License

MIT, see [LICENSE](LICENSE). `hvdrv`, the Linux kernel module, is dual-licensed MIT/GPL.
