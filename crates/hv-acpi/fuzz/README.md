# hv-acpi fuzz targets

[cargo-fuzz](https://github.com/rust-fuzz/cargo-fuzz) targets for the ACPI parsers, one per table:
`rsdp`, `rsdt`, `xsdt`, `dmar`, `madt`, `fadt`, `mcfg`, `hpet`, and `srat`. Each target parses its
input twice: as it is, and fixed up into a table with the right signature, length, and checksum, so
that the fuzzer also explores what comes after the header checks. It then walks every entry,
including DMAR device scopes and their paths. Verus already proves that the parsers can't panic or
read out of bounds; fuzzing checks that end to end, with overflow checks and AddressSanitizer on.

cargo-fuzz needs a nightly toolchain and Linux, so the targets run in a container of the pinned Azure
Linux 4 image. `run.sh` installs the nightly toolchain and cargo-fuzz pinned in `[fuzz]` of
`tools/versions.toml` (cached in the `hv-fuzz-acpi-cache` volume), seeds each target's corpus with the
QEMU fixtures in `../tests/fixtures`, and runs all the targets in parallel. From the repository root:

```powershell
docker run --rm --name hv-fuzz-acpi --cpus 6 --memory 8g `
  -v "${PWD}:/src:ro" -v hv-fuzz-acpi-cache:/cache -v hv-fuzz-acpi-work:/work `
  -v "${PWD}\target\fuzz\hv-acpi:/out" `
  mcr.microsoft.com/azurelinux/core:4-2026113001@sha256:54e137d45452d6fd9a2380832bdd27443fe8aca4a91f00ddd5ce741e2c7a1773 `
  bash /src/crates/hv-acpi/fuzz/run.sh 3600
```

The argument is the run time of each target, in seconds; target names after it select a subset. The
corpora stay in the `hv-fuzz-acpi-work` volume between runs. Each target's log and artifacts land in
`target\fuzz\hv-acpi`, replacing the previous run's, and the script exits non-zero if any target fails
or finds a crash, a timeout, an OOM, or a leak. libFuzzer also writes `slow-unit-*` files for inputs
that took more than 10 seconds; on a busy machine that usually means the container stalled, so the
script reports them without failing. Rerun such an input to check it.
