# hv-guest fuzz target

A [cargo-fuzz](https://github.com/rust-fuzz/cargo-fuzz) target, `differential`, that compares
hv-guest's translation and instruction fetch with the reference model of the differential tests
(`../tests/reference`). The guest's memory is the input's first 64 8-byte words, repeated through the
guest-physical address space, so the fuzzer writes the paging-structure entries itself. The rest of the
input drives the differential tests' scenario generator, then picks the PDPTE registers, the address
where readable memory ends, and how the words repeat: all 64 every 512 bytes, or 8 per frame every 64
bytes, by the frame's number modulo 8, so that a walk or a fetch that reads the wrong frame reads other
values. Verus proves the walker against hv-hwspec's models; fuzzing checks both the models and the code
against an independent reading of the SDM, with overflow checks and AddressSanitizer on.

cargo-fuzz needs a nightly toolchain and Linux, so the target runs in a container of the pinned Azure
Linux 4 image. `run.sh` installs the nightly toolchain and cargo-fuzz pinned in `[fuzz]` of
`tools/versions.toml` (cached in the `hv-fuzz-guest-cache` volume) and runs fuzzing jobs in parallel,
sharing one corpus. From the repository root:

```powershell
docker run --rm --name hv-fuzz-guest --cpus 5 --memory 8g `
  -v "${PWD}:/src:ro" -v hv-fuzz-guest-cache:/cache -v hv-fuzz-guest-work:/work `
  -v "${PWD}\target\fuzz\hv-guest:/out" `
  mcr.microsoft.com/azurelinux/core:4-2026113001@sha256:54e137d45452d6fd9a2380832bdd27443fe8aca4a91f00ddd5ce741e2c7a1773 `
  bash /src/crates/hv-guest/fuzz/run.sh 3600 4
```

The arguments are the run time in seconds and the number of jobs (4 by default). The corpus stays in
the `hv-fuzz-guest-work` volume between runs. The jobs' logs and artifacts land in
`target\fuzz\hv-guest`, replacing the previous run's, and the script exits non-zero if a job fails or
finds a crash, a timeout, an OOM, or a leak. libFuzzer also writes `slow-unit-*` files for inputs that
took more than 10 seconds; on a busy machine that usually means the container stalled, so the script
reports them without failing. Rerun such an input to check it.
