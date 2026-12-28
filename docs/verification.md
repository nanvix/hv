# Verification

hv is verified with [Verus](https://github.com/verus-lang/verus) ([PLAN.md](PLAN.md) §6). This page is
the source of truth for how verified crates are set up, verified, built, and tested; `cargo xtask verify`,
`cargo xtask lint`, and `cargo xtask test` run the commands below. The sample verified crate,
`tests/probes/verus-spike/bitmap` (a bitmap frame allocator), is the template to copy.

## Toolchain

| Component | Version | Notes |
|---|---|---|
| Verus | `0.2026.11.29.f823b28` | `verus`, `cargo-verus`, `rust_verify`, and Z3 4.16.0, from the release zip for the host (`tools/versions.toml`) |
| `vstd` | `0.0.0-2026-11-29-0413` | From crates.io: the version `cargo verus toolchain list` names for the Verus release |
| Rust | 1.100.0 | `rust-toolchain.toml`; the Verus release's toolchain |
| verusfmt | 0.7.4 | `tools/versions.toml` |

Run every `cargo verus` command with:

- the release directory on `PATH`, so that cargo finds `cargo-verus`: on Windows,
  `%LOCALAPPDATA%\hv\tools\verus\<version>\verus-x86-win\`, and `verus-x86-linux/` on Linux;
- `VERUS_Z3_PATH` set to the release's `z3` (`z3.exe` on Windows). When it's unset, the `verus` driver sets
  it for its own child processes only, so cargo records the variable in its fingerprints and finds it
  changed on the next run: every run then re-verifies vstd and every verified crate from scratch.

## Verified crates

A verified crate is a workspace member that opts in through its manifest:

```toml
[package]
name = "hv-example"
version.workspace = true
edition.workspace = true
rust-version.workspace = true
license.workspace = true
repository.workspace = true
publish.workspace = true

[dependencies]
vstd = { workspace = true }   # add `features = ["alloc"]` if the crate allocates

[package.metadata.verus]
verify = true

[package.metadata.hv]
rlimit = 10                   # the crate's budget, see below

[lints]
workspace = true
```

The workspace pins vstd and the VerusSync macros, and declares the cfgs that Verus sets:

```toml
[workspace.dependencies]
verus_state_machines_macros = "=0.0.0-2026-11-29-0413"
vstd = { version = "=0.0.0-2026-11-29-0413", default-features = false }

[workspace.lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(verus_keep_ghost)", "cfg(verus_keep_ghost_body)", "cfg(verus_only)"] }
```

- **Edition 2024** works: verified crates inherit the workspace edition. A standalone `verus <file>` run
  needs `--edition=2024` to match them, since it otherwise compiles an older edition, where let chains are
  an error and `gen` isn't reserved.
- **`no_std`:** vstd without its default features is `no_std`, and its `alloc` feature adds the `Vec` and
  `Box` specifications. Never enable `std`: Cargo unifies features across the build, and the bare-metal
  targets have no `std`.
- **Verified dependencies** are ordinary Cargo dependencies. cargo-verus verifies them too and gives each
  dependent their exported specifications (`.vir` files next to the `.rlib`).
- **Concurrency protocols** are VerusSync tokenized state machines
  ([architecture](architecture/verification.md#concurrency-proofs)). A crate that defines one also depends
  on `verus_state_machines_macros = { workspace = true }`, the release that matches vstd. The
  `tokenized_state_machine!` expansion tests a third cfg, `verus_keep_ghost_body`, which the workspace
  declares with the other two.
- **Metadata keys** are hyphenated in this release: `verify`, `no-vstd`, `is-vstd`, `is-core`,
  `is-builtin`, `is-builtin-macros`, and `fmt-as-rust`, plus `trusted_crates`.
- **Verified for `x86_64-unknown-none`**, the target hv runs on, so results don't depend on the host.

### Module layout

Each module `foo` follows [CONTRIBUTING.md](../CONTRIBUTING.md). With Verus:

| File | Contents |
|---|---|
| `foo.rs` | `#[cfg(verus_keep_ghost)] mod proofs;`, `#[cfg(verus_keep_ghost)] pub mod spec;`, and `#[cfg(test)] mod tests;`, then the code and its contracts inside `verus! { … }` |
| `foo/spec.rs` | Spec functions, `View` impls, and invariants. An invariant over private fields is `pub open(super) spec fn wf(&self)`: anyone can name it, and only `foo` and its children see its body. `spec` is public when public contracts use its items |
| `foo/proofs.rs` | Lemmas, as `pub(super) proof fn lemma_…`. Bit-level facts are `#[verifier::bit_vector]` lemmas |
| `foo/protocol.rs` | For code that follows a concurrency protocol through ghost atomics: the VerusSync machine (`tokenized_state_machine!`), with its fields, transitions, invariants, and `#[inductive]` proofs. Those proofs call `foo/proofs.rs`'s lemmas by full path (`crate::foo::proofs::lemma_…`), since the machine expands into a module of its own. The file starts with `#![allow(dead_code, non_snake_case)]`: only ghost code reads the machine's fields, and its module is named after the machine |
| `foo/tests.rs` | Unit tests: plain Rust outside `verus!`, run with the ghost code erased |
| `<crate>/tests/` | Integration and property tests against the public API |

Plain builds erase the ghost code ([pipeline](#build-pipeline)), which shapes a few rules:

- **Ghost-only modules** (`spec`, `proofs`) are declared under `#[cfg(verus_keep_ghost)]`: Verus sets it
  in its verification and compile passes, and vstd gates its own ghost-only modules with it. Plain builds
  skip these modules, so their imports, and their impls of vstd traits that exist only under Verus
  (`vstd::std_specs`), need no cfg of their own. `foo.rs` names their items by path
  (`spec::num_free(self@)`, `proofs::lemma_new(..)`); a ghost-only import in a module with executable
  code carries `#[cfg(verus_only)]`. Neither cfg ever guards executable code, and a gated module holds no
  executable items or impls: either would let the binary differ from the verified code.
- **Protocol modules** are declared without a cfg (`mod protocol;`), unlike `spec` and `proofs`: the
  executable structs name the machine's token types in their `Tracked<…>` fields, so plain builds compile
  the machine too, with its ghost code erased. A field that only ghost code reads still counts as unused
  there, so it carries `#[allow(dead_code)]` with a comment saying why.
- **A parameter used only in contracts** is unused once they're erased, and clippy rejects it. Pass it
  as `Ghost<T>` instead.
- **Mutable references** use this release's syntax: `requires` clauses name the entry value (`*x` or
  `*old(x)`), and `ensures` clauses say `old(x)` or `final(x)`, for example `final(self)@`.
- **`global layout usize is size == 8;`** lets proofs assume a 64-bit `usize`, and plain builds check it
  with a static assertion. But `cargo xtask verify` rejects it in a crate without trusted items, which it
  verifies with `--no-cheating`, and its expansion trips `unused_braces` in plain builds, so keep widths
  explicit instead (see [Budgets and proof stability](#budgets-and-proof-stability)).

### Pitfalls

Verus `0.2026.11.29.f823b28` and verusfmt 0.7.4 get these wrong or surprising:

- **An `exists` nested under `||`:** Z3 may fail to prove such a goal even when a hypothesis gives the
  witness. Split the cases first (an `if`, or a lemma per case), and in each case take the witness from
  the hypothesis (`let w = choose|w| p(w);`) and assert the goal's body for it.
- **`==` on a derived enum:** in executable code, Verus doesn't know what a `#[derive(PartialEq)]`
  comparison returns, so a contract such as `ensures r == (x == y)` fails. Compare with `match` or
  `matches!`, which it understands.
- **Constants written as shifts:** proofs don't see the value of `const X: u64 = 1 << 16;`, so a
  contract such as `ensures r == 65536` fails. Write the literal: `0x1_0000`.
- **Ghost-only dependencies:** a crate that uses a dependency only in ghost-only modules (a spec crate
  whose modules are all gated, say) doesn't use it in plain builds, and Cargo warns
  (`cargo::unused_dependencies`). Add `use vstd as _;` (or the dependency's name) to `lib.rs`.
- **vstd's `Set` and `Map` are finite:** `Set::new(f)` returns an `Option<Set<A>>`, which is `None` when
  `f` holds for infinitely many values, and `Map::new` takes the domain as a `Set` (`Map::new(dom, f)`).
  For possibly infinite sets and maps, use `ISet` and `IMap`.
- **verusfmt** writes an array repeat expression without the space, `[0;N]`: keep its output, since
  rustfmt doesn't format inside `verus!`. It also adds a blank line after a comment that directly follows
  an `if` block, which moves a `// SAFETY:` comment there one line away from its `unsafe` block. clippy's
  `undocumented_unsafe_blocks` still finds the comment.

### hv-abi in verified code

`hv-abi` is plain Rust, so Verus knows none of its items. Verified crates use it through `hv-abi-verus`,
which re-exports each hv-abi module under the same name, and depend on that crate only:

- **Types:** `hv-abi-verus` gives each hv-abi type a transparent external type specification, in the
  module's ghost-only `spec.rs`. Verus then sees the type's fields, which must all be public, and assumes
  nothing else. Verus accepts one specification per type in a build, so no other crate specifies hv-abi
  types: a second one fails with "duplicate specification".
- **Constants:** Verus can't evaluate hv-abi's constants, so `hv-abi-verus` defines them again as verified
  constants with the same names, next to a compile-time assertion that checks each against hv-abi. An
  associated constant becomes a constant in a module named after its type:
  `hv_abi_verus::boot::memory_type::CONVENTIONAL` for `MemoryType::CONVENTIONAL`.
- **Comparisons** use the fields, as in `t.0 == memory_type::CONVENTIONAL.0`: `==` on an hv-abi type calls
  its derived `PartialEq`, which Verus knows nothing about, so it proves nothing.
- **Methods** of hv-abi have no specifications, and verified code doesn't call them.
- **Functions** whose output verified code models are defined again as verified functions, whose
  postconditions give the model that the module's `spec.rs` defines, next to a compile-time assertion that
  checks each against hv-abi's for every input hv uses: `tlfs::hypercall_code`, for both hypercall
  instructions.
- **A new hv-abi type or constant** that verified code needs gets its specification or verified copy in
  `hv-abi-verus`, and each specification a row under "Library specifications" in [TRUSTED.md](TRUSTED.md).

## Commands

| Task | Command |
|---|---|
| Verify a crate, alone, under its budget | `cargo verus focus -p <crate> --all-features --check-toolchain --target x86_64-unknown-none -- --expand-errors --rlimit <budget>` |
| Verify a crate and its verified dependencies | `cargo verus verify -p <crate> --check-toolchain --target x86_64-unknown-none` |
| Verify one module | `cargo verus focus -p <crate> --all-features --target x86_64-unknown-none -- --verify-module <module>` |
| Verify one function | `cargo verus focus -p <crate> --all-features --target x86_64-unknown-none -- --verify-only-module <module> --verify-function <name>` |
| Build | `cargo build -p <package> --target <target>`: plain cargo |
| Test | `cargo test -p <crate>`: plain cargo, on the host |
| Lint | `cargo clippy -p <crate> --all-targets -- -D warnings` on the host, and `cargo clippy -p <crate> --target x86_64-unknown-none -- -D warnings` (no `--all-targets`: that target has no `test` crate) |
| Check formatting | `cargo fmt --all --check`, and `verusfmt --check --verus-only <files>` for verified crates |

- **Argument order:** cargo-verus's own options (`-p`, `--check-toolchain`, `--fwd-verus-args-to`,
  `--release`, …) come first, then cargo's (`--target`, `-j`), then `--` and Verus's. cargo-verus passes
  everything from its first unknown option on to cargo.
- **`focus`** verifies only the named crate, so each crate is verified once, under its own budget. It
  builds the dependencies without verifying them, in a separate target directory
  (`target/verus-partial`), and gives the Verus options to the named crate only (`--fwd-verus-args-to
  roots` is its default). `--verify-module` and `--verify-function` need it.
- **`verify`** runs `cargo check` with `RUSTC_WRAPPER=verus`, and verifies every verified dependency too:
  vstd (2,095 functions) once per target directory, and the workspace crates that the named crate uses.
  Give every run the same Verus options, or none. They reach vstd and every dependency, and a new set
  re-verifies vstd, which takes minutes. `--fwd-verus-args-to roots` keeps them from the dependencies,
  but those then run with Verus's defaults (`--rlimit 10`, no `--expand-errors`): a dependency whose
  budget is above 10 fails, and since the driver re-verifies a crate whenever its options change, crates
  verified one after another keep re-verifying their shared dependencies.
- **`--check-toolchain`** fails if the vstd that Cargo resolved isn't the one for the installed Verus.
- **verusfmt** formats the code inside `verus!` with `--verus-only`, and rustfmt formats the rest.
  Without `--verus-only`, verusfmt runs rustfmt as edition 2021 unless it gets `--edition 2024`, and its
  import order then disagrees with `cargo fmt`.
- **Diagnosis:** `--expand-errors` narrows a failing assertion down; `--time` and `--time-expanded`
  break the verification time down; `--profile` reports quantifier instantiations when a query hits its
  rlimit.
- **xtask's environment:** `cargo xtask verify` and `cargo xtask lint` take Verus and verusfmt from
  `HV_VERUS_DIR` and `HV_VERUSFMT_DIR` when they're set, and otherwise from
  `%LOCALAPPDATA%\hv\tools\<tool>\<version>\`. Verus runs one solver thread per CPU unless it gets
  `--num-threads`, so concurrent runs on a shared machine oversubscribe it. `cargo xtask verify` passes
  `--num-threads <n>` from its `--threads <n>`, or else from `HV_VERUS_THREADS`; with neither, as in CI,
  Verus keeps its default. A different thread count is a different set of Verus options, so the crates
  that get it are verified again.

## Probes in QEMU

`tests/probes/verus-spike/probe` links the sample crate into both kinds of hv binary: a UEFI application
(`x86_64-unknown-uefi`), and an ELF that QEMU's `-kernel` boots directly through its Xen PVH note
(`x86_64-unknown-none`). Each prints one line to COM1 and exits through `isa-debug-exit`, with status 33
on success and 35 on failure. The probe is its own workspace, so build it from its directory. QEMU isn't on
`PATH` ([dev-setup.md](dev-setup.md)), so resolve the pinned one first, from the repository root:

```powershell
Import-Module .\tools\HvTools.psm1
$qemu = Get-HvToolDir qemu
cd tests\probes\verus-spike\probe
cargo build --target x86_64-unknown-none    # target\x86_64-unknown-none\debug\verus-spike-probe
cargo build --target x86_64-unknown-uefi    # target\x86_64-unknown-uefi\debug\verus-spike-probe.efi
& "$qemu\qemu-system-x86_64.exe" -accel whpx -machine q35 -m 512 -nic none -display none -monitor none `
  -no-reboot -device isa-debug-exit,iobase=0xf4,iosize=0x04 -serial file:probe.log <boot>
```

- ELF: `<boot>` is `-kernel target\x86_64-unknown-none\debug\verus-spike-probe`.
- UEFI: copy the `.efi` to `esp\EFI\BOOT\BOOTX64.EFI` and the OVMF variables (`$qemu\share\edk2-i386-vars.fd`)
  to `ovmf-vars.fd`; `<boot>` is
  `-drive "if=pflash,format=raw,readonly=on,file=$qemu\share\edk2-x86_64-code.fd"
  -drive if=pflash,format=raw,file=ovmf-vars.fd
  -drive if=none,id=esp,format=raw,readonly=on,file=fat:esp -device virtio-blk-pci,drive=esp`.
  Quote a `-drive` value that names `$qemu`: PowerShell 7 doesn't expand a variable inside an unquoted,
  comma-separated argument. A read-only `fat:` drive needs virtio-blk: q35's default disk refuses it.

Both pass with WHPX and with `-accel tcg`, and print
`verus-spike-probe (<target>): allocated [Some(0), Some(1), Some(2)], freed 1, reallocated Some(1),
997 of 1000 frames free: PASS`.

## Build pipeline

**Builds and tests use plain cargo, which erases the ghost code. Verification is a separate gate that every
PR passes: `cargo xtask verify`.** It runs one `cargo verus focus` per verified crate, under that crate's
budget ([Budgets](#budgets-and-proof-stability)), with all of the crate's features, so that code that a
feature gates is verified too (hv-iommu's `test-dma` and hv-vmx's `test-child`, which only hv's test builds turn
on). `cargo verus build` works too, for both bare-metal targets, but hv doesn't use it.

- **The `verus!` macro erases ghost code under plain rustc.** Without `verus_keep_ghost`,
  `verus_builtin_macros` drops spec and proof functions, contracts, `proof` blocks, and ghost variables,
  and passes executable code through unchanged. The sample crate builds for `x86_64-unknown-none`,
  `x86_64-unknown-uefi`, and the host, it's clippy-clean on all three, and its tests pass on the host.
- **`cargo verus build` compiles the same code.** After verifying a crate, the Verus driver compiles it
  in a second rustc pass in which the same macro erases ghost bodies (`verus_keep_ghost` without
  `verus_keep_ghost_body`). Both pipelines compile macro-erased source; neither compiles what the
  verifier saw.
- **Plain cargo is cheaper and simpler.** `cargo verus build` re-verifies, vstd included, because Cargo
  fingerprints builds and checks separately; every build would need Verus; and its compile pass allows
  the `unused_*` and `dead_code` lints. Plain cargo keeps the stock compiler, clippy, rust-analyzer, and
  `cargo test` unchanged.
- **The guarantee comes from CI:** the commit that builds hv is the commit that passed
  `cargo xtask verify`.

vstd, `verus_builtin`, `verus_builtin_macros`, and `verus_state_machines_macros` come from crates.io, at
the versions that the Verus release names. Cargo builds them from source for whichever target a command
selects: erased for plain builds, and through the Verus driver for verification, which exports `vstd.vir`
(`cargo verus verify` also verifies vstd; `focus` doesn't). The release zip's prebuilt `libvstd.rlib` and
`vstd.vir` are for the host with `std`; only direct `verus <file>` runs use them.

## Budgets and proof stability

- **rlimit budget:** each verified crate states its budget as `[package.metadata.hv] rlimit`, and is
  verified alone under it (`focus`, as in [Commands](#commands)): no other crate's run verifies it again,
  with another budget. The rlimit counts solver resources (roughly seconds), so a budget means the same on
  every machine. Verus's default is 10. A function that needs more than its crate's budget gets
  `#[verifier::rlimit(<n>)]` and a comment that says why: the attribute holds however the crate is
  verified, as a dependency included. `cargo xtask verify` gives each crate its budget; its
  `--rlimit <n>` replaces them all.
- **No cheating:** a crate without trusted items also verifies with `--no-cheating`, which rejects
  `assume`, `admit`, `external_body`, and `assume_specification`. That counts the trusted items in the
  `macro_rules!` of the workspace packages that it builds on, since those macros expand in it. A crate
  that uses VerusSync (`verus_state_machines_macros`) can't: its state machines expand to `assume`s and
  `external_body` items, which VerusSync's own soundness argument covers, as part of Verus.
- **No `global` layout directives:** `--no-cheating` also rejects Verus's `global layout usize is size == 8;`
  and `global size_of usize == 8;`, as "`external_body`/`assume_specification` not allowed": the verifier
  takes the layout as an assumption, which only the static assertion checks. Keep widths explicit instead.
  Use `u64` for addresses, sizes, and counts. Where Rust needs a `usize`, as for an index, convert with a
  check that the value fits: test `x <= usize::MAX as u64` before the `as usize`, or take the bound from a
  spec that states it. Then no proof depends on `usize`'s width. A directive also changes how Verus
  encodes `usize` arithmetic for the whole crate: added to the bitmap spike, it made an unrelated lemma's
  postcondition fail.
- **Stability:** a proof must not depend on luck. Nightly CI (the `Verification stability` workflow)
  re-verifies every crate with other Z3 seeds (`--smt-option smt.random_seed=<n>` for n = 1, 2, 3) and with
  one solver instance per function (`-V spinoff-all`), through `cargo xtask verify -- <options>`, which
  passes the options after `--` on to Verus. A proof that fails any of these is fixed before more code
  builds on it. These five can't show a proof that only another seed exhausts (#2932), so before a
  release, after larger proof work, and with a new Verus, measure every crate under all 15 variants:
  `gh workflow run verify-stability.yml -R nanvix/hv -f crates=all -f variants=all`, about three runner
  hours.
- **Margins:** a proof that passes with little budget to spare fails on the next small change or seed
  (#2347). The nightly runs also re-verify under the default seed, and all five run with `--margins`,
  which measures each function's largest query as a share of its crate's budget: Verus's transcript of
  its exchange with Z3 has Z3's resource count before and after each query, and Verus's SMT log names
  the query's function. Two lines: each run's summary lists every function above **70%**, and
  the run fails for one above **80%**, with its function, variant and share. A function above 80%
  that an open issue brings back under is named in its crate's `[package.metadata.hv.above-margin]`
  table, as `"<function>" = <issue>`: the summary shows the issue, the run doesn't fail for it, and
  the entry goes with the fix. To reproduce a row locally, run the variant on its crate, and on the
  function's module for speed: `cargo xtask verify --margins --crate <crate> [--verify-module <module>]
  [-- <options>]`, as `cargo xtask verify --margins --crate hv-partition --verify-module
  dispatch::vp::registers -- --smt-option smt.random_seed=2`.
- **Comparing margins:** with `--save <file>`, `--margins` also writes every function's share. `cargo xtask
  margins <dir>` makes one table from such files, `<dir>/branch/<variant>.tsv`, beside those of another
  tree, `<dir>/base/<variant>.tsv`: the functions above 70%, and those that moved by more than 2 points.
  The functions whose shares swing between the variants come below it ([CI](ci.md)). On demand, the
  stability workflow makes it for a branch and its base ([CI](ci.md#a-branchs-proof-margins)), and a pull
  request may take its margins from there.
- **Hiding a definition costs a query its budget:** a function-level `hide(f)` makes Verus state the fuel of
  the function's whole query with an axiom of its own, in place of its default fact, and Z3 instantiates that
  axiom once for each spec function in the query's context, and again after each backtrack. A `reveal(f)`
  doesn't: Verus states it as a fact local to its proof. In hv-hypercall, whose queries hold about 800 spec
  functions, the axiom made 379,875 of the 451,283 quantifier instances of `vmcall::simple`'s query, which
  took 98.97% of rlimit 10; stated as ground facts, the same fuel took it 0.90%, and with only `inv` hidden it
  still took 101.6% (#2312). So keep a crate's own definitions out of its proofs with `#[verifier::opaque]` on
  the definition, and `reveal(f)` in the proofs that use its body. A `hide` of another crate's definition
  costs the same: measure the query with and without it. A `hide` may stay where nothing cheaper replaces it,
  because the query costs more with the definition visible and, for a crate's own definition, as much with it
  opaque, and the PR that keeps it records those measurements (#2314). Replace all of a query's hides at once,
  since the axiom stays while one of them does: hv-vp's `child::handle_exit` kept five, because making `ready`
  and `settled` opaque instead gained nothing, and took from 67.3% to 72.3% under the default seed and seeds 1
  to 13. With none left, and only `ready` and `vlapic_access` opaque, it takes at most 21.3% (#2864). Without a
  `hide`, a step that fails can make Z3 unfold the visible definitions until the rlimit stops it, and Verus then
  reports the rlimit rather than the step: to find it, hide the definitions whose bodies the proof doesn't need,
  for that run only.
- **A proof that only some seeds exhaust usually leaves Z3 one small fact to find,** often arithmetic.
  That two multiples of 0x1000 are at least 0x1000 apart took hv-ept's `mtrr::run_at` to 96.9% of rlimit
  10 under one seed, and it takes at most 2.2% with the fact in a lemma (#2932). So state the fact in a
  lemma whose conclusion is the goal's own terms. To find the goal, replay the query from Verus's SMT log
  under many seeds: each goal has a label, `%%location_label%%<n>`, and a label asserted false drops its
  goal. The goal may cost the most by itself, as in `run_at`. If none costs much, leave out one at a
  time: the goal at fault is the one without which the query is cheap under each of several bad seeds, as
  in hv-svm's `Filter::msr_exits`. Under a single seed, leaving out any goal may help, by luck. If the
  query is steady by itself under every seed, what runs before it in its module's prover makes it swing.
  If it's also small, as hv-paging's `PageTable::map_table` is, give it a prover of its own
  (`#[verifier::spinoff_prover]`). If it's big, that only keeps it big, so leave out one goal at a time here
  too: hv-vp's `child::vlapic_access` took 52%, and 14% without either of two goals that made each other
  dearer. With one of the two in a lemma, it takes 2.1% (#2945).
- **A function that routes keeps its query to the routing:** each case's handling goes to a function of its own,
  whose ensures state only what the router needs, not the case's whole effect. hv-vp's `child::handle_exit` took
  72.5% of rlimit 10 while five callees' ensures restated the guest state (92% of its quantifier instances were
  vstd's `Map` and `Set` axioms), and 29.1% with each exit kind's handling in a function that ensures only the
  record's frame, as `halt_exit` does (#2483). The steps before a call count too: hv-svm's `Runner::enter_once`
  took 74.6% while its query held the composed VMCB's terms, from the callees that compose the entry, and
  38.1% at most, with no `spinoff_prover`, once those steps went to `prepare_entry`, which ensures only what
  the run and the exit read (#2524). Returns count as well, since each one proves all of the function's ensures:
  the loop of hv-vp's `child::run`, with nine returns, took from 34.6% to 83.7% under seeds 0 to 13, and from
  22.9% to 23.4% under seeds 0 to 3 and `-V spinoff-all` once the entry and its three returns for an entry that
  ran nothing went to a function of their own, `enter_run` (#2746). It had grown back to 28.8%, and takes
  15.3% since its four returns before an entry are in `before_entry`, which takes 6.3% (#3034). A `match`'s
  arms count like returns: `child::handle_exit` took 29.5%, and 12.1% once the exits that hv doesn't handle
  itself were in `unserved_exit`, which takes 3.7% (#3211). A lemma routes
  too: hv-spec's T6 lemmas over a child's exits and calls took up to 66.7% while each proved every kind of
  exit or call in one query, and at most 22.8% with each kind in a lemma of its own. What each kind's lemma
  takes counts as well: one that took the system invariant where it needed only the VP's existence, which the
  router gets once, took 28.96% rather than 16.84% (#2691). The steps after a call count, too: hv-svm's
  `enter_once` had grown back to 69.8%, and takes 8.1% since those after its run are in `Runner::conclude_run`
  (#3025).
- **Where to split a query is worth a trial:** the goals needn't be what costs. hv-vp's
  `answered::lemma_flush_regs` took 50.0%, and each of its two goals alone, one for each stage, 40.7% and 54.4%.
  What cost was to find in one query what hv-spec's steps do to the VP's registers, and what hv's return does to
  the record's. With the first in a lemma of its own (`flushed::lemma_flush_returns`, 14.8%), it takes 4.0%. And
  half a split can cost more than none: with what a run keeps of its block in a lemma, hv-svm's `Block::run` went
  from 47.2% to 72.5%, and with the registers' part in a function of its own as well, it takes 9.7% (#3020). To
  compare several splits in one run, put each into a copy of the function beside it.
- **An invariant keeps its definitions' bodies out of the queries that don't change what they say:** a
  quantifier in an invariant fires in every query that assumes the invariant and holds a term that matches
  its trigger. hv-vp's port invariant said of every record `r` that `M::parked(r) ==
  r.parkable::<M>(M::caps())`: each entry's `M::parked` term unfolded `Record::parkable`, and with it the
  record's XSAVE and CPUID conditions, in each of the port's queries. With the conjunct behind an opaque
  `parks_parkable`, revealed only by lemmas that the record-changing proofs call, `Children::hold`'s query
  went from 28% of rlimit 10 to 13% and `Children::delete`'s from 17% to 4%. A function whose
  postcondition is a closed `wf` spells out each of its conjuncts with a lemma, as `lemma_keeps_writers_kept`
  does, rather than leaving the solver to find them: under two of seeds 0 to 13,
  `Children::get_apic_state`'s query alone (`-V spinoff-all`) found its `wf` unknown with every conjunct
  proved (#2487).
- **A goal that ends unknown with each of its steps proved lacks a term in one of its cases:** Z3 weighs
  only the terms of the case that it is refuting, so it may refute `!b` in a goal `a && b` without `a`'s
  terms, and a quantifier that only those trigger never fires there. Assert `a` before `b`; trigger an
  `assert forall` by its antecedent, which every case holds, rather than by one conjunct of what it implies;
  and name the fields that an existential's trigger reads, since the solver links a field of a value that the
  goal builds, such as `result->apic`, to what built it only once it weighs that field's term. Each steadied
  a proof that a branch's changes had left unknown: hv-vp's `Children::lemma_words_written` under
  `-V spinoff-all`, hv-partition's `Partitions::map_large_rep` under seed 1, and hv-vp's
  `apic::access::proofs::lemma_page_served`, whose query alone was unknown under each of seeds 0 to 9, even
  with each case's witness chosen, and is steady under seeds 0 to 19 with
  `assert(result->apic == post && result->effect == e)` (#2295).

## Unsafe code

Verus checks a verified function against its specification, but not the obligations that Rust's `unsafe`
puts on callers. How hv checks those obligations today:

- **Lints:** the workspace denies `unsafe_op_in_unsafe_fn`, so every unsafe operation sits in an `unsafe`
  block, even inside an `unsafe fn`. It also denies clippy's `undocumented_unsafe_blocks`, so every block and
  `unsafe impl` has a `// SAFETY:` comment. Clippy's `missing_safety_doc`, which `-D warnings` makes an
  error, requires a `# Safety` section on every public `unsafe fn`.
- **Not linted:** a private `unsafe fn`'s contract, `unsafe extern` blocks (the assembly's and the linker
  script's symbols), and `#[unsafe(...)]` attributes (`link_section`, `naked`). Their
  [TRUSTED.md](TRUSTED.md) rows cover them by review.
- **Review:** nothing checks that a `SAFETY:` comment discharges every obligation of its callee's
  `# Safety` section. Reviewers check each call site against the callee's contract. A contract says
  concretely what it requires, never "valid" or "sound" alone. For example, #1075 makes the CR4 and MSR
  writes name hv's running state: its page tables and protections, memory types, descriptor tables and
  TSS, stacks, and GS base.

The first audit of these obligations, on 2026-12-03 at `main` fcf0c469, checked every `unsafe` block,
`unsafe fn`, and `unsafe impl` in hv, hvloader, and the crates, outside tests and proofs: 184 blocks and
68 `unsafe fn`s in 41 files. It found no unsound call on `main`.

- Three gaps were latent: hv's GOP console would keep drawing once the root owns the framebuffer, and CR4.MCE
  and the VT-d tables' CLFLUSH went without a CPUID check.
- The other findings were comments that missed an obligation, had gone stale, or rested on a vague contract.

The owning lines fix them.

Eight `unsafe` constructors have no caller in production code yet: `VtdMem::new`, `Status::new`,
`Mmio::new`, `Unit::start`, `DirectMem::loads`, `DirectRam::new`, `Block::new`, and `Filter::new`. Their
callers come with the glue for VT-d, the hypercalls, and the world switch. Whoever reviews those PRs checks
each call site against these contracts.

## VM-entry review facts

T8's proof reaches the hardware through two facts that Verus can't check
([theorem-coverage.md](theorem-coverage.md), T8):

- **Only the checked path executes VMWRITE, VMLAUNCH, and VMRESUME, and it makes no other VMCS current in between.**
  `cargo xtask trust-report` checks it: only hv-intrinsics' wrappers and hv-vmx's `run`, the files that
  [TRUSTED.md](TRUSTED.md)'s restricted-names table lists, may name the instructions, their wrappers, or the entry
  trampoline. `run`'s files may not name VMPTRLD, which hv-vmx's `Processor::load` executes. And none of the code
  that the report checks may come from a file that it doesn't read, such as through `include!`. An instruction that
  assembly encodes as raw bytes, and an assembly macro that a macro's metavariable names, escape the check, so review
  still covers those.
- **The VMCS field encodings match the SDM's.** On 2026-12-03, at `main` 2f64bb3a, every encoding that hv
  uses matched Linux's `enum vmcs_field` (`arch/x86/include/asm/vmx.h`): the 87 in hv-vmx's `vmcs::field`,
  the trampoline's host RSP, and the segment fields that hv derives from `GUEST_ES_*`. Each field's Rust type
  in the VMCS shadow matched its encoding's width. `crates/hv-vmx/tests/field_encodings.rs` (#1110) checks each
  encoding in `vmcs::field` against a second transcription of SDM Vol. 3D Appendix B, by width, type, and
  index, with the reserved bits clear, so that a typo in either one shows. A field that `vmcs::field` gains
  needs a row there, and the test reads the module's source and fails on a public constant without one.

T6 takes a fact of the first kind: while hv runs guests, only the switch between them writes a register that hv must
switch in software, which is CR2, DR0 to DR3, or DR6 under VMX, and DR0 to DR3 under SVM. The same check confines
these registers' wrappers, and their names in assembly, to the files that the table lists.

## Timings

Measured on 2026-12-01 with the sample crate (24 functions) and `-j 8`, on a 20-thread Intel Alder Lake
machine that other build jobs kept at 90–100% CPU load, so expect wide variation. Linux ran in the pinned
Azure Linux 4 image (`mcr.microsoft.com/azurelinux/core:4-2026113001`) on Docker Desktop, through
`tests/probes/verus-spike/verify-linux.sh`.

| Run | Windows 11, native | Linux, container |
|---|---|---|
| Cold: build the dependencies, verify vstd (2,095 functions) and the crate | 183 s | 196 s |
| The crate alone: wall clock (Verus's `--time` total) | 6.4 s (3.0 s) | 4 s (2.9 s) |
| Nothing to do | 4 s | 1 s |

- The crate's proofs take 0.5–0.7 s of SMT time and 1.4 million rlimit units in all; its costliest
  query still passes with `--rlimit 0.2`.
- Without `VERUS_Z3_PATH`, every run repeats the vstd verification: 2 to 15 minutes, depending on load.
- `cargo verus focus` builds its own copy of the dependencies in `target/verus-partial`; its first run took
  4.5 minutes.
- Building the probe cold with plain cargo took 39 s for `x86_64-unknown-none` (including the host
  proc-macros), then 9 s for `x86_64-unknown-uefi`; with `cargo verus build`, which verifies vstd and the
  crate again for each target, 121 s and 85 s. Both pipelines' binaries pass in QEMU, and their ELFs'
  loadable sections differ by 16 bytes of `.text`.

The Linux run, in the image that `tools/versions.toml` pins by digest (`[azurelinux]`: `build-image`,
then `@`, then `build-image-digest`), with named volumes for the caches:

```powershell
docker run --rm --name hv-verus-spike-linux -v <repo>:/src:ro `
  -v hv-verus-spike-rustup:/root/.rustup -v hv-verus-spike-cargo:/root/.cargo -v hv-verus-spike-target:/target `
  <build-image>@<build-image-digest> bash /src/tests/probes/verus-spike/verify-linux.sh
```

The script reads its other pins from `/src/tools/versions.toml` and checks each download's SHA-256:
rustup-init (`[azurelinux]`) and the Verus Linux release (`[verus]`). It empties the target volume before
the cold run, so every invocation measures all three runs again; the rustup and cargo volumes keep the
toolchain and the crates.io downloads.
