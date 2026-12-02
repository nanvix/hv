# Contributing to hv

hv is built through small pull requests that GitHub Copilot reviews and the orchestrator merges; the
owner decides the design questions. This guide covers the workflow and the conventions that every
change follows. The plan and its confirmed decisions are in [docs/PLAN.md](docs/PLAN.md); the
architecture is described in [docs/architecture/](docs/architecture/).

## Workflow
- One branch per pull request, named `<todo-id>/<topic>` (for example `dev-env-setup/install-verus`). Todo
  IDs come from [docs/PLAN.md](docs/PLAN.md) §9.
- Keep pull requests small: about 400 changed lines, and about 600 at most, not counting `Cargo.lock`,
  generated files, and test fixtures. Each one makes one logical change, and builds and passes its
  checks on its own.
- Base pull requests on `main`. When a change depends on another open pull request, base it on that
  branch, label it `stacked`, and start the description with `Merge after #N`.
- A pull request whose description starts with `Merge after #N`, stacked or not, is opened as a draft
  and stays one until #N merges; then it's marked ready. Only ready pull requests are reviewed and
  merged.
- Every ready pull request gets a GitHub Copilot code review. The repository ruleset
  `copilot-code-review` requests it, runs it again after every push, and skips drafts.
- CI skips drafts too: their jobs report as skipped, and marking a pull request ready for review runs
  them.
- The author addresses every review thread, with a fix on the branch (restacking the drafts above it
  if needed) or a reply that explains why not, and then resolves the thread. Once the review of the
  last push is done, every thread is resolved, and the checks pass, the author adds the
  `ready-to-merge` label, and removes it before pushing again.
- The orchestrator merges labeled pull requests with merge commits, once the checks pass, Copilot's
  review isn't pending, and every conversation is resolved (`main` requires resolved conversations).
  Head branches are deleted on merge, so GitHub retargets stacked pull requests automatically.
- Title: `<todo-id>: <summary>`. Description sections: Summary, Why, What changed, How verified, Trusted
  base, Architecture docs, Design questions (open choices for the owner, with options and a
  recommendation), Follow-ups.
- Commit messages: `<todo-id>: <imperative summary>` (72 characters at most), then a body that explains why.

## Code
- Production code stays clean: no dead code, debug output, or commented-out code. Comments only where they
  clarify something that isn't obvious.
- `unsafe` stays minimal and encapsulated, and every `unsafe` block has a `// SAFETY:` comment.
- External versions are pinned only in [tools/versions.toml](tools/versions.toml).

### Copyright headers
Every source file that has comment syntax starts with the Nanvix copyright header: Rust, TOML (including
`Cargo.toml`), YAML, shell, Python, PowerShell, Dockerfiles, Makefiles, and linker scripts. Markdown,
JSON, test fixtures, and `LICENSE` don't get one. The header is these two lines, followed by a blank line:

```rust
// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.
```

- Rust uses `//` comments, linker scripts `/* … */`, and everything else `#`.
- The header comes first in the file, after the shebang line if there is one. A Dockerfile's parser
  directives (`# syntax=`, `# check=`, `# escape=`) stay above it, because BuildKit reads them only
  before the first comment, blank line, or instruction.
- New files get it now. A sweep adds it to the existing files, and then a lint check enforces it.
- New `.rs` files in `nanvix/openvmm` get the same header; its `Cargo.toml` files follow OpenVMM's own
  license check.

### Verified code (Verus)
Proofs live in separate files from the executable code. For a module `foo`:

| File | Contents |
|---|---|
| `foo.rs` | Executable code, with the contracts Verus needs inline (`requires`, `ensures`, loop `invariant`, `decreases`) and at most short `proof { lemma_…(…); }` calls |
| `foo/spec.rs` | Spec functions, views, and invariants (`mod spec;`) |
| `foo/proofs.rs` | Proof functions and lemmas (`mod proofs;`) |
| `foo/protocol.rs` | A VerusSync state machine, for code that follows a concurrency protocol through ghost atomics (`mod protocol;`, compiled in plain builds too; see `docs/verification.md`) |

Child modules can see their parent's private items, so this split needs no extra visibility. Push
non-trivial reasoning into lemmas, so that executable signatures stay readable.

- No `assume` or `admit` on `main`.
- Every `external_body`, `axiom fn`, and `assume_specification` has an entry in
  [docs/TRUSTED.md](docs/TRUSTED.md), and `cargo xtask trust-report` must not grow without review.
- Verification commands, budgets, and the build pipeline are in `docs/verification.md`.

### Tests
- Unit tests live in `foo/tests.rs`, declared by a single `#[cfg(test)] mod tests;` line.
- Integration and property tests live in `<crate>/tests/`.
- QEMU scenarios live in `tests/scenarios/`, bare-metal test payloads in `tests/payloads/`, and throwaway
  probes in `tests/probes/`.

## Documentation
- [docs/architecture/](docs/architecture/) holds the architecture: components, responsibilities,
  interfaces, invariants, protocols, and trust boundaries, with Mermaid diagrams. It stays architectural;
  implementation details belong in the code and its crate docs.
- A pull request that changes the architecture updates the affected pages in the same pull request.

## Checks before pushing
- `cargo fmt --all --check`.
- clippy with `-D warnings` for every touched crate, on its target.
- `verusfmt --check` and Verus verification for every touched verified crate.
- The tests you added or touched.

`cargo xtask lint`, `cargo xtask verify`, and `cargo xtask test` wrap these, and CI runs them on every pull request
that's ready for review ([docs/ci.md](docs/ci.md)).

## Never commit
Secrets, disk images, ISOs, firmware, packages, archives, or build outputs.
