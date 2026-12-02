# Contributing to hv

hv is built through small pull requests that the owner reviews and merges. This guide covers the workflow
and the conventions that every change follows. The plan and its confirmed decisions are in
[docs/PLAN.md](docs/PLAN.md); the architecture is described in [docs/architecture/](docs/architecture/).

## Workflow
- One branch per pull request, named `<todo-id>/<topic>` (for example `dev-env-setup/install-verus`). Todo
  IDs come from [docs/PLAN.md](docs/PLAN.md) §9.
- Keep pull requests small: about 200 changed lines at most, not counting `Cargo.lock`, generated files, and
  test fixtures. Each one makes one logical change, and builds and passes its checks on its own.
- Base pull requests on `main`. When a change depends on another open pull request, base it on that
  branch, label it `stacked`, and start the description with `Merge after #N`.
- Pull requests are merged with merge commits. Head branches are deleted on merge, so GitHub retargets
  stacked pull requests automatically.
- Title: `<todo-id>: <summary>`. Description sections: Summary, Why, What changed, How verified, Trusted
  base, Architecture docs, Design questions, Follow-ups.
- Commit messages: `<todo-id>: <imperative summary>` (72 characters at most), then a body that explains why.

## Code
- Production code stays clean: no dead code, debug output, or commented-out code. Comments only where they
  clarify something that isn't obvious.
- `unsafe` stays minimal and encapsulated, and every `unsafe` block has a `// SAFETY:` comment.
- External versions are pinned only in [tools/versions.toml](tools/versions.toml).

### Verified code (Verus)
Proofs live in separate files from the executable code. For a module `foo`:

| File | Contents |
|---|---|
| `foo.rs` | Executable code, with the contracts Verus needs inline (`requires`, `ensures`, loop `invariant`, `decreases`) and at most short `proof { lemma_…(…); }` calls |
| `foo/spec.rs` | Spec functions, views, and invariants (`mod spec;`) |
| `foo/proofs.rs` | Proof functions and lemmas (`mod proofs;`) |

Child modules can see their parent's private items, so this split needs no extra visibility. Push
non-trivial reasoning into lemmas, so that executable signatures stay readable.

- No `assume` or `admit` on `main`.
- Every `external_body` and `assume_specification` has an entry in [docs/TRUSTED.md](docs/TRUSTED.md), and
  `cargo xtask trust-report` must not grow without review.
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
([docs/ci.md](docs/ci.md)).

## Never commit
Secrets, disk images, ISOs, firmware, packages, archives, or build outputs.
