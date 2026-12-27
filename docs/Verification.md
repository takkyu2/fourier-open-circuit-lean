# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module index](Modules.md) · [Verify log](verification/verify.log) ·
[Comparator log](verification/comparator.log) ·
[Resources](verification/resources.json) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the clean x86-64 Linux verification executed on
2026-12-26 UTC (`14:50:40Z`, exit status `0`) together with the post-packaging
standalone audit and `PalomarSubmission` static validation on this repository.

## Observed timings and resource usage

A single invocation of `VERIFY_JOBS=4 python3 -B scripts/profile.py` launched
[`scripts/verify.sh`](../scripts/verify.sh) once on Linux x86-64 (4 parallel
workers, single-threaded Lean `-j1` per worker), compiling all 617 buildable
modules (`Challenge`, 615 solution modules, and `scripts/Inventory`; longest
import chain 223 modules) into a fresh output directory excluding any existing
`.lake/build/lib/lean`, auditing `#print axioms` and all local kernel
declarations via [`scripts/Interface.lean`](../scripts/Interface.lean), and
immediately running dual-kernel Lake Comparator replay inside `bubblewrap`
([`scripts/compare.sh`](../scripts/compare.sh)).

| Metric | Observed VM value | Palomar default runner (`16x32`) |
| --- | ---: | ---: |
| Total elapsed wall time (clean build + audits + dual-kernel comparator) | 1,063.74 s (17 min 43.74 s) | 350 min (21,000 s) |
| `con-ron --jobs=2 --verified` observation window | ~21.23 s (71,074 declarations accepted) | 60 min initial window |
| `leanchecker` (Lean default kernel) observation window | ~139.25 s | within job budget |
| `con-ron` / `leanchecker` peak sampled RSS | 0.47 GiB / 0.99 GiB | 31.4 GiB host RAM |
| Peak process-tree total PSS (859 samples) | 9.30 GiB (`9,746,822` KiB) | 31.4 GiB host RAM |
| Peak process-tree total RSS (shared pages counted per process) | 15.01 GiB (`15,742,464` KiB) | 31.4 GiB host RAM |
| Exit status | `0` (`Your solution is okay!`) | `0` |

The ephemeral `Solution` export produced during the comparator run measured
630,813,728 bytes (SHA-256
`72eee9e226208ab6168cb6a181eeaee75b791035e0abf90654f38a015dcea55e`; excluded
from the repository checkout) and contained **71,074** declaration records
(56,283 `thm`, 13,626 `def`, 1,156 `inductive`, 4 `quot`, 3 `axiom`, 2 `opaque`),
matching `con-ron`'s accepted declaration count exactly.

## Standalone packaging updates after the timed run

The VM timed run verified the 632-input snapshot recorded verbatim in
[`docs/verification/vm-inputs.sha256`](verification/vm-inputs.sha256)
(SHA-256 `9bd3db212e4166e3a8a3d57ef5f7f8a8248fd76660bad32d92e02307662b8ac8`).
Packaging into this standalone English repository applied only strictly
non-mathematical updates:

1. **Zero mathematical code edits:** All **616** mathematical Lean files
   ([`Challenge.lean`](../Challenge.lean), [`Solution.lean`](../Solution.lean),
   and all 614 [`Heat/*.lean`](../Heat/) modules),
   [`scripts/Interface.lean`](../scripts/Interface.lean),
   [`comparator.json`](../comparator.json), [`LICENSE`](../LICENSE),
   [`lakefile.toml`](../lakefile.toml), [`lake-manifest.json`](../lake-manifest.json),
   and [`lean-toolchain`](../lean-toolchain) remain **100% byte-for-byte
   identical** to the VM-verified build (`Math Lean SHA256`:
   `9b717e7c85414b94055dee6bf4bcb704230a88f6b69ab63aa8c7046f884a3090`).
2. **One comment line in `scripts/Inventory.lean`:** Line 8 inside the
   module-header docstring of [`scripts/Inventory.lean`](../scripts/Inventory.lean)
   was updated from an internal monorepo directory reference to the companion
   standalone repository name `kagome-plateau-lean` (keeping the exact 84-line
   file layout). Comment-stripped comparison across all **618** `.lean` files
   confirms **0** non-comment token changes (`Code SHA256`:
   `6cd3dc23e9bc901f415d5abd060bd013a3c57224e4d4e636e847513bf8131a1c`).
3. **English documentation, release metadata, and offline manifest check:**
   Updated [`formalization.yaml`](../formalization.yaml) to Palomar v0.4
   person-object provenance, added [`CITATION.cff`](../CITATION.cff) and
   [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
   replaced the Japanese documentation suite with English
   [`README.md`](../README.md), [`docs/Proof.md`](Proof.md),
   [`docs/Modules.md`](Modules.md), and [`docs/Verification.md`](Verification.md),
   consolidated verification outputs into [`docs/verification/`](verification/)
   with host paths replaced by `<project>`, removed `nice` from
   [`scripts/verify.sh`](../scripts/verify.sh) and
   [`scripts/compare.sh`](../scripts/compare.sh), and added offline
   `--manifest` mode to [`scripts/check.py`](../scripts/check.py).

## Scope of verification checks

1. **Specification isolation and zero `sorry` in proofs.**
   [`Challenge.lean`](../Challenge.lean) (999 physical lines, 68,561 bytes)
   imports only `Mathlib` and contains exactly 40 intentional `:= by sorry`
   statement slots matching [`comparator.json`](../comparator.json)
   (40 expected `sorry` warnings in [`clean.out`](verification/clean.out) and
   zero warnings across all 615 solution modules). No proof module imports
   `Challenge.lean`.
2. **Exhaustive axiom and local declaration audit.**
   [`axioms.out`](verification/axioms.out) verifies that all 40 targets depend
   exclusively on `[propext, Classical.choice, Quot.sound]`.
   [`scripts/Interface.lean`](../scripts/Interface.lean)
   ([`interface.out`](verification/interface.out)) forks `Challenge` and
   `Solution` from the same pinned Mathlib environment and audits all **6,909**
   local logical kernel declarations in `Solution` (5,184 theorems and 1,527
   definitions, plus constructors, inductives, and recursors), all **544**
   non-placeholder declarations in `Challenge`, and all **44** declarations in
   `Interface`, while confirming that the six compiler-generated auxiliaries
   (`PureHeat.Tree.{val,law,all}._unsafe_rec`, `PureHeat.Tree.ctorIdx._impl`,
   `PureHeat.Reply.{forecast,chain}._unsafe_rec`) do not enter the logical
   dependency closure (`HeatAudit.auditAll` via `Lake.Check.Axioms.loop`).
   Separately, exact theorem-type equality, permitted axioms
   (`Lake.Check.checkAxioms`), and transitive-definition agreement
   (`Lake.Check.compareAt`) are verified across all 40 comparison targets and
   their relevant dependencies.
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that
   [`comparator.json`](../comparator.json) omits `external_kernels`, validates
   the pinned `con-ron` SHA-256, writes an ephemeral configuration enabling
   `con-ron --jobs=2 --verified`, and runs `lake comparator` inside `bubblewrap`
   so both `con-ron` and Lean's default kernel independently accept all 40
   targets ([`kernels.out`](verification/kernels.out)).
4. **PalomarSubmission static and live ORCID audit.**
   Against `PalomarRegistry/PalomarSubmission` commit
   `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` with PyYAML `6.0.2`, all static
   checks (`load_formalization_metadata`, `normalized_provenance`,
   `load_comparator_config`, `inspect_lean_sources`, verbatim Apache-2.0
   `LICENSE`, pinned toolchain and packages) and live ORCID record validation
   (`0009-0002-7439-7066`) passed on `2026-12-27T08:09:15Z`
   ([`registry.log`](verification/registry.log)).

## Pinned environment and cryptographic fingerprints

| Item | Checked value | Palomar limit |
| --- | --- | --- |
| Verification host (2026-12-26 UTC) | Linux x86-64, Python 3.12, `bubblewrap` 0.12.0 | |
| Lean toolchain | `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) | Supported |
| Mathlib | `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 9 pinned packages) | Pinned |
| `con-ron` (`v4.37.0-rc2`, Linux x86-64) | SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` | Official pin |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` | Verbatim Apache-2.0 |
| Lean source files | 618 `module` files (49,731 lines; max non-Challenge 776 lines) | 10,000 lines / file |
| `Challenge.lean` | 999 lines, 68,561 bytes (`public import Mathlib`) | 1,000 lines, 102,400 bytes |
| Comparison targets | 40 theorems in `PureHeat.Main`, 3 standard axioms | |
| `Math Lean SHA256` (616 files, unchanged from VM) | `9b717e7c85414b94055dee6bf4bcb704230a88f6b69ab63aa8c7046f884a3090` | Byte-exact |
| Comment-stripped `Code SHA256` (all 618 `.lean`) | `6cd3dc23e9bc901f415d5abd060bd013a3c57224e4d4e636e847513bf8131a1c` | Byte-exact |
| Final `Lean SHA256` (all 618 `.lean`) | `4377226e5cf0365c7604e614bd06abdba2e44001c10479ac112c46438ef1e81d` | VM pre-pack: `fa119201...` |
| Final `Inputs SHA256` (634 manifest inputs) | `71e2a37622afa7d5212a8c2412965bb2de53e1cbb397d22b44cf52d39871d213` | Recorded in `sources.sha256` |

## Measurement methodology and caveats

Resource samples in [`resources.json`](verification/resources.json) were
recorded by [`scripts/profile.py`](../scripts/profile.py), polling `/proc`
descendants at roughly 1 s intervals (859 samples). Aggregate RSS double-counts
shared memory pages across processes; aggregate PSS apportions shared pages
proportionally. Short sub-second peaks can fall between samples.

These records document a local self-assessment on a Linux x86-64 VM and do not
guarantee identical runtimes on Palomar's hosted runners, registry acceptance,
or independent mathematical peer review.

## Reproducing from a fresh checkout

Offline source, metadata, and fingerprint verification (requires only Python 3.12+):

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full clean verification and dual-kernel comparison on Linux x86-64:

```sh
export PATH="/opt/palomar/bin:$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
lake build Solution Challenge
VERIFY_JOBS=4 python3 -B scripts/profile.py
```
