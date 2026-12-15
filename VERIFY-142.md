# Verification Receipt — PR #142 (`peter/verified-research-backlog-20261129`)

## Summary Verdict

- **Overall Tranche Verdict:** `PARTIAL` (Lean/mathematical verification **PASS** on all three dossiers; PDF rendering **PENDING** on a TeX-equipped host).
- **Lean & Mathematical Bar:** **PASS** — all three preserved dossiers under `research/verified-combinatorics-frontiers/` (`c5-ramsey`, `erdos-940`, `c19-strip-repair`) are completely and unconditionally formalized in the repository `lean/` package at the pinned toolchain (`Lean 4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), totaling **27 new Lean modules** imported by default via `lean/Mathproofs.lean`:
  1. **`MathProofs.FiveCycleRamsey` (14 modules):** Ported all 13 `c5-ramsey` modules to Lean 4.35.0 (removing both `set_option maxHeartbeats` overrides) and added `Main.lean` proving `K₄` tightness (`C5Radius.sharp_six_tight_K4`) and explicit multicolor Ramsey number upper bounds (`FiveCycleBound.fiveCycleRamseyNum`, `fiveCycleRamseyNum_upper_nat`, `fiveCycleRamseyNum_upper_real`: `R_{k+1}(C₅) ≤ 5 √((54/5)^k (k+1)!)`).
  2. **`MathProofs.Erdos940` (9 modules):** Ported `LocalLift.lean` and `LocalProduct.lean` (`LocalObstruction`) and unconditionally formalized the **entire written theorem** of `erdos-940/PROOF.md` (`Erdos940.erdos940_ordered_progression_coprime` for `r ≥ 4`, `gcd(a, M) = 1`; `Erdos940.erdos940_ordered_progression` for `r ≥ 5`, unrestricted `a`) via CRT disjoint-large-prime coefficient families, small-prime Hensel lifting, finite-field Gauss sums + Fourier inversion, large-prime Hensel lifting, CRT factorization + telescoping tail + `LocalObstruction.product_lower`, and uniform box counting. Scope: ordered representations `T_r(X; a, M)` only (no distinct-sum density claim).
  3. **`MathProofs.C19StripRepair` (4 modules):** Unconditionally formalized the **entire 40-anchor `C₁₉` wide strip repair theorem** (`C19StripRepair.c19_strip_repair_exact_optimum`: local optimum `200`, total optimum `235`, explicit `235`-word witness `seedSet`) from first graph-theoretic principles (`alpha_circ21_le_five`, `box_load_le_five`, `repair_outside_K_zero`) and pure Lean-kernel `rfl` verification of the 24 active box covers and 12 sparse integer OBBT certificates (zero `native_decide`). Scope: local repair optimum holding `frozenVerts` fixed (no global upper bound on `α(G² ⊠ C₁₉)`).
- **Preprint & PDF Status:** `preprints/verified-combinatorics-frontiers/paper.tex` (483 lines, 23,533 bytes, pure ASCII, SHA-256 `5bf16f972eebb58f93d75ba5da91833cc4cd65da5b04c83550b879135f837843`) claims strictly what Lean proves, with 116/116 `\lean{...}` declarations verified against fresh `.olean` files. `paper.pdf` is **pending compilation on a TeX-equipped host**: the verification host (`dominic`) lacks `pdflatex`, `xelatex`, `lualatex`, `tectonic`, `latexmk`, and `article.cls`, and standing rules prohibit fresh software installations.
- **Preserved Dossiers:** Zero modifications under `research/verified-combinatorics-frontiers/`; all `SHA256SUMS` / `MANIFEST.sha256` checksums and Python replays pass unchanged.
- **Axioms (all 494 declarations across all 5 namespaces):** `[propext, Classical.choice, Quot.sound]` only (0 non-standard axioms, 0 `sorry`, 0 `native_decide`, 0 `set_option`).

## Environment and Commit Lineage

- **Host:** `dominic` (Linux x86_64)
- **Toolchain:** `leanprover/lean4:v4.35.0` (`/root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean` and `leanchecker`)
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679` (matching `lean/lake-manifest.json` on `origin/master`)
- **PR #142 base merge:** `origin/master` (`bf871a338c3f8b2258e44b544b5d12184d3520a0`) merged cleanly into `peter/verified-research-backlog-20261129` at `4fc47a52c40b52e37bcd542eb2e972890b2dac7c` (0 conflicts).
- **Incremental commits on PR branch (mirrored to `lane/math-verify-142-wip-20261213`):**
  - `4fc47a52c` — Merge `origin/master` into `peter/verified-research-backlog-20261129`
  - `68402f763` — Port `FiveCycleRamsey` to Lean 4.35 and prove exact `K₄` sharpness and `R_K(C₅)` upper bound (14 modules)
  - `1bc46cd69` — Port `Erdos940` helpers and unconditionally prove full ordered `r`-full progression theorem (`r ≥ 4` coprime, `r ≥ 5` general) (9 modules)
  - `b42a0abb4` — Formalize `C19StripRepair` exact optimum (200 local / 235 total) with pure kernel `rfl` (4 modules)
  - `1f835b964` — Add Lean docs, pure-ASCII preprint `paper.tex`, `README.md`, and `CONTENTS.md` entry
- **TeX availability check on `dominic`:**
  ```text
  $ which pdflatex xelatex lualatex tectonic latexmk
  (exit 1, no output — no TeX engine installed on dominic)
  ```

## 1. Fresh Build from Scratch (`-DwarningAsError=true`)

All 27 modules were compiled freshly from scratch into an empty output directory (`/root/projects/math/scratch/verify-142-cache/fresh142`) with `lean -DwarningAsError=true -R .` (exit code `0`, 0 errors, 0 warnings, total wall time `65.17s`):

| # | Module | Exit | Time |
|---:|---|---:|---:|
| 1 | `MathProofs/FiveCycleRamsey/Radius` | 0 | 1.05s |
| 2 | `MathProofs/FiveCycleRamsey/P4` | 0 | 1.12s |
| 3 | `MathProofs/FiveCycleRamsey/Glue` | 0 | 1.19s |
| 4 | `MathProofs/FiveCycleRamsey/CycleBridge` | 0 | 1.17s |
| 5 | `MathProofs/FiveCycleRamsey/Packing` | 0 | 1.33s |
| 6 | `MathProofs/FiveCycleRamsey/LayerPack` | 0 | 1.19s |
| 7 | `MathProofs/FiveCycleRamsey/BallLedger` | 0 | 1.35s |
| 8 | `MathProofs/FiveCycleRamsey/Delete` | 0 | 1.43s |
| 9 | `MathProofs/FiveCycleRamsey/P4Edge` | 0 | 1.25s |
| 10 | `MathProofs/FiveCycleRamsey/BoundArithmetic` | 0 | 1.33s |
| 11 | `MathProofs/FiveCycleRamsey/Global` | 0 | 2.04s |
| 12 | `MathProofs/FiveCycleRamsey/RamseyBridge` | 0 | 1.92s |
| 13 | `MathProofs/FiveCycleRamsey/Final` | 0 | 1.25s |
| 14 | `MathProofs/FiveCycleRamsey/Main` | 0 | 1.58s |
| 15 | `MathProofs/Erdos940/LocalLift` | 0 | 1.19s |
| 16 | `MathProofs/Erdos940/LocalProduct` | 0 | 1.13s |
| 17 | `MathProofs/Erdos940/Defs` | 0 | 1.24s |
| 18 | `MathProofs/Erdos940/FiniteFamily` | 0 | 1.93s |
| 19 | `MathProofs/Erdos940/SmallPrimeLift` | 0 | 2.09s |
| 20 | `MathProofs/Erdos940/GaussSum` | 0 | 3.39s |
| 21 | `MathProofs/Erdos940/LargePrimeLift` | 0 | 3.97s |
| 22 | `MathProofs/Erdos940/GlobalCount` | 0 | 3.39s |
| 23 | `MathProofs/Erdos940/Main` | 0 | 1.61s |
| 24 | `MathProofs/C19StripRepair/Graph` | 0 | 5.39s |
| 25 | `MathProofs/C19StripRepair/CertEngine` | 0 | 2.52s |
| 26 | `MathProofs/C19StripRepair/CertData` | 0 | 16.09s |
| 27 | `MathProofs/C19StripRepair/Main` | 0 | 1.23s |
| | **Total (27 modules)** | **0** | **65.17s** |

## 2. Independent `leanchecker` Replay & Nonexistent-Module Control

Binary: `/root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker`.

### Nonexistent-module control

```text
$ leanchecker MathProofs.FiveCycleRamsey.DoesNotExist
Exit code: 1 (expected non-zero)
uncaught exception: Could not find any oleans for: MathProofs.FiveCycleRamsey.DoesNotExist
```

### Per-module `leanchecker` replay (all 27 fresh modules)

Every single module exited `0` (total `96.17s`):

```text
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.Radius               2.83s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.P4                   2.93s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.Glue                 2.98s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.CycleBridge          2.95s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.Packing              2.95s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.LayerPack            2.92s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.BallLedger           2.99s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.Delete               3.03s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.P4Edge               2.96s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.BoundArithmetic      2.95s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.Global               3.13s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.RamseyBridge         3.06s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.Final                3.00s
LEANCHECKER_MOD OK MathProofs.FiveCycleRamsey.Main                 3.10s
LEANCHECKER_MOD OK MathProofs.Erdos940.LocalLift                   2.86s
LEANCHECKER_MOD OK MathProofs.Erdos940.LocalProduct                2.95s
LEANCHECKER_MOD OK MathProofs.Erdos940.Defs                        2.97s
LEANCHECKER_MOD OK MathProofs.Erdos940.FiniteFamily                3.38s
LEANCHECKER_MOD OK MathProofs.Erdos940.SmallPrimeLift              3.37s
LEANCHECKER_MOD OK MathProofs.Erdos940.GaussSum                    3.65s
LEANCHECKER_MOD OK MathProofs.Erdos940.LargePrimeLift              3.72s
LEANCHECKER_MOD OK MathProofs.Erdos940.GlobalCount                 3.62s
LEANCHECKER_MOD OK MathProofs.Erdos940.Main                        3.38s
LEANCHECKER_MOD OK MathProofs.C19StripRepair.Graph                 6.06s
LEANCHECKER_MOD OK MathProofs.C19StripRepair.CertEngine            3.42s
LEANCHECKER_MOD OK MathProofs.C19StripRepair.CertData             11.57s
LEANCHECKER_MOD OK MathProofs.C19StripRepair.Main                  2.96s
ALL_27_MOD_REPLAY elapsed=96.17s
```

### Full `--fresh` transitive kernel replay (all 3 root barrels)

Replaying each root barrel and all of its transitive imports (including Mathlib) from an empty kernel environment exited `0`:

```text
LEANCHECKER_FRESH OK MathProofs.FiveCycleRamsey.Main               146.28s
LEANCHECKER_FRESH OK MathProofs.Erdos940.Main                      255.67s
LEANCHECKER_FRESH OK MathProofs.C19StripRepair.Main                125.02s
```

## 3. Environment-Wide Axiom Audit & `#print axioms`

Executed against the freshly compiled `.olean`s (exit `0`):

```text
'C5Radius.c5free_finite_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'C5Radius.c5free_finite_sharp_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'C5Radius.sharp_six_tight_K4' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveCycleBound.multicolor_five_cycle_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveCycleBound.fiveCycleRamseyNum_forces' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveCycleBound.fiveCycleRamseyNum_upper_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveCycleBound.fiveCycleRamseyNum_upper_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalObstruction.congruence_linear_plus_multiple' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalObstruction.lifting_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalObstruction.binomial_first_lift' depends on axioms: [propext, Quot.sound]
'LocalObstruction.normalized_binomial_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'LocalObstruction.product_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos940.uniform_solCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos940.orderedRFullCount_lower_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos940.erdos940_ordered_progression_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos940.erdos940_ordered_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
'C19StripRepair.c19_no_local_201' depends on axioms: [propext, Classical.choice, Quot.sound]
'C19StripRepair.c19_strip_repair_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'C19StripRepair.c19_strip_repair_exact_optimum' depends on axioms: [propext, Classical.choice, Quot.sound]
COLLECT_AXIOMS_AUDIT: decls=494 bad=0 distinct_axioms=[Quot.sound, Classical.choice, propext]
```

## 4. Forbidden-Construct Scan, Clash Checks, Negative Control & Preprint Check

- **Forbidden-construct scan** across all 27 `.lean` files (`sorry`, `admit`, `admits`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option`, `#print axioms`, `partial def` — both code and comments):
  ```text
  FORBIDDEN_SCAN: files=27 hits=0 (exit 0)
  ```
- **Root-name & open-namespace clash checks** against full `import Mathlib` (`open C5Radius`, `open FiveCycleBound`, `open LocalObstruction`, `open Erdos940`, `open C19StripRepair` under `-DwarningAsError=true`):
  ```text
  CLASH_CHECK=OK (exit 0)
  ```
- **Negative control** verifying transitive custom-axiom detection via `#print axioms` and `Lean.collectAxioms`:
  ```text
  'derivedFromBogus' depends on axioms: [bogusTestAxiom]
  NEG_CONTROL_AXIOMS=[bogusTestAxiom] (exit 0)
  ```
- **Preprint `paper.tex` ASCII and `\lean{...}` identifier verification** against fresh `.olean`s:
  ```text
  paper.tex pure ASCII: OK (483 lines, 23533 bytes)
  TEX_LEAN_ID_CHECK: checked=116 missing=0 (exit 0)
  sha256sum: 5bf16f972eebb58f93d75ba5da91833cc4cd65da5b04c83550b879135f837843  preprints/verified-combinatorics-frontiers/paper.tex
  ```

## 5. Preserved Dossier Checksums & Python Replays

All three dossiers under `research/verified-combinatorics-frontiers/` remain unmodified (`git diff` empty):

- **`c5-ramsey/`:** `sha256sum -c SHA256SUMS` (18/18 OK, exit 0); `python3 check.py` (exhaustive check on orders `1..6`, exit 0).
- **`erdos-940/`:** `sha256sum -c SHA256SUMS` (7/7 OK, exit 0); `python3 controls.py` (`exact local counts checked 23004 small-prime lifting residues 159300`, exit 0).
- **`c19-strip-repair/`:** `bash replay.sh` (`MANIFEST.sha256` 8/8 OK; `fresh C19 wide strip repair exact 200 PASS`, exit 0).

## 6. GitHub Actions CI Logs

| Run ID | Event | Head SHA | Conclusion | Notes |
|---|---|---|---|---|
| `49071495849` | `push` | `1bc46cd69` | `success` | `FiveCycleRamsey` + `Erdos940` |
| `49071498894` | `pull_request` | `1bc46cd69` | `success` | `FiveCycleRamsey` + `Erdos940` |
| `49072225611` | `push` | `b42a0abb4` | `success` | All 27 modules (`FiveCycleRamsey` + `Erdos940` + `C19StripRepair`) |
| `49072230086` | `pull_request` | `b42a0abb4` | `success` | `Build completed successfully (18722 jobs).` Zero errors, zero non-module-system warnings across all 27 PR #142 files. |

*(Final CI runs on the docs/preprint/`VERIFY-142.md` tip commits are confirmed green after push.)*

## Coordinator addendum (2026-12-12 ~22:23 PST)

`paper.pdf` built on the coordinator desk with TinyTeX pdflatex (two passes,
exit 0): 7 pages, 379,112 bytes, SHA-256
`62a8f66e33e22db6547e69555ec1a9b10d12f566612757f1c3b3b2808353e739`, from
`paper.tex` SHA-256
`072f39f27009b962fea207e8e0f8551330f6362f49796748d623764eff596306`
(one-line `\lean` macro fix: `\text{...}` wrapper so it is valid in math
mode; no claim text changed). With the PDF present, the tranche meets the
Dec 9 bar: Lean headlines unconditional, fresh build, zero
sorry/admit/native_decide in scoped modules (coordinator grep clean),
standard axioms only, paper PDF present matching tex.
