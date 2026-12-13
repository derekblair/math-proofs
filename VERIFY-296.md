# VERIFY-296 — PR #296 verification lane (math-verify-296) and formalization lanes (math-formalize-296, math-formalize2-296, math-formalize3-296, math-formalize3r-296, math-formalize4r-296, math-formalize5r-296)

- **Lane:** `math-verify-296` on bakkie (batch 13 verify+PDF, math-orchestrator 2026-12-09). Run 2026-12-09 to 2026-12-10 (machine local time).
- **PR:** derekblair/math-proofs#296, "Prove Tokushige’s k=7, k=8 and k=9 cases and determine eight Hamming burning numbers". State recorded by `gh pr view 296`: draft, OPEN, base `master`.
- **Head verified:** `peter/hamming-burning-12-ternary-20261204` @ `3a3824be3f440da5e68d11672ed3521502600a3f`. Before committing, `git fetch` confirmed the remote branch was still at this commit.
- **Merge-base with master:** `4d1c100a70299b6366216f0eeb3a2157457daaf5`.
- **Toolchain:** `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`. `lean --version` prints `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679`. The local cache `~/lean-cache/mathlib-56a00585` is at that commit.
- **Formalization lane:** `math-formalize-296` on bakkie, 2026-12-10, the successor to the FAIL-headline verdict below. It added Lean commits `8843345dc` (Tokushige-form statements and reductions) and `dfcd6cad0` (b(H(20,3)) = 15 and b(H(23,3)) = 17) to the same branch, plus the commit that records this update. Before each push, `git fetch` confirmed that the remote branch was at the expected parent. The details are in §11.
- **Second formalization lane:** `math-formalize2-296` on bakkie, 2026-12-10, the successor to the PARTIAL verdict of `math-formalize-296`. It added Lean commits `350d611b5` (b(H(15,3)) = 12 and b(H(18,3)) = 14), `e33821114` (b(H(21,3)) = 16) and `23c1aa266` (`Statement 7` for 265 profile shapes) to the same branch, plus the commit that records this update. Before each push, `git fetch` confirmed that the remote branch was at the expected parent. The details are in §12.
- **Third formalization lane:** `math-formalize3-296` on bakkie, 2026-12-10, the successor to the PARTIAL verdict of `math-formalize2-296`. It merged master (`68cfa271e`) and added Lean commits `10706d81f` (`Statement 7` for all 281 balanced shapes), `040e79fba` (b(H(24,3)) = 18 reduced to 1,452 mixed profiles) and `4359dccba` (b(H(24,3)) = 18 and `sixBurningNumbers`) to the same branch, plus the commit that records this update. Before each push, `git fetch` confirmed that the remote branch was at the expected parent. The details are in §13.
- **Resumed third formalization lane:** `math-formalize3r-296` on bakkie, 2026-12-10. It merged master (`898005439`) and added Lean commit `f4386d558` (`Statement 7` reduced to 2,444 explicit residual profiles). The `math-verify-296-kimi` resume completed its interrupted verification and recording work (`e9845fd6a`). The details are in §14.
- **Resumed fourth formalization lane:** `math-formalize4r-296` on dominic, 2026-12-12 to 2026-12-13. Resumed from WIP preservation head `84fc2819b` (on top of `4e00cdd3a` / `e9845fd6a`, with `origin/master` @ `07cd3e281` already an ancestor), replaced infeasible 8.28M-leaf brute-force sharding with SWAR adjoint upper-envelope branch-and-bound + `C₃` cyclic shift symmetry, proved **unconditional `Statement 7`** (`Tokushige7.statement7`) and **unconditional `b(H(22,3)) = 16`** (`TokushigeProblem.burningNumber_22`) in commit `ee08bb859`, and added `k`-parametric 1D adjoint upper-envelope reductions for **`Statement 8`** (180 shapes, 450,288 / 13,884,156 raw profiles) and **`Statement 9`** (136 shapes, 253,638 / 30,260,340 raw profiles) in commit `10ac8d707`. The details are in §15.
- **Resumed fifth formalization lane:** `math-formalize5r-296` on dominic, 2026-12-13. Built a clean `k`-parametric framework (`TernaryTokushigeJointK`, `TernaryTokushigeSliceBnB`, `TernaryTokushigeSplitBlocks`, `TernaryTokushigeWalkK`; commit `f81c41951`), proved **unconditional `Statement 8`** (`Tokushige8.statement8`, discharging `Remaining8`, commit `14c792eb5`), proved **unconditional `Statement 9`** (`Tokushige9.statement9`, discharging `Remaining9`), **`b(H(28,3)) = 20`** (`TokushigeProblem.burningNumber_28`), and **`TokushigeProblem.problemCases789_proved : ProblemCases789`** while cutting kernel build times by >11× and peak RSS to ≤3.05 GiB across all shards (commit `2be267f0f`), merged `origin/master` (`c27af0180` in `ff4443e98`, and `992c75ee9` [PR #144] in `8f251dc1a`, strict union on `CONTENTS.md`), replayed all `134/134` declaration-bearing Tranche-5 modules under `leanchecker` v4.35.0 (`4,749.21s`), verified green GitHub Actions `Lean Action CI` (`19,696` jobs), and rebuilt the 29-page `paper.pdf` matching `paper.tex` cleanly with zero warnings. The details are in §16.

## Current verdict (math-formalize5r-296, 2026-12-13): PASS

**Every mathematical headline claim and every bar requirement of PR #296 is unconditionally proved and verified:** C1 (`Statement 7`), C2 (`Statement 8`), C3 (`Statement 9`), and C4 (all 8 headline burning numbers — plus `b(H(22,3)) = 16` and `b(H(28,3)) = 20`) are proved unconditionally in Lean 4.35.0 with fresh `--trust=0` build, zero `sorry`, zero `admit`, zero `native_decide`, zero warnings in the tranche-5 modules, standard axioms `[propext, Classical.choice, Quot.sound]` only, `134/134` `leanchecker` replay, a green merge build (`19,750` jobs) and a rebuilt 29-page `paper.pdf` matching `paper.tex` (§17).

- **Proved (Lean 100% complete).** Every one of the 134 new/changed Tranche-5 modules (132 new + `TernaryTokushige8` + `TernaryTokushige9`, bringing PR #296 to **410** ternary/Hamming `Combinatorics` modules) and the umbrella `Mathproofs.Combinatorics` compiled cleanly with `lean --trust=0` (0 warnings), passes full source hygiene (`0` code hits for `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/`implemented_by`/`extern`/`ofReduceBool`/`#eval`/`set_option`), depends only on `[propext, Classical.choice, Quot.sound]` (`Sweep296M.lean`: **256,218 constants**, `178,550` theorems, `77,642` definitions, `26` other, `0` axiom/opaque declarations, `0` non-standard dependencies), passes v4.35.0 `leanchecker` replay (`134/134` declaration-bearing Tranche-5 modules `rc=0`, `4,749.21s` total; import-only umbrella `Mathproofs.Combinatorics` has 0 declarations), passes byte-for-byte generator determinism (`128/128` generated Lean files match via `cmp -s` from fresh C++ planner compilation + Python generation), and passes GitHub Actions `Lean Action CI` (`19,696` jobs, PR run `49106360527` and WIP push run `49106356223` both `SUCCESS` on `ff4443e98`).
  - **Unconditional `Statement 8` (`k = 8, n = 25`)** (`Tokushige8.statement8`, `Tokushige8.remaining8_proved`, new): certifies all **917 good shapes** (`180` Tranche-4 1D + `4` new pure-1D + `498` 0-branch 2D + `235` BnB 2D; `1,674,504` BnB mults; `10,044` 1D and `12,309` 2D non-root DAG steps), proves partition completeness over all **1,291** partitions of 25 into `≤ 9` parts (`allPartsCovered8`), covers all **374 bad shapes** across **154,190 `CanonMax` profiles** (`134,915` `merge2` + `19,274` `coalU` across `10` walk shards / `1,032` theorems + `1` residual), and discharges the unique split-block residual profile `[5,4,4,2,2,2,2,2,2]` (`Tokushige8.res8_solvable`). **Headline C2 (`k = 8`) is complete.**
  - **Unconditional `Statement 9` (`k = 9, n = 28`) and `b(H(28,3)) = 20`** (`Tokushige9.statement9`, `Tokushige9.remaining9_proved`, `Tokushige9.burningNumber_28`, `TokushigeProblem.burningNumber_28`, new): certifies all **1,463 good shapes** (`136` Tranche-4 1D + `27` new pure-1D [4 at `w=36`, 23 high-mass at `w=41`] + `708` 0-branch 2D + `592` BnB 2D via `bnbSliceTail` + `3,194` named bank constants; `11,481,684` BnB mults; `14,996 + 330` 1D and `25,866` 2D non-root DAG steps), proves partition completeness over all **2,194** partitions of 28 into `≤ 9` parts (`allPartsCovered9`), covers all **731 bad shapes** across **420,206 `CanonMax` profiles** (`369,286` `merge2` + `50,911` `coalU` across `20` walk shards / `2,288` theorems + `9` residuals), and discharges all **9 split-block residual profiles** (`Tokushige9.res9_solvable`). **Headline C3 (`k = 9`) is complete.**
  - **Full `ProblemCases789` conjunction** (`TokushigeProblem.problemCases789_proved : Statement 7 ∧ Statement 8 ∧ Statement 9`, new).
  - **Everything listed as proved in prior verdicts** remains intact verbatim with zero weakening of any statement or hypothesis (`Tokushige7.statement7`, `TokushigeProblem.burningNumber_22`, `TokushigeProblem.sixBurningNumbers`, `Tokushige8.statement8_iff_remaining`, `Tokushige9.statement9_iff_remaining`, etc.).
- **Exact remaining gap.**
  - **NONE.** All PR #296 headline claims C1, C2, C3, and C4 are proved unconditionally in Lean, and `preprints/ternary-hamming-burning-December-9-2026/paper.pdf` is freshly compiled from `paper.tex` with zero warnings and matches the verified results (§17.4). (`k = 6` [Mellino `arXiv:2611.01429v1`, independent computational proof; no priority claim], `k ≥ 10`, and general `n` remain outside PR #296 scope.)
- **Headline status.** **C1 (`k = 7`) COMPLETE; C2 (`k = 8`) COMPLETE; C3 (`k = 9` + `b(H(28,3)) = 20`) COMPLETE; C4 (all 8 burning numbers + `n = 22, 28`) COMPLETE.** Strict tranche verdict: **PASS**.
- **Prior art.** A. Mellino (*Tokushige's Problem 12 at k = 6: an exact computational proof*, `arXiv:2611.01429v1` / `https://hexagonmath.org/2611.01429v1`) covers `k = 6` independently (`k = 7..11` not covered); cited in `paper.tex`, `README.md`, and `CONTENTS.md` with no priority claim.
- **Paper.** `preprints/ternary-hamming-burning-December-9-2026/paper.tex` is updated so every theorem, count, Lean identifier (`211/211` `\lean{...}` declarations verified in the compiled `Mathproofs.Combinatorics` environment via `CheckPaperNames5.lean`), and scope boundary agrees with the checked declarations. `preprints/ternary-hamming-burning-December-9-2026/paper.pdf` is freshly compiled (29 pages, sha256 `5d4003261d8b37d8e15f350b90deaefab28650424a49a1f29d3439169a690cf8`, 0 warnings, 0 overfull boxes, 25/25 embedded Type 1 fonts, §17.4).
- **PR data used.** The generators read the shape/profile lists (`K8-GOOD-SHAPES.tsv`, `K9-GOOD-SHAPES.tsv`, `CHUNK-*.tsv.{gz,xz}`) purely as untrusted hints to plan DAG envelopes, BnB certificates, walk codes, and split matrices. Lean checks every single bank, DAG step, BnB pruning step, partition completeness check, walk certificate, and split-block matrix directly inside its kernel.

## Verdict (math-formalize4r-296, 2026-12-13): PARTIAL; superseded, kept for history

The headline is stated in Lean in Tokushige's original form (§11). **C1 (`Statement 7`, unconditionally) and C4 (all 8 headline burning numbers, plus `b(H(22,3)) = 16`) are now completely proved**, and **C2 (`Statement 8`) and C3 (`Statement 9`) now have `k`-parametric 1D envelope reductions** (`Statement 8 ↔ Remaining8`, `Statement 9 ↔ Remaining9`), but full `Statement 8` and `Statement 9` remain open and `paper.pdf` awaits TeX regeneration on a TeX-equipped host (§15.10). Nothing below claims more than the Lean kernel checked (§15).

- **Proved.** Every new/changed module (24 modules added by tranche 4, bringing PR #296 to 278 `Combinatorics` modules) is kernel-checked from a fresh clean rebuild (`lean --trust=0`, 366.1s total, 0 warnings), depends only on `propext`, `Classical.choice` and `Quot.sound` (2,616 constants swept, 0 axiom/opaque declarations, 0 non-standard axioms), and passes `leanchecker` replay (24/24 `rc=0`, 342.3s total). GitHub Actions `Lean Action CI` passed full-repository builds (`19,082 jobs`) on both `ee08bb859` (push `49054459354`, PR `49054464419`) and `10ac8d707` (push `49056892489`, PR `49056895647`, WIP push `49055445541`) (§15.11).
  - **Unconditional `Statement 7`** (`Tokushige7.statement7`, new): discharges all 2,444 residual profiles (`Tokushige7.residual7_proved : Residual7`) using 32 kernel-verified hybrid two-colour joint shape certificates (`TernaryTokushige7JointCertA`–`H`, `41,499` packed SWAR multiplications total) and tree-recursive residual verification (`TernaryTokushige7JointResidual`). **Headline C1 (`k = 7`) is complete.**
  - **Unconditional `b(H(22,3)) = 16`** (`Tokushige7.burningNumber_22`, `TokushigeProblem.burningNumber_22`, new): derived from `Tokushige7.statement7` via `burningNumber_22_of_statement7`. Together with `n = 12, 15, 18, 20, 21, 23, 24, 25`, **nine exact ternary Hamming burning numbers** (all 8 headline burning numbers + `n = 22`) are now unconditionally proved. **Headline C4 is complete.**
  - **`Statement 8` for 180 accepted 1D envelope shapes and valid coalescings** (`Tokushige8.statement8_accepted`, `statement8_blocks`, `statement8_certified`, new) and exact gap equivalence **`Tokushige8.statement8_iff_remaining : Statement 8 ↔ Remaining8`** (`TernaryTokushige1DEnv`, `TernaryTokushige8Shapes`, `TernaryTokushige8`). These 180 shapes cover 450,288 of the 13,884,156 raw profiles of size 25 (3.24%, count outside Lean); all 180 appear in `K8-GOOD-SHAPES.tsv`.
  - **`Statement 9` for 136 accepted 1D envelope shapes and valid coalescings** (`Tokushige9.statement9_accepted`, `statement9_blocks`, `statement9_certified`, new) and exact gap equivalence **`Tokushige9.statement9_iff_remaining : Statement 9 ↔ Remaining9`** (`TernaryTokushige1DEnv`, `TernaryTokushige9Shapes`, `TernaryTokushige9`). These 136 shapes cover 253,638 of the 30,260,340 raw profiles of size 28 (0.84%, count outside Lean); all 136 appear in `K9-GOOD-SHAPES.tsv`.
  - Everything listed as proved in the previous verdicts (all Tranche 1–3r theorems remain intact without weakening).
- **Stated but not proved: the exact remaining gap (§15.9).**
  - `Tokushige8.Remaining8`: `Statement 8` for centre sequences whose profile shape is not among `acceptedShapes8` (13,433,868 of 13,884,156 raw profiles, count outside Lean).
  - `Tokushige9.Remaining9`: `Statement 9` for centre sequences whose profile shape is not among `acceptedShapes9` (30,006,702 of 30,260,340 raw profiles, count outside Lean).
- **Headline status.** **C1 (`k = 7`) COMPLETE; C4 (all 8 burning numbers + `n = 22`) COMPLETE;** C2 (`k = 8`) partial (180 shapes); C3 (`k = 9`) partial (136 shapes). Overall headline verdict: **PARTIAL**.
- **Prior art.** A. Mellino (*Tokushige's Problem 12 at k = 6: an exact computational proof*, `arXiv:2611.01429v1` / `https://hexagonmath.org/2611.01429v1`) covers `k = 6` independently (`k = 7..11` not covered); cited in `paper.tex` and `README.md` with no priority claim.
- **Paper.** `preprints/ternary-hamming-burning-December-9-2026/paper.tex` is updated so every claim, count, Lean name (32/32 verified in environment), and remaining gap matches Lean verbatim. `paper.pdf` (23 pages, sha256 `aeb08c57f686d580060295b80df451cfc04b3baf0aaa58f77a29a6c0a7ae147c`) remains the historical December 10 tranche-3r build because `dominic` lacks a LaTeX engine (`pdflatex`/`tectonic`/`latex.ltx`); `README.md` and `CONTENTS.md` document the historical-PDF notice pending TeX rebuild (§15.10).
- **PR data used.** For `k = 7` joint certificates, `research/ternary-hamming-burning-12/tokushige7-lean/joint/{joint-bounds32.tsv,needed-joint-shapes.tsv,residual-certificates551.tsv}` were transcription-verified verbatim against `GOOD-JOINT-SHAPES.tsv` (32/32 exact match, 0 mismatches); Lean checks every bank, envelope, branch-and-bound bound, coalescing, and band condition directly in the kernel. For `k = 8` and `k = 9`, Lean proves the 180 and 136 1D envelope shapes from first principles reusing `Tokushige7.bankOf7` (`s = 1..22`).

## Verdict (math-formalize3r-296, 2026-12-10): PARTIAL; superseded, kept for history

The headline is stated in Lean in Tokushige's original form (§11). More of it is now proved, but not all of it. Nothing below claims more than the Lean kernel checked (§14).

- **Proved.** Each item is kernel-checked from a fresh 262-module build at `f4386d558`, depends only on `propext`, `Classical.choice` and `Quot.sound`, and passes a `leanchecker` replay (all 43 modules of this lane). GitHub CI also passed on `f4386d558`: push run 48726897845 and PR run 48726901887 (§14.11).
  - `Statement 7` for every centre list unless one of the 18 symmetric images of its type profile is among 2,444 explicitly listed residual profiles (`Tokushige7.statement7_of_not_residual`, new).
  - `Tokushige7.statement7_iff_residual : Statement 7 ↔ Residual7` (new), reducing the rest of k = 7 to the centre lists whose profiles are in that list.
  - `Statement 7` for every centre list whose first three centres have one of the 281 accepted profile shapes (`Tokushige7.statement7_accepted`, from §13).
  - b(H(24,3)) = 18 and `TokushigeProblem.sixBurningNumbers` (from §13). With n = 12 and 25 from the PR, **all 8 headline burning numbers are proved**, so C4 is complete.
  - Everything listed as proved in the previous verdicts.
- **Stated but not proved: the exact remaining gap (§14.9).**
  - `Tokushige7.Residual7`: `Statement 7` for the centre lists whose profile is one of the 2,444 residual entries. Their 18-image orbits contain 34,326 of the 5,852,925 profiles, a count made outside Lean. This strictly shrinks the previous `Remaining7` gap of 4,410,270 profiles.
  - `Statement 8` and `Statement 9`, with no reduction to a finite certificate. The next faithful increment requires the k-parametric refactor described in §14.9.
- **Headline status.** C1 (k = 7) is partial; C2 and C3 (k = 8, 9) are open; C4 is complete: all eight burning numbers, including the six that the PR had only computer-assisted (n = 15, 18, 20, 21, 23, 24). The headline is not PASS.
- **Paper.** The updated preprint is present as a reproducible 23-page PDF; its claims, verification figures and remaining gap agree with the Lean proof (§14.10).
- **PR data used.** The proofs use the same three PR files as data only: `dimension-21/H21-CERT.tsv.gz.b64` (histograms `m`), `dimension-24/H24-CERT.tsv.gz` (histograms `m` and `cut`), and `GOOD-BALANCED-SHAPES.tsv`. The residual search uses the accepted shapes to propose certificate codes; Lean checks every code. The PR's C++, Node and Python replays were not rerun.

## Verdict (math-formalize3-296, 2026-12-10): PARTIAL; superseded, kept for history

The headline is stated in Lean in Tokushige's original form (§11). More of it is now proved, but not all of it. Nothing below claims more than the Lean kernel checked (§13).

- **Proved.** Each item is kernel-checked from a fresh build at `4359dccba`, depends only on `propext`, `Classical.choice` and `Quot.sound`, and passes a `leanchecker` replay. GitHub CI also built every head that this lane pushed before the review commit, and every run passed. That includes `4359dccba` (push run 48618574567 and PR run 48618589066) and the recording commit `66eb078bf`, whose push run rebuilt every repository module from source (run 48642181692; §13.12).
  - b(H(24,3)) = 18: `TokushigeProblem.burningNumber_24` (new), and with it `TokushigeProblem.sixBurningNumbers : SixBurningNumbers` (new). With n = 12 and 25 from the PR, **all 8 headline burning numbers are proved**, so C4 is complete.
  - `Statement 7` for every centre list whose first three centres have one of the 281 accepted profile shapes (`Tokushige7.statement7_accepted`). Those are all the shapes that the PR's balanced-slice certificate lists, and they cover 1,442,655 of the 5,852,925 type profiles (24.6%), up from 265 shapes and 1,434,726 profiles.
  - Everything listed as proved in the previous verdicts.
- **Stated but not proved: the exact remaining gap (§13.10).**
  - `Tokushige7.Remaining7`: `Statement 7` for the centre lists whose shape is not accepted (4,410,270 profiles). `statement7_iff_remaining` proves `Statement 7 ↔ Remaining7`.
  - `Statement 8` and `Statement 9`, with no reduction. For k = 8, the k = 7 method was measured on the PR's shapes: it would cover 390 of 917 shapes (2,275,254 of 13,884,156 profiles), after a refactor of the k = 7 check into a k-parametric one (§13.10).
- **Headline status.** C1 (k = 7) is partial; C2 and C3 (k = 8, 9) are open; C4 is complete: all eight burning numbers, including the six that the PR had only computer-assisted (n = 15, 18, 20, 21, 23, 24). The headline is not PASS.
- **PR data used.** The proofs use three PR files as data only:
  - the histograms `m` of `dimension-21/H21-CERT.tsv.gz.b64` (n = 21);
  - the histograms `m` and the field `cut` of `dimension-24/H24-CERT.tsv.gz` (n = 24);
  - the shape list `GOOD-BALANCED-SHAPES.tsv` (k = 7).

  Lean checks everything derived from them. The PR's C++, Node and Python replays were not rerun.

## Verdict (math-formalize2-296, 2026-12-10): PARTIAL; superseded, kept for history

The headline is stated in Lean in Tokushige's original form (§11). More of it is now proved, but not all of it. Nothing below claims more than the Lean kernel checked (§12).

- **Proved.** Each item is kernel-checked from a fresh build at `23c1aa266`, depends only on `propext`, `Classical.choice` and `Quot.sound`, and passes a `leanchecker` replay. GitHub CI also built the head `01685a5bd` successfully (§12.15).
  - b(H(15,3)) = 12, b(H(18,3)) = 14 and b(H(21,3)) = 16: `TokushigeProblem.burningNumber_15`, `burningNumber_18` and `burningNumber_21` (new). With n = 20 and 23 from §11 and n = 12 and 25 from the PR, **7 of the 8 headline burning numbers are proved**. Only b(H(24,3)) = 18 is not.
  - `Statement 7` for every centre list whose first three centres have one of 265 accepted profile shapes (`Tokushige7.statement7_accepted`, new). These shapes cover 1,434,726 of the 5,852,925 type profiles (24.5%).
  - Everything listed as proved in the previous verdict.
- **Stated but not proved: the exact remaining gap (§12.13).**
  - `TokushigeProblem.RemainingLowerBound24 := ¬ HasHammingBurningCover 24 17`. `sixBurningNumbers_iff_remaining24` proves `SixBurningNumbers ↔ RemainingLowerBound24`.
  - `Tokushige7.Remaining7`: `Statement 7` for the centre lists whose shape is not accepted (4,418,199 profiles). `statement7_iff_remaining` proves `Statement 7 ↔ Remaining7`.
  - `Statement 8` and `Statement 9`, with no reduction.
- **Headline status.** C1 (k = 7) partial, C2 and C3 (k = 8, 9) open, C4 five of six (n = 24 open). The headline is not PASS.
- **PR data used.** The proofs use two PR files as data only: the histograms `m` of `dimension-21/H21-CERT.tsv.gz.b64` for n = 21, and the shape list `GOOD-BALANCED-SHAPES.tsv` for k = 7. Lean checks everything derived from them. The PR's C++, Node and Python replays were not rerun.

## Verdict (math-formalize-296, 2026-12-10): PARTIAL; superseded, kept for history

The whole headline is now **stated** in Lean, in Tokushige's original form, but only part of it is **proved**. Nothing below claims more than the Lean kernel checked (§11).

- **Proved.** Each item is kernel-checked from a fresh build, depends only on `propext`, `Classical.choice` and `Quot.sound`, and passes a `leanchecker` replay.
  - b(H(20,3)) = 15 and b(H(23,3)) = 17: `TokushigeProblem.burningNumber_20` and `burningNumber_23`. These are 2 of the 6 burning numbers that the PR claimed without Lean. Together with n = 12 and n = 25 from the PR, 4 of the 8 headline burning numbers are now proved.
  - Tokushige's observation: `Statement k → b(H(3k+1,3)) = 2k+2` for k ≥ 1 (`burningNumber_of_statement`).
  - `Statement k` for k ≤ 5 (`statement_le5`), and hence b(H(n,3)) = 4, 6, 8, 10, 12 for n = 4, 7, 10, 13, 16.
  - Paper Lemma 1.1, the equivalence of the g-form and the band form: `g3_lt_iff`.
- **Stated but not proved: the exact remaining gap (§11.9).**
  - `TokushigeProblem.ProblemCases789 := Statement 7 ∧ Statement 8 ∧ Statement 9` (headline C1–C3). Only its consequences `burningNumber_22_of_statement7` and `burningNumber_28_of_statement9` are proved.
  - `TokushigeProblem.RemainingFourLowerBounds`: no burning sequence of length 11, 13, 15 or 17 in H(15,3), H(18,3), H(21,3) or H(24,3) respectively. `sixBurningNumbers_iff` proves `SixBurningNumbers ↔ RemainingFourLowerBounds`, so these four non-existence statements are exactly what C4 still lacks. `FourBall.fineBoundFails_15`, `_18`, `_21` and `_24` prove that the four-ball criterion used for n = 20 and n = 23 cannot establish any of them.
- **Not used.** The proofs above do not depend on the PR's C++, Node or Python certificates, which this lane did not rerun.

## Original verdict (math-verify-296, 2026-12-09); superseded, kept for history

**FAIL at the headline verified-proof + PDF bar.** The Lean statements that do exist are verified, at a narrower scope than the headline (**PASS, scoped partial**).

- **The headline is not in Lean.** The PR's headline claims are Tokushige's Problem 12 for k = 7, 8, 9 and the burning numbers b(H(n,3)) for n = 15, 18, 20, 21, 23, 24. None of them has a Lean statement. They rest on computer-assisted certificates (C++/Node/Python replays), which this lane did not rerun. The PR's own documents say they are not formalized.
- **What is in Lean is verified.** Each of the following statements is faithful, compiles from source with the pinned toolchain, passes a `leanchecker` replay, and depends only on `propext`, `Classical.choice` and `Quot.sound`:
  - b(H(12,3)) = 10 and b(H(25,3)) = 18. These are 2 of the 8 headline burning numbers, and both are **PASS full**.
  - Tokushige's Problem 12 for k ≤ 5 (`small_residual_le5`), **PASS full** for those k. It is not a PR headline claim.
  - The all-k subclass of Problem 12 in which the normalized columns take at most nine distinct values (`nine_normalized_columns`), **PASS scoped**.
  - The all-k first-three-bands profile lemma (`balanced_prefix_all_k`), **PASS scoped**.
- **The paper is written.** It is at `preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf` (9 pages). It states only the scope above and lists the computer-assisted claims as not covered.

## 1. The PR's exact headline claims

These come from the PR title and the body's bold headings, quoted from `gh pr view 296`:

| # | Claim (as stated in the PR) | Lean statement in PR head? |
|---|---|---|
| C1 | "New complete k=7 finite case of Tokushige’s stronger Problem 12": all 22 simultaneous bands for arbitrary ordered centre lists in dimension 22 | **No.** The body says "computer-assisted, not fully formalized in Lean" |
| C2 | "New complete k=8 finite case of the stronger Problem 12": dimension 25 | **No.** The body says "computer-assisted, not fully formalized in Lean" |
| C3 | "Complete k=9 finite case of the stronger Problem 12": dimension 28 | **No.** The body says "computer-assisted, not yet fully formalized in Lean" |
| C4 | "determine eight Hamming burning numbers": b(H(n,3)) = 10, 12, 14, 15, 16, 17, 18, 18 for n = 12, 15, 18, 20, 21, 23, 24, 25 | **Only n = 12 and n = 25.** For n = 15, 18, 20, 21, 23, 24 the body says "computer-assisted only" |

The PR also contains Lean results that are not in the title:

| # | Lean result | Statement |
|---|---|---|
| L1 | `OneCenterBudget.small_residual_le5` (and `small_residual_le3`) | Problem 12 (band form) for every k ≤ 5 |
| L2 | `FullSignatureResidual.nine_normalized_columns` | Problem 12 (band form), every k, when the normalized columns take ≤ 9 distinct values |
| L3 | `TernaryPhaseBridge.balanced_prefix_all_k` | Every k: the first three bands can be met by a balanced histogram on the nine types of the first three centres (profile level) |

**The last paragraph of the PR body is out of date.** It says that the full-column-signature module reduces the problem "with at most 16 homogeneous signature classes to a residual oracle at length ≤31 … the residual numerical oracle is not proved in Lean." In the head commit:

- `full_signature_reduction_literal` (m ≤ 16) is still conditional on that oracle;
- the oracle *is* proved for residual length ≤ 16 (k₀ ≤ 5), via L1 (commits `89c715bf6`, `647f3a3fa`, `3a3824be3`);
- this gives the unconditional L2 for ≤ 9 classes.

The body does not mention L2.

## 2. Statement fidelity

### 2.1 Definitions as printed by Lean (`#print`, probe output)

```
def TernaryCover.HasHammingBurningCover : ℕ → ℕ → Prop :=
fun n k => ∃ center, (∀ (i : Fin k), (center i).length = n) ∧ ∀ w ∈ words n, ∃ i, hamming (center i) w ≤ k - 1 - ↑i
def TernaryContingency.tally : TernaryContingency.Symbol → TernaryContingency.Word → ℕ :=
fun s w => count (fun x => decide (x = s)) w
def OneCenterBudget.goodColor : ℕ → ℕ → ℕ → Bool :=
fun k i x => decide (k + 1 ≤ x + i ∧ x ≤ k + i)
def BalancedNine.Band : ℕ → ℕ → ℕ → Prop :=
fun k i count => k + 1 ≤ count + i ∧ count ≤ k + i
def FullSignatureResidual.normalizeColumns : List FullSignatureResidual.Column → List FullSignatureResidual.Column :=
fun cols => List.map (fun c i => TernaryContingency.diff (c 0) (c i)) cols
```

Other relevant definitions:

- `TernaryContingency.diff c x` is x − c in Z₃. The printed match table agrees, and `TernaryContingency.diff_code` proves `symCode (diff c x) = (symCode x + 3 - symCode c) % 3`.
- `differenceWord` applies `diff` coordinatewise.
- `wordCounts w` is `(tally a w, tally b w, tally c w)`.
- `Symbol` is `Digit`, and `Word` is `List Symbol`.

### 2.2 Headline theorem statements (`#check`, probe output)

```
ternaryHamming12_burningNumber_ten : HasHammingBurningCover 12 10 ∧ ∀ k < 10, ¬HasHammingBurningCover 12 k
ternaryHamming25_burningNumber_eighteen : HasHammingBurningCover 25 18 ∧ ∀ k < 18, ¬HasHammingBurningCover 25 k
OneCenterBudget.small_residual_le5 : ∀ k ≤ 5,
  ∀ (centers : ℕ → TernaryContingency.Word),
    (∀ (i : ℕ), List.length (centers i) = 3 * k + 1) →
      ∃ w,
        List.length w = 3 * k + 1 ∧
          ∀ (i : ℕ),
            1 ≤ i →
              OneCenterBudget.good k i
                  (TernaryContingency.wordCounts (TernaryContingency.differenceWord (centers i) w)) =
                true
FullSignatureResidual.nine_normalized_columns : ∀ (cols : List FullSignatureResidual.Column) (k : ℕ),
  cols.length = 3 * k + 1 →
    ∀ (roster : List FullSignatureResidual.Column),
      roster.length ≤ 9 →
        (∀ c ∈ FullSignatureResidual.normalizeColumns cols, c ∈ roster) →
          ∃ w,
            List.length w = 3 * k + 1 ∧
              ∀ (i : ℕ) (d : TernaryContingency.Symbol),
                BalancedNine.Band k (i + 1)
                  (TernaryContingency.tally d (TernaryContingency.differenceWord (List.map (fun c => c i) cols) w))
TernaryPhaseBridge.balanced_prefix_all_k : ∀ (n : BalancedNine.Size) (k : ℕ),
  BalancedNine.N n = 3 * k + 1 →
    ∃ hist,
      (∀ (t : BalancedNine.Types), BalancedNine.total (hist t) = n t) ∧
        (∀ (t : BalancedNine.Types) (p p' : BalancedNine.Phase), hist t p ≤ hist t p' + 1) ∧
          ∀ (i d : BalancedNine.Phase),
            BalancedNine.Band k (↑i + 1) (BalancedNine.colorTotal (TernaryPhaseBridge.selector i d) hist)
```

### 2.3 Assessment

| Claim | Lean statement | Fidelity |
|---|---|---|
| C4, n = 12 | `ternaryHamming12_burningNumber_ten` | **PASS full.** Tokushige (arXiv:2406.19945v3) defines b(G) as the least b such that Γ_{b−1}(v₁) ∪ … ∪ Γ₀(v_b) = V. `HasHammingBurningCover n k` is exactly that ball-cover condition, with 0-indexed radius k−1−i, centres of length n, and every word of length n covered. The conjunction "10 works and no k < 10 works" is b = 10. |
| C4, n = 25 | `ternaryHamming25_burningNumber_eighteen` | **PASS full**, for the same reason. |
| C4, n = 15, 18, 20, 21, 23, 24 | none | **FAIL.** No Lean statement; computer-assisted only. |
| C1, C2, C3 (k = 7, 8, 9) | none | **FAIL.** No Lean statement. L2 and L3 are *not* substitutes: L2 covers only centre lists with ≤ 9 distinct normalized columns, and L3 covers only bands 1–3 at histogram level. |
| L1 | `small_residual_le5` | **PASS full for k ≤ 5.** Tokushige's g(u_i,w) < i is equivalent to k+1−i ≤ c_s(w−u_i) ≤ k+i for all s ∈ Z₃. This is the elementary equivalence in paper Lemma 1.1; it is *not* formalized, so the Lean statements are in band form *(superseded on 2026-12-10: formalized as `TokushigeProblem.g3_lt_iff`, §11)*. A ℕ-indexed centre sequence subsumes finite lists (entry 0 needs length n but is otherwise unused), and bands with i > 2k are vacuous (`good_late`). A probe derives the `Fin (3k+1)` finite-list form in Lean (§6). |
| L2 | `nine_normalized_columns` | **PASS scoped** (a subclass, every k). Columns are `ℕ → Symbol`; the (i+1)-st centre is `cols.map (fun c => c i)`; `normalizeColumns` subtracts the first centre; "roster of length ≤ 9 contains every normalized column" ⇔ ≤ 9 distinct normalized columns. |
| L3 | `balanced_prefix_all_k` | **PASS scoped** (profile level, first three bands only, every k). Reading it as a statement about words is informal (paper Remark 1.1). |

Non-vacuity and sanity probes (§6) all compile with standard axioms:

- `words n` is exactly the set of length-n words;
- `hamming` counts mismatched positions;
- b(H(1,3)) = 2;
- band 1 at k = 1 fails for w = u, so the band predicate is not vacuous.

## 3. Fresh build from source

**Isolation.**
- The worktree has no `lean/.lake`, and nothing was built inside it.
- Every changed module and every import it needed from the repository was compiled into the initially empty directory `OUT=/tmp/claude-1000/s/175668499768/scratchpad/build296/out` (the driver asserted it was empty).
- Modules were compiled one at a time in topological order, each in its own memory-capped `systemd-run` scope.
- The 25 new modules import only `Lean`/`Std` and each other, so they were compiled entirely from source.
- The five pre-existing modules imported by the umbrella (`Girth5Floor3v`, `Girth5Extremal`, `Girth5Floor3vRegression`, `SidonSat184`, `SidonSat184Census`) import Mathlib. They were compiled from source against the cached Mathlib `.olean` files at the pinned commit; Mathlib itself was not rebuilt.

**Command** (one per module; shown for `TernaryColumnGrouping`; `<MATHLIB_PKG_LIBS>` is the 8 `packages/*/.lake/build/lib/lean` directories of the Mathlib cache):

```
$ systemd-run --user --scope --quiet -p MemoryMax=24G -p MemorySwapMax=0 -E LEAN_PATH=<MATHLIB_PKG_LIBS>:<OUT> timeout 5400 /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -R /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296/lean -o <OUT>/Mathproofs/Combinatorics/TernaryColumnGrouping.olean -i <OUT>/Mathproofs/Combinatorics/TernaryColumnGrouping.ilean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296/lean/Mathproofs/Combinatorics/TernaryColumnGrouping.lean
```

**Result.** The driver printed `ALL_OK 31 modules in 306.8s`. Every `lean` exit status was 0, and no log contains `: error`.

The table below gives, for each module:
- the compile time and peak RSS, from `getrusage(RUSAGE_CHILDREN)` around each `lean`;
- the number of warnings;
- the result of the `leanchecker` replay (§5).

| # | Module (`Mathproofs.Combinatorics.*`) | In PR | `lean` exit | compile s | peak MiB | warnings | `leanchecker` exit | replay s |
|---|---|---|---|---|---|---|---|---|
| 1 | TernaryInitialBands | yes | 0 | 41.2 | 2472 | 3 | 0 | 32.2 |
| 2 | HammingBurningCoverMass | yes | 0 | 13.6 | 1701 | 6 | 0 | 2.5 |
| 3 | TernaryPairConvolution | yes | 0 | 0.6 | 1599 | 2 | 0 | 1.4 |
| 4 | TernaryPairConvolutionCover | yes | 0 | 0.5 | 1574 | 0 | 0 | 1.4 |
| 5 | TernaryContingency | yes | 0 | 0.9 | 1628 | 8 | 0 | 1.6 |
| 6 | FullSignatureResidual | yes | 0 | 0.8 | 1618 | 5 | 0 | 1.6 |
| 7 | TernaryMultinomial | yes | 0 | 0.8 | 1614 | 6 | 0 | 1.8 |
| 8 | TernaryContingencyNumeric | yes | 0 | 0.6 | 1601 | 0 | 0 | 2.4 |
| 9 | TernaryForcedRows | yes | 0 | 0.7 | 1600 | 4 | 0 | 2.0 |
| 10 | TernaryCartesianBudget | yes | 0 | 0.7 | 1606 | 0 | 0 | 2.3 |
| 11 | TernaryOneCenterBudget | yes | 0 | 0.8 | 1606 | 2 | 0 | 2.3 |
| 12 | FullSignatureResidualAdapter | yes | 0 | 0.5 | 1585 | 0 | 0 | 3.1 |
| 13 | TernarySmallResidual | yes | 0 | 5.0 | 2518 | 2 | 0 | 11.9 |
| 14 | TernarySmallResidual4 | yes | 0 | 23.9 | 4008 | 3 | 0 | 47.6 |
| 15 | TernarySmallResidual5 | yes | 0 | 30.8 | 2382 | 0 | 0 | 57.0 |
| 16 | FullSignatureResidualBounded | yes | 0 | 0.6 | 1590 | 0 | 0 | 2.8 |
| 17 | HammingBurningAnchors | yes | 0 | 52.7 | 4061 | 0 | 0 | 121.3 |
| 18 | HammingBurningCaseReduction | yes | 0 | 1.3 | 1633 | 5 | 0 | 2.9 |
| 19 | HammingBurningNumerical | yes | 0 | 9.4 | 2576 | 0 | 0 | 18.4 |
| 20 | HammingBurningCertificates | yes | 0 | 3.3 | 1754 | 19 | 0 | 5.1 |
| 21 | HammingBurningExact12 | yes | 0 | 3.1 | 1641 | 3 | 0 | 3.1 |
| 22 | HammingBurningExact25 | yes | 0 | 1.1 | 1643 | 0 | 0 | 4.2 |
| 23 | TernaryBandDisjoint | yes | 0 | 0.8 | 772 | 0 | 0 | 1.9 |
| 24 | TernaryBandMarginals | yes | 0 | 0.5 | 788 | 0 | 0 | 1.9 |
| 25 | TernaryColumnGrouping | yes | 0 | 0.7 | 1590 | 0 | 0 | 5.1 |
| 26 | Girth5Floor3v | dep (pre-existing) | 0 | 69.6 | 7176 | 133 | — | — |
| 27 | Girth5Extremal | dep (pre-existing) | 0 | 2.5 | 6810 | 0 | — | — |
| 28 | Girth5Floor3vRegression | dep (pre-existing) | 0 | 2.3 | 6774 | 0 | — | — |
| 29 | SidonSat184 | dep (pre-existing) | 0 | 17.6 | 5758 | 0 | — | — |
| 30 | SidonSat184Census | dep (pre-existing) | 0 | 18.1 | 3803 | 0 | — | — |
| 31 | `Mathproofs.Combinatorics` (umbrella, modified by PR) | yes | 0 | 2.0 | 7020 | 0 | — | — |

**Warnings in the 26 PR files: 68, all linter or deprecation notices.** By kind: 34 unused simp argument, 24 local variable resembles constructor, 6 `if_pos` deprecated, 3 `if_neg` deprecated, 1 `if_false` deprecated.

**Log tails** (the last lines of each module log; `PEAK_RSS_KIB` is written by the build wrapper):

```
== HammingBurningExact12
'TernaryCover.ternaryHamming12_burningNumber_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
PEAK_RSS_KIB 1681312
== HammingBurningExact25
'TernaryCover.fastBallRow25_sum' does not depend on any axioms
'TernaryCover.descending_capacity25' depends on axioms: [propext, Quot.sound]
'TernaryCover.ternaryHamming25_burningNumber_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound]
PEAK_RSS_KIB 1683024
== TernarySmallResidual5
'OneCenterBudget.slab5_16' does not depend on any axioms
'OneCenterBudget.budget5_lt' depends on axioms: [propext, Quot.sound]
'OneCenterBudget.small_residual_le5' depends on axioms: [propext, Classical.choice, Quot.sound]
PEAK_RSS_KIB 2439544
== TernaryColumnGrouping
'TernaryColumnGrouping.group_using_roster' depends on axioms: [propext, Quot.sound]
'FullSignatureResidual.nine_normalized_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
PEAK_RSS_KIB 1628724
== TernaryInitialBands
'TernaryPhaseBridge.decoded_count' depends on axioms: [propext, Quot.sound]
'TernaryPhaseBridge.checked_rows_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryPhaseBridge.balanced_prefix_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
PEAK_RSS_KIB 2531492
== Mathproofs.Combinatorics (umbrella): no output from lean (exit 0)
PEAK_RSS_KIB 7188572
```

**CI (GitHub-reported context, not first-hand).** `gh pr checks 296` shows two `build` checks passing. `gh run view` shows both are "Lean Action CI" runs (events `push` and `pull_request`) with `headSha 3a3824be3f440da5e68d11672ed3521502600a3f` and conclusion `success`.

## 4. Source scan (26 changed `.lean` files)

The file list comes from `git diff --name-only 4d1c100a70299b6366216f0eeb3a2157457daaf5 HEAD -- '*.lean'`, which gives 26 files. Hits per pattern (`grep -n -E`):

```
\bsorry\b                                     0
\badmit\b                                     0
native_decide                                 0
ofReduceBool                                  0
implemented_by                                0
@\[extern                                     0
^\s*(private |protected )?axiom\b             0
\bopaque\b                                    0
partial def                                   0
unsafe                                        5
debug\.skipKernelTC                           0
Lean\.reduceBool                              0
trustCompiler                                 0
```

**No `unsafe` declaration exists.** All 5 `unsafe` hits are the theorem name `mass_zero_of_unsafe` (lines 303, 348, 385 and 1090 of `HammingBurningCoverMass.lean`) or a doc comment ("on unsafe states", line 327).

**Options set.** `maxHeartbeats` ×9, `maxRecDepth` ×7, `exponentiation.threshold` ×1, `linter.constructorNameAsVariable` ×1 and `linter.unusedSimpArgs` ×1. None of them affects soundness.

**`#eval`.** There are two lines, `HammingBurningCoverMass.lean:1197–1198`, and both only print values. No proof uses `#eval`, and there is no `native_decide`/`ofReduceBool`. Large finite checks are `decide` / `decide +kernel`, which the kernel checks.

**Dump of declared constants** (a Lean file importing exactly the 25 PR modules): 2209 constants, made up of 1503 `thm`, 686 `def`, 3 `ind`, 14 `ctor` and 3 `rec`, with 0 axioms and 0 opaque constants.

## 5. Axioms

**`#print axioms` for each headline theorem** (probe compiled against the fresh build, `lean --trust=0`, exit 0):

```
'TernaryCover.ternaryHamming12_burningNumber_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryCover.ternaryHamming25_burningNumber_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneCenterBudget.small_residual_le3' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneCenterBudget.small_residual_le5' depends on axioms: [propext, Classical.choice, Quot.sound]
'FullSignatureResidual.nine_normalized_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
'FullSignatureResidual.permuted_nine_full_signatures' depends on axioms: [propext, Classical.choice, Quot.sound]
'FullSignatureResidual.nine_full_signatures_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'FullSignatureResidual.full_signature_literal_residual_le16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryPhaseBridge.balanced_prefix_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Sweep over every constant declared in the 25 PR modules.** The probe applies `Lean.collectAxioms` to each such constant:

```
SWEEP: 2209 constants (1503 theorems) in 25 PR modules
SWEEP: axiom declarations in PR modules: []
SWEEP: union of axioms used by all PR constants: [Classical.choice, Quot.sound, propext]
SWEEP: constants depending on a non-standard axiom: 0 []
```

**Audit of the build logs.** The PR modules' own `#print axioms` commands produced 181 output lines:

| Output | Lines |
|---|---|
| "does not depend on any axioms" | 38 |
| `[propext]` | 21 |
| `[propext, Quot.sound]` | 52 |
| `[propext, Classical.choice, Quot.sound]` | 70 |

The logs contain 0 occurrences of `sorryAx`, `ofReduceBool`, `native_decide` or `trustCompiler`.

## 6. Replay with `leanchecker` and statement probes

### 6.1 Replay

**How the tool works.** `leanchecker` is the declaration replayer shipped in the toolchain (`bin/leanchecker`; source `src/lean/LeanChecker.lean`).
- Non-`--fresh` mode: for module M, it loads the environment of M's imports from the `.olean` files and passes every constant of M through `Environment.replay`, i.e. the kernel.
- Its docstring says: "This is not an external verifier, simply a tool to detect 'environment hacking'."

**How it was run.**
- It was run separately on each of the 25 PR modules against `OUT`, with `LEAN_PATH=<MATHLIB_PKG_LIBS>:<OUT>`, `MemoryMax=24G` and `timeout 3600`.
- The driver was `python3 -I lc.py leanchecker …`, which times each run.

**Result.** Every run exited 0 and printed nothing. The table in §3 gives the per-module times, 337.8 s in total. The heavy kernel modules take time comparable to or longer than their compile, which shows the replay re-checks their proofs: `HammingBurningAnchors` 121.3 s, `TernarySmallResidual5` 57.0 s, `TernarySmallResidual4` 47.6 s, `TernaryInitialBands` 32.2 s.

**The umbrella could not be replayed by itself.** `leanchecker Mathproofs.Combinatorics` matches module names by prefix (`target.isPrefixOf m`). It therefore expanded to all 31 `Mathproofs.Combinatorics.*` modules and replayed them as parallel tasks; five of these load Mathlib. The run was SIGKILLed (exit 137) at the 24 GiB cap. The umbrella file itself contains only `import` lines and declares no constants, so the per-module runs above cover every PR declaration.

**Timing note.** The first replay pass also returned exit 0 for all 25 modules, but its timing column is void: `bc` is not installed on bakkie. That is why the timed rerun was made.

### 6.2 Statement probes

`Probe296.lean` (Appendix A) imports `Mathproofs.Combinatorics` from `OUT`. It was compiled with `lean --trust=0` and finished with `EXIT 0 SECONDS 135.2 PEAK_RSS_MIB 7104`. Its output:

```
'Probe296.words_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probe296.hamming_eq_mismatches' depends on axioms: [propext, Quot.sound]
'Probe296.k3_not_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probe296.k3_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probe296.band_not_vacuous' depends on axioms: [propext]
'Probe296.problem12_le5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probe296.least12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Probe296.least25' depends on axioms: [propext, Classical.choice, Quot.sound]
```

What each probe proves:

| Probe | Statement |
|---|---|
| `words_complete` | `w ∈ words n ↔ w.length = n` |
| `hamming_eq_mismatches` | `hamming x y` = number of mismatched positions in `List.zip x y` |
| `k3_not_one`, `k3_two` | ¬`HasHammingBurningCover 1 1` and `HasHammingBurningCover 1 2`, i.e. b(H(1,3)) = 2 = b(K₃) |
| `band_not_vacuous` | `good 1 1 (wordCounts (differenceWord aaaa aaaa)) = false` |
| `problem12_le5` | For k ≤ 5 and any `u : Fin (3k+1) → List Digit` with all lengths 3k+1, some w of length 3k+1 satisfies every band against every `u i`. This is the finite-list form, derived from `small_residual_le5`. |
| `least12`, `least25` | `HasHammingBurningCover n b ∧ ∀ k, HasHammingBurningCover n k → b ≤ k` for (n,b) = (12,10), (25,18) |

**Probe fix.** The first probe compile had a proof error in this lane's own probe lemma `problem12_le5`: `decide_eq_true_eq` did not fire under `simp`. It was fixed with `of_decide_eq_true`. Nothing in the PR was involved.

## 7. Paper

- **Location:** `preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf`. This follows the existing `preprints/<slug>/paper.{tex,pdf}` layout (e.g. `preprints/c018-a189640/`) and the dated-slug style (e.g. `preprints/erdos-straus-identity-217mod264-October-3-2026/`). The PR contained no paper, so a new one was written.
- **Title:** "Burning Numbers of the Ternary Hamming Graphs H(12,3) and H(25,3) and Small Cases of Tokushige's Simultaneous-Band Problem". Author Derek Blair; date 9 December 2026.
- **Contents:**
  - Theorems 1–5 at exactly the Lean scope (§2.3 rows PASS);
  - proof outlines (§§3–6) with every cited Lean name checked against the constant dump;
  - a verification summary (§7);
  - a section listing the PR's computer-assisted claims (k = 7, 8, 9; n = 15, 18, 20, 21, 23, 24) as **not** covered (§8).
- **Numbers recomputed independently** in Python with exact integer arithmetic, all of which agree:
  - ball sizes 1, 25, 289, 2049, 9969, 35313;
  - the 12,333 and 47,646 capacities;
  - the six dimension-25 histograms summing to 134,386,895,500;
  - the capacity 133,407,062,264;
  - the shell sizes 1, 12, 210, 4,200, 90,090, 2,018,016;
  - the k = 4 and k = 5 budget sums 83,457 and 1,919,947;
  - the fact that exactly the nine listed type vectors avoid all eight coarsening anchors;
  - the PR's profile counts 5,852,925 / 13,884,156 / 30,260,340, which equal C(n+8, 8) for n = 22, 25, 28.
- **Build:**
  - Command: `SOURCE_DATE_EPOCH=1796774400 <tectonic 0.17.0> --only-cached --keep-logs --outdir <scratch> paper.tex`. Tectonic is the binary in the Codex runtime cache, because the bakkie tectonic capability symlink is dangling. The output was copied into the preprint directory.
  - Exit 0. Two independent builds gave byte-identical PDFs.
  - The log has no errors, no overfull boxes, no undefined references or citations, and 3 mild underfull lines.
- **PDF checks:**
  - `pdfinfo`: 9 pages, letter size.
  - `pdffonts`: 20 fonts, all embedded.
  - `pdftotext`: 0 U+FFFD replacement characters.
- **Visual check:** all 9 pages were rendered with `pdftoppm -r 75` and inspected. Text, tables, displays and Lean identifiers are all present, with no missing glyphs.
- **Hashes:**
  - `paper.tex` `ec653f9532409b0d0248acdfa706f5e5b8231c6a2c31eeb5afb2d497f8fceb2c`
  - `paper.pdf` `77e5ed2c2582f0ce0b527818eae3e219930c44429936acb1451503d142a205de` (109,402 bytes)

## 8. Not verified here; caveats

- **Computer-assisted claims not replayed.** None of the certificates and replays for k = 7, 8, 9 or for n = 15, 18, 20, 21, 23, 24 was rerun. This verdict does not depend on them, because they are not Lean.
- **Band-form equivalence is informal.** The equivalence between Tokushige's g(u_i,w) < i and the band form is a three-line argument (paper Lemma 1.1), and it is not formalized. *(Superseded on 2026-12-10: `math-formalize-296` formalized it as `TokushigeProblem.g3_lt_iff`; see §11.)*
- **Publication venue not checked.** Tokushige's problem and bounds were checked against arXiv:2406.19945v3. The EJC publication cited by the PR was not checked.
- **Mathlib was not rebuilt.** It was used from the local cache at the pinned commit. Only the five pre-existing umbrella imports depend on it.
- **No external kernel was run.** `lean4lean` and `nanoda` were not run (§6 used the toolchain's own kernel via `leanchecker`).

## 9. Files

Changed Lean files in the PR (26), with line counts and SHA-256 at `3a3824be3`, all under `lean/Mathproofs/`:

| File | Lines | SHA-256 |
|---|---|---|
| `Combinatorics.lean` (umbrella, modified: +25 imports) | 32 | `2b19878e50a4a84cbaa9cd85e393a049e8365b75f5f6dbce9ec2a181a5b80407` |
| `Combinatorics/FullSignatureResidual.lean` | 257 | `7c1992ac2ed559705b49261855a6b145bb5142301d8a38f38f019226f4214e0f` |
| `Combinatorics/FullSignatureResidualAdapter.lean` | 64 | `1763ac102ccaa9f0fba60365ff6b940c4b6414eae019a4e31649667cb0eadeb4` |
| `Combinatorics/FullSignatureResidualBounded.lean` | 158 | `956e0877a35488ac630c03810df241572ae67210532a56473d1d878a35a9af50` |
| `Combinatorics/HammingBurningAnchors.lean` | 25 | `a893a09b79ee1e4b72ccfdbf5c4de08db38b544076f73bf81b46dcc98c38c9e2` |
| `Combinatorics/HammingBurningCaseReduction.lean` | 628 | `1f241a0a7b96675b354777f9028ad3c8a475f97058b691e4bbf9b2052773c479` |
| `Combinatorics/HammingBurningCertificates.lean` | 661 | `00b31076af215cf15181c1302c85ee2b2434d340ecc3d24ce20c40761a57cf53` |
| `Combinatorics/HammingBurningCoverMass.lean` | 1199 | `17550d94604d99229ae3c6bfa5c640062b111434b58e6e80ac64bf8b3ec3c739` |
| `Combinatorics/HammingBurningExact12.lean` | 425 | `ee8e37bba83d437ec2519fdecb6dca210032d01f44f5f04cba3213a5faed7930` |
| `Combinatorics/HammingBurningExact25.lean` | 430 | `76667718701aa340c7bfb92ff8a662a9faa4aa3ed95c1dccbd76f4ce3a642b34` |
| `Combinatorics/HammingBurningNumerical.lean` | 124 | `c048affabf9857da715a5d7cf93dda519dadb38fc45c6134d30c1902e547ca5c` |
| `Combinatorics/TernaryBandDisjoint.lean` | 28 | `dea8b7ef795e054906201c2969191d03cc2f553d61b28a646052678f5542235b` |
| `Combinatorics/TernaryBandMarginals.lean` | 127 | `e0c6f85ef9fa595d24d9b83a652d30853636e71ec260c6a3de730701c424c80d` |
| `Combinatorics/TernaryCartesianBudget.lean` | 147 | `a2b4b7561c2b1279d056332942c53a5243204186a738c97dc391ced33ca24c5d` |
| `Combinatorics/TernaryColumnGrouping.lean` | 82 | `dd95a59c820feae2c349623f67d83f00f219323c8dcbcd5bccd480f4ae2771c3` |
| `Combinatorics/TernaryContingency.lean` | 449 | `692ce4e386d57f1a0b4967c2b96a123aa19ec7a620859ea80e0554fb6b888d1c` |
| `Combinatorics/TernaryContingencyNumeric.lean` | 156 | `d2c25729ba54def53ec491f079ba75c724dc3048c16da7da40cdd84d64408537` |
| `Combinatorics/TernaryForcedRows.lean` | 113 | `80ef6d85a03b675b76fe6965687891b98f52e963f3d043a94af962f01b3c7856` |
| `Combinatorics/TernaryInitialBands.lean` | 923 | `06741f2e403bba8b3814c41b5a16e85ddd76639656d0097a6fa636a6ea039733` |
| `Combinatorics/TernaryMultinomial.lean` | 270 | `9aa4c18326acf93d0bbf8b532a19bbe3e26bd6cc3f5c894ee34ed8460ae4f2b7` |
| `Combinatorics/TernaryOneCenterBudget.lean` | 166 | `8c68a93bf8558bc5ad4a02fdc472ad76f3f617491e93b4d3889a8e6b43039f05` |
| `Combinatorics/TernaryPairConvolution.lean` | 151 | `90e7c40b5dd900142974790714a59c727382da3062fddb6ff89cdf763742d963` |
| `Combinatorics/TernaryPairConvolutionCover.lean` | 38 | `9557577e491ec05ffb8e5b530e8b126381815f1b3eb5b81fc86d7067967ef69b` |
| `Combinatorics/TernarySmallResidual.lean` | 116 | `637166aab412cebc734a8ae9d348ef5df6ab6a507421c65db7c3d781bfc4c310` |
| `Combinatorics/TernarySmallResidual4.lean` | 78 | `c9a48de2782ccb055f17d6727ee8a67e8db9d1ef010cb3bd707845676e7c7bf9` |
| `Combinatorics/TernarySmallResidual5.lean` | 153 | `99e2e064944360015ef252567f2a18fbbcad1979b1993e2d87d8a422933cf0f9` |

Total: 7,000 lines.

**Import closure of the headline modules:**
- Theorems 1–2 use the `HammingBurning*` modules.
- L1 uses the counting modules (`TernaryContingency*`, `TernaryForcedRows`, `TernaryMultinomial`, `TernaryPairConvolution*`, `TernaryCartesianBudget`, `TernaryOneCenterBudget`, `TernarySmallResidual*`).
- L2 adds `FullSignatureResidual*` and `TernaryColumnGrouping`.
- L3 is `TernaryInitialBands`.
- `TernaryBandDisjoint` and `TernaryBandMarginals` are imported by none of the five headline theorems' modules. They are supporting lemmas only.

## 10. Changes made by this lane

- **Added:** `VERIFY-296.md` (this file), `preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `preprints/ternary-hamming-burning-December-9-2026/paper.pdf`.
- **Untouched:**
  - Lean and proof sources (no build fix was needed);
  - `CONTENTS.md`, `lean/docs/` and `lean/formalization.yaml`. Cataloguing is left to the merge decision, since the headline fails.
- **Not done:** no merge, no un-draft, and no PR comment.

## 11. Formalization lane (math-formalize-296, 2026-12-10)

### 11.1 Brief and outcome

The brief (`/tmp/brief-math-formalize-296.md`) asked for the headline to be formalized in this order of priority:
1. Lean statements that faithfully express k = 7, 8, 9 of Problem 12 and the six missing burning numbers.
2. A reduction of those statements to finite certificates that Lean can check (kernel-checked data, no `native_decide`, no oracle axioms).
3. Proofs.

The verdict is **PARTIAL**. By priority:

| Priority | Item | Status |
|---|---|---|
| (1) statements | `Statement k`: Problem 12 in Tokushige's g-form. Also `ProblemCases789`, `BurningNumberIs` and `SixBurningNumbers` | **done**, in `TernaryTokushigeProblem` (commit `8843345dc`) |
| (2) reductions | `Statement k → BurningNumberIs (3k+1) (2k+2)` (`burningNumber_of_statement`) | **done** |
| (2) reductions | `SixBurningNumbers ↔ RemainingFourLowerBounds` (`sixBurningNumbers_iff`); all six upper halves (`six_upper_covers`) | **done** |
| (2) reductions | Four-ball criterion. `¬ HasHammingBurningCover n L` follows from a finite check over the C(n+5,5) finest profiles (`no_cover_of_fine_bound`), and from its kernel-checkable Boolean form (`no_cover_of_rows`) | **done**, for every n and L with 4 ≤ L ≤ n |
| (2) reductions | `Statement 7`, `Statement 8`, `Statement 9` reduced to finite certificates | **not done** |
| (3) proofs | b(H(20,3)) = 15 and b(H(23,3)) = 17 | **done** (commit `dfcd6cad0`) |
| (3) proofs | b(H(n,3)) for n = 15, 18, 21, 24 | **not done**. The four-ball certificate provably fails there (`fineBoundFails_*`) |
| (3) proofs | `Statement 7`, `Statement 8`, `Statement 9` | **not done** |

Proved by the way:
- `g3_lt_iff`: paper Lemma 1.1, previously informal (§8).
- `statement_le5`: `Statement k` for k ≤ 5.
- `burningNumber_4`, `_7`, `_10`, `_13`, `_16`.

### 11.2 Definitions as printed by Lean (`Probe296F.lean`)

```
def TokushigeProblem.Statement : Nat → Prop :=
fun k =>
  ∀ (u : Fin (3 * k + 1) → List Digit),
    (∀ (j : Fin (3 * k + 1)), (u j).length = 3 * k + 1) →
      ∃ w, w.length = 3 * k + 1 ∧ ∀ (j : Fin (3 * k + 1)), g3 (3 * k + 1) (u j) w < 3 * (↑j + 1)
def TokushigeProblem.g3 : Nat → List Digit → List Digit → Nat :=
fun n u v => max (f3 n u v) (max (f3 n u (shiftWord Digit.b v)) (f3 n u (shiftWord Digit.c v)))
def TokushigeProblem.f3 : Nat → List Digit → List Digit → Nat :=
fun n u v => (2 * ↑n - 3 * ↑(hamming u v)).natAbs
def TokushigeProblem.shiftWord : Digit → List Digit → List Digit :=
fun t v => List.map (fun x => addDigit x t) v
def TokushigeProblem.addDigit : Digit → Digit → Digit :=
fun x x_1 =>
  match x, x_1 with
  | x, Digit.a => x
  | Digit.a, Digit.b => Digit.b
  | Digit.b, Digit.b => Digit.c
  | Digit.c, Digit.b => Digit.a
  | Digit.a, Digit.c => Digit.c
  | Digit.b, Digit.c => Digit.a
  | Digit.c, Digit.c => Digit.b
def TokushigeProblem.BurningNumberIs : Nat → Nat → Prop :=
fun n b => HasHammingBurningCover n b ∧ ∀ (l : Nat), l < b → ¬HasHammingBurningCover n l
def TokushigeProblem.ProblemCases789 : Prop :=
Statement 7 ∧ Statement 8 ∧ Statement 9
def TokushigeProblem.SixBurningNumbers : Prop :=
BurningNumberIs 15 12 ∧
  BurningNumberIs 18 14 ∧ BurningNumberIs 20 15 ∧ BurningNumberIs 21 16 ∧ BurningNumberIs 23 17 ∧ BurningNumberIs 24 18
def TokushigeProblem.RemainingFourLowerBounds : Prop :=
¬HasHammingBurningCover 15 11 ∧
  ¬HasHammingBurningCover 18 13 ∧ ¬HasHammingBurningCover 21 15 ∧ ¬HasHammingBurningCover 24 17
def TernaryCover.HasHammingBurningCover : Nat → Nat → Prop :=
fun n k =>
  ∃ center,
    (∀ (i : Fin k), (center i).length = n) ∧ ∀ (w : List Digit), w ∈ words n → ∃ i, hamming (center i) w ≤ k - 1 - ↑i
def FourBall.FineBoundFails : Nat → Nat → Prop :=
fun n L =>
  ∃ p,
    p.total = n ∧
      (mass FourBall.fineStep (PackedBox.inBox (FourBall.caps n L)) (FourBall.blocks p) fun x => 0) ≤
        (ballSlice n 0 (L - 4)).sum
```

`Statement k` reads as follows:
- for all `u : Fin (3k+1) → List Digit` whose entries all have length 3k+1 (Tokushige's u₁, …, uₙ ∈ 𝔽₃ⁿ),
- there is a `w` of length 3k+1 (w ∈ 𝔽₃ⁿ)
- with `g3 (3k+1) (u j) w < 3(j+1)` for every j, that is, g(u_{j+1}, w) < j+1.

Here:
- `f3 n u v = |2n − 3·d(u,v)| = 3·f(u,v)`, because Tokushige's f(u,v) = |2n/3 − d(u,v)|;
- `g3` is the maximum of `f3` over v, v+𝟏 and v+2·𝟏, so `g3 = 3·g`.

`BurningNumberIs n b` says that a burning sequence of length b exists and that no length l < b has one. `HasHammingBurningCover` is unchanged from the PR (§2.1).

### 11.3 Headline theorem statements (`#check`, `Probe296F.lean`)

```
g3_lt_iff : ∀ (k i : Nat) (u w : List Digit),
  u.length = 3 * k + 1 →
    w.length = 3 * k + 1 →
      (g3 (3 * k + 1) u w < 3 * i ↔
        OneCenterBudget.good k i (TernaryContingency.wordCounts (TernaryContingency.differenceWord u w)) = true)
statement_le5 : ∀ (k : Nat), k ≤ 5 → Statement k
burningNumber_of_statement : ∀ (k : Nat), 1 ≤ k → Statement k → BurningNumberIs (3 * k + 1) (2 * k + 2)
burningNumber_20 : BurningNumberIs 20 15
burningNumber_23 : BurningNumberIs 23 17
sixBurningNumbers_iff : SixBurningNumbers ↔ RemainingFourLowerBounds
FourBall.no_cover_of_fine_bound : ∀ (n L : Nat),
  4 ≤ L →
    L ≤ n →
      (∀ (p : FourBall.Profile),
          p.total = n →
            (ballSlice n 0 (L - 4)).sum <
              mass FourBall.fineStep (PackedBox.inBox (FourBall.caps n L)) (FourBall.blocks p) fun x => 0) →
        ¬HasHammingBurningCover n L
FourBall.fineBoundFails_15 : FourBall.FineBoundFails 15 11
FourBall.fineBoundFails_18 : FourBall.FineBoundFails 18 13
FourBall.fineBoundFails_21 : FourBall.FineBoundFails 21 15
FourBall.fineBoundFails_24 : FourBall.FineBoundFails 24 17
```

### 11.4 How b(H(20,3)) = 15 and b(H(23,3)) = 17 are proved

**Upper halves.** `upper_cover n (2 ≤ n)` gives a burning sequence of length ⌊2n/3⌋+2 that starts with 0ⁿ, 1ⁿ, 2ⁿ. This is Tokushige's upper bound.

**Lower halves.** The two results are `FourBall.Rows20.no_cover_14 : ¬ HasHammingBurningCover 20 14` and `FourBall.Rows23.no_cover_16 : ¬ HasHammingBurningCover 23 16`. Each is `no_cover_of_rows` applied to kernel-checked data. The chain of lemmas:
- `prefix_obstruction` and `descending_capacity`: the words outside the first four balls must fit into the last L−4 balls, whose total size is `(ballSlice n 0 (L-4)).sum`. That size is 193,198,450 for n = 20 and 7,073,861,382 for n = 23.
- `normalize_quad_columns`, then `FourBall.fineOf_le` (which uses `suffix_mass_rect`, the supermodularity of box counts), then `FourBall.exists_fine_profile_le`. Every column is normalized, and splitting an equal-symbol block never increases the outside count. So some profile of six *finest* columns (one pair and two singletons) has an outside count no larger than the actual one.
- `mass_eq_word_count` and `FourBall.count_outside_four`: the DP `mass` equals the literal number of words outside the four balls.
- `FourBall.no_cover_of_fine_bound`: the criterion.
- `PackedBox.prun_mass` and `FourBall.evalSix_mass`: the packed evaluator returns exactly `mass`. It is one natural number in base 2^β, updated by one multiplication and one bitwise mask per column, and the count is its residue mod 2^β − 1.
- `FourBall.no_cover_of_rows`: the Boolean shard checks are sound, and the `AllRows` chain proves that the shards cover every profile.

**Kernel-checked data.** n = 20 has 39 shards covering 53,130 profiles, at most 2,380 per shard, with β = 32. n = 23 has 115 shards covering 98,280 profiles, at most 1,295 per shard, with β = 37. Each shard is `checkABs … = true` or `checkCs … = true`, proved by `decide +kernel`. The side conditions are also proved by `decide +kernel`:
- `box_nodup`: the mixed-radix addresses are strictly increasing;
- `digits_fit`: 3ⁿ < 2^β − 1;
- `capacity`.

**Generated files.** `research/ternary-hamming-burning-12/four-ball-lean/generate_rows.py lean` regenerates the nine `TernaryFourBallRows*` modules byte for byte; `cmp` found all nine identical. The script only chooses where the cuts fall. A wrong cut cannot prove anything, because the `AllRows` chain would fail to typecheck.

**Independent cross-check.** `u4_reference.py` is a Python dictionary DP that shares no code with Lean. It agrees with the kernel evaluator on four profiles per dimension. `Probe296F.probe_reference_values` re-proves those eight values in Lean (§11.8).

### 11.5 Fresh build

**Isolation.**
- Same method and driver as §3: `build.py`, copied unchanged.
- Run at commit `dfcd6cad0`, with only `.tex`/`.md` files modified in the working tree.
- Output directory: the new empty `OUT=/tmp/claude-1000/s/175668499768/scratchpad/f296/final/out`.
- Targets: every `.lean` file changed against the merge-base `4d1c100a7`. That is the 25 PR modules, the 15 modules of this lane and the umbrella (41 targets), plus the 5 pre-existing Mathlib-importing modules that the umbrella imports. Total: 46 compilations, one at a time, each under `MemoryMax=24G`.

**Command.** Identical to §3 except for `OUT`. For example:

```
$ systemd-run --user --scope --quiet -p MemoryMax=24G -p MemorySwapMax=0 -E LEAN_PATH=<MATHLIB_PKG_LIBS>:<OUT> timeout 5400 /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -R /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296/lean -o <OUT>/Mathproofs/Combinatorics/TernaryFourBallBurning.olean -i <OUT>/Mathproofs/Combinatorics/TernaryFourBallBurning.ilean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296/lean/Mathproofs/Combinatorics/TernaryFourBallBurning.lean
```

**Result.** The driver printed `ALL_OK 46 modules in 734.1s`. Every `lean` exit status was 0, and no log contains `: error`. The 15 new modules took 299.7 s with 0 warnings. Their largest peak RSS was 2857 MiB, for `TernaryFourBallRows23C`. The largest peak overall was 7165 MiB, for the pre-existing Mathlib-importing `Girth5Floor3v`. The `leanchecker` columns are filled for the 15 modules replayed in §11.8.

| # | Module (`Mathproofs.Combinatorics.*`, umbrella = `Mathproofs.Combinatorics`) | Origin | `lean` exit | compile s | peak MiB | warnings | `leanchecker` exit | replay s |
|---|---|---|---|---|---|---|---|---|
| 1 | TernaryInitialBands | PR | 0 | 82.3 | 2454 | 3 | — | — |
| 2 | HammingBurningCoverMass | PR | 0 | 23.4 | 1698 | 6 | — | — |
| 3 | TernaryPairConvolution | PR | 0 | 1.9 | 1606 | 2 | — | — |
| 4 | TernaryPairConvolutionCover | PR | 0 | 1.6 | 1575 | 0 | — | — |
| 5 | TernaryContingency | PR | 0 | 2.9 | 1623 | 8 | — | — |
| 6 | FullSignatureResidual | PR | 0 | 2.2 | 1620 | 5 | — | — |
| 7 | TernaryMultinomial | PR | 0 | 2.5 | 1615 | 6 | — | — |
| 8 | TernaryContingencyNumeric | PR | 0 | 1.3 | 1607 | 0 | — | — |
| 9 | TernaryForcedRows | PR | 0 | 1.5 | 1598 | 4 | — | — |
| 10 | TernaryCartesianBudget | PR | 0 | 1.3 | 1605 | 0 | — | — |
| 11 | TernaryOneCenterBudget | PR | 0 | 1.8 | 1606 | 2 | — | — |
| 12 | FullSignatureResidualAdapter | PR | 0 | 1.5 | 1588 | 0 | — | — |
| 13 | TernarySmallResidual | PR | 0 | 8.2 | 2528 | 2 | — | — |
| 14 | TernarySmallResidual4 | PR | 0 | 30.0 | 4008 | 3 | — | — |
| 15 | TernarySmallResidual5 | PR | 0 | 32.0 | 2386 | 0 | — | — |
| 16 | FullSignatureResidualBounded | PR | 0 | 0.7 | 1592 | 0 | — | — |
| 17 | HammingBurningAnchors | PR | 0 | 50.8 | 4063 | 0 | — | — |
| 18 | HammingBurningCaseReduction | PR | 0 | 1.3 | 1633 | 5 | — | — |
| 19 | HammingBurningNumerical | PR | 0 | 8.4 | 2498 | 0 | — | — |
| 20 | HammingBurningCertificates | PR | 0 | 3.1 | 1745 | 19 | — | — |
| 21 | HammingBurningExact12 | PR | 0 | 2.8 | 1645 | 3 | — | — |
| 22 | HammingBurningExact25 | PR | 0 | 1.0 | 1643 | 0 | — | — |
| 23 | TernaryBandDisjoint | PR | 0 | 0.7 | 780 | 0 | — | — |
| 24 | TernaryBandMarginals | PR | 0 | 0.5 | 783 | 0 | — | — |
| 25 | TernaryColumnGrouping | PR | 0 | 0.7 | 1591 | 0 | — | — |
| 26 | TernaryPackedBox | this lane | 0 | 0.9 | 1630 | 0 | 0 | 1.9 |
| 27 | TernaryFourBallReduction | this lane | 0 | 3.1 | 1929 | 0 | 0 | 1.8 |
| 28 | TernaryFourBallCheck | this lane | 0 | 0.7 | 1611 | 0 | 0 | 1.6 |
| 29 | TernaryFourBallRows20A | this lane | 0 | 31.3 | 2642 | 0 | 0 | 58.9 |
| 30 | TernaryFourBallRows20B | this lane | 0 | 25.6 | 2578 | 0 | 0 | 80.1 |
| 31 | TernaryFourBallRows20 | this lane | 0 | 1.2 | 1763 | 0 | 0 | 6.4 |
| 32 | TernaryFourBallRows23A | this lane | 0 | 48.1 | 2797 | 0 | 0 | 138.9 |
| 33 | TernaryFourBallRows23B | this lane | 0 | 39.7 | 2658 | 0 | 0 | 138.5 |
| 34 | TernaryFourBallRows23C | this lane | 0 | 56.7 | 2857 | 0 | 0 | 198.8 |
| 35 | TernaryFourBallRows23D | this lane | 0 | 47.6 | 2827 | 0 | 0 | 167.5 |
| 36 | TernaryFourBallRows23E | this lane | 0 | 38.3 | 2385 | 0 | 0 | 55.0 |
| 37 | TernaryFourBallRows23 | this lane | 0 | 1.7 | 1869 | 0 | 0 | 4.9 |
| 38 | TernaryTokushigeProblem | this lane | 0 | 1.1 | 1639 | 0 | 0 | 2.3 |
| 39 | TernaryFourBallBurning | this lane | 0 | 0.6 | 1594 | 0 | 0 | 2.8 |
| 40 | TernaryFourBallLimits | this lane | 0 | 3.1 | 1877 | 0 | 0 | 7.9 |
| 41 | Girth5Floor3v | pre-existing dep | 0 | 101.9 | 7165 | 133 | — | — |
| 42 | Girth5Extremal | pre-existing dep | 0 | 4.6 | 6801 | 0 | — | — |
| 43 | Girth5Floor3vRegression | pre-existing dep | 0 | 6.2 | 6771 | 0 | — | — |
| 44 | SidonSat184 | pre-existing dep | 0 | 29.4 | 5759 | 0 | — | — |
| 45 | SidonSat184Census | pre-existing dep | 0 | 24.8 | 3811 | 0 | — | — |
| 46 | (umbrella) | PR, changed | 0 | 3.0 | 7018 | 0 | — | — |

**Load.** bakkie is shared, and its load average was 6 to 23 during the build. That is why the times of the PR modules are larger than in §3.

**CI.** The umbrella imports all 15 new modules, so the repository's default build target compiles them. GitHub Actions `Lean Action CI` succeeded on `dfcd6cad0` for both triggers, `push` (run 48517251834) and `pull_request` (run 48517261069).

- The log of run 48517261069 shows `Built Mathproofs.Combinatorics.TernaryFourBallRows23C (133s)`. The other certificate modules took 68 s to 118 s each on the runner.
- The log ends with `Build completed successfully (18418 jobs)`.
- It contains `'TokushigeProblem.burningNumber_20' depends on axioms: [propext, Classical.choice, Quot.sound]` and the same line for `burningNumber_23`.

### 11.6 Source scan (16 changed `.lean` files)

`<16 files>` is `git diff --name-only 3a3824be3 dfcd6cad0 -- 'lean/*.lean'`: the 15 new modules and the umbrella.

```
$ grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\bunsafe\b|implemented_by|extern|set_option\s+(debug|trust)|ofReduceBool' <16 files>
(no output; exit 1)
$ grep -n 'set_option' <16 files>
(no output; exit 1)
$ grep -n '#eval' <16 files>
(no output; exit 1)
```

The 16 files contain no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `#eval`, and set no option at all. Large finite checks use `decide +kernel` only.

### 11.7 Axioms

The modules' own `#print axioms` commands, from the fresh-build logs:

```
'TokushigeProblem.burningNumber_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.evalSix_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.no_cover_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.fineBoundFails_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.fineBoundFails_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.exists_fine_profile_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.no_cover_of_fine_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackedBox.land_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackedBox.prun_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.g3_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.statement_le5' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.no_cover_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_22_of_statement7' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_28_of_statement9' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.six_upper_covers' depends on axioms: [propext, Quot.sound]
```

The probe's `#print axioms` (§11.8):

```
'TokushigeProblem.g3_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.statement_le5' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_25' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_22_of_statement7' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_28_of_statement9' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.upper_cover' depends on axioms: [propext, Quot.sound]
'TokushigeProblem.no_cover_of_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumberIs_of_no_cover' depends on axioms: [propext, Quot.sound]
'FourBall.exists_fine_profile_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.evalSix_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.six_upper_covers' depends on axioms: [propext, Quot.sound]
'FourBall.no_cover_of_fine_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.no_cover_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.Rows20.no_cover_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.Rows23.no_cover_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.fineBoundFails_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.fineBoundFails_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.fineBoundFails_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.fineBoundFails_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackedBox.prun_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_min_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_min_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_band_nonvacuous' depends on axioms: [propext]
'probe_fails_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_limits_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_reference_values' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every headline theorem depends on exactly `[propext, Classical.choice, Quot.sound]`. `six_upper_covers`, `upper_cover` and `burningNumberIs_of_no_cover` depend on `[propext, Quot.sound]`, and `probe_band_nonvacuous` on `[propext]`. Neither listing contains `Lean.ofReduceBool` or a `*._native.native_decide.ax_*` constant.

### 11.8 Replay with `leanchecker`, and statement probes

**Replay.**
- Each of the 15 new modules was replayed by `bin/leanchecker <module>`, against `OUT`, with `MemoryMax=12G`, `timeout 5400` and the toolchain `bin` on `PATH`. The driver is `lc3.py`, which times each run.
- Leaf names match only themselves, because `Name.isPrefixOf` compares whole components.
- The umbrella declares no constants and was not replayed (see §6.1 for why).
- The 25 PR modules are byte-identical to those replayed in §6.1: `git diff --name-status 3a3824be3 dfcd6cad0 -- lean/` lists only the 15 additions and the umbrella.

**Result.** All 15 runs exited 0 and printed nothing. The table in §11.5 gives the per-module times, 867.3 s in total. The certificate modules take 1.4 to 3.5 times their compile time, which shows that the replay re-checks every `decide +kernel` shard: `TernaryFourBallRows23C` 198.8 s, `TernaryFourBallRows23D` 167.5 s, `TernaryFourBallRows23A` 138.9 s.

**Axiom sweep.** `Sweep296F.lean` (Appendix B) applies `Lean.collectAxioms` to every constant declared in the 15 new modules. It was compiled against `OUT` with `lean --trust=0`:

```
constants in Mathproofs.Combinatorics.TernaryTokushigeProblem: 78
constants in Mathproofs.Combinatorics.TernaryPackedBox: 125
constants in Mathproofs.Combinatorics.TernaryFourBallReduction: 77
constants in Mathproofs.Combinatorics.TernaryFourBallCheck: 57
constants in Mathproofs.Combinatorics.TernaryFourBallRows20A: 33
constants in Mathproofs.Combinatorics.TernaryFourBallRows20B: 66
constants in Mathproofs.Combinatorics.TernaryFourBallRows20: 8
constants in Mathproofs.Combinatorics.TernaryFourBallRows23A: 39
constants in Mathproofs.Combinatorics.TernaryFourBallRows23B: 33
constants in Mathproofs.Combinatorics.TernaryFourBallRows23C: 54
constants in Mathproofs.Combinatorics.TernaryFourBallRows23D: 51
constants in Mathproofs.Combinatorics.TernaryFourBallRows23E: 77
constants in Mathproofs.Combinatorics.TernaryFourBallRows23: 8
constants in Mathproofs.Combinatorics.TernaryFourBallLimits: 18
constants in Mathproofs.Combinatorics.TernaryFourBallBurning: 6
SWEEP: 730 constants (626 theorems, 96 definitions, 8 other) in 15 lane modules
SWEEP: axiom declarations in lane modules: []
SWEEP: opaque constants in lane modules: []
SWEEP: union of axioms used by all lane constants: [Classical.choice, Quot.sound, propext]
SWEEP: constants depending on a non-standard axiom: 0 []
EXIT 0 SECONDS 8.6 PEAK_RSS_MIB 1595
```

**Statement probes.** `Probe296F.lean` (Appendix B) imports `TernaryFourBallBurning` and `TernaryFourBallLimits` from `OUT`. It was compiled with `lean --trust=0`: `EXIT 0 SECONDS 7.2 PEAK_RSS_MIB 1886`.

| Probe | Statement |
|---|---|
| `probe_min_20`, `probe_min_23` | `HasHammingBurningCover n b ∧ ∀ k, HasHammingBurningCover n k → b ≤ k` for (n,b) = (20,15), (23,17): a burning sequence of length b exists, and every burning sequence has length at least b |
| `probe_band_nonvacuous` | `¬ g3 4 aaaa aaaa < 3·1`: the condition in `Statement` is not vacuous; w = u fails it at j = 0 |
| `probe_fails_15` | The hypothesis of the four-ball criterion is false at (n,L) = (15,11), so it is not vacuous |
| `probe_limits_exact` | The exact numbers quoted for n = 15, 18, 21, 24: four outside counts (`mass`, the literal count) and four capacities |
| `probe_reference_values` | The two capacities 193,198,450 and 7,073,861,382, and the eight cross-check values of `u4_reference.py` |

### 11.9 The exact remaining gap

*Superseded by §12.13.* Since this section was written, n = 15, 18 and 21 have been proved, so `RemainingFourLowerBounds` has shrunk to `RemainingLowerBound24`, and `Statement 7` is proved for 265 profile shapes. The text below is kept as it was.

Two Lean propositions are stated but not proved.

1. **`TokushigeProblem.ProblemCases789 := Statement 7 ∧ Statement 8 ∧ Statement 9`** (C1–C3).
   - This lane has no reduction of these to a finite certificate.
   - The PR's certificates cover 5,852,925, 13,884,156 and 30,260,340 type profiles of the first three centres. They are computed outside Lean, and nothing in Lean checks them.
   - Only the consequences are proved: `burningNumber_22_of_statement7` and `burningNumber_28_of_statement9`.
2. **`TokushigeProblem.RemainingFourLowerBounds`** (C4 at n = 15, 18, 21, 24):

   ```
   ¬ HasHammingBurningCover 15 11 ∧ ¬ HasHammingBurningCover 18 13 ∧
     ¬ HasHammingBurningCover 21 15 ∧ ¬ HasHammingBurningCover 24 17
   ```

   - `sixBurningNumbers_iff : SixBurningNumbers ↔ RemainingFourLowerBounds` makes these four statements exactly what C4 still lacks. The other halves of C4 are proved: `six_upper_covers`, `burningNumber_20` and `burningNumber_23`.
   - `fineBoundFails_15`, `_18`, `_21` and `_24` prove that the four-ball criterion cannot close this gap. In each dimension the profile (0,0,0,k−2,k+1,k+1), with n = 3k, leaves at most as many words outside four balls as the remaining balls hold.
   - A proof needs more than four balls or a different argument.

### 11.10 Paper

`preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf` were updated to state exactly what Lean now proves. The changes:
- Title and date (10 December 2026).
- Abstract.
- New Theorem 3, b(H(20,3)) = 15 and b(H(23,3)) = 17.
- New Theorem 4, Tokushige's observation, with the corollary b(H(3k+1,3)) = 2k+2 for k ≤ 5.
- Lemma 1.1, now marked as formalized.
- Table 1 rows.
- New Section 5 with the four-ball proof and its limits.
- Verification section.
- The "not covered" section, which names the two unproved statements and the reduction.

The paper does not claim C1–C3, does not claim n = 15, 18, 21, 24, and does not state a minimum over profiles, which was not computed.

**Build.** The paper was built with Tectonic 0.17.0, the Codex-runtime binary, because the capability symlink is dangling on bakkie:

```
$ SOURCE_DATE_EPOCH=1796774400 tectonic --only-cached --keep-logs --outdir <scratch> paper.tex
```

- The run exited 0.
- stderr had 90 Fontconfig lines, which are normal on bakkie, plus notes and underfull-box warnings. `paper.log` contains no overfull box, undefined reference, missing character or TeX error.
- `pdfinfo` reports 12 pages; the previous version had 9.
- `pdffonts` lists 21 fonts, all embedded and subset: Latin Modern Type 1C and MSBM10.
- Every page was rendered with `pdftoppm` and inspected. Titles, tables, displayed formulas and the long Lean names in Table 1 and in the text lay out correctly.
- SHA-256 of the committed `paper.pdf`: `da7be0a7759b6a07e5143f642dc3ee97b44bd2e554ee5589fb3c0d60d7ff17cd`.

### 11.11 Files and commits

Lean files added or changed by this lane, all under `lean/Mathproofs/`:

| File | Lines | SHA-256 |
|---|---|---|
| `Combinatorics.lean` (umbrella, modified: +8 imports since `3a3824be3`) | 40 | `b69a37c9912e2b3d1bf7f06ecc2e9c200994265f41cdc092bd3489f56aadff86` |
| `Combinatorics/TernaryFourBallBurning.lean` | 63 | `3a707040483b83e827050b3f8f93b24598d1846cd51ef64bf68e80227e7e38e0` |
| `Combinatorics/TernaryFourBallCheck.lean` | 204 | `24648bf7f24636d72752ae903e4ebbebb564ccf58244125bff7bacdecac64100` |
| `Combinatorics/TernaryFourBallLimits.lean` | 65 | `dc51a7ad9d2227e36a63f08f90d5fe70fc6ad970f7c6e86c02c23d53d57ef32b` |
| `Combinatorics/TernaryFourBallReduction.lean` | 301 | `dd270f356f49373e906339988c758f2cd76487494afafc8e6cc4343efb4a416a` |
| `Combinatorics/TernaryFourBallRows20A.lean` | 41 | `7df452601c1305ef00df18761b48bfbcf54ac0c238ab7f2961976512bf9d573f` |
| `Combinatorics/TernaryFourBallRows20B.lean` | 110 | `ad5ed83346759fa4262dec362daec9cc568df955a9b73d38d0a7a161fb2f3505` |
| `Combinatorics/TernaryFourBallRows20.lean` | 29 | `a801ce7b6d645d3347bde7cece59596294b832bb58825bbe98bfb7cfbf905184` |
| `Combinatorics/TernaryFourBallRows23A.lean` | 37 | `9258869785acb915939588a4d2a1994ffdaeaa0f42ce2a2b8983d86e29064068` |
| `Combinatorics/TernaryFourBallRows23B.lean` | 34 | `bdd398926b2d0c701cc0859d4089185528fbe91ebd1773367df64b334ffdb6e6` |
| `Combinatorics/TernaryFourBallRows23C.lean` | 48 | `03eb7080014ae698756d46bbc5921581610035cf875e50a8e358b46bf7791f2c` |
| `Combinatorics/TernaryFourBallRows23D.lean` | 50 | `04eff7f4ea4f4437b8a149d863feaa43f09835df1216f74c28fd5700723975b5` |
| `Combinatorics/TernaryFourBallRows23E.lean` | 112 | `4a091b6f4c9d0e9fc2ae3b01da791569d9e2e21a93cf9d703bf16342fd33f4d3` |
| `Combinatorics/TernaryFourBallRows23.lean` | 32 | `71fcda6ca18e7595f6519b1c08a65c94911e7f18154145747827cc60d643f439` |
| `Combinatorics/TernaryPackedBox.lean` | 540 | `bd94def80665f3c281c8f58790cc3a1edcf59bf80eadbb2f15810765e05b9435` |
| `Combinatorics/TernaryTokushigeProblem.lean` | 355 | `1cb566c37981811dae3ed715299a6ad677d3eb73a9646a416a1a2261c067a303` |

Other files:
- `research/ternary-hamming-burning-12/four-ball-lean/`: `README.md`, `generate_rows.py` and `u4_reference.py`.
- A one-paragraph dated note appended to the PR's `research/ternary-hamming-burning-12/LEAN-VERIFICATION.md`. Its last sentence still said that dimensions 20 and 23 had only external replays.

Commits on `peter/hamming-burning-12-ternary-20261204`:
- `8843345dc`: statements and reductions.
- `dfcd6cad0`: four-ball proofs.
- The commit that adds this section, together with the paper and the note.

**Not done:** no merge, no un-draft and no PR comment. `CONTENTS.md`, `lean/docs/` and `lean/formalization.yaml` are untouched, because cataloguing is left to the merge decision.

## 12. Second formalization lane (math-formalize2-296, 2026-12-10)

### 12.1 Brief and outcome

The brief (`/tmp/brief-math-formalize2-296.md`) continued from the PARTIAL verdict of §11. Its targets, in order:
1. `RemainingFourLowerBounds`, smallest first, starting with "no burning sequence of length 11 in H(15,3)". `FourBall.fineBoundFails_15` shows that the four-ball criterion cannot prove this, so a stronger kernel-checkable criterion was needed.
2. If n = 15 lands, n = 18, 21 and 24 in the same way.
3. If a lower bound proves infeasible this tranche, the largest faithful increment toward `Statement 7`, with the exact remaining gap named and no statement weakened.

The verdict is **PARTIAL**.

| Target | Item | Status |
|---|---|---|
| 1 | `¬ HasHammingBurningCover 15 11` | **done** (commit `350d611b5`), two-centre criterion (§12.2) |
| 2 | `¬ HasHammingBurningCover 18 13` | **done** (commit `350d611b5`), two-centre criterion |
| 2 | `¬ HasHammingBurningCover 21 15` | **done** (commit `e33821114`), product histograms (§12.4) |
| 2 | `¬ HasHammingBurningCover 24 17` | **not done**: estimated at about 66 million kernel products (§12.12) |
| 3 | `Statement 7` | **partial** (commit `23c1aa266`): proved for the centre lists with one of 265 accepted profile shapes, 1,434,726 of 5,852,925 profiles; `Statement 7 ↔ Remaining7` names the rest (§12.6) |
| — | `Statement 8`, `Statement 9` | not attempted |

New theorems:
- `TokushigeProblem.burningNumber_15 : BurningNumberIs 15 12`, `burningNumber_18 : BurningNumberIs 18 14` and `burningNumber_21 : BurningNumberIs 21 16`. With n = 12, 20, 23 and 25, **7 of the 8 headline burning numbers are now proved**; only n = 24 is missing.
- `TokushigeProblem.sixBurningNumbers_iff_remaining24 : SixBurningNumbers ↔ RemainingLowerBound24`, where `RemainingLowerBound24 := ¬ HasHammingBurningCover 24 17`. This replaces `RemainingFourLowerBounds` as the exact gap of C4.
- `Tokushige7.statement7_accepted` and `Tokushige7.statement7_iff_remaining : Statement 7 ↔ Remaining7`.

### 12.2 How b(H(15,3)) = 12 and b(H(18,3)) = 14 are proved (commit `350d611b5`)

Details: `research/ternary-hamming-burning-12/two-centre-lean/README.md`. The argument is the one in the PR's `dimension-15/PROOF.md` and `dimension-18/PROOF.md`, checked here by the kernel instead of C++ and Python.

- **Counting.** In a burning sequence of length L, let U be the number of words outside the first three balls, and A and B the numbers of those that are also outside ball 4 (radius L−4) and ball 5 (radius L−5). Ball 4 covers at most U − A of the U words, ball 5 at most U − B, and balls 6, …, L at most their volume T. So a cover needs U ≤ V (V = volume of balls 4, …, L) and A + B ≤ U + T.
- **Reduction** (`TernaryTwoCentreReduction`). U depends only on the profile (x_aaa, x_aab, x_aba, x_abb, x_abc) of the normalized first three centres. On an `aab`, `aba` or `abb` column, moving the fourth centre to the unused symbol never increases A; on an `aaa` column, any symbol other than `a` is best. Both are instances of `suffix_mass_rect` (§11.4). Afterwards A depends only on the profile and on the histogram h of the fourth centre on the `abc` columns; the same holds for B and the fifth centre.
- **Criterion** (`TwoCentre.no_cover_of_two_centre_bound`, in `TernaryProfileBlocked` since `e33821114`):

  ```
  theorem no_cover_of_two_centre_bound (n L : Nat) (hL : 5 ≤ L) (hLn : L ≤ n)
      (hcert : ∀ x a b c d : Nat, x + a + b + c + d = n →
        (ballSlice n 0 (L-3)).sum < outsideThree n L (x, a, b, c, d) ∨
        ∀ hA ∈ splits d, ∀ hB ∈ splits d,
          outsideThree n L (x, a, b, c, d) + (ballSlice n 0 (L-5)).sum <
            outsideFour n L 3 (x, a, b, c, d) hA + outsideFour n L 4 (x, a, b, c, d) hB) :
      ¬ HasHammingBurningCover n L
  ```
- **Kernel check** (`TernaryTwoCentreCheck`, `TwoCentre.no_cover_of_rows`). U, A(h) and B(h) are evaluated by the packed dynamic program of `TernaryPackedBox`, and the minima over h by a fold. The generated shards `TernaryTwoCentreRows15A`, `TernaryTwoCentreRows18A`–`J` are Boolean checks proved by `decide +kernel`; `TernaryTwoCentreRows15` and `TernaryTwoCentreRows18` assemble them into `TwoCentre.Rows15.no_cover_11` and `TwoCentre.Rows18.no_cover_13`.

| n | L | profiles | V (balls 4..L) | T (balls 6..L) | survivors of the volume test |
|---|---|---|---|---|---|
| 15 | 11 | 3,876 | 1,860,906 | 152,532 | 159 |
| 18 | 13 | 7,315 | 65,985,902 | 7,504,604 | 1,443 |

`TernaryTwoCentreBurning` turns them into `burningNumber_15` and `burningNumber_18` with `burningNumberIs_of_no_cover` (upper bounds from `upper_cover`), and proves the intermediate reduction `sixBurningNumbers_iff_remaining : SixBurningNumbers ↔ RemainingTwoLowerBounds` (n = 21 and 24), which `sixBurningNumbers_iff_remaining24` later sharpened.

The survivor counts are those of the PR's `dimension-15` and `dimension-18` proofs. `two_centre_reference.py` (a dense numpy DP that shares no code with Lean) reproduces them, finds no profile the criterion fails to exclude, and agrees with the kernel on U, min A and min B for two profiles per dimension; the tightest, (0,0,0,0,n), have min A + min B − U = 519,750 and 11,653,056, the residues of the PR's proofs.

### 12.3 Intermediate verification and CI of `350d611b5`

- The 16 modules of this commit are covered by the fresh builds of `e33821114` (§12.4) and `23c1aa266` (§12.8).
- GitHub Actions `Lean Action CI` succeeded on `350d611b5` for both triggers: `push` run 48531989136 (11:06:34Z–11:27:44Z) and `pull_request` run 48532001159.
- The full fresh build, sweep and replay of §12.8–§12.11 supersede the per-commit checks.

### 12.4 How b(H(21,3)) = 16 is proved (commit `e33821114`)

Details: `research/ternary-hamming-burning-12/product-histogram-lean/README.md`. The argument is the one in the PR's `dimension-21/DIM21.md`, checked by the kernel instead of C++ and Node.

- **Blocked profiles** (`TernaryProfileBlocked`). `TwoCentre.Blocked n L p`: for all first three centres with profile p and all further centres, some word escapes every ball. `TwoCentre.no_cover_of_blocked`: if all profiles are blocked, `¬ HasHammingBurningCover n L`. Each of the 12,650 profiles of n = 21 is blocked by one of three tests:
  - **Volume** (6,213 profiles, `blocked_of_volume`): more words lie outside the first three balls than the twelve later balls hold (2,205,260,442).
  - **Separate** (421 profiles, `blocked_of_separate`): balls 4 to 7 one at a time, each with its worst further centre, and balls 8 to 15 by volume (24,224,718).
  - **Product** (6,016 profiles, `ProductHist.blocked_of_product`): a product set S of words with fixed symbol counts m_K on the columns of each type K. When the histograms respect the caps of the first three balls, S misses those balls (`agree_first_three`). A further centre with histograms h_K meets S in a ball in exactly a tail of the convolution of the block distributions `distL m_K h_K` (`count_S_ball`). If the largest tails for balls 4 to 15 sum to less than |S| = ∏ multinomial(m_K), the profile is blocked. The m_K are the field `m` of the PR's certificate `dimension-21/H21-CERT.tsv.gz.b64`; nothing else in it is used.
- **Kernel check.** Distributions are packed in base 2^36, so convolution is multiplication and a tail is `(x / B^t) % (B − 1)` (`PackedConv.ptail_enc`). `BlockDist.distP_eq`: the packed `distP m h` computed from contingency tables equals `distL m h`. The generated modules: `TernaryProductBanks21A`–`G` (34 banks, 1,553,053 `pickZ` iterations), `TernaryProductTable21` (251 shapes, data only), `TernaryProductShapes21A`–`H` (`ShapeSound` for every shape, `PackedConv.shapeOK_sound`), `TernaryProductRows21A`–`U` (the 12,650 certificates in 170 shards) and `TernaryProductRows21` (`ProductCheck.H21.no_cover_15 : ¬ HasHammingBurningCover 21 15`).

**Intermediate verification of `e33821114`** (scratch `f7`, superseded by §12.8–§12.11):
- Fresh sequential build with `build.py` into a new empty directory: `ALL_OK 106 modules in 1242.7s`, largest peak RSS 7,202 MiB (pre-existing `Girth5Floor3v`).
- `Probe296G.lean`: exit 0, every `#print axioms` standard.
- `Sweep296G.lean` over the 61 modules that tranche 2 had then added or changed: 4,087 constants (3,362 theorems, 695 definitions, 30 other); axiom declarations `[]`, opaque constants `[]`, union of axioms `[Classical.choice, Quot.sound, propext]`, non-standard 0.
- `leanchecker` on the same 61 modules: every run exited 0, 688.2 s in total, largest peak 2,687 MiB. Slowest: `TernaryProductBanks21A` 38.0 s, `Banks21G` 37.3 s, `Banks21C` 32.2 s, `Banks21B` 30.6 s.
- CI: `push` run 48557706879 succeeded (13:34:02Z–13:58:58Z). GitHub created no `pull_request` run for `e33821114`, because the PR had begun to conflict with `master` (§12.15).

### 12.5 Refactor: `TernaryBlockProduct` (commit `23c1aa266`)

The k = 7 argument counts words of a product set over nine column types; the n = 21 argument did the same over five. The type-independent part was moved, unchanged up to the label type `κ`, from `TernaryProductHistogram` into the new module `TernaryBlockProduct` (namespace `BlockProduct`, `variable {κ : Type} [DecidableEq κ]`): `kindMask_map`, `comp`, `agreeW_replicate`, `esub_const`, `esub_length_count`, `count_and_over_le`, the column-selection and product sections, and `count_inProduct`. `TernaryProductHistogram` now imports it (`open BlockProduct TwoCentre`) and keeps only what is specific to the five types of n = 21; `TernaryProductCheck` gained `BlockProduct` in its `open` line. No statement changed. The fresh build of §12.8 rebuilds every module downstream of the two changed files, and `ProductCheck.H21.no_cover_15` and `burningNumber_21` still depend only on the standard axioms (§12.10).

### 12.6 How `Statement 7` is proved for the accepted shapes (commit `23c1aa266`)

Details: `research/ternary-hamming-burning-12/tokushige7-lean/README.md`. The argument is the balanced-slice test of the PR's `method-limits/problem12-k7/balanced-profiles/GOOD-PROFILES.md`, checked by the kernel instead of Node and C++.

Number the centres `u 0, …, u 21` (Tokushige's u₁, …, u₂₂) and put vⱼ = uⱼ − u₀. Column x has the *type* 3·v₁[x] + v₂[x] ∈ {0, …, 8}. `TokushigeProduct.profile u0 u1 u2 t` counts the columns of type t; `Tokushige7.shapeOf` lists the nonzero counts in increasing order (insertion sort, `typeOrder`). Probes check both on a concrete centre list (§12.11).

1. **First three centres.** `TernaryPhaseBridge.balanced_prefix_all_k` (in the PR) gives for every profile balanced symbol counts m_t on each type (counts differing by at most one) such that every word of the product set S = {u₀ + w′ : w′ has counts m_t on the columns of type t} satisfies bands 1, 2 and 3, those of `u 0`, `u 1` and `u 2` (`TokushigeProduct.agree_band`).
2. **Bad words.** For band i (the centre `u (i−1)`) and a shift s, the words of S that violate band i in colour s are counted exactly by the window `winVal (8−i) (8+i)` of the convolution over the nine types of `distL m_t h_t`, where h_t is the histogram of the shifted centre on the type-t columns (`TokushigeProduct.count_bad`, via `BlockProduct.count_inProduct`). Bands 15 to 22 are vacuous.
3. **Union bound** (`TokushigeProduct.exists_good_word`). If β₄, …, β₁₄ bound these counts for every centre and shift, and 3·Σβᵢ < |S|, some word of S satisfies all 22 bands.
4. **Certificates** (`TernaryTokushige7Check`). |S| and the bounds depend only on the shape: convolution commutes, empty types contribute the factor 1, and the bounds range over all balanced orientations and all centre histograms. `Tokushige7.Cert` holds a shape, a block order, the 11 bounds and the pruning steps; `certOK bankOf c` checks it. `cert_windows` matches the sorted types of a profile to the certificate's blocks; `cert_sound` and `statement7_of_certs` give the statement for every profile whose shape has a certificate.
5. **Banks.** `bankOf7 s` (s = 1, …, 16) holds the packed `distP m h` for every balanced orientation m and every centre histogram h of size s. `BankFacts bankOf7 s` (membership, packing validity, mass) comes from `bankPartOK` and `bankMassOK`, 64 kernel evaluations in `TernaryTokushige7BankChecksA`/`B` (577,786 `pickZ` iterations).
6. **Window pruning** (`TernaryPackedWindows`). A window, unlike a tail, is not monotone under dominance. A partial product y may be dropped for a kept partial product z of the same mass if, for every needed window (a, b) and every shift q up to the degree still to come, tail_{b−q}(y) + tail_{a−q}(z) ≤ tail_{b−q}(z) + tail_{a−q}(y) (`domW`, `tail_pair_conv_le`, `domW_mul`). The certificate marks the kept products with a bit mask and names, for each dropped product, a kept one by its path in a lookup tree (`Tree.ofList`) built from the kept products. The kernel checks the named dominations only and never searches (`coverOK_sound`, `runW_sound`, `windowsOK_sound`). At the end every product must meet the bounds (`winVal_le_of_windowsOK`).

**Generated modules.** `generate_tokushige7.py <lean-root>` writes `TernaryTokushige7Banks`, `TernaryTokushige7BankChecksA`/`B`, `TernaryTokushige7ShapesA`–`J` (265 certificates, each `certOK bankOf7 c = true` by `decide +kernel`, cut into ten runs of about equal kernel cost) and `TernaryTokushige7Accepted` (`accepted7`, `accepted7_ok`, `acceptedShapes7`, and `acceptedShapes7_eq` by `decide +kernel`). The certificates contain 286,388 products and 4,768,171 witness window comparisons. The script only produces data and chooses the block order and the pruning; a wrong choice makes the build fail. Regeneration into an empty scratch tree:

```
$ python3 -I -B research/ternary-hamming-burning-12/tokushige7-lean/generate_tokushige7.py <scratch>/regen
EXIT 0 ELAPSED 7 s
$ cmp <scratch>/regen/Mathproofs/Combinatorics/<f> lean/Mathproofs/Combinatorics/<f>   # for each of the 14 files
identical (all 14)
```

**Coverage.** The PR's `GOOD-BALANCED-SHAPES.tsv` lists 281 shapes. `acceptedShapes7` is the 265 of them with all parts at most 16. The other 16 shapes have a block of size 17 to 22; their banks would need 3,085,657 more `pickZ` iterations (more than five times all the other banks together, about seven more minutes of kernel time) for 7,929 profiles, so they were left in `Remaining7`. `count_profiles.py` enumerates all profiles directly; it is independent of Lean and of the generator:

```
$ python3 -I research/ternary-hamming-burning-12/tokushige7-lean/count_profiles.py \
    lean/Mathproofs/Combinatorics/TernaryTokushige7Accepted.lean \
    research/ternary-hamming-burning-12/method-limits/problem12-k7/balanced-profiles/GOOD-BALANCED-SHAPES.tsv
accepted shapes 265 tsv shapes 281 accepted subset of tsv True
profiles 5852925 covered by accepted 1434726 covered by tsv 1442655 uncovered 4418199
(exit 0)
```

The counts are of ordered profiles without further symmetry reduction. Lean proves the statements, not these counts.

**Final module** `TernaryTokushige7`:

```
theorem statement7_accepted (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22)
    (hacc : shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes7) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1)

def Remaining7 : Prop := ∀ u : Fin 22 → Word, (∀ j, (u j).length = 22) →
    shapeOf (profile (u 0) (u 1) (u 2)) ∉ acceptedShapes7 →
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1)

theorem statement7_iff_remaining : Statement 7 ↔ Remaining7
```

The conclusion of `statement7_accepted` is the body of `Statement 7` at k = 7 (3k + 1 = 22), so the theorem is Problem 12 restricted by the hypothesis `hacc` and nothing else.

**Development note.** `shapeOf` first used `List.mergeSort`, which is defined by well-founded recursion; `decide +kernel` could not evaluate the shape of a concrete profile ("failed to reduce"). It now uses a structurally recursive insertion sort (`insertBy`, `typeOrder_perm`), so the probes below evaluate it. The certificates do not depend on the sort; `cert_windows` only uses that `typeOrder n` is a permutation of the nonzero types.

### 12.7 Definitions and statements as printed by Lean (`Probe296H.lean`)

`Probe296H.lean` (Appendix C) imports `TernaryTokushige7` and `TernaryProductBurning` from the fresh build of §12.8. Its `#print` output for the definitions behind the new statements:

```
def TokushigeProblem.Statement : Nat → Prop :=
fun k =>
  ∀ (u : Fin (3 * k + 1) → List Digit),
    (∀ (j : Fin (3 * k + 1)), (u j).length = 3 * k + 1) →
      ∃ w, w.length = 3 * k + 1 ∧ ∀ (j : Fin (3 * k + 1)), g3 (3 * k + 1) (u j) w < 3 * (↑j + 1)
def Tokushige7.Remaining7 : Prop :=
∀ (u : Fin 22 → Word),
  (∀ (j : Fin 22), List.length (u j) = 22) →
    ¬shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes7 →
      ∃ w, List.length w = 22 ∧ ∀ (j : Fin 22), g3 22 (u j) w < 3 * (↑j + 1)
def TokushigeProduct.profile : Word → Word → Word → Fin 9 → Nat :=
fun u0 u1 u2 t => List.count t (typesOf (differenceWord u0 u1) (differenceWord u0 u2))
def TokushigeProduct.typesOf : Word → Word → List (Fin 9) :=
fun x x_1 => List.brecOn (motive := fun x => Word → List (Fin 9)) x typesOf._f x_1
def TokushigeProduct.typeOf : Digit → Digit → Fin 9 :=
fun y z => ⟨3 * symCode y + symCode z, ⋯⟩
def Tokushige7.shapeOf : (Fin 9 → Nat) → List Nat :=
fun n => List.map n (typeOrder n)
def Tokushige7.typeOrder : (Fin 9 → Nat) → List (Fin 9) :=
fun n => List.foldr (insertBy n) [] (List.filter (fun t => n t != 0) (List.finRange 9))
```

`Remaining7` is `Statement 7` with the extra hypothesis that the shape is not accepted; its conclusion is the same `g3` condition. `profile` counts the type `3·code(u1 − u0) + code(u2 − u0)` of each coordinate (`differenceWord c w` is `w − c`; §11.2), and `shapeOf` lists the nonzero counts sorted by insertion.

The probe also `#check`s every Lean name that the new sections of the paper cite (39 names; all resolve). The headline statements and the criteria behind them:

```
statement7_accepted : ∀ (u : Fin 22 → Word),
  (∀ (j : Fin 22), List.length (u j) = 22) →
    shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes7 →
      ∃ w, List.length w = 22 ∧ ∀ (j : Fin 22), g3 22 (u j) w < 3 * (↑j + 1)
statement7_iff_remaining : Statement 7 ↔ Remaining7
statement7_of_certs : ∀ (bankOf : Nat → List Nat),
  (∀ (s : Nat), 1 ≤ s → s ≤ maxPart → BankFacts bankOf s) →
    ∀ (certs : List Cert),
      (∀ (c : Cert), c ∈ certs → certOK bankOf c = true) →
        ∀ (u : Fin 22 → Word),
          (∀ (j : Fin 22), List.length (u j) = 22) →
            shapeOf (profile (u 0) (u 1) (u 2)) ∈ List.map Cert.shape certs →
              ∃ w, List.length w = 22 ∧ ∀ (j : Fin 22), g3 22 (u j) w < 3 * (↑j + 1)
@cert_sound : ∀ {bankOf : Nat → List Nat} {c : Cert},
  certOK bankOf c = true →
    (∀ (s : Nat), 1 ≤ s → s ≤ maxPart → BankFacts bankOf s) →
      ∀ (n : Fin 9 → Nat),
        shapeOf n = c.shape →
          ∀ (m h : Fin 9 → ColorCounts),
            (∀ (t : Fin 9), m t ∈ balancedOf (n t)) →
              (∀ (t : Fin 9), h t ∈ TernaryNumericRows.simplex (n t)) →
                (PackedConv.convNest (List.map (fun t => BlockDist.distL (m t) (h t)) (List.finRange 9))).sum = c.mass ∧
                  ∀ (r : Nat),
                    r < 11 →
                      PackedWindows.winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
                          (PackedConv.convNest (List.map (fun t => BlockDist.distL (m t) (h t)) (List.finRange 9))) ≤
                        c.bounds.getD r 0
exists_good_word : ∀ (k : Nat) (ctr : Nat → Word),
  (∀ (j : Nat), List.length (ctr j) = 3 * k + 1) →
    ∀ (hist : BalancedNine.Histogram),
      (∀ (i d : BalancedNine.Phase),
          BalancedNine.Band k (↑i + 1) (BalancedNine.colorTotal (TernaryPhaseBridge.selector i d) hist)) →
        ∀ (bounds : List Nat),
          2 * k ≤ bounds.length + 3 →
            (∀ (r : Nat),
                r < bounds.length →
                  ∀ (d : Digit),
                    PackedWindows.winVal (k + 1 - (r + 4)) (k + (r + 4) + 1)
                        (distOf (vOf ctr 1) (vOf ctr 2) (histC hist) (shiftWord d (vOf ctr (r + 3)))) ≤
                      bounds.getD r 0) →
              3 * bounds.sum < (distOf (vOf ctr 1) (vOf ctr 2) (histC hist) (vOf ctr 1)).sum →
                ∃ w,
                  List.length w = 3 * k + 1 ∧
                    ∀ (j : Nat),
                      j < 3 * k + 1 → OneCenterBudget.good k (j + 1) (wordCounts (differenceWord (ctr j) w)) = true
burningNumber_15 : BurningNumberIs 15 12
burningNumber_18 : BurningNumberIs 18 14
burningNumber_21 : BurningNumberIs 21 16
sixBurningNumbers_iff_remaining24 : SixBurningNumbers ↔ RemainingLowerBound24
```

### 12.8 Fresh build at `23c1aa266`

**Isolation.**
- Same method and driver as §3 and §11.5: `build.py`, unchanged.
- Run at commit `23c1aa266`, with only `.tex`/`.md` files modified in the working tree (`git diff --quiet 23c1aa266 -- lean/` exits 0).
- Output directory: the new empty `OUT=/tmp/claude-1000/s/175668499768/scratchpad/f9/out`.
- Targets: every `.lean` file changed against the merge-base `4d1c100a7`. That is the 119 modules of the PR and both formalization lanes and the umbrella (120 targets), plus the 5 pre-existing Mathlib-importing modules that the umbrella imports. Total: 125 compilations, one at a time, each under `MemoryMax=24G`.

**Command.** Identical to §3 except for `OUT`:

```
$ python3 -I build.py /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296 <OUT> <LOGS>
```

which runs, for each module,

```
$ systemd-run --user --scope --quiet -p MemoryMax=24G -p MemorySwapMax=0 -E LEAN_PATH=<MATHLIB_PKG_LIBS>:<OUT> timeout 5400 /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --trust=0 -R /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296/lean -o <OUT>/Mathproofs/Combinatorics/<M>.olean -i <OUT>/Mathproofs/Combinatorics/<M>.ilean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296/lean/Mathproofs/Combinatorics/<M>.lean
```

**Result.** The driver printed `ALL_OK 125 modules in 1812.8s` and exited 0. Every `lean` exit status was 0, and no log contains `: error`.
- The 80 modules of this lane took 1,243.0 s with 0 warnings. Their largest peak RSS was 3,958 MiB, for `TernaryTokushige7BankChecksB`. The 19 modules of the k = 7 increment took 564.9 s.
- The largest peak overall was 7,183 MiB, for the pre-existing Mathlib-importing `Girth5Floor3v`.
- All 201 warnings are in modules this lane did not touch: 68 in the PR's modules and 133 in `Girth5Floor3v`.

The `leanchecker` columns are filled for the 80 modules replayed in §12.11.

| # | Module | origin | lean exit | compile s | peak MiB | warnings | leanchecker exit | replay s |
|---|---|---|---|---|---|---|---|---|
| 1 | TernaryInitialBands | PR | 0 | 39.6 | 2456 | 3 | — | — |
| 2 | HammingBurningCoverMass | PR | 0 | 13.7 | 1703 | 6 | — | — |
| 3 | TernaryPairConvolution | PR | 0 | 0.7 | 1603 | 2 | — | — |
| 4 | TernaryPairConvolutionCover | PR | 0 | 0.6 | 1577 | 0 | — | — |
| 5 | TernaryContingency | PR | 0 | 1.0 | 1634 | 8 | — | — |
| 6 | FullSignatureResidual | PR | 0 | 0.8 | 1622 | 5 | — | — |
| 7 | TernaryMultinomial | PR | 0 | 0.9 | 1611 | 6 | — | — |
| 8 | TernaryContingencyNumeric | PR | 0 | 0.7 | 1603 | 0 | — | — |
| 9 | TernaryForcedRows | PR | 0 | 0.6 | 1603 | 4 | — | — |
| 10 | TernaryCartesianBudget | PR | 0 | 0.6 | 1607 | 0 | — | — |
| 11 | TernaryOneCenterBudget | PR | 0 | 0.8 | 1608 | 2 | — | — |
| 12 | FullSignatureResidualAdapter | PR | 0 | 0.6 | 1589 | 0 | — | — |
| 13 | TernarySmallResidual | PR | 0 | 4.9 | 2528 | 2 | — | — |
| 14 | TernarySmallResidual4 | PR | 0 | 23.1 | 4012 | 3 | — | — |
| 15 | TernarySmallResidual5 | PR | 0 | 29.8 | 2386 | 0 | — | — |
| 16 | FullSignatureResidualBounded | PR | 0 | 0.6 | 1592 | 0 | — | — |
| 17 | HammingBurningAnchors | PR | 0 | 50.4 | 4065 | 0 | — | — |
| 18 | HammingBurningCaseReduction | PR | 0 | 1.3 | 1641 | 5 | — | — |
| 19 | HammingBurningNumerical | PR | 0 | 8.7 | 2468 | 0 | — | — |
| 20 | HammingBurningCertificates | PR | 0 | 3.1 | 1742 | 19 | — | — |
| 21 | HammingBurningExact12 | PR | 0 | 2.7 | 1658 | 3 | — | — |
| 22 | HammingBurningExact25 | PR | 0 | 1.0 | 1645 | 0 | — | — |
| 23 | TernaryBandDisjoint | PR | 0 | 0.7 | 781 | 0 | — | — |
| 24 | TernaryBandMarginals | PR | 0 | 0.5 | 790 | 0 | — | — |
| 25 | TernaryPackedConvolution | this lane | 0 | 0.9 | 1637 | 0 | 0 | 1.2 |
| 26 | TernaryBlockDistribution | this lane | 0 | 1.1 | 1654 | 0 | 0 | 1.3 |
| 27 | TernaryBlockProduct | this lane | 0 | 1.0 | 1643 | 0 | 0 | 1.2 |
| 28 | TernaryColumnGrouping | PR | 0 | 0.7 | 1598 | 0 | — | — |
| 29 | TernaryPackedBox | math-formalize-296 | 0 | 0.8 | 1638 | 0 | — | — |
| 30 | TernaryFourBallReduction | math-formalize-296, changed by this lane | 0 | 4.6 | 2230 | 0 | 0 | 1.4 |
| 31 | TernaryFourBallCheck | math-formalize-296 | 0 | 0.7 | 1617 | 0 | — | — |
| 32 | TernaryFourBallRows20A | math-formalize-296 | 0 | 30.9 | 2630 | 0 | — | — |
| 33 | TernaryFourBallRows20B | math-formalize-296 | 0 | 25.0 | 2580 | 0 | — | — |
| 34 | TernaryFourBallRows20 | math-formalize-296 | 0 | 1.1 | 1765 | 0 | — | — |
| 35 | TernaryFourBallRows23A | math-formalize-296 | 0 | 44.3 | 2798 | 0 | — | — |
| 36 | TernaryFourBallRows23B | math-formalize-296 | 0 | 36.4 | 2841 | 0 | — | — |
| 37 | TernaryFourBallRows23C | math-formalize-296 | 0 | 53.7 | 2860 | 0 | — | — |
| 38 | TernaryFourBallRows23D | math-formalize-296 | 0 | 47.1 | 2823 | 0 | — | — |
| 39 | TernaryFourBallRows23E | math-formalize-296 | 0 | 35.1 | 2391 | 0 | — | — |
| 40 | TernaryFourBallRows23 | math-formalize-296 | 0 | 1.5 | 1872 | 0 | — | — |
| 41 | TernaryTokushigeProblem | math-formalize-296 | 0 | 1.0 | 1640 | 0 | — | — |
| 42 | TernaryFourBallBurning | math-formalize-296 | 0 | 0.5 | 1597 | 0 | — | — |
| 43 | TernaryFourBallLimits | math-formalize-296 | 0 | 2.8 | 1879 | 0 | — | — |
| 44 | TernaryPackedWindows | this lane | 0 | 1.1 | 1663 | 0 | 0 | 1.3 |
| 45 | TernaryTwoCentreReduction | this lane | 0 | 2.0 | 1662 | 0 | 0 | 1.4 |
| 46 | TernaryProfileBlocked | this lane | 0 | 0.9 | 1637 | 0 | 0 | 1.3 |
| 47 | TernaryProductHistogram | this lane | 0 | 1.1 | 1697 | 0 | 0 | 1.5 |
| 48 | TernaryTwoCentreCheck | this lane | 0 | 0.8 | 1633 | 0 | 0 | 1.3 |
| 49 | TernaryProductCheck | this lane | 0 | 0.9 | 1658 | 0 | 0 | 1.3 |
| 50 | TernaryProductBanks21A | this lane | 0 | 37.8 | 3006 | 0 | 0 | 38.1 |
| 51 | TernaryProductBanks21B | this lane | 0 | 29.5 | 2887 | 0 | 0 | 30.7 |
| 52 | TernaryProductBanks21C | this lane | 0 | 30.5 | 2729 | 0 | 0 | 32.0 |
| 53 | TernaryProductBanks21D | this lane | 0 | 16.6 | 2653 | 0 | 0 | 18.0 |
| 54 | TernaryProductBanks21E | this lane | 0 | 21.8 | 2767 | 0 | 0 | 22.1 |
| 55 | TernaryProductBanks21F | this lane | 0 | 27.5 | 2706 | 0 | 0 | 27.7 |
| 56 | TernaryProductBanks21G | this lane | 0 | 38.4 | 2688 | 0 | 0 | 37.7 |
| 57 | TernaryProductTable21 | this lane | 0 | 1.6 | 1699 | 0 | 0 | 1.2 |
| 58 | TernaryProductShapes21A | this lane | 0 | 15.9 | 1967 | 0 | 0 | 15.0 |
| 59 | TernaryProductShapes21B | this lane | 0 | 14.6 | 1923 | 0 | 0 | 14.1 |
| 60 | TernaryProductShapes21C | this lane | 0 | 14.7 | 1944 | 0 | 0 | 14.3 |
| 61 | TernaryProductShapes21D | this lane | 0 | 14.3 | 1912 | 0 | 0 | 14.2 |
| 62 | TernaryProductShapes21E | this lane | 0 | 17.1 | 2146 | 0 | 0 | 17.0 |
| 63 | TernaryProductShapes21F | this lane | 0 | 15.8 | 2058 | 0 | 0 | 15.0 |
| 64 | TernaryProductShapes21G | this lane | 0 | 18.5 | 1944 | 0 | 0 | 17.4 |
| 65 | TernaryProductShapes21H | this lane | 0 | 11.3 | 1870 | 0 | 0 | 11.0 |
| 66 | TernaryProductRows21A | this lane | 0 | 6.8 | 2015 | 0 | 0 | 5.7 |
| 67 | TernaryProductRows21B | this lane | 0 | 8.9 | 2813 | 0 | 0 | 8.4 |
| 68 | TernaryProductRows21C | this lane | 0 | 9.8 | 3122 | 0 | 0 | 9.6 |
| 69 | TernaryProductRows21D | this lane | 0 | 9.3 | 2884 | 0 | 0 | 9.0 |
| 70 | TernaryProductRows21E | this lane | 0 | 7.7 | 2612 | 0 | 0 | 7.5 |
| 71 | TernaryProductRows21F | this lane | 0 | 10.4 | 2972 | 0 | 0 | 9.9 |
| 72 | TernaryProductRows21G | this lane | 0 | 8.2 | 2618 | 0 | 0 | 8.1 |
| 73 | TernaryProductRows21H | this lane | 0 | 7.8 | 2503 | 0 | 0 | 7.7 |
| 74 | TernaryProductRows21I | this lane | 0 | 8.1 | 2608 | 0 | 0 | 8.1 |
| 75 | TernaryProductRows21J | this lane | 0 | 6.7 | 2371 | 0 | 0 | 6.8 |
| 76 | TernaryProductRows21K | this lane | 0 | 8.8 | 2972 | 0 | 0 | 9.2 |
| 77 | TernaryProductRows21L | this lane | 0 | 9.3 | 2831 | 0 | 0 | 9.8 |
| 78 | TernaryProductRows21M | this lane | 0 | 9.6 | 2952 | 0 | 0 | 10.1 |
| 79 | TernaryProductRows21N | this lane | 0 | 7.4 | 2514 | 0 | 0 | 7.7 |
| 80 | TernaryProductRows21O | this lane | 0 | 7.4 | 2527 | 0 | 0 | 7.7 |
| 81 | TernaryProductRows21P | this lane | 0 | 7.1 | 2191 | 0 | 0 | 6.8 |
| 82 | TernaryProductRows21Q | this lane | 0 | 7.8 | 2637 | 0 | 0 | 8.2 |
| 83 | TernaryProductRows21R | this lane | 0 | 7.8 | 2527 | 0 | 0 | 8.0 |
| 84 | TernaryProductRows21S | this lane | 0 | 7.5 | 2401 | 0 | 0 | 7.7 |
| 85 | TernaryProductRows21T | this lane | 0 | 8.5 | 2767 | 0 | 0 | 8.8 |
| 86 | TernaryProductRows21U | this lane | 0 | 6.6 | 2252 | 0 | 0 | 6.5 |
| 87 | TernaryProductRows21 | this lane | 0 | 4.4 | 2765 | 0 | 0 | 5.0 |
| 88 | TernaryTwoCentreRows15A | this lane | 0 | 14.4 | 2515 | 0 | 0 | 15.2 |
| 89 | TernaryTwoCentreRows15 | this lane | 0 | 1.1 | 1667 | 0 | 0 | 1.8 |
| 90 | TernaryTwoCentreRows18A | this lane | 0 | 16.0 | 2626 | 0 | 0 | 18.0 |
| 91 | TernaryTwoCentreRows18B | this lane | 0 | 12.7 | 2589 | 0 | 0 | 14.1 |
| 92 | TernaryTwoCentreRows18C | this lane | 0 | 16.9 | 2554 | 0 | 0 | 21.0 |
| 93 | TernaryTwoCentreRows18D | this lane | 0 | 15.0 | 2493 | 0 | 0 | 17.1 |
| 94 | TernaryTwoCentreRows18E | this lane | 0 | 12.5 | 2488 | 0 | 0 | 14.9 |
| 95 | TernaryTwoCentreRows18F | this lane | 0 | 16.5 | 2907 | 0 | 0 | 17.2 |
| 96 | TernaryTwoCentreRows18G | this lane | 0 | 12.7 | 2512 | 0 | 0 | 13.5 |
| 97 | TernaryTwoCentreRows18H | this lane | 0 | 15.5 | 2530 | 0 | 0 | 16.4 |
| 98 | TernaryTwoCentreRows18I | this lane | 0 | 19.2 | 2804 | 0 | 0 | 19.5 |
| 99 | TernaryTwoCentreRows18J | this lane | 0 | 9.0 | 2354 | 0 | 0 | 9.1 |
| 100 | TernaryTwoCentreRows18 | this lane | 0 | 1.5 | 1710 | 0 | 0 | 2.1 |
| 101 | TernaryTwoCentreBurning | this lane | 0 | 0.5 | 1597 | 0 | 0 | 1.2 |
| 102 | TernaryProductBurning | this lane | 0 | 0.5 | 1603 | 0 | 0 | 1.2 |
| 103 | TernaryTokushigeProduct | this lane | 0 | 1.0 | 1666 | 0 | 0 | 1.3 |
| 104 | TernaryTokushige7Check | this lane | 0 | 1.2 | 1668 | 0 | 0 | 1.3 |
| 105 | TernaryTokushige7Banks | this lane | 0 | 0.7 | 1609 | 0 | 0 | 1.2 |
| 106 | TernaryTokushige7ShapesA | this lane | 0 | 49.1 | 2414 | 0 | 0 | 47.4 |
| 107 | TernaryTokushige7ShapesB | this lane | 0 | 44.3 | 2721 | 0 | 0 | 43.5 |
| 108 | TernaryTokushige7ShapesC | this lane | 0 | 52.5 | 3165 | 0 | 0 | 51.8 |
| 109 | TernaryTokushige7ShapesD | this lane | 0 | 43.5 | 3072 | 0 | 0 | 43.8 |
| 110 | TernaryTokushige7ShapesE | this lane | 0 | 47.4 | 2432 | 0 | 0 | 45.5 |
| 111 | TernaryTokushige7ShapesF | this lane | 0 | 46.8 | 2983 | 0 | 0 | 44.6 |
| 112 | TernaryTokushige7ShapesG | this lane | 0 | 47.5 | 3057 | 0 | 0 | 46.2 |
| 113 | TernaryTokushige7ShapesH | this lane | 0 | 47.7 | 2636 | 0 | 0 | 45.3 |
| 114 | TernaryTokushige7ShapesI | this lane | 0 | 47.2 | 2777 | 0 | 0 | 46.0 |
| 115 | TernaryTokushige7ShapesJ | this lane | 0 | 49.3 | 3156 | 0 | 0 | 47.3 |
| 116 | TernaryTokushige7Accepted | this lane | 0 | 0.9 | 1651 | 0 | 0 | 1.2 |
| 117 | TernaryTokushige7BankChecksA | this lane | 0 | 28.8 | 2649 | 0 | 0 | 27.4 |
| 118 | TernaryTokushige7BankChecksB | this lane | 0 | 54.3 | 3958 | 0 | 0 | 53.5 |
| 119 | TernaryTokushige7 | this lane | 0 | 0.6 | 1600 | 0 | 0 | 1.2 |
| 120 | Girth5Floor3v | pre-existing dep | 0 | 60.5 | 7183 | 133 | — | — |
| 121 | Girth5Extremal | pre-existing dep | 0 | 2.3 | 6812 | 0 | — | — |
| 122 | Girth5Floor3vRegression | pre-existing dep | 0 | 2.2 | 6780 | 0 | — | — |
| 123 | SidonSat184 | pre-existing dep | 0 | 16.8 | 5764 | 0 | — | — |
| 124 | SidonSat184Census | pre-existing dep | 0 | 17.2 | 3807 | 0 | — | — |
| 125 | (umbrella) | PR, changed by every lane | 0 | 2.0 | 7046 | 0 | — | — |

### 12.9 Source scan (81 changed `.lean` files)

`<81 files>` is `git diff --name-only a32464d43 23c1aa266 -- 'lean/*.lean'`: the 79 new modules, `TernaryFourBallReduction` and the umbrella.

```
$ grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\bunsafe\b|implemented_by|extern|set_option\s+(debug|trust)|ofReduceBool' <81 files>
(no output; exit 1)
$ grep -n 'set_option' <81 files>
(no output; exit 1)
$ grep -n '#eval' <81 files>
(no output; exit 1)
$ grep -n '^import' <81 files> | grep -v 'Mathproofs\.'
(no output; exit 1)
```

The 81 files contain no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `#eval`, and set no option at all. They import only `Mathproofs.*` modules; none imports Mathlib or Batteries. Large finite checks use `decide +kernel` only.

### 12.10 Axioms

The 80 modules contain 48 `#print axioms` commands. Their output, from the fresh-build logs:

```
'BlockDist.distL_getD' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockDist.distP_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockDist.distL_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockDist.bankFor_of_rows' depends on axioms: [propext, Quot.sound]
'BlockProduct.count_inProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockProduct.agree_kinds' depends on axioms: [propext, Quot.sound]
'FourBall.exists_fine_profile_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FourBall.no_cover_of_fine_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackedConv.tail_conv_mono' depends on axioms: [propext, Quot.sound]
'PackedConv.ptail_enc' depends on axioms: [propext, Quot.sound]
'PackedConv.shapeOK_sound' depends on axioms: [propext, Quot.sound]
'PackedConv.enc_mem_prods' depends on axioms: [propext, Quot.sound]
'PackedConv.tail_convNest_perm' depends on axioms: [propext, Quot.sound]
'PackedWindows.runW_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackedWindows.windowsOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PackedWindows.winVal_le_of_windowsOK' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers_iff_remaining24' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.shapeSound_of_banks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.fitOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.certOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.no_cover_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHist.count_S_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHist.agree_first_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHist.blocked_of_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.no_cover_of_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.blocked_of_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.blocked_of_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.no_cover_of_two_centre_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.bankFacts_of_checks' depends on axioms: [propext, Quot.sound]
'Tokushige7.cert_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.count_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.agree_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.exists_good_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.statement_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.profile_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.wordCounts_esub_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.evalThree_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.evalFour_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.no_cover_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.exists_histogram_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

40 report `[propext, Classical.choice, Quot.sound]` and 8 report `[propext, Quot.sound]`. The probe's `#print axioms` (§12.11):

```
'probe_accepted' does not depend on any axioms
'probe_shapeOf' depends on axioms: [propext]
'probe_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_uProbe_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_remaining_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_gap7' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_five_of_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_21' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every headline theorem depends on exactly `[propext, Classical.choice, Quot.sound]`. Neither listing contains `Lean.ofReduceBool`, `sorryAx` or a `*._native.native_decide.ax_*` constant. The probe lemmas `probe_accepted` (no axioms) and `probe_shapeOf` (`[propext]`) are pure kernel evaluations.

### 12.11 Replay with `leanchecker`, axiom sweep and statement probes

**Replay.**
- Each of the 80 lane modules was replayed by `bin/leanchecker <module>`, against `OUT`, with `MemoryMax=12G`, `timeout 5400` and the toolchain `bin` on `PATH`, in build order. The driver is `lc3.py` (as in §11.8), which times each run.
- The other 45 modules: the 25 modules of the PR and the 14 other modules of math-formalize-296 are unchanged since their replays in §6.1 and §11.8 (`git diff --name-only 3a3824be3 23c1aa266 -- 'lean/*.lean'` lists none of them). The umbrella declares no constants. The 5 pre-existing Mathlib-importing modules are not part of the PR and were not replayed.

**Result.** All 80 runs exited 0 and printed nothing (each log holds only the command line and the driver's `PEAK_RSS_KIB` line). They took 1,245.8 s in total; the largest peak RSS was 3,709 MiB, for `TernaryTokushige7BankChecksB`. The table in §12.8 gives the per-module times. The slowest replays were `TernaryTokushige7BankChecksB` 53.5 s, `TernaryTokushige7ShapesC` 51.8 s, `TernaryTokushige7ShapesA` 47.4 s and `TernaryTokushige7ShapesJ` 47.3 s. Every lane module that takes at least 5 s to compile (59 modules) takes 0.84 to 1.24 times as long to replay, which shows that the replay re-runs every `decide +kernel` evaluation.

**Axiom sweep.** `Sweep296H.lean` (Appendix C) applies `Lean.collectAxioms` to every constant declared in the 80 lane modules. It was compiled against `OUT` with `lean --trust=0`; the per-module counts are omitted here (every module has at least 3 constants):

```
SWEEP: 5601 constants (4338 theorems, 1219 definitions, 44 other) in 80 lane modules
SWEEP: axiom declarations in lane modules: []
SWEEP: opaque constants in lane modules: []
SWEEP: union of axioms used by all lane constants: [Classical.choice, Quot.sound, propext]
SWEEP: constants depending on a non-standard axiom: 0 []
EXIT 0 SECONDS 2.3 PEAK_RSS_MIB 1632
```

**Statement probes.** `Probe296H.lean` (Appendix C) imports `TernaryTokushige7` and `TernaryProductBurning` from `OUT`. It was compiled with `lean --trust=0`: `EXIT 0 SECONDS 5.9 PEAK_RSS_MIB 3327`.

| Probe | Statement |
|---|---|
| `probe_accepted` | `acceptedShapes7` has 265 entries, no duplicates, and each is an increasing list of parts between 1 and 16 with sum 22 (so each is the shape of some profile) |
| `probe_shapeOf` | `shapeOf` drops zero counts and sorts the rest: the counts `[5,0,2,7,0,4,0,4,0]` give `[2,4,4,5,7]` |
| `probe_profile` | for the concrete centre list `uProbe`, `profile` returns the nine counts `[2,4,4,5,7,0,0,0,0]`, as computed by hand from the type formula `3·(u1 − u0) + (u2 − u0)` |
| `probe_uProbe_shape` | the shape of `uProbe` is `[2,4,4,5,7]` |
| `probe_instance` | `statement7_accepted` applies to `uProbe`: the hypothesis `hacc` can be met, so the theorem is not vacuous |
| `probe_remaining_nonempty` | three equal first centres give the shape `[22]`, which is not accepted, so `Remaining7` is not vacuous either |
| `probe_gap7` | `Statement 7 ↔ Remaining7` |
| `probe_five_of_six` | `BurningNumberIs` for (n, b) = (15,12), (18,14), (20,15), (21,16), (23,17) |

The `#check` lines resolve all 39 Lean names that the new sections of the paper cite.

### 12.12 Why n = 24 was not attempted

*Superseded by §13.4: the third lane proves b(H(24,3)) = 18 with a cheaper criterion.*

The four-ball criterion provably fails at n = 24 (`FourBall.fineBoundFails_24`). The PR's own `dimension-24/DIM24.md`, like `dimension-21/DIM21.md`, needs product-histogram certificates for most surviving profiles, so the two-centre criterion of §12.2 is not expected to suffice (not checked separately). The product test of §12.4 applies in principle. Its cost was estimated from the PR's certificate `dimension-24/H24-CERT.tsv.gz`, decompressed into scratch (script `f6/mixed24.py`, rerun for this record):

```
mixed rows 1452 distinct mixed shapes 983
sum H*|G|*r 65974935 worst (471420, (4, 5, 11, 2, 2), [0, 3, 4], [4, 2, 2], 291, 540)
```

In 1,452 rows the certificate does not fix the histograms of some small blocks but enumerates them (the set G of admissible histograms), each against all centre histograms (H). Checking these rows as in §12.4 needs about 66 million packed products in the kernel. That is more than 200 times the 286,388 products of all 265 k = 7 certificates, which already take about nine minutes of kernel time. It would also have to run on every CI push. This tranche therefore stopped at n = 21 and turned to target 3.

### 12.13 The exact remaining gap

*Superseded by §13.10.*

This replaces §11.9. Three Lean propositions are stated but not proved.

1. **`TokushigeProblem.RemainingLowerBound24 := ¬ HasHammingBurningCover 24 17`** (C4 at n = 24).
   - `sixBurningNumbers_iff_remaining24 : SixBurningNumbers ↔ RemainingLowerBound24` makes this the whole of what C4 still lacks. Everything else in C4 is proved: `six_upper_covers` and `burningNumber_15`, `_18`, `_20`, `_21`, `_23`.
2. **`Tokushige7.Remaining7`** (C1, the rest of k = 7).
   - `statement7_iff_remaining : Statement 7 ↔ Remaining7`. `Remaining7` is `Statement 7` for the centre lists whose shape is not in `acceptedShapes7`: 4,418,199 of the 5,852,925 profiles (direct count, §12.6).
   - 7,929 of these have one of the 16 balanced shapes with a block larger than 16. For the other 4,410,270 the PR uses further certificates (joint two-colour distributions, and for 931,158 profiles coalesced blocks; `method-limits/problem12-k7/full/PROOF.md`), which Lean does not check.
3. **`Statement 8 ∧ Statement 9`** (C2, C3). This lane has no reduction of them to a finite certificate. Only consequences are proved, such as `burningNumber_28_of_statement9`.

`ProblemCases789 = Statement 7 ∧ Statement 8 ∧ Statement 9` is therefore equivalent to `Remaining7 ∧ Statement 8 ∧ Statement 9`. That equivalence follows from `statement7_iff_remaining` alone and is not a separate Lean theorem.

### 12.14 Paper

`preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf` were updated to state exactly what Lean now proves. The changes:
- Title: "Burning Numbers of the Ternary Hamming Graphs H(n,3) for n = 12, 15, 18, 20, 21, 23, 25 and Cases of Tokushige's Simultaneous-Band Problem".
- Abstract.
- New Theorem 4 (b(H(15,3)) = 12, b(H(18,3)) = 14), Theorem 5 (b(H(21,3)) = 16) and Theorem 10 (`Statement 7` for the 265 accepted shapes), each with a proof section (Sections 6, 7 and 10).
- Table 1 rows for the new theorems, a paragraph defining `typesOf`, `profile`, `shapeOf`, `acceptedShapes7` and `Remaining7`, and the module paragraph (119 modules).
- Verification section: a paragraph for this lane, with the numbers of §12.8–§12.11, and the third probe file.
- The "not covered" section: only n = 24 remains open in the burning-number claims; for k = 7 it names `Remaining7` and how the PR covers the remaining profiles; the n = 24 cost estimate of §12.12.
- Appendix A lists the 265 accepted shapes, printed from `TernaryTokushige7Accepted.lean`.

The paper does not claim `Statement 7`, 8 or 9, does not claim b(H(24,3)) = 18, and states the profile counts 1,434,726 and 5,852,925 as a direct enumeration outside Lean.

**Build.** As in §11.10, with the Codex-runtime Tectonic 0.17.0:

```
$ SOURCE_DATE_EPOCH=1796774400 tectonic --only-cached --keep-logs --outdir <scratch> paper.tex
```

- The run exited 0. A second run into a new directory produced a byte-identical PDF.
- stderr had 90 Fontconfig lines, which are normal on bakkie, plus notes and underfull-box warnings (16 in the final TeX pass). `paper.log` contains no overfull box, undefined reference, missing character or TeX error.
- `pdfinfo` reports 18 pages; the version of §11.10 had 12.
- `pdffonts` lists 23 fonts, all embedded and subset: Latin Modern Type 1C and MSBM10. Four of them (`LMMathSymbols6`, `8` and `10` and `LMMathExtension10`) have no ToUnicode map.
- Every page was rendered with `pdftoppm` and inspected. Titles, tables, displayed formulas, the long Lean names in Table 1 and the shape lists of Appendix A lay out correctly.
- SHA-256 of the committed `paper.pdf`: `e13eb6e3842daba5afe5a0a7e9174191d22d123e360fc43c0f9b7b0a045df44f`.

### 12.15 Files, commits and CI

Lean files that this lane added or changed (`git diff --name-only a32464d43 23c1aa266 -- 'lean/*.lean'`): 79 new modules, the changed `TernaryFourBallReduction` (in `350d611b5`) and the umbrella. "Commit" is the last commit that touched the file. `lean/` is unchanged after `23c1aa266`.

| File (under `lean/Mathproofs/`) | Commit | Lines | SHA-256 |
|---|---|---|---|
| `Combinatorics.lean` | `23c1aa266` | 57 | `0014d848fa2b01788ec42ab1791a80bd9e4884b007833f1480b8599b5f6c40b5` |
| `Combinatorics/TernaryBlockDistribution.lean` | `e33821114` | 424 | `75da0fa7353d8be55a810ea4ac3064a375c04b29bf8e1d1946a635a742100bb1` |
| `Combinatorics/TernaryBlockProduct.lean` | `23c1aa266` | 425 | `01bded6f676d3b3cb9221ebfdcc940d899cd1c43d2a6806e4b48bdec15432f9d` |
| `Combinatorics/TernaryFourBallReduction.lean` | `350d611b5` | 324 | `58f37646e7865c5b4a143dc0ae161e00ef4cd973b53d786c1f34588b15414fe4` |
| `Combinatorics/TernaryPackedConvolution.lean` | `e33821114` | 415 | `0c67ff35617d80597dcffb3683a168801a7ab7191d8e999b3897a4584c47b64e` |
| `Combinatorics/TernaryPackedWindows.lean` | `23c1aa266` | 610 | `a59c06cf7e96d3882894abd84cd67e53d217290a228a2ca69b91a71e384efa30` |
| `Combinatorics/TernaryProductBanks21A.lean` | `e33821114` | 267 | `80bcd506243e6c531d61aeb7bffa136841fad2b638e7f10b54e8d0f9e7f1f045` |
| `Combinatorics/TernaryProductBanks21B.lean` | `e33821114` | 50 | `999d12a68c0b5f2a3bc025d617895b400fa565dacf4b615fd5351a15bf3b03f4` |
| `Combinatorics/TernaryProductBanks21C.lean` | `e33821114` | 41 | `636f0665846c1ea0140abd05ca6951b7858eff9e0c4a831a1336a9e8219c57dd` |
| `Combinatorics/TernaryProductBanks21D.lean` | `e33821114` | 29 | `3a023162f107c7db582b650d4965e12edc398756ad65214d2ebefb3a15679869` |
| `Combinatorics/TernaryProductBanks21E.lean` | `e33821114` | 31 | `df5916801f1d26ebd3fd38b72765f2b7c62d1304fdf804dc1a50a7762a80ae2b` |
| `Combinatorics/TernaryProductBanks21F.lean` | `e33821114` | 33 | `e8b9e3e55917443ab9281b34d8600b7eb7f5ced6245f2a1519c4833cf1372a2f` |
| `Combinatorics/TernaryProductBanks21G.lean` | `e33821114` | 36 | `d7956d0d1d8c45371c33c753c9ed4e9fac409d605462842f24d6a7503d3e9ffc` |
| `Combinatorics/TernaryProductBurning.lean` | `e33821114` | 40 | `122c6ee6159ff673e323dc41e9c8220876f210b2aa2e5e658965626aca27dfdf` |
| `Combinatorics/TernaryProductCheck.lean` | `23c1aa266` | 415 | `ae9cd1299138c5503a93cf399da815bb5d7cf6483c82ab85d749be4b4ecf034b` |
| `Combinatorics/TernaryProductHistogram.lean` | `23c1aa266` | 435 | `247875250c2ceb8f79eb7f4e087d45e550fef6f02ef3f2d33852de518af976cb` |
| `Combinatorics/TernaryProductRows21.lean` | `e33821114` | 144 | `5afc2c00cbbe87c8c2aaa63fbeef6abb47874aeaf4062da74652f8295358c9d1` |
| `Combinatorics/TernaryProductRows21A.lean` | `e33821114` | 33 | `6968d717aeb74e319fd197f4bc011188ae4d7877f9d2ddad75a47fbc391108a2` |
| `Combinatorics/TernaryProductRows21B.lean` | `e33821114` | 33 | `8c87601cb43b24b24b563fbe598faa559d4cd4e4926a066f5b7829db998734e8` |
| `Combinatorics/TernaryProductRows21C.lean` | `e33821114` | 36 | `fe76f42772489792f980ae59e8941e5c4b2d708edc8a774e42f4ffa6c72eb3c2` |
| `Combinatorics/TernaryProductRows21D.lean` | `e33821114` | 36 | `bd8eed2fd01753c617423014b35aca3ab18d736aeaa99b8b4541873baff7ad65` |
| `Combinatorics/TernaryProductRows21E.lean` | `e33821114` | 36 | `e2522d65fd58c6973ddb380b23da66149c7bfa8a97410073dd25fe90aae9e8bc` |
| `Combinatorics/TernaryProductRows21F.lean` | `e33821114` | 42 | `57986bc97102f261e91ae8f0f746981f0a8562161666a3231ede831ae9fd4840` |
| `Combinatorics/TernaryProductRows21G.lean` | `e33821114` | 36 | `44c3b51246511e82d5946dae2f05d21c7c204d60080d51bb306ed2e0c41a359f` |
| `Combinatorics/TernaryProductRows21H.lean` | `e33821114` | 42 | `283086b9da5a0d5bf4046031556bf5aa7fb8ec093532b2a13a21257e7490b24c` |
| `Combinatorics/TernaryProductRows21I.lean` | `e33821114` | 42 | `1bff1a50f65d1d546e5832587d5674cd60e5934ed289b6d6b27298302bbe18de` |
| `Combinatorics/TernaryProductRows21J.lean` | `e33821114` | 36 | `9b2187463a145b1f821514e00ec0934bc8368556d8db0e7d54cbf37ba52e6efa` |
| `Combinatorics/TernaryProductRows21K.lean` | `e33821114` | 39 | `c97d8a22910d9ea13418a3ca5e9fb6dfe263a161895f3f7fb14616bbd12fbe82` |
| `Combinatorics/TernaryProductRows21L.lean` | `e33821114` | 39 | `1ae6cdda88f1cb6aba1365ff11c6bc6cbf248b0a3b05f810240c623f9fe95900` |
| `Combinatorics/TernaryProductRows21M.lean` | `e33821114` | 39 | `200cb2b21531936e035564b93a4ff512060f2abab79a37886f0f25e3d18c2f38` |
| `Combinatorics/TernaryProductRows21N.lean` | `e33821114` | 39 | `49670f37e565e4d0c8af9801860949a5b8059b73c6033e0c288a89e7eeab0f80` |
| `Combinatorics/TernaryProductRows21O.lean` | `e33821114` | 36 | `a2c70c64539c3d440ff120a313c15aeb6a47243577bd86870c5adf9a3f68bbf1` |
| `Combinatorics/TernaryProductRows21P.lean` | `e33821114` | 36 | `67239de0514bf025dcfa0900229ef5afff0f5dad1bcef3196fc13b2122c8ed6a` |
| `Combinatorics/TernaryProductRows21Q.lean` | `e33821114` | 36 | `6b81afe2d1c3db3fe807a022fb5fc3a9d99bdc7866f5f50964a3a2422e118a9f` |
| `Combinatorics/TernaryProductRows21R.lean` | `e33821114` | 45 | `64bc886f52b691e83ed9e8b8707ef16ce75c54a76da21575a0828462c01bc67d` |
| `Combinatorics/TernaryProductRows21S.lean` | `e33821114` | 39 | `cdee8f06b461d4fdde0b6590b320ee53b66e3ff26ab5eff1252262656d652778` |
| `Combinatorics/TernaryProductRows21T.lean` | `e33821114` | 36 | `4e7f6be1a6fda452d54c361623fa34926df6510a59f436e29380f52c55d954ad` |
| `Combinatorics/TernaryProductRows21U.lean` | `e33821114` | 69 | `5a5a5b7dbc07d778fabcd66b7b4f5a3409410ccdc8641a730a0cb6b4c34a0c9c` |
| `Combinatorics/TernaryProductShapes21A.lean` | `e33821114` | 257 | `fabbb6149174c21f8d7ce2696ac63c08cf28394a4d33f1bbfcf6d4132d9a5aa4` |
| `Combinatorics/TernaryProductShapes21B.lean` | `e33821114` | 227 | `f20e25ae542468fe23ec3291ba8e59ed9cab146bb2d5d7301611ed1262dbe95c` |
| `Combinatorics/TernaryProductShapes21C.lean` | `e33821114` | 150 | `4be0317d5e3660efa53dfc6b508fc0899a9168423de1639e24648fabceb107db` |
| `Combinatorics/TernaryProductShapes21D.lean` | `e33821114` | 141 | `3cfc4cc731c3216c7de966c92fe355e4a597c763c15e102b897e0154105668ce` |
| `Combinatorics/TernaryProductShapes21E.lean` | `e33821114` | 150 | `f53f94f825657e0f1cd3582c63740e500c4b80927ad02655bb680d3cb3abc5fb` |
| `Combinatorics/TernaryProductShapes21F.lean` | `e33821114` | 177 | `350c7d5312d24b3f9b7fd8b592c1ba325b58bff6e1548221f0777215d30f1b61` |
| `Combinatorics/TernaryProductShapes21G.lean` | `e33821114` | 186 | `0ba92f9544d1f138ddd70bb87a4750576b40488192511cd3b12ae7a56e90ceb2` |
| `Combinatorics/TernaryProductShapes21H.lean` | `e33821114` | 136 | `8efac8b6758382af44f46b3f304e6a2f4c96456c57d07f8e9b8f7949a05bee69` |
| `Combinatorics/TernaryProductTable21.lean` | `e33821114` | 810 | `0d48915b2f6f4d662e48327b99a94c243b8d27390076867a8b369d550f49d260` |
| `Combinatorics/TernaryProfileBlocked.lean` | `e33821114` | 343 | `40af6b87eb8aa795c49c3eab69725bcfea57a8a66a129d11160a01f02a8dea72` |
| `Combinatorics/TernaryTokushige7.lean` | `23c1aa266` | 53 | `298139a3ab4bea7e95633745c84b942b9f219fd1b20475c571cf3cc6a13b0c8e` |
| `Combinatorics/TernaryTokushige7Accepted.lean` | `23c1aa266` | 299 | `2a9102295cd1e96e9a08141acbcf9d33ac1bc38caabb39dfec6f8ca0c73add03` |
| `Combinatorics/TernaryTokushige7BankChecksA.lean` | `23c1aa266` | 105 | `0f1c6959fdd508109258dbf850d2a826f6e13786887353be791261088fd69c87` |
| `Combinatorics/TernaryTokushige7BankChecksB.lean` | `23c1aa266` | 57 | `07bdc0fdc1ac5e9aaba09624950eea544b977b3017de896533096b25fba885e0` |
| `Combinatorics/TernaryTokushige7Banks.lean` | `23c1aa266` | 83 | `ce4a4d5f27597593fd0c6f468525da33aec068b7d2241322c699d0de933f566e` |
| `Combinatorics/TernaryTokushige7Check.lean` | `23c1aa266` | 407 | `d94fa6fd8bd901cffa02304cd151c898eba50b71f7f29f15928efee60059f2e8` |
| `Combinatorics/TernaryTokushige7ShapesA.lean` | `23c1aa266` | 608 | `4438d08a8e84356abaea148310ab00b7bf978b1fbe529013055c60a9ae8b0947` |
| `Combinatorics/TernaryTokushige7ShapesB.lean` | `23c1aa266` | 464 | `7a143868aeea90d57db2d448a5dac2a1a86f27fb5fd42d2a83ca55b3c1b31eb6` |
| `Combinatorics/TernaryTokushige7ShapesC.lean` | `23c1aa266` | 382 | `887dc83ef9446f001c1fb0fee440ecca93baa5d6205a1d5c5e29d4823ffe5e3a` |
| `Combinatorics/TernaryTokushige7ShapesD.lean` | `23c1aa266` | 276 | `62206838eeac9b681986886c72d484ef84319924f7fff1fe901344dcc118e5aa` |
| `Combinatorics/TernaryTokushige7ShapesE.lean` | `23c1aa266` | 428 | `6f2885162fbeae1b1d1a3b08bafa579e0a823e8aa4edc583b2b5235ba78903c7` |
| `Combinatorics/TernaryTokushige7ShapesF.lean` | `23c1aa266` | 360 | `247f2874891f803eb70b37cf47e743b32481c7a2f776c6af9ca40a6dc396363b` |
| `Combinatorics/TernaryTokushige7ShapesG.lean` | `23c1aa266` | 297 | `7aff0e57386ba8bd02f09ab465133303d2e53e8cb0acc14a4f1b95f1acdd4346` |
| `Combinatorics/TernaryTokushige7ShapesH.lean` | `23c1aa266` | 402 | `1e4019718bd34ab441292bcde25b515533de05f40d102a8d4bd55c1cea3e1554` |
| `Combinatorics/TernaryTokushige7ShapesI.lean` | `23c1aa266` | 265 | `08eeb8a3928e46d2c13c5c7ea73287747992dcbdfa1555db3e482ee0e51342b5` |
| `Combinatorics/TernaryTokushige7ShapesJ.lean` | `23c1aa266` | 346 | `82ae9f86ee4845ce58dc8bd745965677857b47d2faac4527ec8be2934d4991fc` |
| `Combinatorics/TernaryTokushigeProduct.lean` | `23c1aa266` | 536 | `a757a8a33f360d1fca2e1b954b616199b77ee03eef266563739d8fdbd2ee27e2` |
| `Combinatorics/TernaryTwoCentreBurning.lean` | `350d611b5` | 46 | `1448345b112e07dea4dfd5b9ea983fde177375d959b16d4813c5e6dffb38f31b` |
| `Combinatorics/TernaryTwoCentreCheck.lean` | `e33821114` | 327 | `6ca79c83f97f7d51b7819ade04fe5731efd1926c68f42132c6e960a027bc3a2b` |
| `Combinatorics/TernaryTwoCentreReduction.lean` | `e33821114` | 307 | `8baef415d2c56b7d14bc215a20df5917c712a910dd3000b47a32836d98602c34` |
| `Combinatorics/TernaryTwoCentreRows15.lean` | `350d611b5` | 36 | `d7a22733ba2a1c351ec888478e54d1c74bcb82db54bde47965deb3d6e82b3d39` |
| `Combinatorics/TernaryTwoCentreRows15A.lean` | `350d611b5` | 106 | `621b654d16ebb2c88ed48425910cb156e2edd648871e8f38810bceed4da4d412` |
| `Combinatorics/TernaryTwoCentreRows18.lean` | `350d611b5` | 36 | `feb932553cd341816e47ca5279010e4cc08aec919dba77b85e99184319170349` |
| `Combinatorics/TernaryTwoCentreRows18A.lean` | `350d611b5` | 34 | `7f4aee1dd1be6e168c73aad9956bf26cddedcd3586d4498c3e8cf90099c490a9` |
| `Combinatorics/TernaryTwoCentreRows18B.lean` | `350d611b5` | 31 | `4941efa24c398485f3201c33f7baea87a9ae261f3312c53aeef75502ee241249` |
| `Combinatorics/TernaryTwoCentreRows18C.lean` | `350d611b5` | 36 | `c653f47cdcabca1b65a002ec331c17794281f3b25c7fe5edf9144766bcba3e5f` |
| `Combinatorics/TernaryTwoCentreRows18D.lean` | `350d611b5` | 35 | `8cbb41a1f38bdf3116ad994165a4110951bd6ba33b04f8c62bfa0271f2f25220` |
| `Combinatorics/TernaryTwoCentreRows18E.lean` | `350d611b5` | 31 | `470ca8d029730d50eabf336aaca0a4437c7ef9ed2364e921ca0439aab1f774d6` |
| `Combinatorics/TernaryTwoCentreRows18F.lean` | `350d611b5` | 36 | `e1e6f001fbc63cedc26e8ffae20d61af439c560770e1a0f2c14a2b80d7b6c949` |
| `Combinatorics/TernaryTwoCentreRows18G.lean` | `350d611b5` | 31 | `4dbb58ffbc74d97f62a3d1e0f8f3fb4404e05bb7928377b457e9c12ac7550bdf` |
| `Combinatorics/TernaryTwoCentreRows18H.lean` | `350d611b5` | 33 | `93ea1b3eaf16952431fd01849676670fdefd1b34bff85a6cb6bf54231391afae` |
| `Combinatorics/TernaryTwoCentreRows18I.lean` | `350d611b5` | 41 | `e166f2c536cd0a69e243b7dd2024bf723ce261c07bd3f31bcdbec04321371733` |
| `Combinatorics/TernaryTwoCentreRows18J.lean` | `350d611b5` | 98 | `fac1626a755031e73c1f406e67bbef5345608725f5b52b968ade66e9fec11a45` |

Other files:
- `research/ternary-hamming-burning-12/two-centre-lean/`: `README.md`, `generate_rows.py`, `two_centre_reference.py` (commit `350d611b5`; README updated in `23c1aa266`).
- `research/ternary-hamming-burning-12/product-histogram-lean/`: `README.md`, `generate_product.py` (commit `e33821114`).
- `research/ternary-hamming-burning-12/tokushige7-lean/`: `README.md`, `generate_tokushige7.py`, `count_profiles.py` (commit `23c1aa266`; in the recording commit the README states the centre indices and windows more precisely and says "more than five times").
- A dated note appended to `research/ternary-hamming-burning-12/LEAN-VERIFICATION.md`.

Commits on `peter/hamming-burning-12-ternary-20261204`:
- `350d611b5`: b(H(15,3)) = 12 and b(H(18,3)) = 14 (two-centre criterion).
- `e33821114`: b(H(21,3)) = 16 (product histograms).
- `23c1aa266`: `Statement 7` for 265 profile shapes, and the `TernaryBlockProduct` refactor.
- `01685a5bd`: this section, the paper, the README refinement and the note.
- The commit that adds the CI paragraph below (`VERIFY-296.md` only).

**CI of the head.** GitHub Actions `Lean Action CI` succeeded on `01685a5bd`, the first pushed head that contains `23c1aa266`: `push` run 48578709864, 15:18:56Z–16:04:05Z. It restored no cache (`Cache not found for input keys`). The cache of run 48557706879 had been evicted: entries are about 2.1 GiB, and at 16:05Z the repository held four of them, all created after 15:59Z by this and other branches. So the run rebuilt everything.
- The build step reports `Build completed successfully (18522 jobs)`.
- Each of the 80 lane modules has a `Built Mathproofs.Combinatorics.<M> (<time>)` line. The slowest were `TernaryTokushige7BankChecksB` (153 s), `TernaryTokushige7ShapesC` (142 s) and `TernaryTokushige7ShapesA` (137 s).
- The log contains `'Tokushige7.statement7_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]` and the same line for `statement7_iff_remaining`, `burningNumber_15`, `burningNumber_18`, `burningNumber_21` and `sixBurningNumbers_iff_remaining24`. Its 258 `depends on axioms` lines name no axiom other than `propext`, `Classical.choice` and `Quot.sound`. It contains no `sorryAx`, `Lean.ofReduceBool` or `native_decide` axiom, and no `error:`.
- GitHub created no `pull_request` run (merge state below).

**Merge state.** PR #291 was merged into `master` at 2026-12-10 11:59Z and added two imports to `lean/Mathproofs/Combinatorics.lean`, right where this branch adds its own. Since then the PR conflicts with `master` in that one file: `gh pr view 296` reports `mergeable: CONFLICTING`, `mergeStateStatus: DIRTY`, and `git merge-tree --write-tree --name-only origin/master <c>` reports exactly this conflict for `<c>` = `3a3824be3`, `dfcd6cad0`, `350d611b5`, `e33821114` and `23c1aa266`. GitHub therefore creates no `pull_request` runs; `push` runs still build the branch head. Resolving the conflict needs a merge with `master`, which the brief rules out, so it is left to the merge decision.

**Not done:** no merge, no un-draft and no PR comment. `CONTENTS.md`, `lean/docs/` and `lean/formalization.yaml` are untouched, as in §11.11.

## 13. Third formalization lane (math-formalize3-296, 2026-12-10)

### 13.1 Brief and outcome

The brief (`/tmp/brief-math-formalize3-296.md`, launched 2026-12-10 around 08:30 PST) continued from the PARTIAL verdict of §12. Its tasks, in order:
1. Merge current master into the branch (union-resolve, no statement weakened), push fast-forward and confirm CI green.
2. The largest faithful increment, in this priority:
   - (a) the 16 remaining `Statement 7` shapes with a block of size 17 to 22, extending `acceptedShapes7`;
   - (b) `RemainingLowerBound24`, with a kernel-checkable criterion cheaper than the estimate of about 66 million packed products in §12.12;
   - (c) `Statement 8` / `Statement 9`.
   No statement may be weakened, and any remaining gap is to be restated as a strictly smaller explicit hypothesis.
3. Paper: update the preprint to claim exactly what Lean proves, and add a `CONTENTS.md` entry.

The verdict is **PARTIAL**. The headline is not proved, because `Statement 7` in full, `Statement 8` and `Statement 9` remain open.

| Task | Item | Status |
|---|---|---|
| 1 | merge master `1847c25b3` | **done**: commit `68cfa271e`. CI green: push run 48593054713, PR run 48593049425 (§13.2) |
| 2a | the 16 shapes with a block of size 17 to 22 | **done**: commit `10706d81f`. `Statement 7` for all 281 balanced shapes, 1,442,655 profiles (§13.3) |
| 2b | `RemainingLowerBound24` | **done**: commits `040e79fba` and `4359dccba`. `burningNumber_24` and `sixBurningNumbers` (§13.4) |
| 2c | `Statement 8`, `Statement 9` | **not done**. Feasibility for k = 8 measured; a refactor is needed first (§13.10) |
| 3 | paper and `CONTENTS.md` | **done** (§13.11) |

New theorems:
- `TokushigeProblem.burningNumber_24 : BurningNumberIs 24 18`, `TokushigeProblem.remainingLowerBound24 : RemainingLowerBound24`, and `TokushigeProblem.sixBurningNumbers : SixBurningNumbers`. **All 8 headline burning numbers are now proved**, so C4 is complete.
- `ProductCheck.H24.no_cover_17 : (∀ p ∈ mixed24, TwoCentre.Blocked 24 17 p) → ¬ HasHammingBurningCover 24 17` and `ProductCheck.H24.mixed24_blocked : ∀ p ∈ mixed24, TwoCentre.Blocked 24 17 p`.
- The mixed test: `ProductMixed.blocked_of_mixedFit`, `ProductMixed.blocked_of_mixedCerts`, `ProductMixed.mixedUpTo_seg`, `ProductMixed.blocked_of_mixedUpTo`, `ProductMixed.jointBankFor_of_checks` and `ProductMixed.mixedSound_of_banks`.
- `Tokushige7.statement7_accepted` has the same statement as before, but `acceptedShapes7` now lists all 281 shapes of `GOOD-BALANCED-SHAPES.tsv`.

Superseded: `TokushigeProblem.Remaining24`, `remainingLowerBound24_iff_remaining` and `sixBurningNumbers_iff_mixed24` (commit `040e79fba`) reduced the lower bound to the 1,452 mixed profiles. Commit `4359dccba` removes them, because `remainingLowerBound24` now proves the lower bound outright. `sixBurningNumbers_iff_remaining24` and `RemainingLowerBound24` are kept, so the names that §12 cites still resolve.

### 13.2 Merge of master (commit `68cfa271e`)

- `git merge origin/master` with master at `1847c25b3`.
- The only conflict was the import list of `lean/Mathproofs/Combinatorics.lean`. Master had added `ErdosGyarfasNearGirth` and `ErdosGyarfasFiniteTurns` (PR #291), and this branch had added the Hamming-burning and ternary modules. The resolution keeps both sets of imports. The header comment now counts the 57 imports; it had said 30 since the first formalization lane.
- No Lean statement changed. The merge also brought master's own changes to `lean/Mathproofs.lean` and `lean/lakefile.lean` (`lean_lib Mathproofs.MatrixExponent`), which this branch had not touched.
- The push was a fast-forward of the remote branch from `fd1dfd8e6`. GitHub CI passed on `68cfa271e`: push run 48593054713 and PR run 48593049425, both `success`.
- After the merge, the merge-base with master is `1847c25b3`. `origin/master` was still at `1847c25b3` when this section was written.

### 13.3 `Statement 7` for all 281 shapes (commit `10706d81f`)

Until this lane, the banks stopped at block size 16, and the 16 shapes of `GOOD-BALANCED-SHAPES.tsv` with a part between 17 and 22 were left in `Remaining7` (7,929 profiles). Their banks cost about 3.1 million more `pickZ` iterations. One kernel evaluation over a whole orientation of size 22 (376,740 iterations) peaked at 12 GB, too much for a CI runner. The change:
- `TernaryTokushige7Check`: `bankPartOK_of_rows` assembles the check of one balanced orientation from row shards (`bankRowsUpTo_shard` of `TernaryBlockDistribution`), so a bank check can be cut into kernel evaluations of at most 40,000 `pickZ` iterations each.
- `generate_tokushige7.py`: `MAXPART = 22`, row shards, eight bank-check modules balanced by cost (`TernaryTokushige7BankChecksA`–`H`, 3,663,443 `pickZ` iterations in 183 kernel evaluations), and the new `TernaryTokushige7BankFacts`, which assembles `BankFacts bankOf7 s` for `s = 1, …, 22`.
- The certificate modules `TernaryTokushige7ShapesA`–`J` now hold 281 certificates with 287,395 products and 4,800,354 witness window comparisons; before, they held 265 with 286,388 and 4,768,171.
- `acceptedShapes7` has 281 entries. They cover 1,442,655 of the 5,852,925 profiles (24.6%; direct count). Every shape with at most four parts is accepted (kernel-checked by `probe_upTo4`, §13.9).
- The theorem statements `statement7_accepted` and `statement7_iff_remaining` are unchanged. `Remaining7` now concerns the 4,410,270 profiles whose shape is not among the 281.
- Incremental build of the 24 affected modules: `ALL_OK 24 modules in 928.2s`, largest peak 3,173 MiB.

### 13.4 How b(H(24,3)) = 18 is proved (commits `040e79fba` and `4359dccba`)

**Reduction to the mixed profiles (commit `040e79fba`).** The product machinery of §12.4 is instantiated for n = 24 (`L = 17`, packing base `2^40`; every mass is below `3^24 < 2^40 - 1`). Of the 20,475 profiles of the first three centres:
- 4,681 pass the volume test: the fourteen later balls hold 70,840,520,254 words;
- 14,342 pass the product test, with the histograms `m` of the ordinary rows of the PR's `dimension-24/H24-CERT.tsv.gz`;
- the other 1,452 rows of the certificate are *mixed* (field `cut` nonzero). `TernaryProductCheck` takes them as assumed profiles (`Cert.assumed`, `Env.assumed`), which gives `ProductCheck.H24.no_cover_17`.

The certificate's own bounds (`exact` or `envelope`) are not used. The generator sets every shape bound to the exact maximum; `shapeOK` checks only that it is an upper bound. Shared changes in that commit:
- `ProductHist.blocked_of_testSet`: the product test's conclusion for any test set that misses the first three balls. `blocked_of_product` is now its case `S = inS`.
- `TernaryProfileBlocked`: lemmas that the mixed test reuses.
- `TernaryProductTable21` and `TernaryProductRows21` were regenerated for the new environment format (`assumed = []`). Their theorems are unchanged.

**The mixed test (commit `4359dccba`).** `TernaryProductMixed` (namespace `ProductMixed`) proves the test that the PR's mixed rows use. A mixed row splits the nonzero column types into *large* types, with fixed histograms (field `m`), and *small* types: type `k` with `x_k > 0` is small when bit `k` of `cut − 32` is set if `cut ≥ 32`, and when `x_k ≤ cut` otherwise (as in `dimension-24/replay24.js`).
- **Test set.** `S` is the union, over all joint histograms of the small types, of the product sets with the fixed histograms on the large types and the joint histogram on the small ones. Only admissible joint histograms count: those whose agreements with the first three centres (`use`), added to the large blocks', stay within the caps `(n−L, n−L+1, n−L+2) = (7, 8, 9)`. Then `S` misses the first three balls. `jointList` enumerates the admissible joint histograms without repetition (`jointList_nodup`, `jointList_caps`), so the product sets are disjoint (`inS_unique`).
- **Counting.** `|S| = ∏_large multinomial(m_K) · Σ_joint ∏_small multinomial(m_K)`. A further centre with histograms `h_K` meets `S` in a ball in a tail of `(∗_large distL m_K h_K) ∗ J`, where `J = Σ_joint ∗_small distL m_K h_K` is the joint distribution.
- `blocked_of_mixedFit` concludes through `ProductHist.blocked_of_testSet`.
- **Kernel check, in three layers.**
  - *Tables.* `distRow B p h` is the packed `distL x h` for every histogram `x` of size `p`. `table_eq` checks a table of all rows by `tableRowsOK` shards. Sizes 1, 2, 3, 4, 5 and 7 occur, with 75,657 `pickZ` iterations.
  - *Joint banks.* `jointSum` evaluates the packed `J` from one table row per small type, recursing through the types and skipping inadmissible histograms (`jointSum_distRow`). `jointBankFor_of_checks` proves `JointBankFor` (every centre's `J` is in the bank, every entry is valid, and the mass is `τ`) from one `decide +kernel` over all choices of rows (`allChoices`). There are 399 joint blocks (small types, sizes and caps), 66,732 choices and 33,869 bank entries.
  - *Mixed shapes.* A `MixedShape` lists the large blocks' histograms, the joint block, its position in the staged product and the tail bounds. `mixedSound_of_banks` derives `MixedSound` (the bounds hold and sum to less than `|S|`) from `shapeOK` over the large banks with the joint bank inserted. There are 983 mixed shapes, and the large blocks use 47 banks: 39 for ordinary shapes and 8 more only for mixed shapes.
- **Certificates.** `mixedCertsOK` checks, for each of the 1,452 profiles, that the profile matches its shape: its large types (together with the small types, a permutation of the five types), the sizes, the caps and the bound length. `blocked_of_mixedCerts` turns a passing check into `Blocked`. The kernel runs the check on segments of 300 profiles (`(mixed24.drop a).take k`), and `mixedUpTo_seg` chains the segments; `blocked_of_mixedUpTo` then gives `ProductCheck.H24.mixed24_blocked`. A single evaluation over all 1,452 certificates had peaked at 6,711 MiB (measured on the incremental build: 2,069 MiB for the first 363 and 3,017 MiB for the first 726, so memory grows faster than the segment length).

**Why this is cheaper than §12.12.** §12.12 estimated about 66 million packed products, for multiplying every admissible joint histogram against every centre histogram inside each shape's staged product. Here the sum over joint histograms is formed once per joint block and centre choice, by `jointSum` (66,732 evaluations in all). It yields a bank of distinct packed values, and the staged product then treats that bank as one more factor, with dominance pruning. The generator's cost model puts the 983 mixed shapes at 422,059 units and the joint banks at 6,642,259 units. In the kernel, the six joint-bank modules took 311.6 s and the 29 mixed-shape modules 520.9 s (§13.6).

**Generated modules** (`research/ternary-hamming-burning-12/product-histogram-lean/generate_product.py`, about 6 minutes; the README there documents them):

| Module | Contents |
|---|---|
| `TernaryProductBanks24A`–`L` | 47 banks (3,598,757 `pickZ` iterations) |
| `TernaryProductTable24` | 385 shapes, the 1,452 mixed profiles `mixed24` and `env24`; data only |
| `TernaryProductShapes24A`–`W` | `ShapeSound` for the 385 shapes |
| `TernaryProductRows24A`–`K`, `TernaryProductRows24` | the 20,475 certificates in 69 shards; `no_cover_17` |
| `TernaryProductJointTables24` | tables for the small block sizes 1, 2, 3, 4, 5, 7 |
| `TernaryProductJointBanks24A`–`F` | the 399 joint banks |
| `TernaryProductMixedTable24` | the 983 mixed shapes and the certificates `mixedCerts24`; data only |
| `TernaryProductMixedShapes24A`–`AC` | `MixedSound` for every mixed shape |
| `TernaryProductMixed24` | the certificate checks in 5 segments of at most 300; `mixed24_blocked` |

`TernaryProductBurning` then proves:

```lean
theorem remainingLowerBound24 : RemainingLowerBound24 :=
  ProductCheck.H24.no_cover_17 ProductCheck.H24.mixed24_blocked

theorem burningNumber_24 : BurningNumberIs 24 18 :=
  burningNumberIs_of_no_cover 24 17 (by decide) (by decide) remainingLowerBound24

theorem sixBurningNumbers : SixBurningNumbers :=
  ⟨burningNumber_15, burningNumber_18, burningNumber_20, burningNumber_21, burningNumber_23,
    burningNumber_24⟩
```

The generator reproduces both instances: rerunning it for n = 21 leaves the n = 21 modules byte for byte unchanged (§13.6).

**PR data used.** The histograms `m` and the field `cut` of `dimension-24/H24-CERT.tsv.gz`. The PR's bounds, its Node replay and its search code are not used.

### 13.5 Definitions and statements as printed by Lean (`Probe296I.lean`)

`Probe296I.lean` (Appendix D) imports `TernaryTokushige7`, `TernaryProductBurning` and `TernaryFourBallLimits` from the fresh build of §13.6. Its `#print` output for the definitions behind the new statements:

```
def TokushigeProblem.SixBurningNumbers : Prop :=
BurningNumberIs 15 12 ∧
  BurningNumberIs 18 14 ∧ BurningNumberIs 20 15 ∧ BurningNumberIs 21 16 ∧ BurningNumberIs 23 17 ∧ BurningNumberIs 24 18
def TokushigeProblem.BurningNumberIs : Nat → Nat → Prop :=
fun n b => HasHammingBurningCover n b ∧ ∀ (l : Nat), l < b → ¬HasHammingBurningCover n l
def TokushigeProblem.RemainingLowerBound24 : Prop :=
¬HasHammingBurningCover 24 17
def TwoCentre.Blocked : Nat → Nat → TripleMultiplicity → Prop :=
fun n L p =>
  ∀ (a b c : List Digit),
    a.length = n →
      b.length = n →
        c.length = n →
          TwoCentre.profileOf a b c = p →
            ∀ (rest : List (List Digit)),
              rest.length = L - 3 →
                (∀ (x : List Digit), x ∈ rest → x.length = n) →
                  ∃ w, w ∈ words n ∧ over (descendingHammingBalls (a :: b :: c :: rest)) w = false
def ProductMixed.use : TripleKind → ColorCounts → Nat × Nat × Nat :=
fun K x =>
  (BlockProduct.comp x (representative K).fst, BlockProduct.comp x (representative K).snd.fst,
    BlockProduct.comp x (representative K).snd.snd)
def ProductMixed.fits : Nat × Nat × Nat → Nat × Nat × Nat → Bool :=
fun u c => decide (u.fst ≤ c.fst) && decide (u.snd.fst ≤ c.snd.fst) && decide (u.snd.snd ≤ c.snd.snd)
def ProductMixed.jointList : List TripleKind → List Nat → Nat × Nat × Nat → List (List ColorCounts) :=
fun x x_1 x_2 =>
  List.brecOn (motive := fun x => List Nat → Nat × Nat × Nat → List (List ColorCounts)) x ProductMixed.jointList._f x_1
    x_2
def ProductMixed.jointSum : List TripleKind → List Nat → Nat × Nat × Nat → List (List Nat) → Nat :=
fun x x_1 x_2 x_3 =>
  List.brecOn (motive := fun x => List Nat → Nat × Nat × Nat → List (List Nat) → Nat) x ProductMixed.jointSum._f x_1 x_2
    x_3
def ProductMixed.JointBankFor : Nat → List TripleKind → List Nat → Nat × Nat × Nat → Nat → List Nat → Prop :=
fun B ks ps c τ bank =>
  (∀ (hs : List ColorCounts),
      PackedConv.Forall2 (fun p h => h ∈ TernaryNumericRows.simplex p) ps hs →
        ProductMixed.jointP B (ProductMixed.jointList ks ps c) hs ∈ bank) ∧
    (∀ (q : Nat), q ∈ bank → PackedConv.Valid B τ q) ∧
      τ = (List.map (fun g => (List.map ProductCheck.tau g).prod) (ProductMixed.jointList ks ps c)).sum
structure ProductMixed.MixedShape : Type
number of parameters: 0
fields:
  ProductMixed.MixedShape.ms : List ColorCounts
  ProductMixed.MixedShape.jpos : Nat
  ProductMixed.MixedShape.ks : List TripleKind
  ProductMixed.MixedShape.ps : List Nat
  ProductMixed.MixedShape.caps : Nat × Nat × Nat
  ProductMixed.MixedShape.bound : List Nat
constructor:
  ProductMixed.MixedShape.mk (ms : List ColorCounts) (jpos : Nat) (ks : List TripleKind) (ps : List Nat)
    (caps : Nat × Nat × Nat) (bound : List Nat) : ProductMixed.MixedShape
def ProductMixed.MixedBound : Nat → ProductMixed.MixedShape → Prop :=
fun T0 s =>
  ∀ (hb hs : List ColorCounts),
    PackedConv.Forall2 (fun m h => h ∈ TernaryNumericRows.simplex (ProductCheck.size m)) s.ms hb →
      PackedConv.Forall2 (fun p h => h ∈ TernaryNumericRows.simplex p) s.ps hs →
        ∀ (i : Nat),
          i < s.bound.length →
            (List.map
                  (fun g =>
                    PackedConv.tail (T0 + i)
                      (PackedConv.convNest (List.zipWith BlockDist.distL (s.ms ++ g) (hb ++ hs))))
                  (ProductMixed.jointList s.ks s.ps s.caps)).sum ≤
              s.bound.getD i 0
def ProductMixed.MixedSound : Nat → ProductMixed.MixedShape → Prop :=
fun T0 s =>
  ProductMixed.MixedBound T0 s ∧ s.bound.sum < (List.map ProductCheck.tau s.ms).prod * ProductMixed.jointSize s
def ProductMixed.mixedFitOK : Nat → Nat → ProductMixed.MixedShape → TripleMultiplicity → List TripleKind → Bool :=
fun n L s p σb =>
  (σb ++ s.ks).isPerm ProductHist.allKinds &&
              decide (List.map (ProductHist.kindCount p) σb = List.map ProductCheck.size s.ms) &&
            decide (List.map (ProductHist.kindCount p) s.ks = s.ps) &&
          decide
            ((List.zipWith (fun K x => BlockProduct.comp x (representative K).fst) σb s.ms).sum + s.caps.fst ≤ n - L) &&
        decide
          ((List.zipWith (fun K x => BlockProduct.comp x (representative K).snd.fst) σb s.ms).sum + s.caps.snd.fst ≤
            n - L + 1) &&
      decide
        ((List.zipWith (fun K x => BlockProduct.comp x (representative K).snd.snd) σb s.ms).sum + s.caps.snd.snd ≤
          n - L + 2) &&
    decide (s.bound.length = L - 3)
```

`jointList` and `jointSum` are structural recursions on the list of small types, so Lean prints them through `List.brecOn`. Their clauses are in `TernaryProductMixed.lean`. `jointList_nil` and `jointList_cons` state them for `jointList`, and `jointSum_distRow` (below) states what `jointSum` computes.

Its `#check` output covers 26 names: the 22 Lean names cited in the paragraphs of the paper that this lane added or changed, and `remainingLowerBound24`, `sixBurningNumbers_iff_remaining24`, `blocked_of_mixedUpTo` and `TwoCentre.no_cover_of_blocked`. All of them resolve:

```
burningNumber_24 : BurningNumberIs 24 18
sixBurningNumbers : SixBurningNumbers
remainingLowerBound24 : RemainingLowerBound24
sixBurningNumbers_iff_remaining24 : SixBurningNumbers ↔ RemainingLowerBound24
ProductCheck.H24.no_cover_17 : (∀ (p : TripleMultiplicity), p ∈ ProductCheck.H24.mixed24 → TwoCentre.Blocked 24 17 p) →
  ¬HasHammingBurningCover 24 17
ProductCheck.H24.mixed24_blocked : ∀ (p : TripleMultiplicity), p ∈ ProductCheck.H24.mixed24 → TwoCentre.Blocked 24 17 p
@ProductMixed.blocked_of_mixedFit : ∀ {n L : Nat},
  3 ≤ L →
    L ≤ n →
      ∀ {s : ProductMixed.MixedShape},
        ProductMixed.MixedSound (n - L + 4) s →
          ∀ {p : TripleMultiplicity} {σb : List TripleKind},
            ProductMixed.mixedFitOK n L s p σb = true → TwoCentre.Blocked n L p
@ProductMixed.blocked_of_mixedCerts : ∀ {n L : Nat},
  3 ≤ L →
    L ≤ n →
      ∀ {table : List ProductMixed.MixedShape},
        (∀ (s : ProductMixed.MixedShape), s ∈ table → ProductMixed.MixedSound (n - L + 4) s) →
          ∀ {profiles : List TripleMultiplicity} {certs : List (List TripleKind × Nat)},
            ProductMixed.mixedCertsOK n L table profiles certs = true →
              ∀ (p : TripleMultiplicity), p ∈ profiles → TwoCentre.Blocked n L p
@ProductMixed.mixedUpTo_seg : ∀ {n L : Nat},
  3 ≤ L →
    L ≤ n →
      ∀ {table : List ProductMixed.MixedShape},
        (∀ (s : ProductMixed.MixedShape), s ∈ table → ProductMixed.MixedSound (n - L + 4) s) →
          ∀ {profiles : List TripleMultiplicity} {certs : List (List TripleKind × Nat)} {a k : Nat},
            ProductMixed.MixedUpTo n L profiles a →
              ProductMixed.mixedCertsOK n L table (List.take k (List.drop a profiles))
                    (List.take k (List.drop a certs)) =
                  true →
                ProductMixed.MixedUpTo n L profiles (a + k)
@ProductMixed.blocked_of_mixedUpTo : ∀ {n L : Nat} {profiles : List TripleMultiplicity} {a : Nat},
  ProductMixed.MixedUpTo n L profiles a →
    profiles.length ≤ a → ∀ (p : TripleMultiplicity), p ∈ profiles → TwoCentre.Blocked n L p
@ProductMixed.jointBankFor_of_checks : ∀ {B τ : Nat} {ks : List TripleKind} {ps : List Nat} {c : Nat × Nat × Nat}
  {bank : List Nat} {tabs : List (List (List Nat))},
  ks.length = ps.length →
    PackedConv.Forall2 (fun p tab => tab = List.map (ProductMixed.distRow B p) (TernaryNumericRows.simplex p)) ps tabs →
      ProductMixed.allChoices (fun rows => bank.contains (ProductMixed.jointSum ks ps c rows)) tabs = true →
        bank.all (BlockDist.validOK B τ (ps.sum + 1)) = true →
          ProductMixed.jointSum ks ps c
                (List.map (fun p => List.map ProductCheck.tau (TernaryNumericRows.simplex p)) ps) =
              τ →
            ProductMixed.JointBankFor B ks ps c τ bank
@ProductMixed.mixedSound_of_banks : ∀ {B T T0 τ : Nat},
  2 ≤ B →
    ∀ {s : ProductMixed.MixedShape} {banks : List (List Nat)} {jbank : List Nat},
      PackedConv.Forall2 (fun m b => BlockDist.BankFor B m (ProductCheck.tau m) b) s.ms banks →
        ProductMixed.JointBankFor B s.ks s.ps s.caps τ jbank →
          (∀ (m : ColorCounts), m ∈ s.ms → 1 ≤ ProductCheck.tau m) →
            1 ≤ τ →
              (List.map ProductCheck.tau s.ms).prod * τ < B - 1 →
                T0 + s.bound.length ≤ T + 1 →
                  PackedConv.shapeOK B T T0 (List.take s.jpos banks ++ jbank :: List.drop s.jpos banks) s.bound = true →
                    s.bound.sum < (List.map ProductCheck.tau s.ms).prod * τ → ProductMixed.MixedSound T0 s
@ProductMixed.table_eq : ∀ {B p : Nat} {tab : List (List Nat)},
  ProductMixed.TableRowsUpTo B p tab (TernaryNumericRows.simplex p).length →
    tab.length = (TernaryNumericRows.simplex p).length →
      tab = List.map (ProductMixed.distRow B p) (TernaryNumericRows.simplex p)
@ProductMixed.jointSum_distRow : ∀ {B : Nat} {ks : List TripleKind} {ps : List Nat} {hs : List ColorCounts}
  (c : Nat × Nat × Nat),
  ks.length = ps.length →
    ps.length = hs.length →
      ProductMixed.jointSum ks ps c (List.zipWith (ProductMixed.distRow B) ps hs) =
        ProductMixed.jointP B (ProductMixed.jointList ks ps c) hs
@ProductHist.blocked_of_testSet : ∀ {n L : Nat},
  3 ≤ L →
    L ≤ n →
      ∀ {p : TripleMultiplicity} (S : List Digit → List Digit → List Digit → List Digit → Bool) (bound : Nat → Nat),
        (∀ (a b c : List Digit),
            a.length = n →
              b.length = n →
                c.length = n →
                  TwoCentre.profileOf a b c = p →
                    ∀ (w : List Digit),
                      w ∈ words n →
                        S a b c w = true →
                          BlockDist.agreeW a w ≤ n - L ∧
                            BlockDist.agreeW b w ≤ n - L + 1 ∧ BlockDist.agreeW c w ≤ n - L + 2) →
          (∀ (a b c : List Digit),
              a.length = n →
                b.length = n →
                  c.length = n →
                    TwoCentre.profileOf a b c = p →
                      ∀ (x : List Digit),
                        x.length = n →
                          ∀ (i : Nat),
                            i < L - 3 →
                              count (fun w => S a b c w && inHammingBall x (L - 4 - i) w) (words n) ≤ bound i) →
            (∀ (a b c : List Digit),
                a.length = n →
                  b.length = n →
                    c.length = n →
                      TwoCentre.profileOf a b c = p → HammingCover.sumTo bound (L - 3) < count (S a b c) (words n)) →
              TwoCentre.Blocked n L p
FourBall.fineBoundFails_24 : FourBall.FineBoundFails 24 17
TwoCentre.no_cover_of_blocked : ∀ (n L : Nat),
  3 ≤ L →
    (∀ (x a b c d : Nat), x + a + b + c + d = n → TwoCentre.Blocked n L (x, a, b, c, d)) → ¬HasHammingBurningCover n L
statement7_accepted : ∀ (u : Fin 22 → Word),
  (∀ (j : Fin 22), List.length (u j) = 22) →
    shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes7 →
      ∃ w, List.length w = 22 ∧ ∀ (j : Fin 22), g3 22 (u j) w < 3 * (↑j + 1)
statement7_iff_remaining : Statement 7 ↔ Remaining7
Remaining7 : Prop
PackedWindows.windowsOK : Nat →
  Nat → (Nat → List (Nat × Nat)) → List (Nat × List Nat) → List PackedWindows.Step → List ((Nat × Nat) × Nat) → Bool
@PackedWindows.runW_sound : ∀ {B : Nat} {conds : Nat → List (Nat × Nat)},
  2 ≤ B →
    PackedWindows.Closed conds →
      ∀ (banks : List (Nat × List Nat)) (steps : List PackedWindows.Step) (τs items out : List Nat) (seen : Nat → Prop)
        (σ : Nat),
        PackedConv.Forall2 (fun sb τ => ∀ (q : Nat), q ∈ sb.snd → PackedWindows.ValidLen B τ (sb.fst + 1) q) banks τs →
          (∀ (τ : Nat), τ ∈ τs → 1 ≤ τ) →
            σ * τs.prod < B - 1 →
              (∀ (x : Nat), seen x → PackedConv.Valid B σ x) →
                (∀ (y : Nat), y ∈ items → PackedConv.Valid B σ y) →
                  (∀ (x : Nat),
                      seen x → ∃ y, y ∈ items ∧ PackedWindows.domW B (conds (PackedWindows.degSum banks)) x y = true) →
                    PackedWindows.runW B conds items banks steps = some out →
                      (∀ (y : Nat), y ∈ out → PackedConv.Valid B (σ * τs.prod) y) ∧
                        ∀ (x : Nat),
                          seen x →
                            ∀ (z : Nat),
                              PackedWindows.IsProd (List.map Prod.snd banks) z →
                                ∃ y, y ∈ out ∧ PackedWindows.domW B (conds 0) (z * x) y = true
@PackedWindows.coverOK_sound : ∀ {dom : Nat → Nat → Bool} {D : Nat} {look : Nat → Option Nat} (m w : Nat)
  (items : List Nat),
  PackedWindows.coverOK dom D look m w items = true →
    ∀ (x : Nat), x ∈ items → x ∈ PackedWindows.maskFilter m items ∨ ∃ j y, look j = some y ∧ dom x y = true
@PackedWindows.domW_mul : ∀ {B τ σ len q y z R s : Nat} {conds : Nat → List (Nat × Nat)},
  2 ≤ B →
    PackedWindows.Closed conds →
      σ < B - 1 →
        τ * σ < B - 1 →
          len ≤ s + 1 →
            PackedWindows.ValidLen B τ len q →
              PackedConv.Valid B σ y →
                PackedConv.Valid B σ z →
                  PackedWindows.domW B (conds (R + s)) y z = true →
                    PackedWindows.domW B (conds R) (q * y) (q * z) = true
@PackedWindows.tail_pair_conv_le : ∀ {D D' : List Nat} (P : List Nat) (a b : Nat),
  (∀ (p : Nat),
      p < P.length →
        PackedConv.tail (b - p) D + PackedConv.tail (a - p) D' ≤
          PackedConv.tail (b - p) D' + PackedConv.tail (a - p) D) →
    PackedConv.tail b (PackedConv.conv P D) + PackedConv.tail a (PackedConv.conv P D') ≤
      PackedConv.tail b (PackedConv.conv P D') + PackedConv.tail a (PackedConv.conv P D)
OneCenterBudget.small_residual_le5 : ∀ (k : Nat),
  k ≤ 5 →
    ∀ (centers : Nat → Word),
      (∀ (i : Nat), List.length (centers i) = 3 * k + 1) →
        ∃ w,
          List.length w = 3 * k + 1 ∧
            ∀ (i : Nat), 1 ≤ i → OneCenterBudget.good k i (wordCounts (differenceWord (centers i) w)) = true
```

### 13.6 Fresh build at `4359dccba`

**Isolation.**
- Same method and driver as §3, §11.5 and §12.8: `build.py`. Only its merge-base constant changed, to `BASE = "1847c25b394305c49cf67ace948d215a6e824417"`, the merge-base with master after the merge of §13.2.
- Run at commit `4359dccba`, with only `.tex`/`.md` files modified in the working tree (`git diff --quiet 4359dccba -- lean/` exits 0).
- Output directory: the new empty `OUT=/tmp/claude-1000/s/175668499768/scratchpad/f10/out`.
- Targets: every `.lean` file changed against the merge-base `1847c25b3`. That is the 213 modules of the PR and the three formalization lanes, plus the umbrella (214 targets).
- The umbrella also imports 7 pre-existing modules from master, which are compiled as dependencies. Six use Mathlib (`Girth5Floor3v`, `Girth5Extremal`, `Girth5Floor3vRegression`, `SidonSat184`, `SidonSat184Census`, `ErdosGyarfasNearGirth`); `ErdosGyarfasFiniteTurns` imports only `Lean`.
- Total: 221 compilations, one at a time, each under `MemoryMax=24G`.

**Command.** Identical to §12.8 except for `OUT`:

```
$ python3 -I build.py /home/derekblair/projects/math/math-proofs/worktrees/math-verify-296 <OUT> <LOGS>
```

**Result.** The driver printed `ALL_OK 221 modules in 4226.9s` and exited 0. Every `lean` exit status was 0, and no log contains `: error`.
- The 116 modules of this lane took 2,961.4 s with 0 warnings. Their largest peak RSS was 3,587 MiB, for `TernaryProductMixed24` (it was 6,720 MiB before the certificate check was split into segments, §13.4).
  - The 94 new modules took 2,304.7 s and the 22 changed ones 656.7 s.
  - The 87 new modules of Theorem h24 took 1,987.3 s. Of these, the 48 of the reduction (`040e79fba`) took 1,119.2 s and the 39 of the mixed test 868.1 s.
  - The 23 modules of `Statement 7` that this lane added or changed took 964.5 s.
  - The slowest were `TernaryProductBanks24L` (74.8 s), `TernaryTokushige7BankChecksA` (72.3 s) and `TernaryProductJointBanks24A` (71.5 s).
- The largest peak overall was 7,181 MiB, for the pre-existing Mathlib-importing `Girth5Floor3v`.
- All 201 warnings are in modules this lane did not touch: 68 in the PR's modules and 133 in `Girth5Floor3v`.

The `leanchecker` columns are filled for the 116 modules replayed in §13.9.

| # | Module | origin | lean exit | compile s | peak MiB | warnings | leanchecker exit | replay s |
|---|---|---|---|---|---|---|---|---|
| 1 | TernaryInitialBands | PR | 0 | 40.4 | 2425 | 3 | — | — |
| 2 | HammingBurningCoverMass | PR | 0 | 13.7 | 1707 | 6 | — | — |
| 3 | TernaryPairConvolution | PR | 0 | 0.6 | 1599 | 2 | — | — |
| 4 | TernaryPairConvolutionCover | PR | 0 | 0.6 | 1578 | 0 | — | — |
| 5 | TernaryContingency | PR | 0 | 0.9 | 1636 | 8 | — | — |
| 6 | FullSignatureResidual | PR | 0 | 0.7 | 1620 | 5 | — | — |
| 7 | TernaryMultinomial | PR | 0 | 0.8 | 1613 | 6 | — | — |
| 8 | TernaryContingencyNumeric | PR | 0 | 0.7 | 1604 | 0 | — | — |
| 9 | TernaryForcedRows | PR | 0 | 0.7 | 1604 | 4 | — | — |
| 10 | TernaryCartesianBudget | PR | 0 | 0.6 | 1605 | 0 | — | — |
| 11 | TernaryOneCenterBudget | PR | 0 | 0.8 | 1604 | 2 | — | — |
| 12 | FullSignatureResidualAdapter | PR | 0 | 0.5 | 1589 | 0 | — | — |
| 13 | TernarySmallResidual | PR | 0 | 4.9 | 2526 | 2 | — | — |
| 14 | TernarySmallResidual4 | PR | 0 | 23.6 | 4012 | 3 | — | — |
| 15 | TernarySmallResidual5 | PR | 0 | 29.8 | 2383 | 0 | — | — |
| 16 | FullSignatureResidualBounded | PR | 0 | 0.6 | 1596 | 0 | — | — |
| 17 | HammingBurningAnchors | PR | 0 | 51.7 | 4064 | 0 | — | — |
| 18 | HammingBurningCaseReduction | PR | 0 | 1.3 | 1644 | 5 | — | — |
| 19 | HammingBurningNumerical | PR | 0 | 9.4 | 2514 | 0 | — | — |
| 20 | HammingBurningCertificates | PR | 0 | 3.4 | 1741 | 19 | — | — |
| 21 | HammingBurningExact12 | PR | 0 | 3.0 | 1658 | 3 | — | — |
| 22 | HammingBurningExact25 | PR | 0 | 1.0 | 1643 | 0 | — | — |
| 23 | TernaryBandDisjoint | PR | 0 | 0.7 | 781 | 0 | — | — |
| 24 | TernaryBandMarginals | PR | 0 | 0.5 | 786 | 0 | — | — |
| 25 | TernaryPackedConvolution | math-formalize2-296 | 0 | 0.9 | 1636 | 0 | — | — |
| 26 | TernaryBlockDistribution | math-formalize2-296 | 0 | 1.2 | 1635 | 0 | — | — |
| 27 | TernaryBlockProduct | math-formalize2-296 | 0 | 1.0 | 1643 | 0 | — | — |
| 28 | TernaryColumnGrouping | PR | 0 | 0.7 | 1598 | 0 | — | — |
| 29 | TernaryPackedBox | math-formalize-296 | 0 | 0.9 | 1634 | 0 | — | — |
| 30 | TernaryFourBallReduction | math-formalize-296, changed by math-formalize2-296 | 0 | 4.9 | 2232 | 0 | — | — |
| 31 | TernaryFourBallCheck | math-formalize-296 | 0 | 0.8 | 1615 | 0 | — | — |
| 32 | TernaryFourBallRows20A | math-formalize-296 | 0 | 34.0 | 2627 | 0 | — | — |
| 33 | TernaryFourBallRows20B | math-formalize-296 | 0 | 27.3 | 2572 | 0 | — | — |
| 34 | TernaryFourBallRows20 | math-formalize-296 | 0 | 1.3 | 1765 | 0 | — | — |
| 35 | TernaryFourBallRows23A | math-formalize-296 | 0 | 46.5 | 2794 | 0 | — | — |
| 36 | TernaryFourBallRows23B | math-formalize-296 | 0 | 36.9 | 2659 | 0 | — | — |
| 37 | TernaryFourBallRows23C | math-formalize-296 | 0 | 54.6 | 2911 | 0 | — | — |
| 38 | TernaryFourBallRows23D | math-formalize-296 | 0 | 47.0 | 2828 | 0 | — | — |
| 39 | TernaryFourBallRows23E | math-formalize-296 | 0 | 35.4 | 2390 | 0 | — | — |
| 40 | TernaryFourBallRows23 | math-formalize-296 | 0 | 1.5 | 1871 | 0 | — | — |
| 41 | TernaryTokushigeProblem | math-formalize-296 | 0 | 0.9 | 1640 | 0 | — | — |
| 42 | TernaryFourBallBurning | math-formalize-296 | 0 | 0.5 | 1595 | 0 | — | — |
| 43 | TernaryFourBallLimits | math-formalize-296 | 0 | 2.8 | 1880 | 0 | — | — |
| 44 | TernaryPackedWindows | math-formalize2-296 | 0 | 1.2 | 1666 | 0 | — | — |
| 45 | TernaryTwoCentreReduction | math-formalize2-296 | 0 | 1.9 | 1665 | 0 | — | — |
| 46 | TernaryProfileBlocked | math-formalize2-296, changed by this lane | 0 | 0.9 | 1636 | 0 | 0 | 1.4 |
| 47 | TernaryProductHistogram | math-formalize2-296, changed by this lane | 0 | 1.1 | 1699 | 0 | 0 | 1.4 |
| 48 | TernaryTwoCentreCheck | math-formalize2-296 | 0 | 0.8 | 1627 | 0 | — | — |
| 49 | TernaryProductCheck | math-formalize2-296, changed by this lane | 0 | 0.9 | 1656 | 0 | 0 | 1.3 |
| 50 | TernaryProductBanks21A | math-formalize2-296 | 0 | 38.2 | 3009 | 0 | — | — |
| 51 | TernaryProductBanks21B | math-formalize2-296 | 0 | 30.0 | 2887 | 0 | — | — |
| 52 | TernaryProductBanks21C | math-formalize2-296 | 0 | 30.7 | 2729 | 0 | — | — |
| 53 | TernaryProductBanks21D | math-formalize2-296 | 0 | 16.6 | 2651 | 0 | — | — |
| 54 | TernaryProductBanks21E | math-formalize2-296 | 0 | 21.9 | 2767 | 0 | — | — |
| 55 | TernaryProductBanks21F | math-formalize2-296 | 0 | 27.6 | 2706 | 0 | — | — |
| 56 | TernaryProductBanks21G | math-formalize2-296 | 0 | 37.8 | 2688 | 0 | — | — |
| 57 | TernaryProductBanks24A | this lane | 0 | 42.1 | 3043 | 0 | 0 | 40.8 |
| 58 | TernaryProductBanks24B | this lane | 0 | 38.1 | 2918 | 0 | 0 | 38.7 |
| 59 | TernaryProductBanks24C | this lane | 0 | 31.5 | 2729 | 0 | 0 | 32.2 |
| 60 | TernaryProductBanks24D | this lane | 0 | 16.8 | 2651 | 0 | 0 | 16.9 |
| 61 | TernaryProductBanks24E | this lane | 0 | 22.0 | 2770 | 0 | 0 | 22.3 |
| 62 | TernaryProductBanks24F | this lane | 0 | 27.4 | 2705 | 0 | 0 | 29.4 |
| 63 | TernaryProductBanks24G | this lane | 0 | 27.6 | 2698 | 0 | 0 | 29.0 |
| 64 | TernaryProductBanks24H | this lane | 0 | 37.8 | 2691 | 0 | 0 | 37.7 |
| 65 | TernaryProductBanks24I | this lane | 0 | 34.7 | 2677 | 0 | 0 | 34.7 |
| 66 | TernaryProductBanks24J | this lane | 0 | 47.0 | 2892 | 0 | 0 | 45.3 |
| 67 | TernaryProductBanks24K | this lane | 0 | 56.8 | 3022 | 0 | 0 | 55.5 |
| 68 | TernaryProductBanks24L | this lane | 0 | 74.8 | 2804 | 0 | 0 | 72.1 |
| 69 | TernaryProductTable21 | math-formalize2-296, changed by this lane | 0 | 1.6 | 1699 | 0 | 0 | 1.1 |
| 70 | TernaryProductShapes21A | math-formalize2-296 | 0 | 15.9 | 1986 | 0 | — | — |
| 71 | TernaryProductShapes21B | math-formalize2-296 | 0 | 15.3 | 1928 | 0 | — | — |
| 72 | TernaryProductShapes21C | math-formalize2-296 | 0 | 15.3 | 1965 | 0 | — | — |
| 73 | TernaryProductShapes21D | math-formalize2-296 | 0 | 14.9 | 1915 | 0 | — | — |
| 74 | TernaryProductShapes21E | math-formalize2-296 | 0 | 18.9 | 2160 | 0 | — | — |
| 75 | TernaryProductShapes21F | math-formalize2-296 | 0 | 16.8 | 2070 | 0 | — | — |
| 76 | TernaryProductShapes21G | math-formalize2-296 | 0 | 19.2 | 1942 | 0 | — | — |
| 77 | TernaryProductShapes21H | math-formalize2-296 | 0 | 11.9 | 1866 | 0 | — | — |
| 78 | TernaryProductRows21A | math-formalize2-296 | 0 | 7.2 | 2009 | 0 | — | — |
| 79 | TernaryProductRows21B | math-formalize2-296 | 0 | 8.9 | 2819 | 0 | — | — |
| 80 | TernaryProductRows21C | math-formalize2-296 | 0 | 9.6 | 3117 | 0 | — | — |
| 81 | TernaryProductRows21D | math-formalize2-296 | 0 | 8.7 | 2885 | 0 | — | — |
| 82 | TernaryProductRows21E | math-formalize2-296 | 0 | 7.2 | 2610 | 0 | — | — |
| 83 | TernaryProductRows21F | math-formalize2-296 | 0 | 9.9 | 2963 | 0 | — | — |
| 84 | TernaryProductRows21G | math-formalize2-296 | 0 | 7.7 | 2614 | 0 | — | — |
| 85 | TernaryProductRows21H | math-formalize2-296 | 0 | 7.4 | 2502 | 0 | — | — |
| 86 | TernaryProductRows21I | math-formalize2-296 | 0 | 7.6 | 2609 | 0 | — | — |
| 87 | TernaryProductRows21J | math-formalize2-296 | 0 | 6.5 | 2370 | 0 | — | — |
| 88 | TernaryProductRows21K | math-formalize2-296 | 0 | 8.8 | 2982 | 0 | — | — |
| 89 | TernaryProductRows21L | math-formalize2-296 | 0 | 9.3 | 2870 | 0 | — | — |
| 90 | TernaryProductRows21M | math-formalize2-296 | 0 | 9.8 | 2950 | 0 | — | — |
| 91 | TernaryProductRows21N | math-formalize2-296 | 0 | 7.5 | 2519 | 0 | — | — |
| 92 | TernaryProductRows21O | math-formalize2-296 | 0 | 7.6 | 2503 | 0 | — | — |
| 93 | TernaryProductRows21P | math-formalize2-296 | 0 | 7.4 | 2181 | 0 | — | — |
| 94 | TernaryProductRows21Q | math-formalize2-296 | 0 | 8.0 | 2633 | 0 | — | — |
| 95 | TernaryProductRows21R | math-formalize2-296 | 0 | 8.4 | 2526 | 0 | — | — |
| 96 | TernaryProductRows21S | math-formalize2-296 | 0 | 8.1 | 2471 | 0 | — | — |
| 97 | TernaryProductRows21T | math-formalize2-296 | 0 | 9.1 | 2766 | 0 | — | — |
| 98 | TernaryProductRows21U | math-formalize2-296 | 0 | 7.0 | 2250 | 0 | — | — |
| 99 | TernaryProductRows21 | math-formalize2-296, changed by this lane | 0 | 4.6 | 2770 | 0 | 0 | 5.0 |
| 100 | TernaryProductTable24 | this lane | 0 | 4.4 | 1961 | 0 | 0 | 1.1 |
| 101 | TernaryProductShapes24A | this lane | 0 | 24.9 | 2098 | 0 | 0 | 22.7 |
| 102 | TernaryProductShapes24B | this lane | 0 | 20.5 | 2017 | 0 | 0 | 18.5 |
| 103 | TernaryProductShapes24C | this lane | 0 | 20.9 | 2312 | 0 | 0 | 18.8 |
| 104 | TernaryProductShapes24D | this lane | 0 | 20.6 | 2197 | 0 | 0 | 18.6 |
| 105 | TernaryProductShapes24E | this lane | 0 | 19.3 | 2002 | 0 | 0 | 17.2 |
| 106 | TernaryProductShapes24F | this lane | 0 | 19.2 | 2304 | 0 | 0 | 16.8 |
| 107 | TernaryProductShapes24G | this lane | 0 | 24.2 | 2621 | 0 | 0 | 22.4 |
| 108 | TernaryProductShapes24H | this lane | 0 | 19.6 | 2607 | 0 | 0 | 18.3 |
| 109 | TernaryProductShapes24I | this lane | 0 | 22.0 | 2196 | 0 | 0 | 20.0 |
| 110 | TernaryProductShapes24J | this lane | 0 | 21.4 | 2541 | 0 | 0 | 17.2 |
| 111 | TernaryProductShapes24K | this lane | 0 | 27.6 | 2536 | 0 | 0 | 21.5 |
| 112 | TernaryProductShapes24L | this lane | 0 | 20.8 | 2311 | 0 | 0 | 16.4 |
| 113 | TernaryProductShapes24M | this lane | 0 | 23.6 | 2271 | 0 | 0 | 19.6 |
| 114 | TernaryProductShapes24N | this lane | 0 | 24.4 | 2206 | 0 | 0 | 20.2 |
| 115 | TernaryProductShapes24O | this lane | 0 | 24.5 | 2533 | 0 | 0 | 15.6 |
| 116 | TernaryProductShapes24P | this lane | 0 | 32.9 | 2236 | 0 | 0 | 21.8 |
| 117 | TernaryProductShapes24Q | this lane | 0 | 29.0 | 2004 | 0 | 0 | 19.1 |
| 118 | TernaryProductShapes24R | this lane | 0 | 22.5 | 2766 | 0 | 0 | 17.9 |
| 119 | TernaryProductShapes24S | this lane | 0 | 29.1 | 2271 | 0 | 0 | 23.0 |
| 120 | TernaryProductShapes24T | this lane | 0 | 21.3 | 2077 | 0 | 0 | 16.5 |
| 121 | TernaryProductShapes24U | this lane | 0 | 22.2 | 2286 | 0 | 0 | 18.3 |
| 122 | TernaryProductShapes24V | this lane | 0 | 26.6 | 2000 | 0 | 0 | 21.9 |
| 123 | TernaryProductShapes24W | this lane | 0 | 3.6 | 1721 | 0 | 0 | 3.5 |
| 124 | TernaryProductRows24A | this lane | 0 | 12.5 | 2131 | 0 | 0 | 6.7 |
| 125 | TernaryProductRows24B | this lane | 0 | 9.1 | 2059 | 0 | 0 | 6.0 |
| 126 | TernaryProductRows24C | this lane | 0 | 8.9 | 2202 | 0 | 0 | 6.6 |
| 127 | TernaryProductRows24D | this lane | 0 | 12.8 | 2881 | 0 | 0 | 9.6 |
| 128 | TernaryProductRows24E | this lane | 0 | 15.8 | 2466 | 0 | 0 | 9.3 |
| 129 | TernaryProductRows24F | this lane | 0 | 10.9 | 2041 | 0 | 0 | 6.5 |
| 130 | TernaryProductRows24G | this lane | 0 | 14.2 | 2907 | 0 | 0 | 10.2 |
| 131 | TernaryProductRows24H | this lane | 0 | 13.5 | 2695 | 0 | 0 | 10.0 |
| 132 | TernaryProductRows24I | this lane | 0 | 10.6 | 2211 | 0 | 0 | 7.1 |
| 133 | TernaryProductRows24J | this lane | 0 | 16.0 | 2694 | 0 | 0 | 11.2 |
| 134 | TernaryProductRows24K | this lane | 0 | 11.5 | 2241 | 0 | 0 | 8.2 |
| 135 | TernaryProductRows24 | this lane | 0 | 1.7 | 1830 | 0 | 0 | 1.8 |
| 136 | TernaryProductMixed | this lane | 0 | 1.5 | 1714 | 0 | 0 | 1.3 |
| 137 | TernaryProductMixedTable24 | this lane | 0 | 8.8 | 2170 | 0 | 0 | 1.2 |
| 138 | TernaryProductJointTables24 | this lane | 0 | 9.5 | 2596 | 0 | 0 | 8.1 |
| 139 | TernaryProductJointBanks24A | this lane | 0 | 71.5 | 2645 | 0 | 0 | 48.0 |
| 140 | TernaryProductMixedShapes24A | this lane | 0 | 19.6 | 1941 | 0 | 0 | 14.8 |
| 141 | TernaryProductMixedShapes24B | this lane | 0 | 23.0 | 2135 | 0 | 0 | 16.9 |
| 142 | TernaryProductMixedShapes24C | this lane | 0 | 19.6 | 1851 | 0 | 0 | 15.9 |
| 143 | TernaryProductMixedShapes24D | this lane | 0 | 22.0 | 1977 | 0 | 0 | 17.9 |
| 144 | TernaryProductMixedShapes24E | this lane | 0 | 18.6 | 1848 | 0 | 0 | 15.4 |
| 145 | TernaryProductMixedShapes24F | this lane | 0 | 18.0 | 1967 | 0 | 0 | 16.8 |
| 146 | TernaryProductMixedShapes24G | this lane | 0 | 17.9 | 1901 | 0 | 0 | 17.1 |
| 147 | TernaryProductMixedShapes24H | this lane | 0 | 19.4 | 1944 | 0 | 0 | 18.5 |
| 148 | TernaryProductMixedShapes24I | this lane | 0 | 15.4 | 1847 | 0 | 0 | 15.2 |
| 149 | TernaryProductMixedShapes24J | this lane | 0 | 17.8 | 1982 | 0 | 0 | 16.5 |
| 150 | TernaryProductMixedShapes24K | this lane | 0 | 16.7 | 2089 | 0 | 0 | 15.7 |
| 151 | TernaryProductMixedShapes24L | this lane | 0 | 18.1 | 2008 | 0 | 0 | 16.6 |
| 152 | TernaryProductMixedShapes24M | this lane | 0 | 17.6 | 2043 | 0 | 0 | 16.8 |
| 153 | TernaryProductJointBanks24B | this lane | 0 | 59.3 | 2416 | 0 | 0 | 52.2 |
| 154 | TernaryProductMixedShapes24N | this lane | 0 | 16.2 | 1915 | 0 | 0 | 15.2 |
| 155 | TernaryProductMixedShapes24O | this lane | 0 | 16.2 | 1983 | 0 | 0 | 15.3 |
| 156 | TernaryProductMixedShapes24P | this lane | 0 | 15.5 | 1957 | 0 | 0 | 14.4 |
| 157 | TernaryProductMixedShapes24Q | this lane | 0 | 12.4 | 1941 | 0 | 0 | 12.3 |
| 158 | TernaryProductMixedShapes24R | this lane | 0 | 14.7 | 1964 | 0 | 0 | 13.7 |
| 159 | TernaryProductMixedShapes24S | this lane | 0 | 16.8 | 2138 | 0 | 0 | 16.3 |
| 160 | TernaryProductJointBanks24C | this lane | 0 | 49.1 | 2741 | 0 | 0 | 42.5 |
| 161 | TernaryProductMixedShapes24T | this lane | 0 | 18.1 | 2000 | 0 | 0 | 17.1 |
| 162 | TernaryProductMixedShapes24U | this lane | 0 | 19.6 | 2047 | 0 | 0 | 18.4 |
| 163 | TernaryProductMixedShapes24V | this lane | 0 | 19.5 | 1971 | 0 | 0 | 18.8 |
| 164 | TernaryProductMixedShapes24W | this lane | 0 | 18.7 | 2142 | 0 | 0 | 18.3 |
| 165 | TernaryProductJointBanks24D | this lane | 0 | 48.6 | 3358 | 0 | 0 | 44.4 |
| 166 | TernaryProductJointBanks24E | this lane | 0 | 50.1 | 3049 | 0 | 0 | 45.4 |
| 167 | TernaryProductMixedShapes24X | this lane | 0 | 23.8 | 2094 | 0 | 0 | 23.7 |
| 168 | TernaryProductMixedShapes24Y | this lane | 0 | 20.1 | 1991 | 0 | 0 | 19.5 |
| 169 | TernaryProductMixedShapes24Z | this lane | 0 | 18.4 | 2120 | 0 | 0 | 17.6 |
| 170 | TernaryProductJointBanks24F | this lane | 0 | 33.0 | 2982 | 0 | 0 | 30.6 |
| 171 | TernaryProductMixedShapes24AA | this lane | 0 | 19.0 | 2376 | 0 | 0 | 18.8 |
| 172 | TernaryProductMixedShapes24AB | this lane | 0 | 16.1 | 2051 | 0 | 0 | 15.4 |
| 173 | TernaryProductMixedShapes24AC | this lane | 0 | 12.1 | 2051 | 0 | 0 | 12.1 |
| 174 | TernaryProductMixed24 | this lane | 0 | 15.8 | 3587 | 0 | 0 | 16.4 |
| 175 | TernaryTwoCentreRows15A | math-formalize2-296 | 0 | 14.5 | 2522 | 0 | — | — |
| 176 | TernaryTwoCentreRows15 | math-formalize2-296 | 0 | 1.1 | 1665 | 0 | — | — |
| 177 | TernaryTwoCentreRows18A | math-formalize2-296 | 0 | 16.2 | 2681 | 0 | — | — |
| 178 | TernaryTwoCentreRows18B | math-formalize2-296 | 0 | 12.9 | 2581 | 0 | — | — |
| 179 | TernaryTwoCentreRows18C | math-formalize2-296 | 0 | 17.0 | 2559 | 0 | — | — |
| 180 | TernaryTwoCentreRows18D | math-formalize2-296 | 0 | 15.2 | 2436 | 0 | — | — |
| 181 | TernaryTwoCentreRows18E | math-formalize2-296 | 0 | 12.7 | 2488 | 0 | — | — |
| 182 | TernaryTwoCentreRows18F | math-formalize2-296 | 0 | 16.6 | 2912 | 0 | — | — |
| 183 | TernaryTwoCentreRows18G | math-formalize2-296 | 0 | 12.8 | 2510 | 0 | — | — |
| 184 | TernaryTwoCentreRows18H | math-formalize2-296 | 0 | 15.5 | 2531 | 0 | — | — |
| 185 | TernaryTwoCentreRows18I | math-formalize2-296 | 0 | 19.0 | 2794 | 0 | — | — |
| 186 | TernaryTwoCentreRows18J | math-formalize2-296 | 0 | 9.0 | 2303 | 0 | — | — |
| 187 | TernaryTwoCentreRows18 | math-formalize2-296 | 0 | 1.6 | 1708 | 0 | — | — |
| 188 | TernaryTwoCentreBurning | math-formalize2-296 | 0 | 0.5 | 1597 | 0 | — | — |
| 189 | TernaryProductBurning | math-formalize2-296, changed by this lane | 0 | 0.5 | 1649 | 0 | 0 | 1.2 |
| 190 | TernaryTokushigeProduct | math-formalize2-296 | 0 | 1.0 | 1664 | 0 | — | — |
| 191 | TernaryTokushige7Check | math-formalize2-296, changed by this lane | 0 | 1.3 | 1667 | 0 | 0 | 1.3 |
| 192 | TernaryTokushige7Banks | math-formalize2-296, changed by this lane | 0 | 0.8 | 1626 | 0 | 0 | 1.1 |
| 193 | TernaryTokushige7ShapesA | math-formalize2-296, changed by this lane | 0 | 49.8 | 2433 | 0 | 0 | 48.3 |
| 194 | TernaryTokushige7ShapesB | math-formalize2-296, changed by this lane | 0 | 44.7 | 2725 | 0 | 0 | 43.6 |
| 195 | TernaryTokushige7ShapesC | math-formalize2-296, changed by this lane | 0 | 53.3 | 3173 | 0 | 0 | 52.4 |
| 196 | TernaryTokushige7ShapesD | math-formalize2-296, changed by this lane | 0 | 42.3 | 3076 | 0 | 0 | 41.9 |
| 197 | TernaryTokushige7ShapesE | math-formalize2-296, changed by this lane | 0 | 49.5 | 2437 | 0 | 0 | 45.5 |
| 198 | TernaryTokushige7ShapesF | math-formalize2-296, changed by this lane | 0 | 52.5 | 2985 | 0 | 0 | 46.5 |
| 199 | TernaryTokushige7ShapesG | math-formalize2-296, changed by this lane | 0 | 55.5 | 3058 | 0 | 0 | 46.4 |
| 200 | TernaryTokushige7ShapesH | math-formalize2-296, changed by this lane | 0 | 56.1 | 2637 | 0 | 0 | 46.0 |
| 201 | TernaryTokushige7ShapesI | math-formalize2-296, changed by this lane | 0 | 52.9 | 2788 | 0 | 0 | 46.7 |
| 202 | TernaryTokushige7ShapesJ | math-formalize2-296, changed by this lane | 0 | 50.4 | 3164 | 0 | 0 | 48.8 |
| 203 | TernaryTokushige7Accepted | math-formalize2-296, changed by this lane | 0 | 0.9 | 1660 | 0 | 0 | 1.2 |
| 204 | TernaryTokushige7BankChecksA | math-formalize2-296, changed by this lane | 0 | 72.3 | 3027 | 0 | 0 | 69.5 |
| 205 | TernaryTokushige7BankChecksB | math-formalize2-296, changed by this lane | 0 | 64.2 | 2772 | 0 | 0 | 62.6 |
| 206 | TernaryTokushige7BankChecksC | this lane | 0 | 64.1 | 2821 | 0 | 0 | 62.9 |
| 207 | TernaryTokushige7BankChecksD | this lane | 0 | 55.7 | 2718 | 0 | 0 | 54.5 |
| 208 | TernaryTokushige7BankChecksE | this lane | 0 | 61.8 | 2705 | 0 | 0 | 63.5 |
| 209 | TernaryTokushige7BankChecksF | this lane | 0 | 44.7 | 2889 | 0 | 0 | 44.8 |
| 210 | TernaryTokushige7BankChecksG | this lane | 0 | 44.7 | 2913 | 0 | 0 | 44.0 |
| 211 | TernaryTokushige7BankChecksH | this lane | 0 | 45.8 | 2911 | 0 | 0 | 45.0 |
| 212 | TernaryTokushige7BankFacts | this lane | 0 | 0.6 | 1617 | 0 | 0 | 1.2 |
| 213 | TernaryTokushige7 | math-formalize2-296, changed by this lane | 0 | 0.6 | 1602 | 0 | 0 | 1.1 |
| 214 | Girth5Floor3v | pre-existing dep | 0 | 59.4 | 7181 | 133 | — | — |
| 215 | Girth5Extremal | pre-existing dep | 0 | 2.3 | 6815 | 0 | — | — |
| 216 | Girth5Floor3vRegression | pre-existing dep | 0 | 2.2 | 6780 | 0 | — | — |
| 217 | SidonSat184 | pre-existing dep | 0 | 16.5 | 5749 | 0 | — | — |
| 218 | SidonSat184Census | pre-existing dep | 0 | 17.0 | 3815 | 0 | — | — |
| 219 | ErdosGyarfasNearGirth | pre-existing dep | 0 | 2.8 | 6849 | 0 | — | — |
| 220 | ErdosGyarfasFiniteTurns | pre-existing dep | 0 | 0.6 | 1603 | 0 | — | — |
| 221 | (umbrella) | PR, changed by every lane | 0 | 2.3 | 7090 | 0 | — | — |

### 13.7 Source scan (116 changed `.lean` files)

`<116 files>` is `git diff --name-only 68cfa271e 4359dccba -- 'lean/*.lean'`: the 94 new modules and the 22 changed ones. The merge `68cfa271e` itself changed only the import list and header comment of the umbrella (§13.2), and §12.9 scanned the umbrella.

```
$ grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\bunsafe\b|implemented_by|extern|set_option\s+(debug|trust)|ofReduceBool' <116 files>
(no output; exit 1)
$ grep -n 'set_option' <116 files>
(no output; exit 1)
$ grep -n '#eval' <116 files>
(no output; exit 1)
$ grep -n '^import' <116 files> | grep -v 'Mathproofs\.'
(no output; exit 1)
```

The 116 files contain no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or `#eval`, and set no option at all. They import only `Mathproofs.*` modules; none imports Mathlib or Batteries. Large finite checks use `decide +kernel` only (3,887 lines).

### 13.8 Axioms

The 116 modules contain 30 `#print axioms` commands. Their output, from the fresh-build logs, in build order:

```
'TwoCentre.no_cover_of_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.blocked_of_no_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.blocked_of_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.blocked_of_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoCentre.no_cover_of_two_centre_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHist.count_S_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHist.agree_first_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHist.blocked_of_testSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductHist.blocked_of_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.shapeSound_of_banks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.fitOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.certOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.no_cover_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.jointBankFor_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.mixedSound_of_banks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.blocked_of_mixedFit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.blocked_of_mixedCerts' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.mixedUpTo_seg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.blocked_of_mixedUpTo' depends on axioms: [propext]
'TokushigeProblem.burningNumber_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers_iff_remaining24' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.bankPartOK_of_rows' depends on axioms: [propext, Quot.sound]
'Tokushige7.bankFacts_of_checks' depends on axioms: [propext, Quot.sound]
'Tokushige7.cert_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every line lists a subset of `[propext, Classical.choice, Quot.sound]`.

### 13.9 Replay with `leanchecker`, axiom sweep and statement probes

**Replay.**
- Each of the 116 lane modules was replayed by `bin/leanchecker <module>`, against `OUT`, with `MemoryMax=12G`, `timeout 5400` and the toolchain `bin` on `PATH`, in build order. The driver is `lc3.py` (as in §11.8 and §12.11), which times each run.
- The other 97 modules of the PR and the earlier lanes are unchanged since their replays in §6.1, §11.8 and §12.11 (`git diff --name-only 23c1aa266 4359dccba` lists none of them). The umbrella declares no constants. The 7 pre-existing modules from master were not replayed.

**Result.** All 116 runs exited 0 and printed nothing: each log holds only the command line and the driver's `PEAK_RSS_KIB` line. They took 2,676.0 s in total. The largest peak RSS was 3,369 MiB, for `TernaryProductMixed24`. The table in §13.6 gives the per-module times. The slowest replays were `TernaryProductBanks24L` (72.1 s), `TernaryTokushige7BankChecksA` (69.5 s) and `TernaryTokushige7BankChecksE` (63.5 s).

**Axiom sweep.** `Sweep296I.lean` (Appendix D) applies `Lean.collectAxioms` to every constant declared in the 116 lane modules. It was compiled against `OUT` with `lean --trust=0`; the per-module counts are omitted here (every module has at least 3 constants):

```
SWEEP: 14797 constants (12025 theorems, 2748 definitions, 24 other) in 116 lane modules
SWEEP: axiom declarations in lane modules: []
SWEEP: opaque constants in lane modules: []
SWEEP: union of axioms used by all lane constants: [Classical.choice, Quot.sound, propext]
SWEEP: constants depending on a non-standard axiom: 0 []
EXIT 0 SECONDS 2.7 PEAK_RSS_MIB 1681
```

**Statement probes.** `Probe296I.lean` (Appendix D) imports `TernaryTokushige7`, `TernaryProductBurning` and `TernaryFourBallLimits` from `OUT`. It was compiled with `lean --trust=0`: `EXIT 0 SECONDS 9.7 PEAK_RSS_MIB 3595`, with no errors or warnings. `probe_gap_lengths` was added after the review of §13.13; the run before it (`EXIT 0 SECONDS 10.3 PEAK_RSS_MIB 3584`) gave the same output without that probe's line.

| Probe | Statement |
|---|---|
| `probe_min_24` | b(H(24,3)) = 18 read as `HasHammingBurningCover 24 18 ∧ ∀ k, HasHammingBurningCover 24 k → 18 ≤ k`: a burning sequence of length 18 exists, and every burning sequence has length at least 18 |
| `probe_six` | `sixBurningNumbers` unfolded: `BurningNumberIs` for (n, b) = (15,12), (18,14), (20,15), (21,16), (23,17), (24,18) |
| `probe_accepted` | `acceptedShapes7` has 281 entries, no duplicates, and each is a nondecreasing list of parts between 1 and 22 with sum 22 |
| `probe_upTo4` | the 136 shapes with at most four parts, enumerated in the probe, are distinct and all in `acceptedShapes7` |
| `probe_equal_accepted` | three equal first centres give the shape `[22]`, which is now accepted |
| `probe_gap_shape` | the concrete centre list `uGap` has the shape `[1, 1, 1, 1, 18]` |
| `probe_remaining_nonempty` | that shape is not accepted |
| `probe_gap_lengths` | every centre of `uGap` has length 22; with the two rows above, `uGap` meets both hypotheses of `Remaining7`, so `Remaining7` is not vacuous |
| `probe_gap7` | `Statement 7 ↔ Remaining7` |
| `probe_mixed_count` | `mixed24` has 1,452 entries and no duplicates, so the hypothesis of `no_cover_17` is a statement about 1,452 distinct profiles |

`probe_mixed_count` checks distinctness in one pass, as a strictly increasing list of codes `enc25 p` (base 25, since every count is at most 24). A first version used `decide +kernel` on `mixed24.Nodup`, which compares all pairs. Compiled alone, it was killed at the 12 GB cap (`EXIT -9 SECONDS 28.9 PEAK_RSS_MIB 13735`); in the first run of the probe file it ended the same way (`EXIT -9 SECONDS 38.2 PEAK_RSS_MIB 13751`). The version in Appendix D is the one recorded above.

The `#print axioms` output of the probe file:

```
'probe_min_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_accepted' does not depend on any axioms
'probe_upTo4' depends on axioms: [propext, Quot.sound]
'probe_equal_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_gap_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_remaining_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_gap_lengths' does not depend on any axioms
'probe_gap7' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_mixed_count' depends on axioms: [propext, Quot.sound]
'TokushigeProblem.burningNumber_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.remainingLowerBound24' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.H24.mixed24_blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductCheck.H24.no_cover_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.blocked_of_mixedFit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.blocked_of_mixedCerts' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.mixedUpTo_seg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.blocked_of_mixedUpTo' depends on axioms: [propext]
'ProductMixed.jointBankFor_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProductMixed.mixedSound_of_banks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 13.10 The exact remaining gap

This replaces §12.13. C4 is complete (`sixBurningNumbers`). Two Lean propositions remain stated but not proved.

1. **`Tokushige7.Remaining7`** (C1, the rest of k = 7).
   - `statement7_iff_remaining : Statement 7 ↔ Remaining7`. `Remaining7` is `Statement 7` for the centre lists whose shape is not in `acceptedShapes7`. Their profiles number 4,410,270 of the 5,852,925 (direct count), and `probe_gap_shape`, `probe_remaining_nonempty` and `probe_gap_lengths` exhibit one (shape `[1, 1, 1, 1, 18]`).
   - The 281 accepted shapes are all the shapes of `GOOD-BALANCED-SHAPES.tsv`; the PR's balanced-slice certificate lists no other shape, and its `GOOD-PROFILES.md` says that the other 4,410,270 profiles "are not decided by this certificate". For the other profiles the PR uses further certificates (joint two-colour distributions, and for 931,158 profiles coalesced blocks; `method-limits/problem12-k7/full/PROOF.md`), which Lean does not check.
2. **`Statement 8 ∧ Statement 9`** (C2, C3). There is no reduction to a finite certificate yet; only consequences such as `burningNumber_28_of_statement9` are proved.

`ProblemCases789 = Statement 7 ∧ Statement 8 ∧ Statement 9` is therefore equivalent to `Remaining7 ∧ Statement 8 ∧ Statement 9`. This follows from `statement7_iff_remaining` alone and is not a separate Lean theorem.

**Task 2c, measured but not attempted.** The k = 7 method is the balanced product set with one-dimensional windows and a union bound over the three symbols (§12.6). The lane ran that method's certificate computation at k = 8 (n = 25, packing base `2^40`, windows `(max(9 − i, 0), 9 + i)` for `i = 4, …, 16`) on the 917 shapes of the PR's `method-limits/problem12-k8/K8-GOOD-SHAPES.tsv`, which cover 11,114,190 profiles (the PR's other 2,769,966 profiles use blocks that are not unions of types). It used `generate_tokushige7.py`'s `certificate` with the constants `N, K, B, MAXPART, W0` patched; the scratch script is not committed.
- **Pass:** 390 of the 917 shapes, `3 Σ βᵢ < |S|`. They cover 2,275,254 of the 13,884,156 profiles (16.4%). Among them are all shapes with at most three parts, 119 of the 120 four-part shapes, 125 of the 192 five-part shapes, and 81 of the 540 shapes with six to nine parts.
- **Cost:** their certificates need 834,201 packed products, about 2.9 times the 287,395 of k = 7, plus banks up to block size 25.
- **Fail:** the other 527 shapes need the PR's own test, which counts the joint distribution of two colour counts exactly instead of taking a union bound. Lean has no framework for that test yet.

The lane did not build the k = 8 instance. `TernaryTokushige7Check`, `TernaryTokushige7` and `generate_tokushige7.py` are written for n = 22 (`Fin 22`, `maxPart = 22`, the packing base `2^36`, the windows of k = 7). A k = 8 instance should not be a copy of them. Under the repository's clean-architecture rule, the right first step is a refactor: one k-parametric check module and generator, instantiated for k = 7 (re-proving `statement7_accepted` unchanged) and k = 8 (`Statement 8` for the 390 shapes, with `Statement 8 ↔ Remaining8`). That refactor touches the k = 7 modules, so it is recommended for a later tranche rather than started at the end of this one. k = 9 (1,463 shapes in `K9-GOOD-SHAPES.tsv`, n = 28) has not been measured.

### 13.11 Paper

`preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf` were updated to state exactly what Lean now proves.

**Changes.**
- Title, PDF metadata, abstract and introduction: `n = 24` joins the list, with b(H(24,3)) = 18. The abstract says that the six burning numbers for which the PR gives only computer-assisted certificates are all proved, and that k = 7, 8, 9 in full are not.
- New Theorem 6, b(H(24,3)) = 18, with a new Section 8 ("Proof of Theorem 6"):
  - volume and product tests;
  - the mixed test (union of product sets over admissible joint histograms, the joint distribution `J`, the disjointness);
  - the kernel check (tables, joint banks, mixed shapes, certificates in segments).
- Theorem 11 (k = 7): 281 shapes and 1,442,655 profiles. The paper adds that every shape with at most four parts is listed, a fact also checked by `probe_upTo4`. The Coverage paragraph now explains the row shards. The bank and certificate counts in Section 11 are updated to 22 banks, 183 kernel evaluations, 3,663,443 table entries, 287,395 products and 4,800,354 domination conditions.
- Table 1 gains `burningNumber_24` and `sixBurningNumbers`. The module paragraph now counts 213 modules and names the n = 24 modules. The paragraph on profiles and shapes says that `acceptedShapes7` has 281 lists.
- Verification section:
  - a new paragraph for this lane, with the numbers of §13.6–§13.9;
  - the second lane's paragraph now says that its 119 modules were those of the PR and the first two lanes, since Section 2 now counts 213;
  - the second lane's probe description is put in the past tense where it no longer holds (`acceptedShapes7` had 265 entries, and the shape `(22)` was not accepted at that head);
  - a description of the fourth probe file.
- Section "Claims of pull request #296 not covered here": (b) is now proved in full. The bullet that reduced (b) to `RemainingLowerBound24` is removed. The k = 7 bullet now says that `Remaining7` concerns 4,410,270 profiles, none of them with a balanced-slice shape.
- Appendix A lists all 281 shapes, printed from `TernaryTokushige7Accepted.lean` (including the one-part shape `(22)` and the shapes with a part from 17 to 22).
- The bibliography entry for the PR names this lane's head.

The paper does not claim `Statement 7` in full, `Statement 8` or `Statement 9`. It states the profile counts 1,442,655 and 5,852,925 as a direct enumeration outside Lean.

**Build.** As in §12.14:

```
$ SOURCE_DATE_EPOCH=1796774400 tectonic --only-cached --keep-logs --outdir <scratch> paper.tex
```

- The run exited 0. A second run into a new directory produced a byte-identical PDF.
- stderr had 90 Fontconfig lines, which are normal on bakkie, notes, underfull-box warnings (17 in the final TeX pass) and one overfull-box warning (8.0 pt, the Scope paragraph) from an earlier TeX pass. `paper.log`, the log of the final pass, contains no overfull box, undefined reference, missing character or TeX error.
- `pdfinfo` reports 20 pages; the version of §12.14 had 18.
- `pdffonts` lists 24 fonts, all Type 1C, embedded and subset: Latin Modern and MSBM10. Four of them (`LMMathSymbols6`, `8` and `10` and `LMMathExtension10`) have no ToUnicode map.
- Every page was rendered with `pdftoppm` and inspected. Titles, tables, displayed formulas (including the joint distribution `J` of Section 8), the long Lean names in Table 1 and the shape lists of Appendix A lay out correctly. The inspection found one stale count on page 6 ("a literal list of 265 lists"), which was corrected to 281 before the build of the recording commit. After the review of §13.13 the changed pages (1, 3, 4, 6, 12, 13, 16, 18 and 19) were rendered again and inspected.
- SHA-256 of the committed `paper.pdf`, after the review of §13.13: `6f52aec27ff4f272dff0bb40824ce6d6ec90e5fd6263f6367f310899eb5a4f42`. The version of the recording commit `66eb078bf` had `48fe56254d7f941e4fd5ba465f6a5238437d648f94d08f46360901b4db58b0a4`; rebuilding its source reproduces that file byte for byte.

### 13.12 Files, commits and CI

Lean files that this lane added or changed after the merge (`git diff --name-only 68cfa271e 4359dccba -- 'lean/*.lean'`): 94 new modules and 22 changed ones. The merge `68cfa271e` changed only the import list and header comment of the umbrella `lean/Mathproofs/Combinatorics.lean` (§13.2). "Commit" is the last commit that touched the file. `lean/` is unchanged after `4359dccba`.

| File (under `lean/Mathproofs/`) | Commit | Lines | SHA-256 |
|---|---|---|---|
| `Combinatorics/TernaryProductBanks24A.lean` | `4359dccba` | 336 | `555d8d3893fc7ad1382247d7d764403e3ed1da4514b249e8fc29fb3c6f18f20c` |
| `Combinatorics/TernaryProductBanks24B.lean` | `4359dccba` | 61 | `d3d964dfd09f579c557f50b1c54bbac3011b7e2f789ecacc9c5ba86801ae4f93` |
| `Combinatorics/TernaryProductBanks24C.lean` | `040e79fba` | 41 | `9103f06c72b203b6a7aa5a194963956d32641b497ccd11487474a15ebc1eb21a` |
| `Combinatorics/TernaryProductBanks24D.lean` | `040e79fba` | 29 | `c7c0f89f9f8246e81ee9de113b0b31ff01bf70267a6df378e2633e02fa4b1ac8` |
| `Combinatorics/TernaryProductBanks24E.lean` | `040e79fba` | 31 | `6fcb14dab077edae6f0f47f0059becd591db443fdc9cfda9b9e7457e5a95a76d` |
| `Combinatorics/TernaryProductBanks24F.lean` | `040e79fba` | 33 | `c8d273d9cfbf3f365dbca90d2dd1384f97a99b8db946c09fb7e407c87f59f0fa` |
| `Combinatorics/TernaryProductBanks24G.lean` | `040e79fba` | 33 | `f33bd1d9eef999e9f6c55194c1f84a188a4c2eef105efe1ebc61d87f2d67003f` |
| `Combinatorics/TernaryProductBanks24H.lean` | `040e79fba` | 36 | `3c8f1ee66338c00c3184c7ec4661dd6e38fe45001ea94d31395a0a74ecd54e33` |
| `Combinatorics/TernaryProductBanks24I.lean` | `040e79fba` | 36 | `086a590339762d958d75190ecb1a5797376d845cfc16e8f9b7ba21294d8b04bf` |
| `Combinatorics/TernaryProductBanks24J.lean` | `040e79fba` | 38 | `e5947e17e52133333257af3cb9c27917a3e4b06508aa17c7c0b11d59cbd58502` |
| `Combinatorics/TernaryProductBanks24K.lean` | `040e79fba` | 40 | `f063d7e819507f4c043cb70272d30f6bbd47d947b0cbb886f63bcb41dd5cffcd` |
| `Combinatorics/TernaryProductBanks24L.lean` | `040e79fba` | 42 | `63f40e33594d972de32937de0d4f0690389e647fe8b3d9a73f9bc8027d7d10b9` |
| `Combinatorics/TernaryProductBurning.lean` | `4359dccba` | 59 | `015ddd9fd7cab7168d2df134391479662f1db6039e2cf22217071eef73e3578b` |
| `Combinatorics/TernaryProductCheck.lean` | `040e79fba` | 428 | `aab8a4a2b83727a1b0a8637a2de0db5157290723aeeeade966dfdcd91ce7535b` |
| `Combinatorics/TernaryProductHistogram.lean` | `040e79fba` | 484 | `7e24c96d3f00733c5a20ce1526a52e5759603939115d08ba11c1ff146524ec5e` |
| `Combinatorics/TernaryProductJointBanks24A.lean` | `4359dccba` | 6608 | `3928c4c835735c18dc9ce1fc0a0c34320adf832a5028b19e0e18cc6b18303342` |
| `Combinatorics/TernaryProductJointBanks24B.lean` | `4359dccba` | 5962 | `f89abacdb3b54367656729938ba09017d4cdbf91080a0c21446e528895053b26` |
| `Combinatorics/TernaryProductJointBanks24C.lean` | `4359dccba` | 7445 | `87eeebfec87e7c36d5c38c21005a1a83efbb1c3a35ee914061e33d671ddffbc8` |
| `Combinatorics/TernaryProductJointBanks24D.lean` | `4359dccba` | 5568 | `ac37f5cc7b4f7019b075b29c3a9ca5397fb5f7429312bdaeb53d0945edf76b03` |
| `Combinatorics/TernaryProductJointBanks24E.lean` | `4359dccba` | 6545 | `daff4b5d93a6b7f18a10bcd4a0aafa68b94b5172617e16f2b78c436b9a23132d` |
| `Combinatorics/TernaryProductJointBanks24F.lean` | `4359dccba` | 4231 | `317314120e8c54ed30561865100535ea56dd5a3ded213b534caeed5fdad1497a` |
| `Combinatorics/TernaryProductJointTables24.lean` | `4359dccba` | 150 | `3641bc34dd3d8dc3c7fee0de4bfb09dac7488fac2662685a956dc62dd7d39a0f` |
| `Combinatorics/TernaryProductMixed24.lean` | `4359dccba` | 64 | `bc39db357181b8b088ff581ef6c10bc3c8ee36271a700282a925b9a8dbe6bfb2` |
| `Combinatorics/TernaryProductMixed.lean` | `4359dccba` | 851 | `ebaf1a5c6bcf0b5c31b80dc05ca7a562874530dec44f5cdcdae2c34086dd3ad4` |
| `Combinatorics/TernaryProductMixedShapes24AA.lean` | `4359dccba` | 138 | `4ab79d5ea180a90314049df8dcc56cbe414c005f3fdcd374a1b9f34bd8e4480a` |
| `Combinatorics/TernaryProductMixedShapes24AB.lean` | `4359dccba` | 123 | `3bd94c6a4cff777f0752157707329f2395defa51a68df65dc99b44fd6b2694c6` |
| `Combinatorics/TernaryProductMixedShapes24AC.lean` | `4359dccba` | 102 | `2a1df1222ce74a38e5be7fd27f41b9743e3c01bc4529264aca72ddea4dd0ff26` |
| `Combinatorics/TernaryProductMixedShapes24A.lean` | `4359dccba` | 127 | `3df055d6bf881fa87d2f6c24415ff6899849f20eefed2a85e1edeee985608f53` |
| `Combinatorics/TernaryProductMixedShapes24B.lean` | `4359dccba` | 143 | `9284befeb067d645dece5a27248079fbc7482d2aa7f96554648ffe5200e74c66` |
| `Combinatorics/TernaryProductMixedShapes24C.lean` | `4359dccba` | 153 | `322a134e5e7557dd0eb8fb5d3c3593e8813eb357cf54cb2bcbeead0dd6730c3f` |
| `Combinatorics/TernaryProductMixedShapes24D.lean` | `4359dccba` | 210 | `9e7da92c96e6a4502876b4e550c04ed51df2e9034a1aa8a8adb9576fc92d25a4` |
| `Combinatorics/TernaryProductMixedShapes24E.lean` | `4359dccba` | 132 | `15fe9b2620defc5e57342de728dc29443934605dcada8b4a24fb2a08a8b9450f` |
| `Combinatorics/TernaryProductMixedShapes24F.lean` | `4359dccba` | 200 | `846ff1b16c61f8623a84b5a2db33f987ac48161085c009de34d09365d7199653` |
| `Combinatorics/TernaryProductMixedShapes24G.lean` | `4359dccba` | 158 | `fe80204ee32331e7bca65482bb622f8f58ba781f4d7ab0e300c5d47cf356dfc6` |
| `Combinatorics/TernaryProductMixedShapes24H.lean` | `4359dccba` | 199 | `29ef18dac91bd9f474e24572c0373000d6633312d2f700126843b360dd745eaf` |
| `Combinatorics/TernaryProductMixedShapes24I.lean` | `4359dccba` | 132 | `9367d36649ed86793e3db176df23df01fcf64d3f59de6c3c205aff66e414ca54` |
| `Combinatorics/TernaryProductMixedShapes24J.lean` | `4359dccba` | 232 | `39008f80ed709fa3191a57cf21cb2395ad536ff39b2b093ba890140b1964ad6e` |
| `Combinatorics/TernaryProductMixedShapes24K.lean` | `4359dccba` | 249 | `75735e5b08ad419af933107437f8f774b52ea3bda8793328375818d90078a8ea` |
| `Combinatorics/TernaryProductMixedShapes24L.lean` | `4359dccba` | 253 | `0dc475057fe0aa17c9e48771190452afd08fec132a45abc23a152f1480a57058` |
| `Combinatorics/TernaryProductMixedShapes24M.lean` | `4359dccba` | 202 | `18a23e5587d5598b005053ac962ca07f6a05758c5c6559d2ad47364d52fdd955` |
| `Combinatorics/TernaryProductMixedShapes24N.lean` | `4359dccba` | 298 | `97cefd9da8bec6d7404b3ca59aa1a450f13661a4144627c3b7e5e43645e7e646` |
| `Combinatorics/TernaryProductMixedShapes24O.lean` | `4359dccba` | 297 | `6093d136f86277a0a777d3a13ed7fd5d693dcb5a7685302a6bf569dcbc3afe64` |
| `Combinatorics/TernaryProductMixedShapes24P.lean` | `4359dccba` | 257 | `28b37eb68e23230c00e30893551cff3362eb9df0ae3726d9f1b3c2e552eebd13` |
| `Combinatorics/TernaryProductMixedShapes24Q.lean` | `4359dccba` | 121 | `d669dc5356fe713235f6b99b39ccdcc8af2d38f8cb2412b6d12111c80b411b3d` |
| `Combinatorics/TernaryProductMixedShapes24R.lean` | `4359dccba` | 257 | `54f9fc8360f0ba4b9e6e06a80c2605d12346f54f9507408ffbaabc478fbf7515` |
| `Combinatorics/TernaryProductMixedShapes24S.lean` | `4359dccba` | 154 | `cb18412f08322596d3214614166567507a2da5b6a04ecbdcc3d6cb7fb9f8fcd8` |
| `Combinatorics/TernaryProductMixedShapes24T.lean` | `4359dccba` | 219 | `9fe2b9ac2b4bacb86cc99625ef615e4ce217efc362d19b3f0fce225c962fc44e` |
| `Combinatorics/TernaryProductMixedShapes24U.lean` | `4359dccba` | 223 | `9b484708e3f47931e6a381defe4e48738f44c437552d8a44bd63111e54a62487` |
| `Combinatorics/TernaryProductMixedShapes24V.lean` | `4359dccba` | 204 | `e571512b63ad3b5ebb6473b1cb81cac7f8047f7f819b5a4811667c7d32e1594d` |
| `Combinatorics/TernaryProductMixedShapes24W.lean` | `4359dccba` | 182 | `c07fae95143cbf80b56b8359fb0362b620c9acf362dfe5f9f53de902aaeb5ad7` |
| `Combinatorics/TernaryProductMixedShapes24X.lean` | `4359dccba` | 214 | `23b827244ab449c8a85e8fbfd76af7bf425c2021ce4f9c2b66506a1c0b508c7b` |
| `Combinatorics/TernaryProductMixedShapes24Y.lean` | `4359dccba` | 231 | `1dd1814feb88416598c5b9c9aae6145447ac4445126b1cdbfff003d3fb29af96` |
| `Combinatorics/TernaryProductMixedShapes24Z.lean` | `4359dccba` | 168 | `3e40fa6ffe4ae2090a46b3bcd92df6f32a4449b12d95cb5d8c7288eaf4bd3a4f` |
| `Combinatorics/TernaryProductMixedTable24.lean` | `4359dccba` | 3452 | `1f9e3335cf2ccf3f409e4f25c406a377c45e31609bdd3ef0cdb76307305963a9` |
| `Combinatorics/TernaryProductRows21.lean` | `040e79fba` | 144 | `d752ea67c38fcb19909c60cb52b0caea4ce5a5e8d1df9cd6e68354ee8aa12d8b` |
| `Combinatorics/TernaryProductRows24A.lean` | `040e79fba` | 33 | `27a38ebf379c8a4c5b8cf9b99716d6a361c3a23fdc95eb562d67c1c7402ed67d` |
| `Combinatorics/TernaryProductRows24B.lean` | `040e79fba` | 30 | `09adbd88c953dc6ab57e453665fffb129e5f5825c31113ff77f0aae70d5de55d` |
| `Combinatorics/TernaryProductRows24C.lean` | `040e79fba` | 30 | `97bd7c9671614bcb8f3b6ccd4b83a37115a9e73414a2303ab7499e3743968d47` |
| `Combinatorics/TernaryProductRows24D.lean` | `040e79fba` | 33 | `2d605e3831b2cee67002cd671d8585230cad96163d815f435a9262c224dd52b4` |
| `Combinatorics/TernaryProductRows24E.lean` | `040e79fba` | 30 | `94defec5fa5ae660689f1112222618cb1416701ab29f8e80841675f93c441270` |
| `Combinatorics/TernaryProductRows24F.lean` | `040e79fba` | 33 | `27cce2e8a6ab72d8f89c254e81b2387d170e0b8222b718ccaaff675739e3757a` |
| `Combinatorics/TernaryProductRows24G.lean` | `040e79fba` | 30 | `a7b61e93ab58f50a3a8ec778934535bcc71ffd93450b305f728898c75e60a538` |
| `Combinatorics/TernaryProductRows24H.lean` | `040e79fba` | 30 | `4216cc7689c8b789bfc23972e368268f53cccb54beb8320d09506480aa103f10` |
| `Combinatorics/TernaryProductRows24I.lean` | `040e79fba` | 30 | `7c3975478429ea9a9295b2e49a6f00fcf9d4d21bef5342de46f01a9cc813ab54` |
| `Combinatorics/TernaryProductRows24J.lean` | `040e79fba` | 30 | `08d7777d59f630c8be5aa0cd1546ba3200d0a939166cae4e5e5c8b4b5507830c` |
| `Combinatorics/TernaryProductRows24K.lean` | `040e79fba` | 63 | `b7612d3deebf2f5d02b8d1ba63aae175b7ab60f5cd23eaf819ac58dc9699b32c` |
| `Combinatorics/TernaryProductRows24.lean` | `040e79fba` | 161 | `af8001b465af4175c2cd5b690e1392b0a2756214551909fc91401783ac2263ac` |
| `Combinatorics/TernaryProductShapes24A.lean` | `040e79fba` | 210 | `7e98bc9171b0d75349c0fb30b91a282777a5f6a6f57e754eab601e35dc32c318` |
| `Combinatorics/TernaryProductShapes24B.lean` | `040e79fba` | 116 | `52b6ca09de553c921559bf307929439244d0887c6d7ce3e225f3e40d2f607764` |
| `Combinatorics/TernaryProductShapes24C.lean` | `040e79fba` | 126 | `0c31fbc36cb5d57a9a8dbf9cdf118d2e8530c157970e88daf6c1b35738655c54` |
| `Combinatorics/TernaryProductShapes24D.lean` | `040e79fba` | 142 | `e964c2a91edbb1d18112e71289cbbba83045f84e05f502ff33de6eea14441768` |
| `Combinatorics/TernaryProductShapes24E.lean` | `040e79fba` | 147 | `c5a7b7dca04342e624303648cb98fb3d0127832f085819461fc16dc91066bf8a` |
| `Combinatorics/TernaryProductShapes24F.lean` | `040e79fba` | 86 | `26dbc47c95f677edc009cb35c9b4494414e626bf50c3828f848189b365001793` |
| `Combinatorics/TernaryProductShapes24G.lean` | `040e79fba` | 85 | `b3a6722f44613c40a8f3c0603be5c6851bf7af8f00cd7a6b2ab49f32e3f4c673` |
| `Combinatorics/TernaryProductShapes24H.lean` | `040e79fba` | 102 | `415f1e3ac30f1b6cec70001d78f9ca6b7ef8226a2f0ad2262f1321d4ecb9c7d3` |
| `Combinatorics/TernaryProductShapes24I.lean` | `040e79fba` | 75 | `261e8bd50441860e74dac9b0e8ada14c447969266456a6a4a797dbba6417f53a` |
| `Combinatorics/TernaryProductShapes24J.lean` | `040e79fba` | 75 | `4959e73d51e7a383c1cbf3a4ed9d21061e6e9daa617db3cab5f9924c9353909c` |
| `Combinatorics/TernaryProductShapes24K.lean` | `040e79fba` | 85 | `248aaef19e90920c155b81a3e6672242b08d3b33e05651c88660199e1428c525` |
| `Combinatorics/TernaryProductShapes24L.lean` | `040e79fba` | 90 | `b92148ae2a21ddcdbe9d2f92389bda81de202093bc876d68fe560c8fc4724f64` |
| `Combinatorics/TernaryProductShapes24M.lean` | `040e79fba` | 86 | `1d5671fff99d62ee53461370b44380bcbcb9fc2143861edf15a0e9d6dbec6d49` |
| `Combinatorics/TernaryProductShapes24N.lean` | `040e79fba` | 117 | `265feafa2069e2f990b5d82cd5845c03826c8fcb55f4c5cc7c52f666eb392b08` |
| `Combinatorics/TernaryProductShapes24O.lean` | `040e79fba` | 81 | `9781bfba5c33e438b9755481b93e37b2f00a919b5dbc21eb60e512d4d771e9eb` |
| `Combinatorics/TernaryProductShapes24P.lean` | `040e79fba` | 110 | `ab2647dc84313dadd34454e0c26efd48b6a8fa1b1d458a5a5f736d11c9b8da3f` |
| `Combinatorics/TernaryProductShapes24Q.lean` | `040e79fba` | 105 | `cddc51b0b89df2d0703dcf82dca36c71762716b6573c490cadb4057a1c8abc87` |
| `Combinatorics/TernaryProductShapes24R.lean` | `040e79fba` | 90 | `a498e8ba4438e43f33f364ee106f6911958bf788d2d7b310bf957c83b045a93a` |
| `Combinatorics/TernaryProductShapes24S.lean` | `040e79fba` | 111 | `5ee22ee04d362ecfcb3a1ec79ad3451e46e0a91d49b4c41b87427a98971fc7f8` |
| `Combinatorics/TernaryProductShapes24T.lean` | `040e79fba` | 121 | `caec83c538980c13eb7ffb6eb988670a15d78dc38ecc584b39ce5fd5e19a80e2` |
| `Combinatorics/TernaryProductShapes24U.lean` | `040e79fba` | 89 | `4e4acd43ea5c61d38c7de3a82979dfc2a56d425623ed2e7e2a13b3b9f6b0b1e3` |
| `Combinatorics/TernaryProductShapes24V.lean` | `040e79fba` | 123 | `3b861dc8a1ed9759341ced08cab7fde5793c1c413df9c3a7fc988c886be56155` |
| `Combinatorics/TernaryProductShapes24W.lean` | `040e79fba` | 35 | `67461283b05e1976a3a1e868607b87f2d605b76acae4d130f70fd5e740bdd5e7` |
| `Combinatorics/TernaryProductTable21.lean` | `040e79fba` | 811 | `9049838833a7f4a4bfa2dc44dbdfb1195b1c2709f22010a774bb480ea544a2b7` |
| `Combinatorics/TernaryProductTable24.lean` | `040e79fba` | 1461 | `fe59bd4acf116e6ff0f8a86fcd53c47c08953a6c077816275db3e8bdf8935f0b` |
| `Combinatorics/TernaryProfileBlocked.lean` | `040e79fba` | 390 | `07b772dbe1ed4ae8945b835d7a47ca773faab20a704212135d65c0c086980b17` |
| `Combinatorics/TernaryTokushige7Accepted.lean` | `10706d81f` | 315 | `76f3efef40702fdf690bf208712f515decf38aa760a13cec9eae56eaa9299674` |
| `Combinatorics/TernaryTokushige7BankChecksA.lean` | `10706d81f` | 257 | `0eab8b145703f69433b366d21cbb9bd3a9a91be41422f4451821e8dad2958856` |
| `Combinatorics/TernaryTokushige7BankChecksB.lean` | `10706d81f` | 58 | `cc30329af58de243d5586786fb9ef12f03dcdf2475e8fc4b8db9c0ca4d6aabe6` |
| `Combinatorics/TernaryTokushige7BankChecksC.lean` | `10706d81f` | 55 | `7939193ef76f566afadf7b4e9b17e67ca992acfe1fd02730dd4abc59f7321823` |
| `Combinatorics/TernaryTokushige7BankChecksD.lean` | `10706d81f` | 45 | `7a8f7f69cec2c512d7e4d38fdb2dcfd27d591dfe9c9ea9525100323e391996f9` |
| `Combinatorics/TernaryTokushige7BankChecksE.lean` | `10706d81f` | 48 | `d3c528f4b23ef71dc4fabbb9668125a72c763a16cafe23823efbfb4f63983064` |
| `Combinatorics/TernaryTokushige7BankChecksF.lean` | `10706d81f` | 42 | `b0e49e1798d0a4311c6877836fc717e47095bad2ced2a3335f476c30daeb124f` |
| `Combinatorics/TernaryTokushige7BankChecksG.lean` | `10706d81f` | 36 | `155337c6071b212f3cae710c5e63a33027b5b02756f15ebb95b7ebdd0731671e` |
| `Combinatorics/TernaryTokushige7BankChecksH.lean` | `10706d81f` | 38 | `97a9edc5c15c4689d06bd966b061f274c0ccd90bb2371cebecddddd41aa30f51` |
| `Combinatorics/TernaryTokushige7BankFacts.lean` | `10706d81f` | 115 | `68d5502f3f79ed1f5c1d956ea5b2c9310fbd63738de2c813365e631da16d4160` |
| `Combinatorics/TernaryTokushige7Banks.lean` | `10706d81f` | 107 | `5cf5d6ebe9808552b54d37509b5f264fb2e5906e3a3f7a263e50253f1df83cbc` |
| `Combinatorics/TernaryTokushige7Check.lean` | `10706d81f` | 419 | `6c5b2b9dd905893f0da5fbd15cf2074da6d00d56129dec6bb34db4105dc7b936` |
| `Combinatorics/TernaryTokushige7.lean` | `10706d81f` | 55 | `daab34887a3a303e1f7791da878886d83db71d762c20bbb337e1f4b3df6daccb` |
| `Combinatorics/TernaryTokushige7ShapesA.lean` | `10706d81f` | 647 | `0699d14b9df4d6d615a3139aece5f63da5e64be87726b97072e4577da8d7c816` |
| `Combinatorics/TernaryTokushige7ShapesB.lean` | `10706d81f` | 489 | `b3ee702ebae0d61cb0a5f02a5c840502ed21d395565152c40ace19b75373cf59` |
| `Combinatorics/TernaryTokushige7ShapesC.lean` | `10706d81f` | 394 | `cb687b0be02b2177328a1d78a59be06a803222def61ec5abfc394723eebf9e77` |
| `Combinatorics/TernaryTokushige7ShapesD.lean` | `10706d81f` | 287 | `d4d35a48f4cd252620ae6db9e050e8ce58e10d4d64d6654d51ea0166e373f3a4` |
| `Combinatorics/TernaryTokushige7ShapesE.lean` | `10706d81f` | 439 | `a015581c97551ed661b15e6dd677b79b248530857306322aeadcc03d170eea2a` |
| `Combinatorics/TernaryTokushige7ShapesF.lean` | `10706d81f` | 385 | `d1e4a5bd5b7e29444c82f9f2b6d236b81f75035f43178c689fcfe8c8db4d2933` |
| `Combinatorics/TernaryTokushige7ShapesG.lean` | `10706d81f` | 309 | `877044076a6d9d0d8310fe6aab1620d161bee91e027cbdfe597fee82f5db7916` |
| `Combinatorics/TernaryTokushige7ShapesH.lean` | `10706d81f` | 413 | `60ef17aca4cc5a002038fb3097f64c6c4c571c612468fc41b8232b155882e58c` |
| `Combinatorics/TernaryTokushige7ShapesI.lean` | `10706d81f` | 276 | `1cc740d068da2894b93721bea476195a8715754d4da0cd0209d009ca191a9ffd` |
| `Combinatorics/TernaryTokushige7ShapesJ.lean` | `10706d81f` | 379 | `7f458309afcd466c860921bab002951b704bd9297e92c3325072daf98b242822` |

Other files:
- `research/ternary-hamming-burning-12/tokushige7-lean/`: `README.md`, `generate_tokushige7.py` (commit `10706d81f`).
- `research/ternary-hamming-burning-12/product-histogram-lean/`: `README.md`, `generate_product.py` (commits `040e79fba` and `4359dccba`; the README again in the review commit).
- A second dated note appended to `research/ternary-hamming-burning-12/LEAN-VERIFICATION.md` (commit `4359dccba`).
- `preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf`, `CONTENTS.md` and this file (the recording commit `66eb078bf` and the review commit).

Commits on `peter/hamming-burning-12-ternary-20261204`:
- `68cfa271e`: merge of `origin/master` at `1847c25b3`.
- `10706d81f`: `Statement 7` for all 281 balanced shapes.
- `040e79fba`: b(H(24,3)) = 18 reduced to the 1,452 mixed profiles.
- `4359dccba`: b(H(24,3)) = 18 and `sixBurningNumbers`.
- `66eb078bf`: the recording commit: this section, the paper and `CONTENTS.md`.
- The review commit: the corrections of §13.13 to the paper, `CONTENTS.md`, the product-histogram README and this file. It changes no Lean file.

Before each push, `git fetch` and `git merge-base --is-ancestor origin/peter/hamming-burning-12-ternary-20261204 HEAD` confirmed a fast-forward. `origin/master` stayed at `1847c25b3` throughout.

**CI.** GitHub Actions `Lean Action CI` succeeded on every head this lane pushed before the review commit:

| Head | Event | Run | Time (UTC) | Conclusion |
|---|---|---|---|---|
| `68cfa271e` (merge) | `push` | 48593054713 | 16:27:56–16:36:21 | success |
| `68cfa271e` (merge) | `pull_request` | 48593049425 | 16:27:54–17:02:36 | success |
| `040e79fba` (with `10706d81f`) | `push` | 48607068933 | 17:40:41–18:30:19 | success |
| `040e79fba` (with `10706d81f`) | `pull_request` | 48607086750 | 17:40:45–18:45:29 | success |
| `4359dccba` | `push` | 48618574567 | 18:38:27–18:54:52 | success |
| `4359dccba` | `pull_request` | 48618589066 | 18:38:32–19:26:11 | success |
| `66eb078bf` (recording) | `push` | 48642181692 | 20:37:59–21:29:05 | success |
| `66eb078bf` (recording) | `pull_request` | 48642195370 | 20:38:03–21:52:03 | success |

The `push` run on `4359dccba` (log fetched with `gh run view 48618574567 --log`):
- It restored the cache of the `040e79fba` run (`Cache restored from key: lake-Linux-X64-…-040e79fba24be2305ba511bfe59c3a021f3f2e33`) and rebuilt 68 modules: the 42 that `4359dccba` changed, the 24 that depend on its changed banks (`TernaryProductShapes24A`–`W` and `TernaryProductRows24`), the umbrella and the root `Mathproofs`. The build step reports `Build completed successfully (18866 jobs)`.
- The slowest were `TernaryProductJointBanks24B` (140 s), `TernaryProductJointBanks24A` and `TernaryProductJointBanks24E` (124 s each), and `TernaryProductJointBanks24C` (119 s). `TernaryProductMixed24` took 25 s.
- The log contains `'TokushigeProblem.burningNumber_24' depends on axioms: [propext, Classical.choice, Quot.sound]` and the same line for `sixBurningNumbers`, `sixBurningNumbers_iff_remaining24`, `burningNumber_21`, `ProductMixed.blocked_of_mixedFit`, `ProductMixed.blocked_of_mixedCerts`, `ProductMixed.mixedUpTo_seg`, `ProductMixed.jointBankFor_of_checks` and `ProductMixed.mixedSound_of_banks`; `ProductMixed.blocked_of_mixedUpTo` uses `[propext]` only.

The `push` run on `66eb078bf` (log fetched with `gh run view 48642181692 --log`) found no cache: `Cache not found for input keys: lake-Linux-X64-…-66eb078bf2ac643083bb6e0b76ff40efc65db6af`. It therefore rebuilt every module of the repository from source, with Mathlib's `.olean` files fetched by `lake exe cache get`. The build step reports `Build completed successfully (18866 jobs)`. In this run `TernaryProductJointBanks24B` took 125 s and `TernaryProductMixed24` 31 s, and the log has the same standard axiom line for `TokushigeProblem.burningNumber_24`. The review commit changes no Lean file. Its own runs are not recorded here.

**Not done:** no merge, no un-draft and no PR comment. `lean/docs/` and `lean/formalization.yaml` are untouched, because cataloguing is left to the merge decision. `CONTENTS.md` has the entry that the brief asked for.

### 13.13 Review of the recording commit

After `66eb078bf`, the paper was checked against the Lean code in two more ways.

**Name check.** `Dump296.lean` (Appendix D) imports the umbrella from `OUT` and writes the name of every constant declared in a `Mathproofs.*` module. Private names are mapped to their user names, and internal names are skipped. Compiled with `lean --trust=0`, it gave `EXIT 0 SECONDS 89.5 PEAK_RSS_MIB 7129` and 11,454 names.
- A script extracts the `\lean{}` names from `paper.tex` and resolves each one as a full name or as a `.`-suffix of a full name. All 134 distinct names resolve.
- Only `budget3` matches two constants: `H12Packed.budget3` and `OneCenterBudget.budget3`. The paper cites it in the table of Section 9, where it means the second.
- The only dotted `\texttt{}` names that do not resolve are the axioms `Classical.choice` and `Quot.sound` and the option `exponentiation.threshold`.

**Independent review.** A read-only reviewer agent compared the parts of the paper that this lane added or changed with the Lean sources, the generators' outputs and `Probe296I.lean`. It was given the code, not this record. It found no misstated Lean theorem. It recomputed the counts of Sections 1.3, 2, 8 and 11 and found them correct, apart from the findings below. Each finding was checked against the sources before it was applied.
1. **Exact maxima.** Sections 8 and 11 said that Lean checks that the shape bounds (n = 24) and the β_i (k = 7) are exact maxima. Lean checks less:
   - `boundOK` (`TernaryPackedConvolution.lean`) and `boundW` (`TernaryPackedWindows.lean`) check only upper bounds;
   - `certOK` (`TernaryTokushige7Check.lean`) adds `3 * Σ β < mass`;
   - the generators make the bounds exact.

   The paper, the product-histogram README and §13.4 now say this.
2. **Import closure.** Section 2 said that two modules lie outside the import closure of the theorems. Only the umbrella imports `TernaryFourBallLimits`, so there are three.
3. **Module counts.** Section 2 counted the second lane's modules per commit (16, 44 and 19). Its module paragraph groups them differently:
   - `TernaryProfileBlocked`, added with Theorem 5, is listed under Theorem 4;
   - `TernaryBlockProduct`, added with Theorem 11, is listed under Theorem 5.

   The counts now follow the paragraph: 17, 44 and 18.
4. **Profile count.** The abstract gave the count 1,442,655 without saying that it is made outside Lean. Section 1.3 and the Scope paragraph do say so.
5. **Six burning numbers.** The abstract and Section 8 called the burning numbers of `sixBurningNumbers` the six that the PR claims; the PR claims eight. The paper, `CONTENTS.md` and §13.11 now call them the six for which the PR gives only computer-assisted certificates.
6. **Banks and segments.** Section 8 is corrected in two places:
   - the 47 banks serve the 385 shapes as well as the mixed shapes;
   - the last certificate segment has 252 profiles, so the paper now says "at most 300".
7. **Balanced-slice test.** Section 13 said that no shape of `Remaining7` passes the PR's balanced-slice test. The PR's checker verifies only the 281 listed shapes (`GOOD-SHAPES-REPLAY.log`), and `GOOD-PROFILES.md` says that the other profiles "are not decided by this certificate". The paper, the verdict and §13.10 now say that none of these shapes is among the 281 that the certificate lists.
8. **Probe lengths.** The fourth probe file claimed that `Remaining7` is not vacuous, but it left the lengths of `uGap` to construction. `probe_gap_lengths` now checks them (§13.9, Appendix D).
9. **Abstract, n = 21 and 24.** The abstract said that n = 21 and n = 24 are proved by a union bound over a structured set of words. It left out the volume test (6,213 and 4,681 profiles) and, for n = 21, the separate test (421 profiles).
   - The reviewer proposed "most profiles". That is false for n = 21, where the product test settles 6,016 of the 12,650 profiles.
   - The abstract now names the volume count and the worst-centre reduction.

**Found while applying the findings.**
- The probes check that each accepted shape is a nondecreasing list (`p.1 ≤ p.2`). "Increasing" became "nondecreasing" in the paper (Theorem 11, both probe descriptions, Appendix A) and in §13.9.
- Two notes on §12, which is kept as written:
  - the table of §12.11 uses "increasing" in the same sense;
  - the second lane's `probe_remaining_nonempty` also left the lengths (of `List.replicate 22 .a`) to construction.
- §13.11 described the stderr of the paper build without its overfull-box warning from an earlier TeX pass. The build of `66eb078bf` prints the same warning.
- The first new wording of finding 2 put three long module names in a row, and the line ran 25.9 pt into the margin. It was rephrased.

**Rebuild.** The paper was rebuilt as in §13.11, and a second build was byte-identical. The final TeX pass has no overfull box, 17 underfull boxes and no undefined reference. The PDF has 20 pages and the same 24 fonts.

## 14. Resumed third formalization lane (math-formalize3r-296, 2026-12-10)

### 14.1 Brief and outcome

The brief (`/tmp/brief-math-formalize3r-296.md`, 2026-12-10 around 18:26 PST) resumed the lane of §13 after bakkie rebooted at about 14:12 PST; the session math-formalize3-296 had died with it. The worktree was clean at `7b0ff3fcd`, the head of §13.13. The tasks, in order:
1. Confirm the worktree is clean at `7b0ff3fcd`, merge current master if it has moved (union-resolve, no statement weakened), push, and confirm CI green.
2. The largest faithful increment, in the priority of §13:
   - (a) the remaining `Statement 7` shapes;
   - (b) `RemainingLowerBound24`, if still open;
   - (c) `Statement 8` / `Statement 9`.
   No statement may be weakened, and any remaining gap is to be restated as a strictly smaller explicit hypothesis.
3. The preprint claims exactly what Lean proves, and `CONTENTS.md` has an entry.

The verdict is **PARTIAL**. The headline is not proved: `Statement 7` in full, `Statement 8` and `Statement 9` remain open.

| Task | Item | Status |
|---|---|---|
| 1 | merge master `07cd3e281` | **done**: commit `898005439`. CI green: push run 48698197287, PR run 48698192578 (§14.2) |
| 2a | the rest of `Statement 7` | **done in part**: `Statement 7 ↔ Residual7`, an explicit list of 2,444 profiles, and `Statement 7` for every centre list unless a symmetric image of its profile is in that list (§14.3) |
| 2b | `RemainingLowerBound24` | already proved in §13 (`TokushigeProblem.remainingLowerBound24`); nothing left to do |
| 2c | `Statement 8`, `Statement 9` | **not done**. The refactor that §13.10 recommends first is still needed |
| 3 | paper and `CONTENTS.md` | **done** (§14.10) |

New theorems:
- `Tokushige7.statement7_of_not_residual`: for `u : Fin 22 → Word` with every `(u j).length = 22`, if for all `d₁ d₂ : Digit` and `s : Bool` the list `(List.finRange 9).map (fun t => profile (u 0) (u 1) (u 2) (transType (negDigit d₁) (negDigit d₂) (if s then negType t else t)))` is not in `residual7`, then `∃ w, w.length = 22 ∧ ∀ j, g3 22 (u j) w < 3 * (j.val + 1)`.
- `Tokushige7.statement7_iff_residual : Statement 7 ↔ Residual7`. `Residual7` is `Statement 7` for the centre lists whose profile, as the list `[n₀, …, n₈]`, is in `Tokushige7Walk.residual7` (2,444 entries).
- On the way: `Tokushige7.statement7_iff_uncertified : Statement 7 ↔ Uncertified7`, `Tokushige7.statement7_certified`, `Tokushige7.statement7_blocks` and `Tokushige7.statement7_of_blocks` (coalesced blocks); `TokushigeSymmetry.exists_normal_form` (symmetries); `TokushigeBlockCheck.bands_sound` and `Tokushige7Walk.good_of_normalForm` (the kernel walk); `Tokushige7Walk.allPrefixGood` (the walk itself).

Nothing was removed. `statement7_accepted`, `statement7_iff_remaining` and `Remaining7` are unchanged, so §12 and §13 still resolve.

### 14.2 Merge of master (commit `898005439`)

- `origin/master` had moved from `1847c25b3` to `07cd3e281` (merge of PR #293). `git merge origin/master` at `7b0ff3fcd` gave `898005439`.
- The merge only adds files: 538 files with 43,400 insertions and no deletions relative to `7b0ff3fcd` (`VERIFY-293.md`, `lean/Main.lean`, the `lean/MathProofs/Erdos86/` library and research files). It touches no file of this branch, so no Lean statement changed and nothing needed resolving. `lean/Mathproofs/Combinatorics.lean`, `lean/Mathproofs.lean` and `lean/lakefile.lean` are identical in `7b0ff3fcd` and `898005439`.
- The push was a fast-forward from `7b0ff3fcd`. CI passed on `898005439`: push run 48698197287 and PR run 48698192578, both `success`.
- The merge-base with master is now `07cd3e281`, and `origin/master` was still there when this section was written.

### 14.3 How `Statement 7` is reduced to 2,444 profiles

The argument has three steps. The research README (`research/ternary-hamming-burning-12/tokushige7-lean/README.md`, section "Coalesced blocks, symmetry and the residual profiles") and Section 12 of the paper give the details.

1. **Coalescing** (`TernaryTokushigeBlocks`; `statement7_of_blocks` in `TernaryTokushige7Check`). A labelling `β : Fin 9 → Fin 9` merges types into blocks. The product set prescribes balanced symbol counts on each block (`balVec p φ`), and the later centres see only the block sizes, so an accepted certificate of the block shape applies unchanged (`cert_sound` is reused as it is). On a merged block the agreements with the first three centres are bounded by `Σ_c (h_c + m_c − p)` and `Σ_c min(h_c, m_c)` (`agree_bounds`). `FirstBands 7 n β m` requires the summed bounds to lie in `[7 − j, 8 + j]` for `j = 0, 1, 2` and every shift. A profile is **certified** (`Certified7`) if its shape is accepted or some coalescing with an accepted block shape passes `FirstBands`.
2. **Symmetry** (`TernaryTokushigeSymmetry`). Translating `u₁` or `u₂` by a constant, or negating every centre, permutes the nine types and keeps solvability. Every profile has an image in normal form (`NormalForm`: `n₀` is a largest count, and `(n₁, n₃, n₄, n₅) ≥ (n₂, n₆, n₈, n₇)` lexicographically). `statement7_iff_uncertified` combines the two steps: `Statement 7` is equivalent to `Uncertified7`, the statement for the centre lists whose profile is in normal form and not certified.
3. **The walk** (`TernaryTokushigeBlockCheck`, `TernaryTokushige7Walk` and generated data). The kernel enumerates the normal-form profiles of sum 22, by prefix `(n₀, n₁, n₂)` (`enumPre`, 447 prefixes) and nested loops over `n₃, …, n₇`, and reads one code per profile: an accepted shape (looked up in a tree of `acceptedShapes7`), a coalescing (labels base 9, merged labels as a bit mask, phases base 3, checked by `bands`), or `0` for a member of `residual7`. `bands_sound` identifies the packed evaluator with `FirstBands`; `good_of_normalForm` turns a passing walk over `enumPre` into "every normal-form profile is certified or in `residual7`".

`statement7_iff_residual` follows from steps 1–3. `statement7_of_not_residual` normalizes the given profile and applies the walk; the normalized profile is not residual by hypothesis, so it is certified.

**The codes.** `nfcert.cpp` (committed in `research/ternary-hamming-burning-12/tokushige7-lean/`) walks the normal-form profiles in the kernel walk's order. For each it tries the profile's own shape, then every partition of the occupied types into blocks and every phase per block, and keeps the passing certificate with the fewest columns in merged blocks:

| Normal-form profiles of sum 22 | Count |
|---|---|
| accepted shape | 92,485 |
| coalescing | 284,630 |
| no certificate found (`residual7`) | 2,444 |
| total | 379,559 |

Lean checks every code it is given and nothing else. It does not check that the search was exhaustive, so the search's correctness affects only how long `residual7` is, not the truth of the theorems.

**Facts about `residual7`.**
- Kernel-checked by `Probe296J.lean` (§14.8): 2,444 distinct entries, each a list of 9 counts with sum 22, each in normal form. Their shapes are exactly 62 distinct shapes (those of Appendix B of the paper), each with 6 to 9 parts, and none of them is accepted. So every centre list of `Residual7` is one of `Remaining7`, and `Residual7` restricts `Statement 7` to 2,444 of the 4,410,270 profiles of `Remaining7`.
- Direct counts outside Lean (Python over the generated Lean file): the number of entries of each shape (Appendix B of the paper). Under the 18 symmetries the entries form 1,938 orbits, which contain 34,326 of the 5,852,925 profiles; every normal-form member of these orbits is itself in `residual7`. By `statement7_of_not_residual`, `Statement 7` holds for every centre list whose profile lies outside these 34,326.

**Generated modules** (`generate_tokushige7_walk.py`, from `accepted_order.txt` and the program output `nfcerts.tsv`):

| Module | Contents |
|---|---|
| `TernaryTokushige7WalkData` | two balanced search trees (`ST`): `shapeT`, the accepted shapes by index (`shapeT_vals : ∀ v ∈ shapeT.vals, v ∈ acceptedShapes7`, by `decide +kernel`), and `residualT`, the residual profiles by `key9` (the profile in base 32, `n₀` the most significant digit); `residual7 := residualT.vals`, in lexicographic order (`residual7_length`). Each tree is cut into literals of at most 255 entries: `shapeT_0`, `shapeT_1` and `residualT_0`–`residualT_15`, under skeletons of 1 and 15 nodes |
| `TernaryTokushige7Segs01`–`33` | per prefix the codes, `segR … = some []` by `decide +kernel` for each range of `n₃`, and `PrefixGood residual7 n₀ n₁ n₂` |
| `TernaryTokushige7SegsAll` | `enumPre_eq` (the 33 prefix lists, in order, by `decide +kernel`) and `allPrefixGood : AllPre residual7 enumPre` |

There are 561 kernel evaluations of the walk. A range of `n₃` holds at most 2,000 profiles unless one value of `n₃` has more; the largest holds 2,030.

**Reproducibility.**
- `nfcert.cpp` was run twice: once as the development binary, once compiled from the committed source (`g++ -O2`, 6 min 9 s). The two `nfcerts.tsv` (379,559 lines, 18 MB, not committed) are byte-identical (SHA-256 prefix `a9a1446a24adec2a`).
- `generate_tokushige7_walk.py order` and `lean`, run in a scratch copy from the committed source and the second `nfcerts.tsv`, rewrite `accepted_order.txt` and all 35 generated modules byte for byte. The Kimi resume independently compared those 36 regenerated files with the worktree: `GENERATOR_REPRO_COMPARE files=36 different=0`.
- The Kimi resume also recomputed the symmetry count directly from the committed tree data: `RESIDUAL_ORBITS residual=2444 orbits=1938 union=34326 normal_in_union=2444 normal_subset=True total_profiles=5852925`.
- `python3 -I count_profiles.py <TernaryTokushige7Accepted.lean> <GOOD-BALANCED-SHAPES.tsv>` exited 0 and printed `profiles 5852925 covered by accepted 1442655 covered by tsv 1442655 uncovered 4410270`; it also confirmed 281 shapes in both lists and `accepted subset of tsv True`.
- The four paragraphs of the paper's Appendix B match the table generated from the committed tree data verbatim: `APPENDIX_B_COMPARE paragraphs=4 verbatim=True`.
- A direct audit of the retained `nfcerts.tsv` confirmed its full SHA-256 `a9a1446a24adec2ae38346b29937e24c5b17b7c30473947486eef4744670bca2`, 379,559 lines, and printed `NFCERT_AUDIT profiles=379559 unique=379559 lex_sorted=True identity=92485 coalesced=284630 residual=2444 residual_matches_tree=True normal_forms=True`.
- An independent exhaustive enumeration of all compositions of 22 into nine counts gave `NORMAL_FORM_CENSUS total=5852925 normal=379559 search=379559 exact_match=True`, so the search file contains exactly the profiles satisfying the normal-form predicate.

**Development notes.**
- A first cut of the walk into evaluations of up to 3,000 profiles peaked at 3,983 MiB (`TernaryTokushige7Segs02`). The cut of 2,000 keeps the peaks of §14.5.
- The first version of the walk scanned the list `residual7` linearly for each residual profile (`memL`). The kernel's reduction of the scan nests one level deeper per entry. In the first chain build the eight evaluations of `TernaryTokushige7Segs06` that contain residual profiles failed with `(kernel) deep recursion detected`; their residual profiles lie at positions 1,562–1,895 of the list. Every earlier evaluation passed, with residual profiles at positions 1–1,561, and so did the ninth evaluation of `TernaryTokushige7Segs06`, which has none. The build stops at the first failing module, so the later modules were not run. The residual profiles are now stored in a balanced search tree keyed by `key9`, the same tree type (`ST`) as the accepted shapes, and `resOK` looks a profile up in at most 12 nodes. The code format is unchanged, and the 33 walk modules changed only in the tree passed to `segR`.
- The elaborator limits nesting too. A single list literal of the 2,444 residual profiles exceeded its maximum recursion depth, and so did the first literal of `residualT`, a tree 12 levels deep (`maximum recursion depth has been reached` at the definition; the 9-level `shapeT` had elaborated). The generator now cuts every tree into literals of at most 255 entries, 8 levels deep, under a skeleton that names them; a lookup still visits at most 12 nodes.
- The elaborator could not unify the counts of `segGood_join` with `min (22 − n₀ − n₁ − n₂) n₀ + 1`, so the generator passes them explicitly (`segGood_join (a := …) (b := …)`).

**Refactors.** Under the repository's clean-architecture rule the new argument reuses the existing machinery instead of copying it:
- `TernaryTokushigeProduct`: the counting over the nine types is generalized to columns with arbitrary labels (`distCols`, `count_ge_cols`, `count_inS_cols`, `count_bad_cols`, `exists_good_word_of`, `first_three_hist`). `count_ge`, `count_bad` and `exists_good_word` are re-derived from them with unchanged statements; no declaration of the module was removed or restated (a signature comparison against `7b0ff3fcd` found 51 unchanged and 6 added).
- `TernaryTokushige7Check`: imports `TernaryTokushigeBlocks` instead of `TernaryTokushigeProduct` and adds `balVec_mem` and `statement7_of_blocks` beside `statement7_of_certs`; its 37 declarations at `7b0ff3fcd` are unchanged. The balanced block counts `bal` and `balVec` live in `TernaryTokushigeBlocks`, beside `FirstBands`, which uses them.
- The kernel-evaluable forms are separate from the definitions they evaluate: `TernaryTokushigeBlockCheck` (packed `Nat`/`Bool`-recursor evaluator, proved equal to the definitions of `TernaryTokushigeBlocks`) and `TernaryTokushige7Walk` (the walk and its soundness, independent of the data). The data modules are generated.

### 14.4 Definitions and statements as printed by Lean

`Probe296J.lean` (Appendix E) imports `TernaryTokushige7Residual`. Its `#print` output for the definitions behind the new statements is:

```
def TokushigeProblem.Statement : Nat → Prop :=
fun k =>
  ∀ (u : Fin (3 * k + 1) → List Digit),
    (∀ (j : Fin (3 * k + 1)), (u j).length = 3 * k + 1) →
      ∃ w, w.length = 3 * k + 1 ∧ ∀ (j : Fin (3 * k + 1)), g3 (3 * k + 1) (u j) w < 3 * (↑j + 1)
def Tokushige7.Residual7 : Prop :=
∀ (u : Fin 22 → Word),
  (∀ (j : Fin 22), List.length (u j) = 22) →
    List.map (profile (u 0) (u 1) (u 2)) (List.finRange 9) ∈ residual7 →
      ∃ w, List.length w = 22 ∧ ∀ (j : Fin 22), g3 22 (u j) w < 3 * (↑j + 1)
def Tokushige7.Uncertified7 : Prop :=
∀ (u : Fin 22 → Word),
  (∀ (j : Fin 22), List.length (u j) = 22) →
    NormalForm (profile (u 0) (u 1) (u 2)) →
      ¬Certified7 (profile (u 0) (u 1) (u 2)) → ∃ w, List.length w = 22 ∧ ∀ (j : Fin 22), g3 22 (u j) w < 3 * (↑j + 1)
def Tokushige7.Certified7 : (Fin 9 → Nat) → Prop :=
fun n =>
  shapeOf n ∈ acceptedShapes7 ∨
    ∃ β φ, shapeOf (blockSize n β) ∈ acceptedShapes7 ∧ FirstBands 7 n β fun b => balVec (blockSize n β b) (φ b)
def TokushigeSymmetry.NormalForm : (Fin 9 → Nat) → Prop :=
fun n => (∀ (t : Fin 9), n t ≤ n 0) ∧ Lex4 (n 1) (n 3) (n 4) (n 5) (n 2) (n 6) (n 8) (n 7)
def TokushigeSymmetry.Lex4 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ => b₁ < a₁ ∨ b₁ = a₁ ∧ (b₂ < a₂ ∨ b₂ = a₂ ∧ (b₃ < a₃ ∨ b₃ = a₃ ∧ b₄ ≤ a₄))
def TokushigeBlocks.FirstBands : Nat → (Fin 9 → Nat) → (Fin 9 → Fin 9) → (Fin 9 → ColorCounts) → Prop :=
fun k n β m =>
  ∀ (j : Nat),
    j < 3 →
      ∀ (d : Digit),
        k + 1 ≤ (sum9 fun b => lo3 (blockHist n β (shiftLetter j d) b) (m b) (blockSize n β b)) + (j + 1) ∧
          (sum9 fun b => hi3 (blockHist n β (shiftLetter j d) b) (m b)) ≤ k + (j + 1)
def Tokushige7Walk.residual7 : List (List Nat) :=
residualT.vals
```

In particular, `residual7` prints as `residualT.vals`, not as a separate literal list. The probe's `probe_residual_def` restates `Residual7` by `Iff.rfl`, and `probe_residual_iff` restates the library's `Statement 7 ↔ Residual7` directly.

### 14.5 Fresh build at `f4386d558`

**Isolation.**
- Same method and driver as §13.6: `build.py`, with target `@changed:07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, the merge-base after §14.2.
- The build began at `f4386d558` with a new empty `OUT=/tmp/fh-math-run-vwscnw_a/claude-1000/-home-derekblair-projects-math/233e7ef0-8644-43cb-8a4d-9373f6b2c619/scratchpad/fresh14/out`. The Lean tree is identical at the WIP snapshot and after it (`git diff --quiet f4386d558..HEAD -- lean/` exits 0).
- Targets: the 254 modules of the PR and four formalization lanes, plus the umbrella. The umbrella also imports the seven pre-existing modules from master, so the closure has 262 compilations.
- The initial run compiled 202 modules, all with exit 0, before the Claude lane stopped. The Kimi resume used the same output directory and `--incremental` to compile the remaining 60 modules. Every one of the 262 modules therefore has a fresh source compilation in this initially empty output directory; the resumed run did not reuse another build's `.olean` files.
- Each compilation used `lean --trust=0`, `MemoryMax=24G`, `MemorySwapMax=0` and `timeout 5400`, one at a time under the shared build lock.

**Commands.** As in §13.6:

```
$ python3 -I build.py <REPO> <OUT> <LOGS> @changed:07cd3e281292b9e13387a5982d4298a4bdfb8d5c
$ python3 -I build.py <REPO> <OUT> <LOGS> --incremental @changed:07cd3e281292b9e13387a5982d4298a4bdfb8d5c
```

**Result.** The resumed driver printed `ALL_OK 60 modules in 1722.3s (262 in closure)` and exited 0. A separate audit found all 262 `.olean` files and an `EXIT 0` line in every one of the 262 logs: `BUILD_AUDIT modules=262 exit0=262 oleans=262 seconds=4606.2 warnings=201 peak_mib=7191`. The 4,606.2 seconds are the sum of the per-module times in the two runs; the interruption's wall time is not included.
- The 43 modules of this lane took 888.4 s with 0 warnings. Their largest peak RSS was 3,053 MiB, for `TernaryTokushige7Segs05`.
- The other 219 modules took 3,717.8 s. Their 201 warnings are unchanged from §13.6: 68 in PR modules and 133 in the pre-existing `Girth5Floor3v`.
- The largest peak overall was 7,191 MiB, for the pre-existing Mathlib-importing `Girth5Floor3v`.

The `leanchecker` columns are filled for the 43 modules replayed in §14.8.

| # | Module | origin | lean exit | compile s | peak MiB | warnings | leanchecker exit | replay s |
|---|---|---|---|---|---|---|---|---|
| 1 | Girth5Floor3v | pre-existing dep | 0 | 62.0 | 7191 | 133 | — | — |
| 2 | Girth5Extremal | pre-existing dep | 0 | 2.0 | 6803 | 0 | — | — |
| 3 | Girth5Floor3vRegression | pre-existing dep | 0 | 2.0 | 6784 | 0 | — | — |
| 4 | SidonSat184 | pre-existing dep | 0 | 15.1 | 5747 | 0 | — | — |
| 5 | SidonSat184Census | pre-existing dep | 0 | 14.6 | 3799 | 0 | — | — |
| 6 | ErdosGyarfasNearGirth | pre-existing dep | 0 | 2.5 | 6847 | 0 | — | — |
| 7 | ErdosGyarfasFiniteTurns | pre-existing dep | 0 | 0.6 | 1598 | 0 | — | — |
| 8 | HammingBurningNumerical | PR | 0 | 7.9 | 2437 | 0 | — | — |
| 9 | HammingBurningCoverMass | PR | 0 | 13.0 | 1707 | 6 | — | — |
| 10 | HammingBurningAnchors | PR | 0 | 45.6 | 4066 | 0 | — | — |
| 11 | HammingBurningCaseReduction | PR | 0 | 1.2 | 1642 | 5 | — | — |
| 12 | HammingBurningCertificates | PR | 0 | 2.8 | 1740 | 19 | — | — |
| 13 | HammingBurningExact12 | PR | 0 | 2.5 | 1643 | 3 | — | — |
| 14 | HammingBurningExact25 | PR | 0 | 0.9 | 1640 | 0 | — | — |
| 15 | TernaryBandDisjoint | PR | 0 | 0.6 | 776 | 0 | — | — |
| 16 | TernaryBandMarginals | PR | 0 | 0.4 | 784 | 0 | — | — |
| 17 | TernaryCartesianBudget | PR | 0 | 0.5 | 1611 | 0 | — | — |
| 18 | TernaryInitialBands | PR | 0 | 35.9 | 2451 | 3 | — | — |
| 19 | TernaryPairConvolution | PR | 0 | 0.5 | 1604 | 2 | — | — |
| 20 | TernaryPairConvolutionCover | PR | 0 | 0.5 | 1577 | 0 | — | — |
| 21 | TernaryContingency | PR | 0 | 0.8 | 1633 | 8 | — | — |
| 22 | FullSignatureResidual | PR | 0 | 0.6 | 1620 | 5 | — | — |
| 23 | TernaryMultinomial | PR | 0 | 0.7 | 1616 | 6 | — | — |
| 24 | TernaryContingencyNumeric | PR | 0 | 0.5 | 1603 | 0 | — | — |
| 25 | TernaryForcedRows | PR | 0 | 0.6 | 1605 | 4 | — | — |
| 26 | TernaryOneCenterBudget | PR | 0 | 0.7 | 1605 | 2 | — | — |
| 27 | TernarySmallResidual | PR | 0 | 4.4 | 2521 | 2 | — | — |
| 28 | TernarySmallResidual4 | PR | 0 | 21.5 | 4009 | 3 | — | — |
| 29 | TernarySmallResidual5 | PR | 0 | 26.4 | 2377 | 0 | — | — |
| 30 | FullSignatureResidualAdapter | PR | 0 | 0.5 | 1588 | 0 | — | — |
| 31 | FullSignatureResidualBounded | PR | 0 | 0.5 | 1595 | 0 | — | — |
| 32 | TernaryColumnGrouping | PR | 0 | 0.6 | 1595 | 0 | — | — |
| 33 | TernaryTokushigeProblem | math-formalize-296 | 0 | 0.8 | 1637 | 0 | — | — |
| 34 | TernaryPackedBox | math-formalize-296 | 0 | 0.7 | 1633 | 0 | — | — |
| 35 | TernaryFourBallReduction | math-formalize-296, changed by math-formalize2-296 | 0 | 4.3 | 2233 | 0 | — | — |
| 36 | TernaryFourBallCheck | math-formalize-296 | 0 | 0.6 | 1616 | 0 | — | — |
| 37 | TernaryFourBallRows20A | math-formalize-296 | 0 | 29.0 | 2626 | 0 | — | — |
| 38 | TernaryFourBallRows20B | math-formalize-296 | 0 | 23.5 | 2524 | 0 | — | — |
| 39 | TernaryFourBallRows20 | math-formalize-296 | 0 | 1.0 | 1764 | 0 | — | — |
| 40 | TernaryFourBallRows23A | math-formalize-296 | 0 | 42.4 | 2825 | 0 | — | — |
| 41 | TernaryFourBallRows23B | math-formalize-296 | 0 | 35.0 | 2660 | 0 | — | — |
| 42 | TernaryFourBallRows23C | math-formalize-296 | 0 | 50.5 | 2991 | 0 | — | — |
| 43 | TernaryFourBallRows23D | math-formalize-296 | 0 | 44.9 | 2825 | 0 | — | — |
| 44 | TernaryFourBallRows23E | math-formalize-296 | 0 | 34.3 | 2395 | 0 | — | — |
| 45 | TernaryFourBallRows23 | math-formalize-296 | 0 | 1.3 | 1870 | 0 | — | — |
| 46 | TernaryFourBallLimits | math-formalize-296 | 0 | 2.4 | 1877 | 0 | — | — |
| 47 | TernaryFourBallBurning | math-formalize-296 | 0 | 0.5 | 1594 | 0 | — | — |
| 48 | TernaryTwoCentreReduction | math-formalize2-296 | 0 | 1.7 | 1656 | 0 | — | — |
| 49 | TernaryProfileBlocked | math-formalize2-296, changed by math-formalize3-296 | 0 | 0.8 | 1645 | 0 | — | — |
| 50 | TernaryTwoCentreCheck | math-formalize2-296 | 0 | 0.7 | 1630 | 0 | — | — |
| 51 | TernaryTwoCentreRows15A | math-formalize2-296 | 0 | 12.7 | 2528 | 0 | — | — |
| 52 | TernaryTwoCentreRows15 | math-formalize2-296 | 0 | 0.9 | 1665 | 0 | — | — |
| 53 | TernaryTwoCentreRows18A | math-formalize2-296 | 0 | 14.9 | 2629 | 0 | — | — |
| 54 | TernaryTwoCentreRows18B | math-formalize2-296 | 0 | 12.8 | 2586 | 0 | — | — |
| 55 | TernaryTwoCentreRows18C | math-formalize2-296 | 0 | 16.8 | 2545 | 0 | — | — |
| 56 | TernaryTwoCentreRows18D | math-formalize2-296 | 0 | 14.3 | 2440 | 0 | — | — |
| 57 | TernaryTwoCentreRows18E | math-formalize2-296 | 0 | 11.9 | 2471 | 0 | — | — |
| 58 | TernaryTwoCentreRows18F | math-formalize2-296 | 0 | 15.7 | 2909 | 0 | — | — |
| 59 | TernaryTwoCentreRows18G | math-formalize2-296 | 0 | 12.0 | 2510 | 0 | — | — |
| 60 | TernaryTwoCentreRows18H | math-formalize2-296 | 0 | 14.3 | 2565 | 0 | — | — |
| 61 | TernaryTwoCentreRows18I | math-formalize2-296 | 0 | 17.6 | 2756 | 0 | — | — |
| 62 | TernaryTwoCentreRows18J | math-formalize2-296 | 0 | 8.2 | 2365 | 0 | — | — |
| 63 | TernaryTwoCentreRows18 | math-formalize2-296 | 0 | 1.3 | 1709 | 0 | — | — |
| 64 | TernaryTwoCentreBurning | math-formalize2-296 | 0 | 0.5 | 1594 | 0 | — | — |
| 65 | TernaryPackedConvolution | math-formalize2-296 | 0 | 0.8 | 1636 | 0 | — | — |
| 66 | TernaryBlockDistribution | math-formalize2-296 | 0 | 1.0 | 1649 | 0 | — | — |
| 67 | TernaryBlockProduct | math-formalize2-296 | 0 | 0.9 | 1646 | 0 | — | — |
| 68 | TernaryProductHistogram | math-formalize2-296, changed by math-formalize3-296 | 0 | 1.0 | 1690 | 0 | — | — |
| 69 | TernaryProductCheck | math-formalize2-296, changed by math-formalize3-296 | 0 | 0.8 | 1653 | 0 | — | — |
| 70 | TernaryProductTable21 | math-formalize2-296, changed by math-formalize3-296 | 0 | 1.4 | 1698 | 0 | — | — |
| 71 | TernaryProductBanks21A | math-formalize2-296 | 0 | 34.1 | 3003 | 0 | — | — |
| 72 | TernaryProductBanks21B | math-formalize2-296 | 0 | 27.7 | 2886 | 0 | — | — |
| 73 | TernaryProductBanks21D | math-formalize2-296 | 0 | 14.9 | 2650 | 0 | — | — |
| 74 | TernaryProductBanks21E | math-formalize2-296 | 0 | 19.4 | 2766 | 0 | — | — |
| 75 | TernaryProductShapes21A | math-formalize2-296 | 0 | 13.9 | 2027 | 0 | — | — |
| 76 | TernaryProductBanks21F | math-formalize2-296 | 0 | 24.9 | 2703 | 0 | — | — |
| 77 | TernaryProductShapes21B | math-formalize2-296 | 0 | 13.3 | 1928 | 0 | — | — |
| 78 | TernaryProductShapes21C | math-formalize2-296 | 0 | 13.5 | 1950 | 0 | — | — |
| 79 | TernaryProductBanks21C | math-formalize2-296 | 0 | 28.5 | 2728 | 0 | — | — |
| 80 | TernaryProductShapes21D | math-formalize2-296 | 0 | 12.9 | 1914 | 0 | — | — |
| 81 | TernaryProductShapes21E | math-formalize2-296 | 0 | 15.4 | 2148 | 0 | — | — |
| 82 | TernaryProductShapes21F | math-formalize2-296 | 0 | 13.7 | 2060 | 0 | — | — |
| 83 | TernaryProductShapes21G | math-formalize2-296 | 0 | 15.4 | 1973 | 0 | — | — |
| 84 | TernaryProductBanks21G | math-formalize2-296 | 0 | 33.6 | 2687 | 0 | — | — |
| 85 | TernaryProductShapes21H | math-formalize2-296 | 0 | 9.2 | 1869 | 0 | — | — |
| 86 | TernaryProductRows21A | math-formalize2-296 | 0 | 5.6 | 2014 | 0 | — | — |
| 87 | TernaryProductRows21B | math-formalize2-296 | 0 | 7.8 | 2808 | 0 | — | — |
| 88 | TernaryProductRows21C | math-formalize2-296 | 0 | 8.6 | 3121 | 0 | — | — |
| 89 | TernaryProductRows21D | math-formalize2-296 | 0 | 8.1 | 2887 | 0 | — | — |
| 90 | TernaryProductRows21E | math-formalize2-296 | 0 | 6.6 | 2613 | 0 | — | — |
| 91 | TernaryProductRows21F | math-formalize2-296 | 0 | 9.1 | 2969 | 0 | — | — |
| 92 | TernaryProductRows21G | math-formalize2-296 | 0 | 7.0 | 2612 | 0 | — | — |
| 93 | TernaryProductRows21H | math-formalize2-296 | 0 | 6.9 | 2493 | 0 | — | — |
| 94 | TernaryProductRows21I | math-formalize2-296 | 0 | 7.1 | 2607 | 0 | — | — |
| 95 | TernaryProductRows21J | math-formalize2-296 | 0 | 5.8 | 2365 | 0 | — | — |
| 96 | TernaryProductRows21K | math-formalize2-296 | 0 | 7.8 | 2972 | 0 | — | — |
| 97 | TernaryProductRows21L | math-formalize2-296 | 0 | 8.4 | 2864 | 0 | — | — |
| 98 | TernaryProductRows21M | math-formalize2-296 | 0 | 8.8 | 2950 | 0 | — | — |
| 99 | TernaryProductRows21N | math-formalize2-296 | 0 | 6.7 | 2508 | 0 | — | — |
| 100 | TernaryProductRows21O | math-formalize2-296 | 0 | 6.8 | 2504 | 0 | — | — |
| 101 | TernaryProductRows21P | math-formalize2-296 | 0 | 6.7 | 2194 | 0 | — | — |
| 102 | TernaryProductRows21Q | math-formalize2-296 | 0 | 8.0 | 2637 | 0 | — | — |
| 103 | TernaryProductRows21R | math-formalize2-296 | 0 | 7.2 | 2515 | 0 | — | — |
| 104 | TernaryProductRows21S | math-formalize2-296 | 0 | 7.3 | 2458 | 0 | — | — |
| 105 | TernaryProductRows21T | math-formalize2-296 | 0 | 8.3 | 2765 | 0 | — | — |
| 106 | TernaryProductRows21U | math-formalize2-296 | 0 | 6.1 | 2248 | 0 | — | — |
| 107 | TernaryProductRows21 | math-formalize2-296, changed by math-formalize3-296 | 0 | 3.9 | 2759 | 0 | — | — |
| 108 | TernaryProductTable24 | math-formalize3-296 | 0 | 3.8 | 1957 | 0 | — | — |
| 109 | TernaryProductBanks24A | math-formalize3-296 | 0 | 36.2 | 3043 | 0 | — | — |
| 110 | TernaryProductBanks24B | math-formalize3-296 | 0 | 34.6 | 2916 | 0 | — | — |
| 111 | TernaryProductBanks24D | math-formalize3-296 | 0 | 15.2 | 2650 | 0 | — | — |
| 112 | TernaryProductBanks24E | math-formalize3-296 | 0 | 19.8 | 2767 | 0 | — | — |
| 113 | TernaryProductBanks24F | math-formalize3-296 | 0 | 25.6 | 2703 | 0 | — | — |
| 114 | TernaryProductBanks24I | math-formalize3-296 | 0 | 31.9 | 2676 | 0 | — | — |
| 115 | TernaryProductBanks24J | math-formalize3-296 | 0 | 41.3 | 2893 | 0 | — | — |
| 116 | TernaryProductShapes24A | math-formalize3-296 | 0 | 21.1 | 2081 | 0 | — | — |
| 117 | TernaryProductShapes24B | math-formalize3-296 | 0 | 18.7 | 2028 | 0 | — | — |
| 118 | TernaryProductShapes24C | math-formalize3-296 | 0 | 18.7 | 2333 | 0 | — | — |
| 119 | TernaryProductShapes24D | math-formalize3-296 | 0 | 16.7 | 2200 | 0 | — | — |
| 120 | TernaryProductBanks24K | math-formalize3-296 | 0 | 51.0 | 3046 | 0 | — | — |
| 121 | TernaryProductShapes24E | math-formalize3-296 | 0 | 17.0 | 2034 | 0 | — | — |
| 122 | TernaryProductBanks24C | math-formalize3-296 | 0 | 28.3 | 2728 | 0 | — | — |
| 123 | TernaryProductShapes24F | math-formalize3-296 | 0 | 15.0 | 2320 | 0 | — | — |
| 124 | TernaryProductShapes24G | math-formalize3-296 | 0 | 20.2 | 2632 | 0 | — | — |
| 125 | TernaryProductBanks24G | math-formalize3-296 | 0 | 26.6 | 2697 | 0 | — | — |
| 126 | TernaryProductShapes24H | math-formalize3-296 | 0 | 16.5 | 2610 | 0 | — | — |
| 127 | TernaryProductShapes24I | math-formalize3-296 | 0 | 18.0 | 2177 | 0 | — | — |
| 128 | TernaryProductShapes24J | math-formalize3-296 | 0 | 15.6 | 2544 | 0 | — | — |
| 129 | TernaryProductShapes24K | math-formalize3-296 | 0 | 19.6 | 2537 | 0 | — | — |
| 130 | TernaryProductShapes24L | math-formalize3-296 | 0 | 14.5 | 2308 | 0 | — | — |
| 131 | TernaryProductShapes24M | math-formalize3-296 | 0 | 17.4 | 2273 | 0 | — | — |
| 132 | TernaryProductShapes24N | math-formalize3-296 | 0 | 18.0 | 2206 | 0 | — | — |
| 133 | TernaryProductShapes24O | math-formalize3-296 | 0 | 13.6 | 2540 | 0 | — | — |
| 134 | TernaryProductShapes24P | math-formalize3-296 | 0 | 19.4 | 2238 | 0 | — | — |
| 135 | TernaryProductShapes24Q | math-formalize3-296 | 0 | 16.9 | 2005 | 0 | — | — |
| 136 | TernaryProductShapes24R | math-formalize3-296 | 0 | 15.7 | 2767 | 0 | — | — |
| 137 | TernaryProductBanks24H | math-formalize3-296 | 0 | 33.8 | 2688 | 0 | — | — |
| 138 | TernaryProductShapes24S | math-formalize3-296 | 0 | 20.4 | 2271 | 0 | — | — |
| 139 | TernaryProductShapes24T | math-formalize3-296 | 0 | 14.4 | 2072 | 0 | — | — |
| 140 | TernaryProductShapes24U | math-formalize3-296 | 0 | 16.1 | 2289 | 0 | — | — |
| 141 | TernaryProductShapes24V | math-formalize3-296 | 0 | 19.9 | 2011 | 0 | — | — |
| 142 | TernaryProductBanks24L | math-formalize3-296 | 0 | 67.2 | 2802 | 0 | — | — |
| 143 | TernaryProductShapes24W | math-formalize3-296 | 0 | 2.8 | 1720 | 0 | — | — |
| 144 | TernaryProductRows24A | math-formalize3-296 | 0 | 6.8 | 2117 | 0 | — | — |
| 145 | TernaryProductRows24B | math-formalize3-296 | 0 | 6.0 | 2071 | 0 | — | — |
| 146 | TernaryProductRows24C | math-formalize3-296 | 0 | 7.4 | 2202 | 0 | — | — |
| 147 | TernaryProductRows24D | math-formalize3-296 | 0 | 10.6 | 2876 | 0 | — | — |
| 148 | TernaryProductRows24E | math-formalize3-296 | 0 | 10.1 | 2459 | 0 | — | — |
| 149 | TernaryProductRows24F | math-formalize3-296 | 0 | 7.3 | 2053 | 0 | — | — |
| 150 | TernaryProductRows24G | math-formalize3-296 | 0 | 10.7 | 2900 | 0 | — | — |
| 151 | TernaryProductRows24H | math-formalize3-296 | 0 | 11.2 | 2701 | 0 | — | — |
| 152 | TernaryProductRows24I | math-formalize3-296 | 0 | 8.2 | 2209 | 0 | — | — |
| 153 | TernaryProductRows24J | math-formalize3-296 | 0 | 12.4 | 2689 | 0 | — | — |
| 154 | TernaryProductRows24K | math-formalize3-296 | 0 | 8.9 | 2241 | 0 | — | — |
| 155 | TernaryProductRows24 | math-formalize3-296 | 0 | 1.3 | 1833 | 0 | — | — |
| 156 | TernaryProductMixed | math-formalize3-296 | 0 | 1.2 | 1715 | 0 | — | — |
| 157 | TernaryProductMixedTable24 | math-formalize3-296 | 0 | 16.5 | 2168 | 0 | — | — |
| 158 | TernaryProductJointTables24 | math-formalize3-296 | 0 | 14.0 | 2592 | 0 | — | — |
| 159 | TernaryProductJointBanks24A | math-formalize3-296 | 0 | 57.6 | 2641 | 0 | — | — |
| 160 | TernaryProductMixedShapes24A | math-formalize3-296 | 0 | 15.1 | 1949 | 0 | — | — |
| 161 | TernaryProductMixedShapes24B | math-formalize3-296 | 0 | 26.4 | 2131 | 0 | — | — |
| 162 | TernaryProductMixedShapes24C | math-formalize3-296 | 0 | 16.3 | 1850 | 0 | — | — |
| 163 | TernaryProductMixedShapes24D | math-formalize3-296 | 0 | 18.8 | 1967 | 0 | — | — |
| 164 | TernaryProductMixedShapes24E | math-formalize3-296 | 0 | 15.2 | 1852 | 0 | — | — |
| 165 | TernaryProductMixedShapes24F | math-formalize3-296 | 0 | 15.7 | 1966 | 0 | — | — |
| 166 | TernaryProductMixedShapes24G | math-formalize3-296 | 0 | 15.4 | 1894 | 0 | — | — |
| 167 | TernaryProductMixedShapes24H | math-formalize3-296 | 0 | 17.6 | 1945 | 0 | — | — |
| 168 | TernaryProductMixedShapes24I | math-formalize3-296 | 0 | 14.3 | 1846 | 0 | — | — |
| 169 | TernaryProductMixedShapes24J | math-formalize3-296 | 0 | 15.9 | 1990 | 0 | — | — |
| 170 | TernaryProductMixedShapes24K | math-formalize3-296 | 0 | 16.4 | 2087 | 0 | — | — |
| 171 | TernaryProductMixedShapes24L | math-formalize3-296 | 0 | 17.2 | 2026 | 0 | — | — |
| 172 | TernaryProductMixedShapes24M | math-formalize3-296 | 0 | 17.3 | 2046 | 0 | — | — |
| 173 | TernaryProductJointBanks24B | math-formalize3-296 | 0 | 56.3 | 2419 | 0 | — | — |
| 174 | TernaryProductMixedShapes24N | math-formalize3-296 | 0 | 15.6 | 1910 | 0 | — | — |
| 175 | TernaryProductMixedShapes24O | math-formalize3-296 | 0 | 15.2 | 1975 | 0 | — | — |
| 176 | TernaryProductMixedShapes24P | math-formalize3-296 | 0 | 14.2 | 1984 | 0 | — | — |
| 177 | TernaryProductMixedShapes24Q | math-formalize3-296 | 0 | 11.4 | 1935 | 0 | — | — |
| 178 | TernaryProductMixedShapes24R | math-formalize3-296 | 0 | 13.4 | 1965 | 0 | — | — |
| 179 | TernaryProductMixedShapes24S | math-formalize3-296 | 0 | 16.2 | 2138 | 0 | — | — |
| 180 | TernaryProductJointBanks24C | math-formalize3-296 | 0 | 47.1 | 2740 | 0 | — | — |
| 181 | TernaryProductMixedShapes24T | math-formalize3-296 | 0 | 17.8 | 1995 | 0 | — | — |
| 182 | TernaryProductMixedShapes24U | math-formalize3-296 | 0 | 19.5 | 2047 | 0 | — | — |
| 183 | TernaryProductMixedShapes24V | math-formalize3-296 | 0 | 18.7 | 1973 | 0 | — | — |
| 184 | TernaryProductMixedShapes24W | math-formalize3-296 | 0 | 18.0 | 2152 | 0 | — | — |
| 185 | TernaryProductJointBanks24D | math-formalize3-296 | 0 | 51.4 | 3356 | 0 | — | — |
| 186 | TernaryProductJointBanks24E | math-formalize3-296 | 0 | 48.7 | 3046 | 0 | — | — |
| 187 | TernaryProductMixedShapes24X | math-formalize3-296 | 0 | 23.6 | 2096 | 0 | — | — |
| 188 | TernaryProductMixedShapes24Y | math-formalize3-296 | 0 | 19.6 | 1985 | 0 | — | — |
| 189 | TernaryProductMixedShapes24Z | math-formalize3-296 | 0 | 18.3 | 2113 | 0 | — | — |
| 190 | TernaryProductJointBanks24F | math-formalize3-296 | 0 | 32.6 | 2980 | 0 | — | — |
| 191 | TernaryProductMixedShapes24AA | math-formalize3-296 | 0 | 18.2 | 2374 | 0 | — | — |
| 192 | TernaryProductMixedShapes24AB | math-formalize3-296 | 0 | 14.7 | 2050 | 0 | — | — |
| 193 | TernaryProductMixedShapes24AC | math-formalize3-296 | 0 | 11.2 | 2037 | 0 | — | — |
| 194 | TernaryProductMixed24 | math-formalize3-296 | 0 | 14.3 | 3586 | 0 | — | — |
| 195 | TernaryProductBurning | math-formalize2-296, changed by math-formalize3-296 | 0 | 0.5 | 1636 | 0 | — | — |
| 196 | TernaryPackedWindows | math-formalize2-296 | 0 | 1.1 | 1664 | 0 | — | — |
| 197 | TernaryTokushigeProduct | math-formalize2-296, changed by this lane | 0 | 0.9 | 1662 | 0 | 0 | 1.2 |
| 198 | TernaryTokushigeBlocks | this lane | 0 | 1.1 | 1700 | 0 | 0 | 1.3 |
| 199 | TernaryTokushige7Check | math-formalize2-296, changed by math-formalize3-296 and this lane | 0 | 2.0 | 1672 | 0 | 0 | 1.3 |
| 200 | TernaryTokushige7Banks | math-formalize2-296, changed by math-formalize3-296 | 0 | 0.7 | 1626 | 0 | — | — |
| 201 | TernaryTokushige7ShapesA | math-formalize2-296, changed by math-formalize3-296 | 0 | 43.4 | 2421 | 0 | — | — |
| 202 | TernaryTokushige7ShapesB | math-formalize2-296, changed by math-formalize3-296 | 0 | 39.2 | 2723 | 0 | — | — |
| 203 | TernaryTokushige7ShapesC | math-formalize2-296, changed by math-formalize3-296 | 0 | 46.4 | 3170 | 0 | — | — |
| 204 | TernaryTokushige7ShapesD | math-formalize2-296, changed by math-formalize3-296 | 0 | 36.8 | 3074 | 0 | — | — |
| 205 | TernaryTokushige7ShapesE | math-formalize2-296, changed by math-formalize3-296 | 0 | 40.8 | 2443 | 0 | — | — |
| 206 | TernaryTokushige7ShapesF | math-formalize2-296, changed by math-formalize3-296 | 0 | 41.3 | 2991 | 0 | — | — |
| 207 | TernaryTokushige7ShapesG | math-formalize2-296, changed by math-formalize3-296 | 0 | 41.4 | 3061 | 0 | — | — |
| 208 | TernaryTokushige7ShapesH | math-formalize2-296, changed by math-formalize3-296 | 0 | 41.5 | 2644 | 0 | — | — |
| 209 | TernaryTokushige7ShapesI | math-formalize2-296, changed by math-formalize3-296 | 0 | 41.5 | 2785 | 0 | — | — |
| 210 | TernaryTokushige7ShapesJ | math-formalize2-296, changed by math-formalize3-296 | 0 | 43.5 | 3160 | 0 | — | — |
| 211 | TernaryTokushige7Accepted | math-formalize2-296, changed by math-formalize3-296 | 0 | 0.8 | 1653 | 0 | — | — |
| 212 | TernaryTokushige7BankChecksA | math-formalize2-296, changed by math-formalize3-296 | 0 | 63.8 | 3023 | 0 | — | — |
| 213 | TernaryTokushige7BankChecksB | math-formalize2-296, changed by math-formalize3-296 | 0 | 56.8 | 2768 | 0 | — | — |
| 214 | TernaryTokushige7BankChecksC | math-formalize3-296 | 0 | 57.3 | 2816 | 0 | — | — |
| 215 | TernaryTokushige7BankChecksD | math-formalize3-296 | 0 | 49.3 | 2716 | 0 | — | — |
| 216 | TernaryTokushige7BankChecksE | math-formalize3-296 | 0 | 54.7 | 2700 | 0 | — | — |
| 217 | TernaryTokushige7BankChecksF | math-formalize3-296 | 0 | 39.8 | 2886 | 0 | — | — |
| 218 | TernaryTokushige7BankChecksG | math-formalize3-296 | 0 | 40.9 | 2910 | 0 | — | — |
| 219 | TernaryTokushige7BankChecksH | math-formalize3-296 | 0 | 43.8 | 2908 | 0 | — | — |
| 220 | TernaryTokushige7BankFacts | math-formalize3-296 | 0 | 0.6 | 1613 | 0 | — | — |
| 221 | TernaryTokushige7 | math-formalize2-296, changed by math-formalize3-296 | 0 | 0.5 | 1601 | 0 | — | — |
| 222 | TernaryTokushigeSymmetry | this lane | 0 | 0.7 | 1646 | 0 | 0 | 1.2 |
| 223 | TernaryTokushigeBlockCheck | this lane | 0 | 1.4 | 1746 | 0 | 0 | 1.4 |
| 224 | TernaryTokushige7Coalesced | this lane | 0 | 0.5 | 1613 | 0 | 0 | 1.1 |
| 225 | TernaryTokushige7Walk | this lane | 0 | 1.2 | 1684 | 0 | 0 | 1.4 |
| 226 | TernaryTokushige7WalkData | this lane | 0 | 5.7 | 2752 | 0 | 0 | 3.7 |
| 227 | TernaryTokushige7Segs01 | this lane | 0 | 28.6 | 2804 | 0 | 0 | 24.2 |
| 228 | TernaryTokushige7Segs02 | this lane | 0 | 39.7 | 2999 | 0 | 0 | 34.0 |
| 229 | TernaryTokushige7Segs03 | this lane | 0 | 35.3 | 2814 | 0 | 0 | 29.3 |
| 230 | TernaryTokushige7Segs04 | this lane | 0 | 28.7 | 2944 | 0 | 0 | 23.9 |
| 231 | TernaryTokushige7Segs05 | this lane | 0 | 37.2 | 3053 | 0 | 0 | 30.5 |
| 232 | TernaryTokushige7Segs06 | this lane | 0 | 35.7 | 3022 | 0 | 0 | 30.2 |
| 233 | TernaryTokushige7Segs07 | this lane | 0 | 37.0 | 3021 | 0 | 0 | 32.2 |
| 234 | TernaryTokushige7Segs08 | this lane | 0 | 25.5 | 2809 | 0 | 0 | 23.4 |
| 235 | TernaryTokushige7Segs09 | this lane | 0 | 31.0 | 2979 | 0 | 0 | 27.9 |
| 236 | TernaryTokushige7Segs10 | this lane | 0 | 29.2 | 2827 | 0 | 0 | 26.0 |
| 237 | TernaryTokushige7Segs11 | this lane | 0 | 28.2 | 2919 | 0 | 0 | 25.8 |
| 238 | TernaryTokushige7Segs12 | this lane | 0 | 22.7 | 2818 | 0 | 0 | 20.5 |
| 239 | TernaryTokushige7Segs13 | this lane | 0 | 33.9 | 2890 | 0 | 0 | 29.1 |
| 240 | TernaryTokushige7Segs14 | this lane | 0 | 27.6 | 2951 | 0 | 0 | 24.5 |
| 241 | TernaryTokushige7Segs15 | this lane | 0 | 33.7 | 3015 | 0 | 0 | 27.7 |
| 242 | TernaryTokushige7Segs16 | this lane | 0 | 29.3 | 2708 | 0 | 0 | 24.0 |
| 243 | TernaryTokushige7Segs17 | this lane | 0 | 30.8 | 2953 | 0 | 0 | 25.5 |
| 244 | TernaryTokushige7Segs18 | this lane | 0 | 21.5 | 2427 | 0 | 0 | 17.2 |
| 245 | TernaryTokushige7Segs19 | this lane | 0 | 28.2 | 2739 | 0 | 0 | 23.5 |
| 246 | TernaryTokushige7Segs20 | this lane | 0 | 36.8 | 2923 | 0 | 0 | 30.5 |
| 247 | TernaryTokushige7Segs21 | this lane | 0 | 25.7 | 2797 | 0 | 0 | 20.8 |
| 248 | TernaryTokushige7Segs22 | this lane | 0 | 26.4 | 2917 | 0 | 0 | 21.8 |
| 249 | TernaryTokushige7Segs23 | this lane | 0 | 18.7 | 2288 | 0 | 0 | 14.7 |
| 250 | TernaryTokushige7Segs24 | this lane | 0 | 27.5 | 2946 | 0 | 0 | 23.6 |
| 251 | TernaryTokushige7Segs25 | this lane | 0 | 20.1 | 2626 | 0 | 0 | 18.5 |
| 252 | TernaryTokushige7Segs26 | this lane | 0 | 16.8 | 2462 | 0 | 0 | 15.1 |
| 253 | TernaryTokushige7Segs27 | this lane | 0 | 20.0 | 2770 | 0 | 0 | 18.5 |
| 254 | TernaryTokushige7Segs28 | this lane | 0 | 25.9 | 2976 | 0 | 0 | 23.3 |
| 255 | TernaryTokushige7Segs29 | this lane | 0 | 19.0 | 2621 | 0 | 0 | 16.7 |
| 256 | TernaryTokushige7Segs30 | this lane | 0 | 19.3 | 2565 | 0 | 0 | 17.7 |
| 257 | TernaryTokushige7Segs31 | this lane | 0 | 14.5 | 2497 | 0 | 0 | 12.9 |
| 258 | TernaryTokushige7Segs32 | this lane | 0 | 16.1 | 2384 | 0 | 0 | 14.2 |
| 259 | TernaryTokushige7Segs33 | this lane | 0 | 3.1 | 1822 | 0 | 0 | 2.9 |
| 260 | TernaryTokushige7SegsAll | this lane | 0 | 0.7 | 1769 | 0 | 0 | 1.4 |
| 261 | TernaryTokushige7Residual | this lane | 0 | 0.5 | 1695 | 0 | 0 | 1.2 |
| 262 | (umbrella) | PR, changed by every lane | 0 | 10.0 | 7146 | 0 | — | — |

### 14.6 Source scan (43 changed `.lean` modules)

The scan covers the 41 new modules and the two changed modules, excluding the umbrella (whose import-list changes were scanned in the earlier lanes). The Kimi resume ran the same patterns with `Grep` and then ran an exact-file Python scanner for a single exit status:

```
$ python3 -I - <<'PY'   # exact-file scanner; files from git diff 7b0ff3fcd f4386d558 -- lean/Mathproofs/Combinatorics
SOURCE_SCAN files=43 banned=0 set_option=0 eval=0 non_mathproof_imports=0 kernel_decide_lines=564 print_axioms=39
EXIT 0
```

Here `banned` counts `sorry`, `admit`, `native_decide`, `axiom` declarations, `unsafe`, `implemented_by`, `extern`, trust/debug option overrides and `ofReduceBool`. The 43 modules contain none of those, no `set_option` and no `#eval`; every import is a `Mathproofs.*` module. Large finite checks use `decide +kernel` (564 lines, including the 561 evaluations of the walk).

### 14.7 Axioms

The 43 lane modules contain 39 `#print axioms` commands. An audit of the successful full CI build at `f4386d558` matched every command to exactly one output line: `CI_AXIOM_AUDIT commands=39 matched=39 missing=0 nonstandard=0`. The fresh local build logs independently give `LOCAL_AXIOM_AUDIT commands=39 matched=39 missing=0 nonstandard=0`. The lines, with CI's timestamps and source locations removed, are:

```
'Tokushige7.bankPartOK_of_rows' depends on axioms: [propext, Quot.sound]
'Tokushige7.bankFacts_of_checks' depends on axioms: [propext, Quot.sound]
'Tokushige7.cert_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.balVec_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_uncertified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_not_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7Walk.shapeOK_sound' depends on axioms: [propext]
'Tokushige7Walk.leafC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7Walk.segGood_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7Walk.good_of_normalForm' depends on axioms: [propext, Quot.sound]
'TokushigeBlockCheck.blockSize_eq' depends on axioms: [propext, Quot.sound]
'TokushigeBlockCheck.lo_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlockCheck.hi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlockCheck.bands_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlocks.agree_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlocks.esub_blockCols_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlocks.agree_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlocks.first_three_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlocks.exists_good_word_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlocks.wordCounts_esub_blocks_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.count_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.agree_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.exists_good_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.statement_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.profile_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProduct.wordCounts_esub_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.g3_shift_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.g3_neg_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.solvable_of_shiftAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.solvable_of_negAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.profile_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.profile_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.exists_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every line lists a subset of `[propext, Classical.choice, Quot.sound]`.

### 14.8 Replay with `leanchecker`, axiom sweep and statement probes

**Replay.** Each of the 43 lane modules was run through `bin/leanchecker <module>` against the fresh `OUT`, with `MemoryMax=12G`, `MemorySwapMax=0` and `timeout 5400`, in the order of `lane_modules.txt`:

```
$ python3 -I lc.py <OUT> <LCLOGS> lane_modules.txt
```

The other 211 modules are unchanged since their replays in the earlier lanes. The umbrella declares no constants, and the seven pre-existing dependencies were not replayed.

**Result.** The driver printed `LC_DONE 43 modules, 0 failed, 766.6s` and exited 0. All 43 logs contain only the command and a final `EXIT 0` line; no replay reported an error. The per-module times sum to 765.8 s. The largest peak RSS was 2,578 MiB, for `TernaryTokushige7Segs05`, and the slowest replay was `TernaryTokushige7Segs02` at 34.0 s. The table in §14.5 gives every per-module result.

**Axiom sweep.** `Sweep296J.lean` (Appendix E) applies `Lean.collectAxioms` to every constant declared in the 43 lane modules. It was compiled against the fresh build with `lean --trust=0`; its output is identical to the development run. The per-module counts are omitted here (every module has at least 3 constants):

```
SWEEP: 3321 constants (2055 theorems, 1256 definitions, 10 other) in 43 lane modules
SWEEP: axiom declarations in lane modules: []
SWEEP: opaque constants in lane modules: []
SWEEP: union of axioms used by all lane constants: [Classical.choice, Quot.sound, propext]
SWEEP: constants depending on a non-standard axiom: 0 []
EXIT 0 SECONDS 2.1 PEAK_RSS_MIB 1695
```

**Statement probes.** `Probe296J.lean` (Appendix E) was compiled against the fresh build with `lean --trust=0`: `EXIT 0 SECONDS 9.3 PEAK_RSS_MIB 2448`, with no errors or warnings. Its 56 output lines before the exit line are identical to the development run.

| Probe | Statement |
|---|---|
| `probe_residual_iff` | the library's `Statement 7 ↔ Residual7` |
| `probe_residual_def` | `Residual7` unfolded as the band statement for centre lists whose profile list belongs to `residual7` |
| `probe_residual_list` | `residual7` has 2,444 distinct entries, each a list of nine counts with sum 22 |
| `probe_residual_shapes` | exactly 62 distinct shapes, each with 6 to 9 parts, with a witness in `residual7` for every shape and every residual profile's shape in the list |
| `probe_residual_unaccepted` | no residual profile has an accepted shape |
| `probe_residual_all_nf` | every residual profile satisfies the Boolean normal-form predicate |
| `probe_residual_in_remaining` | every centre list of `Residual7` also meets the shape hypothesis of `Remaining7` |
| `probe_residual_nonempty` | `uRes` has centres of length 22 and its profile is the first residual entry, so `Residual7` is not vacuous |
| `probe_residual_nf` | that first residual profile satisfies `TokushigeSymmetry.NormalForm` |
| `probe_gap_in_remaining` | `uGap` has centres of length 22 and an unaccepted shape |
| `probe_gap_solved` | no symmetric image of `uGap`'s profile is residual, and `statement7_of_not_residual` gives its good word |
| `probe_not_residual` | the unconditional `statement7_of_not_residual`, restated |

The `#print axioms` output of the probe file is:

```
'probe_residual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_residual_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_residual_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_residual_shapes' depends on axioms: [propext, Quot.sound]
'probe_residual_unaccepted' depends on axioms: [propext, Quot.sound]
'probe_residual_all_nf' depends on axioms: [propext]
'probe_residual_in_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_residual_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_residual_nf' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_gap_in_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_gap_solved' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_not_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_not_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_uncertified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7Walk.good_of_normalForm' depends on axioms: [propext, Quot.sound]
'Tokushige7Walk.allPrefixGood' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeBlockCheck.bands_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeSymmetry.exists_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every probe and every library theorem printed here uses only a subset of the three standard axioms.

### 14.9 The exact remaining gap

This replaces §13.10. Two Lean propositions remain stated but not proved.

1. **`Tokushige7.Residual7`** (C1, the rest of k = 7).
   - `statement7_iff_residual : Statement 7 ↔ Residual7`. `Residual7` is `Statement 7` for the centre lists whose profile, as the list `[n₀, …, n₈]`, is one of the 2,444 entries of `Tokushige7Walk.residual7`.
   - It is a strictly smaller hypothesis than `Remaining7` of §13.10. Every entry of `residual7` has an unaccepted shape (`probe_residual_unaccepted`), so every centre list of `Residual7` is one of `Remaining7` (`probe_residual_in_remaining`) and `Remaining7` implies `Residual7`. The inclusion is strict: `uGap` of §13.9 is one of `Remaining7` (shape `[1, 1, 1, 1, 18]`), but no symmetric image of its profile is residual, so it is not one of `Residual7`, and `statement7_of_not_residual` decides it (`probe_gap_solved`).
   - `Residual7` is not vacuous: `uRes` meets both of its hypotheses with the first entry of `residual7` (`probe_residual_nonempty`).
   - By `statement7_of_not_residual`, `Statement 7` holds for every centre list unless one of the 18 symmetric images of its profile is in `residual7`. Those profiles number 34,326 of the 5,852,925 (a count made outside Lean).
   - The search of `nfcert.cpp` found no certificate of either kind for the 2,444 profiles: no accepted shape, and no coalescing of the occupied types with any phases that passes `FirstBands` with an accepted block shape. Lean does not prove that none exists. Besides coalesced blocks, the PR's full k = 7 certificate (`method-limits/problem12-k7/full/PROOF.md`, §13.10) uses joint two-colour distributions; Lean has no check for those yet.
2. **`Statement 8 ∧ Statement 9`** (C2, C3). Unchanged since §13.10. There is no reduction to a finite certificate yet; only consequences such as `burningNumber_28_of_statement9` are proved.

`ProblemCases789 = Statement 7 ∧ Statement 8 ∧ Statement 9` is therefore equivalent to `Residual7 ∧ Statement 8 ∧ Statement 9`. This follows from `statement7_iff_residual` alone and is not a separate Lean theorem.

**Task 2c, not attempted.** §13.10 recommends a refactor before any k = 8 instance: one k-parametric check module and generator, instantiated for k = 7 and k = 8. That is still the first step, and it is larger now. The modules of this lane split as follows:
- `TernaryTokushigeBlocks`, `TernaryTokushigeSymmetry` and `TernaryTokushigeBlockCheck` do not depend on k or n: `FirstBands` and `bands` take k as an argument, and the symmetries act on words of any length.
- `TernaryTokushige7Coalesced`, `TernaryTokushige7Walk`, `TernaryTokushige7Residual` and `generate_tokushige7_walk.py` are written for k = 7 and n = 22, like `TernaryTokushige7Check` and `generate_tokushige7.py` before them.

A k = 8 instance built by copying them would double the n = 22 code. Under the repository's clean-architecture rule the lane stops here and recommends the refactor for the next tranche: make the certificate check, the walk and both generators parametric in k, re-prove `statement7_accepted` and `statement7_iff_residual` unchanged, then instantiate k = 8. It touches every k = 7 module, so it should not be started at the end of a tranche.

### 14.10 Paper

`preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf` were updated to state exactly what Lean proves.

**Changes.**
- The abstract now lists five results about Tokushige's problem; the fifth is `statement7_of_not_residual` and `statement7_iff_residual`.
- A new theorem after the 281-shape theorem gives both forms of the residual reduction. The introduction defines the 2,444-vector list, its 18 symmetries, the 62 shapes and the external orbit count (1,938 orbits, 34,326 profiles), and distinguishes the kernel-checked facts from the external counts.
- A new proof section explains coalesced blocks, the first-three-band bounds, the 18 symmetries, the normal form and the kernel enumeration. It also explains why the search program supplies only data: a wrong code makes the Lean build fail.
- The module count is 254: 41 new modules, with `TernaryTokushigeProduct` and `TernaryTokushige7Check` extended. The formal-statement table and module-structure paragraph include the new theorem names.
- The verification section adds the fresh-build, source-scan, axiom-sweep, replay and generator-reproduction figures of §14.5–§14.8. The statement-probe paragraph adds the fifth probe file and its non-vacuity and strict-inclusion checks.
- The "not covered" section retains the full k = 7, 8, 9 caveat, but replaces the old k = 7 remainder with `Residual7`. It says explicitly that Lean does not check the PR's further certificates.
- Appendix B lists the 62 residual shapes and their per-shape counts, grouped by six through nine parts. The counts are identified as computed outside Lean; a kernel probe checks exactly the shape set.
- The bibliography names `f4386d558`. `CONTENTS.md` states the new scoped theorem and the exact remaining gap. The research README distinguishes the balanced-tree representation from the external orbit count.
- During the Kimi resume, a stale sentence that called `residual7` a literal list was corrected: it is `residualT.vals`, the lexicographically ordered flattening of the balanced search tree.

**Build.** With `T=/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic` and the sandbox cache used by the earlier lanes:

```
$ XDG_CACHE_HOME=/home/derekblair/.cache/fh-sandbox/math/cache SOURCE_DATE_EPOCH=1796774400 $T --only-cached --keep-logs --outdir <scratch> paper.tex
```

- Two runs into separate new directories both exited 0 and produced byte-identical PDFs. The committed `paper.pdf` is byte-identical to both.
- Each run's stderr has 90 Fontconfig lines (the known bakkie configuration warnings) and one overfull-box warning from an earlier TeX pass (8.02844 pt at the Scope paragraph). The final `paper.log` has no overfull box, undefined reference, missing character or TeX error, and has 18 underfull-box warnings.
- `pdfinfo` reports 23 pages; the previous version had 20. `pdffonts` lists 27 fonts, all Type 1C, embedded and subset. Five math-symbol fonts have no ToUnicode map: `LMMathSymbols6`, `8`, `9`, `10` and `LMMathExtension10`.
- `pdftotext -layout` found no placeholders, unresolved-reference markers or stale native-code/sorry tokens, and confirmed the verified figures 4,606.2, 888.4, 3,053, 3,321, 2,055 and 766.6.
- All 23 pages were rendered with `pdftoppm` and inspected in six contact sheets. Titles, the new Theorem 12 and its proof, tables, displayed formulas, long Lean names, references and both shape appendices lay out correctly with no clipping or overlap.
- SHA-256 of the committed `paper.pdf`: `aeb08c57f686d580060295b80df451cfc04b3baf0aaa58f77a29a6c0a7ae147c`.

**Name check.** `Dump296.lean` (Appendix D) was compiled against the fresh umbrella build with `lean --trust=0`: `EXIT 0 SECONDS 84.7 PEAK_RSS_MIB 7194`, and printed `DUMPED 13844`. A script extracts every `\lean{...}` reference from the paper and resolves it as a full dumped name or a suffix of one. All 151 distinct references resolve: `NAME_CHECK refs=151 resolved=151 missing=0 ambiguous=1`. As in §13.13, the only ambiguous short name is `budget3`, which matches `H12Packed.budget3` and `OneCenterBudget.budget3`; its occurrence in Section 9 means the latter.

The paper does not claim `Statement 7` in full, `Statement 8` or `Statement 9`. The profile counts 1,442,655, 4,410,270, 34,326 and 5,852,925 are identified as direct enumerations outside Lean.

### 14.11 Files, commits and CI

Lean files that this lane added or changed after the merge: 41 new modules, two changed modules and the umbrella. Line counts and SHA-256 are at `f4386d558` (the Lean tree is unchanged after it). "Status" is relative to `7b0ff3fcd`. The Kimi resume checked every row against the worktree: `FILE_MANIFEST rows=44 mismatches=0 new=41 changed=3`.

| File (under `lean/Mathproofs/`) | Status | Lines | SHA-256 |
|---|---|---|---|
| `Combinatorics.lean` | changed | 64 | `0ff6e2df182a8a3c3d6fcfef68cba3cf21adb75e872e01c0169d9f5924259e1b` |
| `Combinatorics/TernaryTokushige7Check.lean` | changed | 470 | `10b5c31cfd09a573ede509d86266e958ac3e9d803d1b0b605e7e17ca3ac01a40` |
| `Combinatorics/TernaryTokushige7Coalesced.lean` | new | 136 | `f17eee0eafd151ca961241d82148f3e901504a995f946e536290561efdf2ca19` |
| `Combinatorics/TernaryTokushige7Residual.lean` | new | 85 | `2f7e4c3a336879129da90d4fad835aefbc13a27921492b928693f174436fe9d1` |
| `Combinatorics/TernaryTokushige7Segs01.lean` | new | 2464 | `b0415c851923dd026e314732beab97dc585d6272031179d7b4834a2442e954e0` |
| `Combinatorics/TernaryTokushige7Segs02.lean` | new | 3220 | `603f43125854ac7cd91ff98204cc2fc203405290443469f21b23e5c187a1a53e` |
| `Combinatorics/TernaryTokushige7Segs03.lean` | new | 2682 | `e60dca0c092a0a12f7555ba925c46d472ea41181050a1e099855e1e100a79a27` |
| `Combinatorics/TernaryTokushige7Segs04.lean` | new | 2289 | `b0779bb01479a7fc8d3892ed655ee851d5d6e8f372f44973a9738adec25e6a99` |
| `Combinatorics/TernaryTokushige7Segs05.lean` | new | 2902 | `d69908cb740df324a0b9e43bc45a1d62306041a81ae7cd338f7dbcf638820cab` |
| `Combinatorics/TernaryTokushige7Segs06.lean` | new | 2857 | `8331c8dcff0cb7957f961769c2346b29edf0fdd88b244b916f4d902721a975de` |
| `Combinatorics/TernaryTokushige7Segs07.lean` | new | 3409 | `b98f0d0c71de9b594f3097af85502dcd1680cb6729057f93f957e47a26efdfba` |
| `Combinatorics/TernaryTokushige7Segs08.lean` | new | 2269 | `5a76851e07b17277725a0658c73c0c034188d38930c251c76e67dfb0324aa297` |
| `Combinatorics/TernaryTokushige7Segs09.lean` | new | 2738 | `adfab2323367456bb1bdba38a7381c48e2b50821135b32830f210a3bf880db81` |
| `Combinatorics/TernaryTokushige7Segs10.lean` | new | 2703 | `66f710c625ac7d7fe300de2f25888dbf9920ed0d35cf3816b12a38999393374a` |
| `Combinatorics/TernaryTokushige7Segs11.lean` | new | 2571 | `a1049472d1ab71d6db7be7ba35d4b115d1708c44395b65e1c8ed828596b6abe7` |
| `Combinatorics/TernaryTokushige7Segs12.lean` | new | 2150 | `15a038cb7cea76d09003bef12a956b29a28de11782f07735f239493a8a64dc87` |
| `Combinatorics/TernaryTokushige7Segs13.lean` | new | 3211 | `dcbdb180cf6e1812de62cdad49d040402756309aff2203dd11bfa8137e0f08ff` |
| `Combinatorics/TernaryTokushige7Segs14.lean` | new | 2458 | `b9d70527cd6d7e0ef8e394e57cbc6a1c5df24e2f881398e5783928dc6f7ed1b2` |
| `Combinatorics/TernaryTokushige7Segs15.lean` | new | 2772 | `2aaf052dbd485e269c297509b26d39cec16c1dcb0b8c7c42c8cdbc4637e95554` |
| `Combinatorics/TernaryTokushige7Segs16.lean` | new | 2514 | `6fc7450f4ec662b9f76cff882418dd9f49238124ed3dfd96d5f52d142db5bf25` |
| `Combinatorics/TernaryTokushige7Segs17.lean` | new | 2552 | `0cbaecb6fa9a47f4410087c7399e02e36375dbcb523b681138c6b9a39675b9b0` |
| `Combinatorics/TernaryTokushige7Segs18.lean` | new | 2003 | `85ba145cc91ae713a032e839b29d9231f68904b20739f684fc95e5973ac7ac48` |
| `Combinatorics/TernaryTokushige7Segs19.lean` | new | 2571 | `d3ce71504cd4e65cbc260b471af2afab4d722e6e5e0e0729940a2e77e8488fba` |
| `Combinatorics/TernaryTokushige7Segs20.lean` | new | 3039 | `094973f0c9f52b9826398e881d549b319951d760dca851555283d6c1f0f1f50d` |
| `Combinatorics/TernaryTokushige7Segs21.lean` | new | 2141 | `3a7601d2d4f53ae9c43d8cc89084f418b73efb832b9214acedf49f6bd7e6eb05` |
| `Combinatorics/TernaryTokushige7Segs22.lean` | new | 2313 | `cedd41e83cb40cee6f0f694fcd8b5a82dbe30aba0948f8b4afc9a3ecfb709b66` |
| `Combinatorics/TernaryTokushige7Segs23.lean` | new | 2034 | `f55f3518856147069e79dcf52c3ff75b35c7a1278f658c2aaf8ff22279ea22d1` |
| `Combinatorics/TernaryTokushige7Segs24.lean` | new | 2440 | `3867c20f1e94838124af6b82f3f21c7606acb47689cbe1b06312205975f2f5b5` |
| `Combinatorics/TernaryTokushige7Segs25.lean` | new | 1914 | `4ef92ed832db2873e2877a9d2647b0c964560d009be8667f6ffd29b26d3c458a` |
| `Combinatorics/TernaryTokushige7Segs26.lean` | new | 1893 | `bb5e3b570f5209704a8771b46ee42dfefba3857bfea47cbe735ae00e5d62b473` |
| `Combinatorics/TernaryTokushige7Segs27.lean` | new | 2135 | `cf2d1c3713f6f2650936f5ad1a7207f7fbd22d74a238669d05a97ad979c97e75` |
| `Combinatorics/TernaryTokushige7Segs28.lean` | new | 2440 | `9d45486088790259bdef159fd50bfd6b258c037ca810f0e322007af53f0f5b8c` |
| `Combinatorics/TernaryTokushige7Segs29.lean` | new | 2254 | `57aaae07ee16836bdc72ddca98a7066aa41055999bbedd6c02ac972b5a9af1e2` |
| `Combinatorics/TernaryTokushige7Segs30.lean` | new | 2122 | `6cd05698d576e26889076bbce36b02277ed36c38b0f3c1a6ab2578c74b34dec8` |
| `Combinatorics/TernaryTokushige7Segs31.lean` | new | 1968 | `98e1c5e61c4d3ed2037331622b81cab3b48397d08183202ece539d55003262dc` |
| `Combinatorics/TernaryTokushige7Segs32.lean` | new | 2455 | `29993430a4239b08426fa6a0616bb563829333408f80977634f345aed435433e` |
| `Combinatorics/TernaryTokushige7Segs33.lean` | new | 1056 | `be104bde2a914476a4026a3adcc86002f52e399d8d125011c8b3c871dc5182da` |
| `Combinatorics/TernaryTokushige7SegsAll.lean` | new | 90 | `c6792599b79ab321a3f64e844d52d8b8119cdcfeef496479958f65f5ac23b420` |
| `Combinatorics/TernaryTokushige7Walk.lean` | new | 548 | `b553e7736391a36eead15fd3591515e1b387fe965db128a8b475c40bb79ec10b` |
| `Combinatorics/TernaryTokushige7WalkData.lean` | new | 4804 | `5fcc49abfcc588ee41f2286d0d5c8a07fcdf211870efac5b50b23940d2620da9` |
| `Combinatorics/TernaryTokushigeBlockCheck.lean` | new | 513 | `a3c390dd5a44331c7dc322d5d6b48df1a1652e20fc0a32aadb4af758fa4aad3d` |
| `Combinatorics/TernaryTokushigeBlocks.lean` | new | 390 | `136687249aeacbf922eddac2b498e28583234e676fa95e08e8d271822b3d14f0` |
| `Combinatorics/TernaryTokushigeProduct.lean` | changed | 593 | `81dc4fb847f60ff4d2bee542cdfd2df366e4666768ac6e6114f1ea7fd4d5e796` |
| `Combinatorics/TernaryTokushigeSymmetry.lean` | new | 326 | `f09795a2cb5401a8c58d82cff0740ff33150392816c4eb93a0df50ce12489e48` |

Other files:
- `research/ternary-hamming-burning-12/LEAN-VERIFICATION.md`: the dated update for this reduction.
- `research/ternary-hamming-burning-12/tokushige7-lean/`: `README.md`, `accepted_order.txt`, `generate_tokushige7_walk.py` and `nfcert.cpp`.
- `preprints/ternary-hamming-burning-December-9-2026/paper.tex` and `paper.pdf`, `CONTENTS.md` and this file.
- Commit `898005439` merges master; commit `f4386d558` contains the Lean proof increment and research sources. Commit `83d95225b` is the WIP snapshot of the paper, `CONTENTS.md` and README edits made when the Claude lane stopped.
- The recording commit on the WIP branch contains this §14, the current verdict, the final `paper.tex` and the 23-page `paper.pdf`. Its SHA and the `/tmp/DONE-math-formalize3r-296` verdict are reported at completion.

**CI at `f4386d558`.** GitHub Actions `Lean Action CI` push run 48726897845 succeeded (2026-12-11 06:15:36–07:18:04 UTC), and pull-request run 48726901887 also succeeded (06:15:38–07:39:53 UTC). The push log says `Cache not found`, then `Build completed successfully (19034 jobs)`, so this was a full repository build rather than a cache replay. It also prints:

```
'Tokushige7.statement7_iff_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7_of_not_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 15. Fourth formalization lane (math-formalize4r-296, 2026-12-12 to 2026-12-13)

### 15.1 Brief and outcome

Resumed tranche 4 on `dominic` from the preserved WIP branch `origin/lane/math-verify-296-wip-20261210` @ `84fc2819b` (two commits ahead of PR #296 head `origin/peter/hamming-burning-12-ternary-20261204` @ `e9845fd6a`). Verified `origin/master` (`07cd3e281292b9e13387a5982d4298a4bdfb8d5c`) is already an ancestor of both `e9845fd6a` and `HEAD`.

The prior WIP commit (`4e00cdd3a` / `84fc2819b`) had built the exact two-colour contingency encoding (`TernaryPackedCoeff`, `TernaryTokushigeJoint`, `TernaryTokushigeJointBlocks`) and generated 32 shape modules using brute-force leaf sharding (`8,282,272` leaves across 32 shapes), which was computationally infeasible inside the Lean kernel (~20+ CPU-days). Tranche 4 replaced brute-force sharding with a **`k`-parametric SWAR adjoint upper-envelope branch-and-bound** framework (`TernaryTokushigeJointEnv`) plus **`C₃` cyclic-shift symmetry** on the first block (`TernaryTokushigeJointCheck`) and **O(1) SWAR bank validity checking**, cutting the entire 32-shape verification to **41,499 packed multiplications** (`~3.5 min` sequential kernel time) and discharging all 2,444 residual profiles of `Residual7` unconditionally.

Tranche 4 then instantiated the same `k`-parametric SWAR envelope-chain theorem (`TernaryTokushigeJointEnv.ip_convNest_le_of_envChain`) in one dimension (`TernaryTokushige1DEnv`), reusing the already-verified base-`2^36` banks `Tokushige7.bankOf7` (`1 ≤ s ≤ 22`) with zero new bank checks, to certify **180 shapes for `Statement 8`** (450,288 / 13,884,156 raw profiles) and **136 shapes for `Statement 9`** (253,638 / 30,260,340 raw profiles) in ~44 seconds total.

### 15.2 Transcription check

Before proving, verified all tranche-4 data tables verbatim against source:
- `research/ternary-hamming-burning-12/tokushige7-lean/joint/joint-bounds32.tsv` vs `needed-joint-shapes.tsv` and `GOOD-JOINT-SHAPES.tsv`: **32/32 shapes exact match, 0 mismatches**.
- `joint/accepted551.txt` vs `TWO-COLOR-PLUS-ONE-COLOR-SHAPES.tsv`: exact match.
- `joint/residual-certificates551.tsv` (2,444 rows): every row verified in Python to satisfy exact Lean `vOK`, `bands 7`, and `jointShape` checks before Lean generation.
- All 180 `k = 8` shapes in `TernaryTokushige8Shapes.lean` verified present in `method-limits/problem12-k8/K8-GOOD-SHAPES.tsv` (180/180); all 136 `k = 9` shapes in `TernaryTokushige9Shapes.lean` verified present in `method-limits/problem12-k9/K9-GOOD-SHAPES.tsv` (136/136).

### 15.3 How unconditional `Statement 7`, `b(H(22,3)) = 16`, and `Statement 8`/`9` 1D reductions are proved

1. **`TernaryTokushigeJointEnv.lean` (953 lines):** Pure `k`-parametric SWAR arithmetic (`swarLeMask`, `envValid`, `envStepOK`, `bankValidFastOK`, `envChainOK`, `bnbOK`) with soundness theorems `envStepOK_sound`, `ip_convNest_le_of_envChain`, `bnbOK_sound`, and `jointBankValid_of_fastCheck`.
2. **`TernaryTokushigeJointCheck.lean` (1,120 lines):** `C₃` cyclic shift invariance (`shiftCounts`, `badWord_shiftWord`, `JointBankC3For`, `JointBankAllFacts`), `mkEnvLevels`, `WinChecked`, `JointCertChecked`, `jointCert_sound_c3`, and `statement7_of_joint_cert`.
3. **Generated `k = 7` joint data & certificates (13 modules by `generate_tokushige7_joint.py`):**
   - `TernaryTokushige7JointKernels`: 11 individual `winKernel_eq_0..10` theorems assembled into `winKernels_eq`.
   - `TernaryTokushige7JointBanks` + `TernaryTokushige7JointBankFacts`: `C₃` orbit representatives for sizes 1–2, full banks for sizes 3–10, verified by fast SWAR `bankValidFastOK` in 12.4s.
   - `TernaryTokushige7JointCertA`–`H` + `TernaryTokushige7JointShapes`: 8 balanced buckets proving all 32 joint shape certificates (`41,499` packed multiplications, `41,659` DFS calls total) → `Tokushige7.jointCerts_checked`.
   - `TernaryTokushige7JointResidualData`: 16 balanced subtrees (`≤ 255` entries / `≤ 8` levels each) assembled into `residualJT` (2,444 residual codes) + `jointShapeT`.
4. **`TernaryTokushige7JointResidual.lean` (197 lines):** Tree-recursive `stAllVals` checks (`residualLookupTree` and `residualValidTree`, 38.1s combined) verify coverage and validity of all 2,444 residual profiles → **`Tokushige7.residual7_proved : Residual7`**, **`Tokushige7.statement7 : Statement 7`**, **`Tokushige7.burningNumber_22 : BurningNumberIs 22 16`**, and **`TokushigeProblem.burningNumber_22 : BurningNumberIs 22 16`**.
5. **`TernaryTokushige1DEnv.lean` (475 lines):** `k`-parametric 1D adjoint upper-envelope verifier instantiating `TernaryTokushigeJointEnv.ip_convNest_le_of_envChain` at `w = 36`, `L = 3k + 1` with `winVal_eq_ip`, reusing `Tokushige7.bankOf7` (`1 ≤ s ≤ 22`) via `Tokushige7.bankFacts_all` to prove `statement_of_env1DCerts` and `statement_of_env1DBlocks` for arbitrary `k ≥ 2`.
6. **`TernaryTokushige8Shapes`, `TernaryTokushige8`, `TernaryTokushige9Shapes`, `TernaryTokushige9`:** Certify 180 shapes for `k = 8` (`acceptedShapes8`, 450,288 / 13,884,156 raw profiles) and 136 shapes for `k = 9` (`acceptedShapes9`, 253,638 / 30,260,340 raw profiles), proving `statement8_accepted`, `statement8_blocks`, `statement8_certified`, `statement8_iff_remaining : Statement 8 ↔ Remaining8`, and the exact `k = 9` counterparts.

### 15.4 Definitions and statements as printed by Lean

From `Probe296L.lean` compiled under `lean --trust=0` against the freshly built `.olean`s:

```lean
def TokushigeProblem.Statement : Nat → Prop :=
fun k =>
  ∀ (u : Fin (3 * k + 1) → List Digit),
    (∀ (j : Fin (3 * k + 1)), (u j).length = 3 * k + 1) →
      ∃ w, w.length = 3 * k + 1 ∧ ∀ (j : Fin (3 * k + 1)), g3 (3 * k + 1) (u j) w < 3 * (↑j + 1)
def TokushigeProblem.BurningNumberIs : Nat → Nat → Prop :=
fun n b => HasHammingBurningCover n b ∧ ∀ (l : Nat), l < b → ¬HasHammingBurningCover n l
theorem Tokushige7.statement7 : Statement 7 :=
statement7_iff_residual.mpr residual7_proved
theorem TokushigeProblem.burningNumber_22 : BurningNumberIs 22 16 :=
Tokushige7.burningNumber_22
def Tokushige8.Remaining8 : Prop :=
∀ (u : Fin 25 → Word),
  (∀ (j : Fin 25), List.length (u j) = 25) →
    ¬shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes8 →
      ∃ w, List.length w = 25 ∧ ∀ (j : Fin 25), g3 25 (u j) w < 3 * (↑j + 1)
def Tokushige9.Remaining9 : Prop :=
∀ (u : Fin 28 → Word),
  (∀ (j : Fin 28), List.length (u j) = 28) →
    ¬shapeOf (profile (u 0) (u 1) (u 2)) ∈ acceptedShapes9 →
      ∃ w, List.length w = 28 ∧ ∀ (j : Fin 28), g3 28 (u j) w < 3 * (↑j + 1)
```

### 15.5 Fresh build at `10ac8d707`

Built with Lean `v4.35.0` (`lean --trust=0`) on `dominic` into `/root/projects/math/scratch/verify-296-cache/out/` (with the full pre-existing `k = 7` dependency chain of 90 modules freshly compiled from an empty output directory earlier in the same session, and all 24 tranche-4 modules deleted and freshly rebuilt cleanly in a single sequential pass). All 24 tranche-4 compilations exited with status `0` and **zero warnings** (`ZERO_WARNINGS_24_OF_24`), total `366.1s`:

| Module | `lean --trust=0` | `leanchecker` | Exit | Warnings |
|---|---:|---:|---:|---:|
| `Mathproofs.Combinatorics.TernaryPackedCoeff` | 1.3s | 1.36s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushigeJoint` | 2.2s | 1.80s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushigeJointBlocks` | 2.1s | 1.41s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushigeJointEnv` | 3.0s | 2.01s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushigeJointCheck` | 2.8s | 1.93s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointKernels` | 57.3s | 57.91s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointBanks` | 1.4s | 1.24s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointBankFacts` | 12.4s | 11.77s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertA` | 9.0s | 9.10s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertB` | 5.5s | 5.54s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertC` | 19.9s | 19.77s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertD` | 15.3s | 14.36s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertE` | 45.1s | 44.98s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertF` | 34.0s | 32.88s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertG` | 31.1s | 29.67s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointCertH` | 29.4s | 27.09s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointShapes` | 1.2s | 1.27s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointResidualData` | 4.5s | 1.34s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige7JointResidual` | 38.1s | 36.17s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige1DEnv` | 4.2s | 1.54s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige8Shapes` | 22.9s | 18.92s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige8` | 1.1s | 1.30s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige9Shapes` | 21.3s | 18.61s | 0 / 0 | 0 |
| `Mathproofs.Combinatorics.TernaryTokushige9` | 1.1s | 1.30s | 0 / 0 | 0 |
| **Total (24 tranche-4 modules)** | **366.1s** | **342.27s** | **24/24** | **0** |

**Generator determinism checks (exit code `0` for both):**
- `generate_tokushige7_joint.py` regenerated into `/root/projects/math/scratch/verify-296-cache/regen-test`: **13/13** generated `.lean` files byte-for-byte `IDENTICAL` (`cmp -s`).
- `generate_tokushige_1d_env.py` regenerated into `/root/projects/math/scratch/verify-296-cache/regen-1d-test`: **2/2** generated `.lean` files (`TernaryTokushige8Shapes.lean`, `TernaryTokushige9Shapes.lean`) byte-for-byte `IDENTICAL` (`cmp -s`).

### 15.6 Source scan (24 tranche-4 `.lean` modules + `Combinatorics.lean`)

Command:
```sh
grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|ofReduceBool|#eval)\b' \
  lean/Mathproofs/Combinatorics.lean <all 24 tranche-4 .lean files>
```
Result: **0 matches** (`CLEAN_0_MATCHES`, exit code `1` from grep = no matches).

`set_option` scan across the same 25 files: only 4 local `set_option ... in` directives in the preserved WIP foundation modules `TernaryTokushigeJoint.lean` (lines 281, 383, 401: `exponentiation.threshold 1000`, `maxRecDepth 4000`) and `TernaryTokushigeJointBlocks.lean` (line 221: `maxRecDepth 10000`). **Zero `set_option`** in all other 22 tranche-4 modules.

### 15.7 Axioms

Direct `#print axioms` output from fresh compilation of `TernaryTokushige7JointResidual`, `TernaryTokushige8`, and `TernaryTokushige9`:

```
'Tokushige7.residual7_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.statement7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige7.burningNumber_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 15.8 Replay with `leanchecker`, axiom sweep and statement probes

- **`leanchecker` (v4.35.0):** Ran individually on all 24 tranche-4 modules against `/root/projects/math/scratch/verify-296-cache/out`; **24/24 exited with status `0`** (`342.27s` total; per-module table in §15.5).
- **Axiom sweep (`Sweep296L.lean`, Appendix F.2, `SWEEP_RC=0`):**
  - `SWEEP: 2616 constants (1644 theorems, 948 definitions, 24 other) in 24 lane modules`
  - `SWEEP: axiom declarations in lane modules: []`
  - `SWEEP: opaque constants in lane modules: []`
  - `SWEEP: union of axioms used by all lane constants: [Classical.choice, Quot.sound, propext]`
  - `SWEEP: constants depending on a non-standard axiom: 0 []`
- **Statement fidelity and non-vacuity probes (`Probe296L.lean`, Appendix F.1, `PROBE_RC=0`):**
  - Unfolds `Statement 7` (`probe_statement7_def`, `probe_statement7_unconditional`) and `BurningNumberIs 22 16` (`probe_burningNumber22_def`, `probe_burningNumber22_unconditional`).
  - Verifies `jointCerts` has 32 distinct shapes summing to 22 with parts in `[1, 10]` (`probe_jointCerts_32`), applies unconditional `Tokushige7.statement7` to `uZero22` (`probe_nonvacuous_statement7`), and confirms `statement7_iff_residual`, `statement7_iff_remaining`, and `statement7_iff_uncertified` remain intact (`probe_preserved_k7`).
  - Verifies `acceptedShapes8` (180 distinct sorted positive partitions of 25 of length `≤ 9`) and `acceptedShapes9` (136 distinct sorted positive partitions of 28 of length `≤ 9`), demonstrates non-vacuity of `statement8_accepted` on shape `[3, 22]`, `Remaining8` on shape `[25]`, `statement9_accepted` on shape `[9, 9, 10]`, and `Remaining9` on shape `[28]`, and verifies `statement8_iff_remaining` and `statement9_iff_remaining`.
  - All 13 probe theorems depend only on `[propext, Classical.choice, Quot.sound]` (or no axioms).

### 15.9 The exact remaining gap

- **C1 (`Statement 7`) and C4 (all 8 headline burning numbers + `b(H(22,3)) = 16`):** **CLOSED unconditionally.**
- **C2 (`Statement 8`):** Reduced by `Tokushige8.statement8_iff_remaining` to `Tokushige8.Remaining8`, covering the 13,433,868 of 13,884,156 raw profiles whose uncoalesced shape is not among the 180 shapes of `acceptedShapes8`. Closing full `Statement 8` requires extending the 2-colour joint encoding (`TernaryTokushigeJoint`/`JointBlocks`/`JointCheck`) parametrically to `D = 26`, `W = 36` for the remaining 737 shapes of `K8-GOOD-SHAPES.tsv` (plus `bank23..25` for the 4 shapes with parts > 22), formalizing the 885,793-profile normal-form walk, and proving the single split-block profile `(2,2,2,2,2,2,4,4,5)`.
- **C3 (`Statement 9`):** Reduced by `Tokushige9.statement9_iff_remaining` to `Tokushige9.Remaining9`, covering the 30,006,702 of 30,260,340 raw profiles whose uncoalesced shape is not among the 136 shapes of `acceptedShapes9`. Closing full `Statement 9` requires the `k`-parametric 2-colour joint encoding at `D = 29`, `W ≥ 40` for the 1,463 shapes of `K9-GOOD-SHAPES.tsv`, the normal-form walk over 30,260,340 raw profiles, and the 9 split-block profiles.

### 15.10 Paper

- Updated `preprints/ternary-hamming-burning-December-9-2026/paper.tex` with Theorems 11 (`thm:k7full`, unconditional `Statement 7` and `b(H(22,3)) = 16`) and 12 (`thm:k89`, `Statement 8` 180 shapes and `Statement 9` 136 shapes), Sections 11 (`sec:k7joint`) and 12 (`sec:k89`), updated module counts (278 modules), updated Table 1, updated Section 13 (`sec:verification`), updated Section 14 (`sec:notcovered`), and Mellino `k = 6` prior-art citation (`\bibitem{mellino}`, `arXiv:2611.01429v1` / `https://hexagonmath.org/2611.01429v1`).
- Verified all 32 newly cited Lean declaration names in `paper.tex` against the compiled Lean environment (`CheckPaperNames.lean`, `CHECK_RC=0`).
- **Historical PDF notice:** `dominic` has only bare `texlive-base`/`texlive-binaries` (`pdftex`/`xetex`/`luatex` plain TeX) and lacks `pdflatex`, `latex.ltx`, `article.cls`, `tectonic`, `latexmk`, or any TeX Docker image; standing rules prohibit unauthorized fresh software installs. Following `math-proofs` precedent (`CONTENTS.md`, `preprints/erdos-straus-identity-217mod264-October-3-2026/README.md`), the committed 23-page PDF (`preprints/ternary-hamming-burning-December-9-2026/paper.pdf`, sha256 `aeb08c57f686d580060295b80df451cfc04b3baf0aaa58f77a29a6c0a7ae147c`) is preserved intact as the historical December 10 tranche-3r build, and `preprints/ternary-hamming-burning-December-9-2026/README.md` and `CONTENTS.md` clearly mark it historical pending PDF regeneration on a TeX-equipped host (e.g., `bakkie`).

### 15.11 Files, commits and CI

Tranche-4 commits on `peter/hamming-burning-12-ternary-20261204` (and mirrored on `lane/math-verify-296-wip-20261210`):
- `4e00cdd3a` / `84fc2819b`: preserved prior WIP (`TernaryPackedCoeff`, `TernaryTokushigeJoint`, `TernaryTokushigeJointBlocks`, joint data tables).
- `e474b626c` / `ee08bb859`: SWAR adjoint upper-envelope BnB framework, all 32 `k = 7` joint shape certs, unconditional `Tokushige7.statement7` and `TokushigeProblem.burningNumber_22` (removed infeasible `JointCert0..31` and stray `Bench296L.lean`).
- `10ac8d707`: `k`-parametric `TernaryTokushige1DEnv`, `TernaryTokushige8Shapes`, `TernaryTokushige8`, `TernaryTokushige9Shapes`, `TernaryTokushige9`, `generate_tokushige_1d_env.py`, and `Mathproofs/Combinatorics.lean` (79 imports, 278 PR #296 modules).
- Recording commit: updates `preprints/ternary-hamming-burning-December-9-2026/{paper.tex,README.md}`, `CONTENTS.md`, and `VERIFY-296.md` (§15 and Appendix F).

**GitHub Actions `Lean Action CI`:**
- **At `ee08bb859`** (unconditional `Statement 7` and `b(H(22,3)) = 16`):
  - Push run `49054459354`: **SUCCESS** (2026-12-13 02:05:00–03:09:27 UTC).
  - Pull-request run `49054464419`: **SUCCESS** (2026-12-13 02:05:03–03:09:21 UTC).
- **At `10ac8d707`** (adds `Statement 8` 180 shapes and `Statement 9` 136 shapes; full repository build, `Build completed successfully (19082 jobs)`):
  - Push run `49056892489`: **SUCCESS** (2026-12-13 02:32:40–04:05:28 UTC).
  - Pull-request run `49056895647`: **SUCCESS** (2026-12-13 02:32:42–03:50:40 UTC).
  - WIP branch push run `49055445541`: **SUCCESS** (2026-12-13 02:16:09–03:22:30 UTC).
- Excerpt from CI log `49056892489`:
  ```
  'Tokushige8.statement8_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tokushige9.statement9_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tokushige7.statement7' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tokushige7.burningNumber_22' depends on axioms: [propext, Classical.choice, Quot.sound]
  'TokushigeProblem.burningNumber_22' depends on axioms: [propext, Classical.choice, Quot.sound]
  Build completed successfully (19082 jobs).
  ```

## 16. Fifth formalization lane (math-formalize5r-296, 2026-12-13)

### 16.1 Brief and outcome

Executed Tranche 5 (`math-formalize5r-296`) on `dominic` in worktree `/root/projects/math/math-proofs/worktrees/math-verify-296-agy`, discharging both remaining headline gaps (`Tokushige8.Remaining8` and `Tokushige9.Remaining9`) unconditionally without altering or weakening any prior theorem.

1. **Shared `k`-parametric core (`f81c41951`, extended in `2be267f0f`):**
   - `TernaryTokushigeJointK.lean` (`3,125` lines): `k`-parametric two-colour joint encoding (`diffCodeK`, `jointDistFast_eq_enc`), full and `S₃`-reduced symmetry banks (`JointBankFactsK`, `jointBankFactsK_of_allOK`), memory-bounded chunked verification for large banks (`jointBankChunkOK`, `jointBankFactsK_of_chunks`), and general `ShapeCertified` soundness (`statement_of_shapeCertified_ordinary`, `statement_of_shapeCertified_blocks`).
   - `TernaryTokushigeSliceBnB.lean` (`1,374` lines): tail-passing polynomial-slice branch-and-bound (`SliceDAGChain`, `SelTail`, `exists_perm_chain_suffix`, `bnbSliceTail_sound`, `win2D_bound_of_bnbSliceTail`, `win2D_bound_of_bnbSliceTail_sym`), eliminating redundant full-polynomial multiplications and equal-size ordering work in the Lean kernel.
   - `TernaryTokushigeSplitBlocks.lean` (`394` lines): `9 × 9` transport-matrix coordinate splitting (`FirstBandsSplit`, `firstBandsSplit_of_ok`, `exists_relabel_of_split`, `statement_of_shapeCertified_split`) for profiles that cannot be solved by whole-type coalescing alone.
   - `TernaryTokushigeWalkK.lean` (`2,309` lines): balanced `KeyTree` lookup for both good and bad shapes, `O(N log N)` zero-walk partition completeness check (`allPartsCoveredTree`, `sortByKey`), 48-bit packed `CanonMax` walk certificates (`checkMerge2_sound`, `checkCoalU_sound`, `leafOK_sound`), per-slot-1 splitting (`walk7`, `badShapeCovered_of_picks`) for shapes with more than 800 profiles (group sizes in §17.2), and top-level assembly (`statement_of_walkK_tree`).
2. **Unconditional `Statement 8` (`k = 8, n = 25`, `14c792eb5`, optimized in `2be267f0f`):**
   - `48` new generated modules (`TernaryTokushige8Banks`, `BankChecksA..D`, `BankFacts`, `Env1DA..B`, `Env2D00..12`, `Shapes1D`, `JointCert01..12`, `AllShapes`, `WalkData`, `Walk01..10`, `WalkAll`, `Split`) + extended `TernaryTokushige8.lean`.
   - Certifies all **917 good shapes** (`180` Tranche-4 1D + `4` new pure-1D using `bank1D8_23..25` + `498` 0-branch 2D + `235` BnB 2D at `(stride, w) = (26, 30)`, `1,674,504` BnB mults; `10,044` 1D and `12,309` 2D non-root DAG steps).
   - Proves `allPartsCovered8` over all **1,291** partitions of 25 into `≤ 9` parts, walks all **374 bad shapes** across **154,190 `CanonMax` profiles** (`134,915` `merge2` + `19,274` `coalU` + `1` residual across `10` walk shards / `1,032` theorems), and proves `res8_solvable` for `[5, 4, 4, 2, 2, 2, 2, 2, 2]` (transported to certified shape `[1, 2, 2, 2, 3, 3, 3, 4, 5]`) → **`Tokushige8.statement8`** and **`Tokushige8.remaining8_proved`**.
3. **Unconditional `Statement 9` (`k = 9, n = 28`), `b(H(28,3)) = 20`, and `ProblemCases789` (`2be267f0f`):**
   - `80` new generated modules (`TernaryTokushige9Banks`, `BankChecksA..I`, `BankFacts`, `BankSyms`, `Env1DA..C`, `Env1DHi`, `Env2D00..14`, `Shapes1D`, `JointCert01..24`, `AllShapes`, `WalkData`, `Walk01..20`, `WalkAll`, `Split`) + extended `TernaryTokushige9.lean`.
   - Certifies all **1,463 good shapes** (`136` Tranche-4 1D + `27` new pure-1D [4 at `w = 36`, 23 high-mass at `w = 41` in `Env1DHi` with `330` DAG steps] + `708` 0-branch 2D + `592` BnB 2D at `(stride, w) = (29, 36)`, `11,481,684` BnB mults across 24 buckets; `14,996` `w = 36` 1D and `25,866` 2D non-root DAG steps).
   - `TernaryTokushige9BankSyms.lean` defines **3,194 named bank entry constants** (`2,555` `b9_*_*` + `639` `s9_*_*`, linked to `bank2D9` / `bankS3_9` by `rfl`), avoiding the Lean 4.35 kernel big-`Nat`-literal `expr_hash` cliff and speeding up `9JointCert01..24` by **>11×** (`39–60s` per bucket, ~18.5 min sequential total vs ~3.4 hours unoptimized).
   - Proves `allPartsCovered9` over all **2,194** partitions of 28 into `≤ 9` parts, walks all **731 bad shapes** across **420,206 `CanonMax` profiles** (`369,286` `merge2` + `50,911` `coalU` + `9` residuals across `20` walk shards / `2,288` theorems), and proves `res9_solvable` for all 9 split-block residual profiles → **`Tokushige9.statement9`**, **`Tokushige9.remaining9_proved`**, **`Tokushige9.burningNumber_28`**, **`TokushigeProblem.burningNumber_28`**, and **`TokushigeProblem.problemCases789_proved`**.
4. **CI memory-footprint engineering (`2be267f0f`):**
   - Earlier WIP CI run `49083494651` on `14c792eb5` OOM'd `ubuntu-latest` (16 GB RAM, 4 vCPUs) due to monolithic walk and large-bank checks (`8Walk01`: `10.75 GB`, `9Walk01`: `12.69 GB`, `9WalkAll`: `14.26 GB`, `9BankChecksG`: `7.69 GB`).
   - Per-slot-1 `walk7` splitting, `O(N log N)` `allPartsCoveredTree`, and chunked `jointBankFactsK_of_chunks` cut peak RSS to **`2.35 GB`** (`8Walk01`), **`2.39 GB`** (`9Walk01`), **`<1 GB`** (`9WalkAll`, `9.5s`), and **`3.05 GB`** (`9BankChecksG`, `126s`), making 16 GB CI completely safe under `-j 4`.
5. **Clean union merges of `origin/master` (`ff4443e98`, `8f251dc1a`):**
   - Merged `origin/master` @ `c27af0180` (PRs #138, #142, #318, #145; commit message noted `c8d61c150`, actual second parent `c27af0180`) cleanly with a strict union on `CONTENTS.md` in `ff4443e98`.
   - Merged subsequent `origin/master` @ `992c75ee9` (PR #144, `LinearC3`, zero overlap with `Mathproofs/Combinatorics`) cleanly with zero conflicts in `8f251dc1a`. Verified `git rev-list --count HEAD..origin/master = 0`.

### 16.2 Definitions and statements verified by `Probe296M.lean`

`Probe296M.lean` (Appendix G.1, `lean --trust=0`, `rc=0`) unfolds and checks:
- Unconditional `Tokushige7.statement7`, `Tokushige8.statement8`, and `Tokushige9.statement9` directly against literal `∀ u : Fin (3k+1) → List Digit, ...` quantifiers.
- Unconditional `TokushigeProblem.problemCases789_proved : ProblemCases789`, `TokushigeProblem.burningNumber_22`, `burningNumber_of_statement 8 (by decide) Tokushige8.statement8 : BurningNumberIs 25 18`, `TokushigeProblem.burningNumber_28 : BurningNumberIs 28 20`, and `TokushigeProblem.sixBurningNumbers`.
- Discharged `Tokushige8.remaining8_proved : Remaining8`, `Tokushige9.remaining9_proved : Remaining9`, and preserved Tranche-4 equivalences `(Statement 7 ↔ Residual7) ∧ (Statement 8 ↔ Remaining8) ∧ (Statement 9 ↔ Remaining9)`.
- Kernel-verified shape/tree/residual counts: `goodShapes8.length = 917 ∧ badShapes8.length = 374 ∧ goodTree8.vals.length = 917 ∧ badTree8.vals.length = 374 ∧ res8.length = 1` (`probe_k8_counts`), and `goodShapes9.length = 1463 ∧ badShapes9.length = 731 ∧ goodTree9.vals.length = 1463 ∧ badTree9.vals.length = 731 ∧ res9.length = 9` (`probe_k9_counts`).
- Non-vacuity on concrete centre lists `uZero8`, `uZero9`, and the concrete unique `k = 8` split-block centre list `uSplit8` (`profile = [5, 4, 4, 2, 2, 2, 2, 2, 2] ∈ res8`, solved by `res8_solvable`).

### 16.3 Fresh build (`lean --trust=0`) and zero warnings at `ff4443e98`

All 134 Tranche-5 scoped modules (`299,400` lines of Lean) and the umbrella `Mathproofs.Combinatorics` were compiled with Lean `v4.35.0` (`lean --trust=0`) into `/root/projects/math/scratch/verify-296-cache/out/`. The final full rebuild pass compiled `125` modules sequentially in **`5,095.0s`** (`1h 25m 0s`, `ALL_OK built=125/418 total=5095.0s`, rc=0; the other 10 Tranche-5 modules — the 4 core modules, `8Banks`, `9Banks`, `8WalkData`, `9WalkData`, `8Walk01`, `9Walk01` — had been freshly built under `lean --trust=0` immediately prior in the same session):
- `8BankChecksA..D` + `8BankFacts`: `60.5s`, `56.6s`, `121.7s`, `37.7s`, `2.5s` (`279.0s`).
- `8Env1DA..B` + `8Env2D00..12` + `8Shapes1D`: `21.5s`, `42.9s`, `7.3–15.6s` each, `1.9s`.
- `8JointCert01..12` + `8AllShapes`: `27.7–79.3s` each, `1.7s`.
- `8Walk02..10` + `8WalkAll` + `8Split` + `TernaryTokushige8`: `38.6–68.6s` each, `10.4s`, `8.4s`, `2.0s`.
- `9BankSyms` + `9BankChecksA..I` + `9BankFacts`: `15.7s`, `31.1–138.5s` each, `3.4s`.
- `9Env1DA..C` + `9Env1DHi` + `9Env2D00..14` + `9Shapes1D`: `22.4s`, `47.6s`, `50.2s`, `6.4s`, `19.6–41.3s` each, `7.0s`.
- `9JointCert01..24` + `9AllShapes`: `39.4–60.4s` each (`~18.5 min` total), `2.7s`.
- `9Walk02..20` + `9WalkAll` + `9Split` + `TernaryTokushige9` + `Mathproofs.Combinatorics`: `51.6–66.9s` each, `9.5s`, `57.5s`, `3.3s`, `64.4s`.
- **Warnings scan across all 135 module build logs (`134` Tranche-5 modules + `Mathproofs.Combinatorics`):** **`0` warnings** (`Checked 135 logs: missing=0, warnings=0`).

### 16.4 Generator determinism (`cmp -s`, `128/128` byte-for-byte match)

Recompiled both C++ planners (`plan_k8_shapes.cpp` in `5.85s`, `plan_k9_shapes.cpp` in `66.90s`) and ran all four Python generators (`generate_tokushige8_shapes.py`, `generate_tokushige8_walk.py`, `generate_tokushige9_shapes.py`, `generate_tokushige9_walk.py`) into a clean temporary directory `/root/projects/math/scratch/verify-296-cache/det_check`, comparing every emitted file with `cmp -s` against `lean/Mathproofs/Combinatorics/`:
- Result: **`DETERMINISM_ALL_MATCH: 128/128 generated Lean files match byte-for-byte (cmp -s rc=0)!`**

### 16.5 Source hygiene scan (134 Tranche-5 modules)

Scanned all 134 Tranche-5 modules for `sorry`, `admit`, `native_decide`, `\baxiom\b`, `unsafe`, `implemented_by`, `extern`, `ofReduceBool`, `#eval`, and `set_option`:
- Result: **0 code matches** (only the English words "admit"/"admitting" inside three module docstrings). Zero `set_option` directives across all 134 Tranche-5 modules.

### 16.6 Axioms and full constant sweep (`Sweep296M.lean`)

Direct `#print axioms` output from `TernaryTokushige8.lean` and `TernaryTokushige9.lean` build logs:

```
'Tokushige8.statement8_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.remaining8_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9_iff_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.remaining9_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.burningNumber_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.problemCases789_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Full environment sweep (`Sweep296M.lean`, Appendix G.2, `rc=0`):
```
SWEEP: 256218 constants (178550 theorems, 77642 definitions, 26 other) in 134 lane modules
SWEEP: modules with 0 constants: []
SWEEP: axiom declarations in lane modules: []
SWEEP: opaque constants in lane modules: []
SWEEP: union of axioms used by all lane constants: [Classical.choice, Quot.sound, propext]
SWEEP: constants depending on a non-standard axiom: 0 []
```

### 16.7 Replay with `leanchecker` (v4.35.0)

Ran `leanchecker` (Lean v4.35.0, `LEAN_SYSROOT=/root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0`, sequential pinned 1 core via `taskset -c 15 nice -n 10`) individually against `/root/projects/math/scratch/verify-296-cache/out` on every one of the **134** declaration-bearing Tranche-5 modules (`lean/Mathproofs/Combinatorics/TernaryTokushige{JointK,SliceBnB,SplitBlocks,WalkK,8*,9*}.lean`). Full log preserved at `/root/projects/math/scratch/verify-296-cache/leanchecker_tranche5.log`:

- **Result:** **`134/134` exited with status `0`**, total replay time **`4,749.21s`** (`79.2 min`), slowest single module `TernaryTokushige9BankChecksG` (`114.75s`).
  - Core (4 modules: `JointK`, `SliceBnB`, `SplitBlocks`, `WalkK`): `31.78s` (`6.55–9.47s`).
  - `k = 8` Banks/Facts (6 modules): `333.87s` (`6.79–94.83s`).
  - `k = 8` Envelopes/1D (16 modules): `157.39s` (`6.68–15.88s`).
  - `k = 8` JointCert/AllShapes (13 modules): `544.61s` (`7.61–69.31s`).
  - `k = 8` Walk/Split/Main (14 modules): `637.49s` (`6.88–85.82s`).
  - `k = 9` Banks/Syms/Facts (12 modules): `716.82s` (`6.41–114.75s`).
  - `k = 9` Envelopes/1D (20 modules): `273.56s` (`7.54–18.72s`).
  - `k = 9` JointCert/AllShapes (25 modules): `684.15s` (`6.46–42.52s`).
  - `k = 9` Walk/Split/Main (24 modules): `1,369.54s` (`7.31–103.06s`).
- **Import-only umbrella note:** Consistent with §§11–15, `lean/Mathproofs/Combinatorics.lean` contains zero declarations (verified via `grep -vE '^\s*(import |--|/-|$)' lean/Mathproofs/Combinatorics.lean`: 0 lines); it was compiled cleanly under `lean --trust=0` (`64.4s`, 0 warnings), imported in `Sweep296M.lean` (`rc=0`, `320.76s` re-run) and `CheckPaperNames5.lean` (`rc=0`, `100.08s`), and built cleanly in CI.

### 16.8 Exact remaining gap

- **NONE.** Headlines **C1 (`Statement 7`)**, **C2 (`Statement 8`)**, **C3 (`Statement 9` + `b(H(28,3)) = 20`)**, and **C4 (all 8 burning numbers + `n = 22, 28`)** are all unconditionally proved in Lean with zero external hypotheses, and `paper.pdf` is freshly compiled matching `paper.tex` verbatim (§16.10).
- **Outside PR #296 scope:** `k = 6` (covered independently by A. Mellino, `arXiv:2611.01429v1`; no priority claimed), `k ≥ 10`, and general `n`.

### 16.9 Paper, `README.md`, and `CONTENTS.md`

- Updated `preprints/ternary-hamming-burning-December-9-2026/paper.tex` with Theorem~\ref{thm:k89full}, Table~\ref{tab:k789}, Section~\ref{sec:k89full}, updated module count (`410` ternary/Hamming modules), updated Table~\ref{tab:lean} (widened to `0.82\textwidth` at `\footnotesize` with `[htbp]` placement), updated Section~\ref{sec:verification} (`Fifth formalization lane`, recording the exact `134/134` `4,749.21s` `leanchecker` replay), updated Section~\ref{sec:notcovered}, and clean `\IfFileExists` preamble fallbacks (so full TeX Live hosts use `T1`/`lmodern`/`booktabs`/`hyperref` identically while minimal `texlive-latex-base` builds cleanly with Type 1 Computer Modern and `\pdfinfo`).
- Mechanically verified **all `211` unique `\lean{...}` declarations** (`156` namespaced + `55` short) across the entire `paper.tex` against the compiled `Mathproofs.Combinatorics` environment (`CheckPaperNames5.lean`, `rc=0`, `100.08s`).
- Updated `preprints/ternary-hamming-burning-December-9-2026/README.md` and `CONTENTS.md` (strictly preserving all merged `origin/master` entries, including PR #144).

### 16.10 Compiled PDF at the merged PR head (superseded by §17.4)

- Rebuilt `preprints/ternary-hamming-burning-December-9-2026/paper.pdf` directly from `paper.tex` using the pre-installed local TeX Live 2023 container (`alexgshaw/overfull-hbox:20251031`, `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` × 3 passes, exit code `0`, zero fresh software installs):
  - **Pages:** `29` (Letter `612 x 792 pts`; Table 1 on page 6, Table 6 on page 21, Fifth formalization lane on pages 26–27, References on page 29).
  - **File size:** `454,346` bytes.
  - **SHA-256:** `9c83fc8d9c11cf8a113ea17e58e969a400946a2b5b53ea115e09682e445be37a`.
  - **Diagnostics:** Pass-3 log scan `grep -iE "warning|undefined|overfull|error|!" pass3.log` returned **0 matches** (`NONE`); `pdffonts` confirms **25/25 embedded Type 1 vector fonts** (`0` Type 3 bitmap fonts); visually verified rendered PNGs (`pdftoppm -png -r 150`) of pages 6, 20, 21, 26, 27, and 29.

### 16.11 Commits and GitHub Actions CI

Tranche-5 commits on `peter/hamming-burning-12-ternary-20261204` (and mirrored on `lane/math-verify-296-wip-20261210`):
- `f81c41951`: Shared `k`-parametric core (`TernaryTokushigeJointK`, `TernaryTokushigeSplitBlocks`, `TernaryTokushigeWalkK`).
- `14c792eb5`: Unconditional `Tokushige8.statement8` (`k = 8, n = 25`, 48 new modules).
- `2be267f0f`: Unconditional `Tokushige9.statement9` (`k = 9, n = 28`), `b(H(28,3)) = 20`, `ProblemCases789`, `TernaryTokushigeSliceBnB` + `BankSyms` (>11× speedup), and CI memory-footprint optimizations across both `k = 8` and `k = 9` (81 new modules + umbrella).
- `ff4443e98`: Clean union merge of `origin/master` (`c27af0180`, bringing in PRs #138, #142, #318, #145).
- `8f251dc1a`: Clean merge of `origin/master` (`992c75ee9`, bringing in PR #144 `LinearC3`, zero conflicts).
- Recording commit: updates `preprints/ternary-hamming-burning-December-9-2026/{paper.tex,paper.pdf,README.md}`, `CONTENTS.md`, and `VERIFY-296.md` (§16 and Appendix G).

**GitHub Actions `Lean Action CI`:**
- Commit `f81c41951` (WIP push): run `49072562715` — **SUCCESS** (`1h 39m 49s`).
- Commit `ff4443e98` (full Tranche-5 Lean proof + `origin/master` @ `c27af0180`):
  - PR #296 `pull_request` run **`49106360527`**: **SUCCESS** (`Build completed successfully (19696 jobs).`, `11:54:39Z` → `14:01:10Z`, `2h 06m 31s`, `.lake` cache saved).
  - WIP branch `push` run **`49106356223`**: **SUCCESS** (`Build completed successfully (19696 jobs).`, `11:54:36Z` → `13:50:19Z`, `1h 55m 43s`).
  - PR branch `push` run **`49106357344`**: running on identical commit `ff4443e98` at recording time (full repository build already green via PR run `49106360527` and WIP run `49106356223`).
- Final recording commit (docs + rebuilt `paper.pdf` on top of `8f251dc1a` merging PR #144): CI confirmed after push.

## 17. Resumed verification and corrections to the paper (2026-12-13)

**Verdict — PASS.** Statements 7, 8 and 9 are unconditional. Both remaining-case propositions follow without an additional hypothesis. All eight headline burning numbers and the values at 22 and 28 are proved. The changes in this follow-up concern the presentation and verification of the existing proofs.

### 17.1 Source and build provenance

When work resumed, GitHub showed that #296 had already been merged on 2026-12-13 at 14:54:55 UTC. The PR head `7e3180d7e8aa373bc8ff6989263e96ded63082dc` and the merge `26614aa2e35533e467bae91d7a1f137b60ab1ac0` have the same tree, `f01e6568f9306748be36f76e26d8cb42238ad791`. The worktree was clean. The follow-up is on `lane/math-verify-296-wip-20261210`.

- `git diff --exit-code 7e3180d7e 26614aa2e` and `git diff --exit-code ff4443e98 7e3180d7e -- 'lean/Mathproofs/Combinatorics*'` both exited 0.
- `gh run view 49106357344 -R derekblair/math-proofs --json conclusion` exited 0. This last outstanding run from §16.11 succeeded.
- `gh run list -R derekblair/math-proofs --commit 7e3180d7e8aa373bc8ff6989263e96ded63082dc` exited 0. Runs [49119315074](https://github.com/derekblair/math-proofs/actions/runs/49119315074), [49119310833](https://github.com/derekblair/math-proofs/actions/runs/49119310833) and [49119310807](https://github.com/derekblair/math-proofs/actions/runs/49119310807) succeeded.
- `gh run view 49124365486 -R derekblair/math-proofs --log` exited 0. The [merge build](https://github.com/derekblair/math-proofs/actions/runs/49124365486) recorded `Built` for each of the 410 modules and the umbrella in the PR diff, with zero of those modules marked `Replayed`. Lean 4.35.0 reported `Build completed successfully (19750 jobs).`
- Before edits, all 418 modules in the local import closure had up-to-date outputs. The 134 distinct entries with `rc=0` in the saved `leanchecker_tranche5.log` matched the complete set of declaration-bearing modules changed in tranche 5. All 135 tranche-5 build logs were present and contained no warnings or errors. The wider merge build reported 68 linter and deprecation warnings in 13 earlier modules.

### 17.2 Certificate counts

The corrections below supersede the descriptions in §16 where they differ. The 2D width is the exponent in the packing base. The shape lookup key uses base 16, with the multiplicity of part size `d` in digit `d - 1`. The walk generator splits a shape with more than 800 canonical profiles by its second count. The threshold applies to the whole shape. A single group can be larger.

| k | Partitions into at most nine parts | 2D stride and width | Direct shapes | Walked shapes | Largest group | Single-pair merges | General coalescings | Split profiles |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 1,291 | 26, 30 | 917 | 374 | 1,620 | 134,915 | 19,274 | 1 |
| 9 | 2,194 | 29, 36 | 1,463 | 731 | 2,340 | 369,286 | 50,911 | 9 |

For k = 7, there are 732 partitions of 22 into at most nine parts. The proof walks normal-form profiles directly. The first row of Table 6 now uses the same partition convention for all three values of k. The paper describes the split witnesses without claiming that every alternative coalescing must fail.

Independent enumeration found that the two lookup trees for each of k = 8, 9 are disjoint and cover exactly the partitions. The key stored at every node agrees with the sum of `16 ** (d - 1)` over the parts. Each pair of stride and width arguments in the joint certificates agrees with the corresponding bank theorem (4,178 uses for k = 8 and 10,474 for k = 9). Decoding the 48-bit words in the 648 and 1,537 walk checks gave the counts in the table. The following check of those streams exited 0 from the repository root.

```python
import re
from collections import Counter
from pathlib import Path

root = Path("lean/Mathproofs/Combinatorics")
for k, expected in [(8, (648, 1620, 134915, 19274, 1)),
                    (9, (1537, 2340, 369286, 50911, 9))]:
    lengths, tags = [], Counter()
    for path in root.glob(f"TernaryTokushige{k}Walk[0-9][0-9].lean"):
        for group in re.findall(r"unpackChunks \[(.*?)\]", path.read_text()):
            count = 0
            for size, data in re.findall(r"\((\d+), (0x[0-9a-f]+)\)", group):
                count += int(size)
                x = int(data, 16)
                for _ in range(int(size)):
                    code = x % (1 << 48)
                    tags["split" if code == 0 else "merge" if code % 2 else "coal"] += 1
                    x >>= 48
                assert x == 0
            lengths.append(count)
    assert (len(lengths), max(lengths), tags["merge"], tags["coal"], tags["split"]) == expected
```

With `out` set to a fresh workshop directory, both generators and all comparisons exited 0. The search exited 1 (no matches), so the final test exited 0. The two generators reproduced all 36 files. Compared with the merged tree, only comment lines 6 and 7 changed in 30 shards. The other six files were byte-identical. The two top-level modules also have updated comments about the now-proved remainders. All 32 changed Lean files are byte-identical to the merge outside documentation comments. The source scan found no prohibited tokens in any of the 411 scoped files, including comments.

```bash
for k in 8 9; do
  python3 "research/ternary-hamming-burning-12/tokushige${k}-lean/generate_tokushige${k}_walk.py" --out-dir "$out" || exit 1
done
for f in "$out"/*.lean; do
  cmp -s "$f" "lean/Mathproofs/Combinatorics/${f##*/}" || exit 1
done
git diff --name-only 26614aa2e^1 HEAD -- 'lean/*.lean' > "$out/scope"
test "$(wc -l < "$out/scope")" -eq 411
mapfile -t files < "$out/scope"
rc=0
rg -n '\b(sorry|admit|native_decide|axiom|implemented_by|ofReduceBool|extern)\b' "${files[@]}" || rc=$?
test "$rc" -eq 1
```

### 17.3 Lean recheck

The Lean tree at [`d23c730020cef7e5971f5a58fea6a47a6a27b063`](https://github.com/derekblair/math-proofs/actions/runs/49154825692) differs from the merge only in the comments described above. Under the shared build lock, the three modules below were freshly compiled on the workshop volume in dependency order with Lean 4.35.0. Each command exited 0. The three builds took 64.0, 2.4 and 3.6 seconds, respectively, and the combined probe took 11.4 seconds. The isolated output directory used the earlier build's unchanged declarations for dependencies, including the comment-only walk shards. The root filesystem remained above the 100 GiB floor.

```bash
# LEAN_PATH points to the isolated output tree and the pinned dependency libraries.
for part in 7JointResidual 8 9; do
  m="Mathproofs/Combinatorics/TernaryTokushige$part"
  lean --trust=0 -R lean -o "$out/$m.olean" -i "$out/$m.ilean" "lean/$m.lean" || exit 1
done
lean --trust=0 Recheck296.lean
```

`Recheck296.lean` consists of Appendix G.1 followed by these checks. The original probes test the literal quantifiers, the old equivalences, the burning numbers and non-vacuity. The additional theorems check the corrected partition counts, bank parameters and shape key.

```lean
#check @Tokushige7.statement7
#check @Tokushige8.statement8
#check @Tokushige9.statement9
#check @TokushigeProblem.problemCases789_proved
#check @TokushigeProblem.burningNumber_28
#print axioms Tokushige7.statement7
#print axioms Tokushige8.statement8
#print axioms Tokushige9.statement9
#print axioms Tokushige8.remaining8_proved
#print axioms Tokushige9.remaining9_proved
#print axioms TokushigeProblem.problemCases789_proved
#print axioms TokushigeProblem.burningNumber_22
#print axioms TokushigeProblem.burningNumber_28
#print axioms TokushigeProblem.sixBurningNumbers

#print axioms TernaryCover.ternaryHamming12_burningNumber_ten
#print axioms TernaryCover.ternaryHamming25_burningNumber_eighteen

theorem paper_partition_counts :
    (enumParts 9 22 1).length = 732 ∧
    (enumParts 9 25 1).length = 1291 ∧
    (enumParts 9 28 1).length = 2194 := by decide +kernel

theorem paper_packing8 (s : Nat) (h : 1 ≤ s) (h' : s ≤ 21) :
    JointBankFactsK 26 30 bankS3_8 bank2D8 s := jointBankFacts8_all s h h'

theorem paper_packing9 (s : Nat) (h : 1 ≤ s) (h' : s ≤ 25) :
    JointBankFactsK 29 36 bankS3_9 bank2D9 s := jointBankFacts9_all s h h'

theorem paper_shape_key (l : List Nat) (hl : l.length ≤ 9) (d : Nat) (hd : 1 ≤ d) :
    (shapeKey l / 16 ^ (d - 1)) % 16 = l.count d := shapeKey_digit_eq hl hd

#print axioms paper_partition_counts
#print axioms paper_packing8
#print axioms paper_packing9
#print axioms paper_shape_key
```

Output of the recheck (exit 0)

```text
'probe_statement7_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_statement8_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_statement9_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_problemCases789' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_burningNumber22' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_burningNumber25_from_stmt8' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_burningNumber28' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_sixBurningNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_remaining8_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_remaining9_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_preserved_tranche4' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_k8_counts' does not depend on any axioms
'probe_k9_counts' does not depend on any axioms
'probe_nonvacuous_stmt8' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nonvacuous_stmt9' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_uSplit8_solved' depends on axioms: [propext, Classical.choice, Quot.sound]
statement7 : Statement 7
statement8 : Statement 8
statement9 : Statement 9
problemCases789_proved : ProblemCases789
TokushigeProblem.burningNumber_28 : BurningNumberIs 28 20
'Tokushige7.statement7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.statement8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.statement9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige8.remaining8_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tokushige9.remaining9_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.problemCases789_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.burningNumber_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'TokushigeProblem.sixBurningNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryCover.ternaryHamming12_burningNumber_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'TernaryCover.ternaryHamming25_burningNumber_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'paper_partition_counts' does not depend on any axioms
'paper_packing8' depends on axioms: [propext, Classical.choice, Quot.sound]
'paper_packing9' depends on axioms: [propext, Classical.choice, Quot.sound]
'paper_shape_key' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 17.4 Corrected preprint

The original §16.10 checksum identifies the PDF at the merged PR head. The corrected copy in this branch replaces that PDF. The set of 211 distinct Lean names referenced by the TeX source is unchanged. Rendered pages 21–23 and 27 were inspected for legibility after the edits.

Three runs of `pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex` exited 0 using the existing `alexgshaw/overfull-hbox:20251031` image (TeX Live 2023, working directory `/paper`, `SOURCE_DATE_EPOCH=1797190894`). Pass three had no warnings, undefined references or overfull boxes. `pdfinfo`, `pdffonts`, `pdftotext -layout` and `sha256sum paper.tex paper.pdf` exited 0. The PDF has 29 Letter pages, 455,124 bytes and 25 embedded Type 1 fonts.

```text
c464cd947cc4a8fbb9d4d8bef1e2cd5823f98c33bffbde34ecf6fbabcbab61f0  paper.tex
5d4003261d8b37d8e15f350b90deaefab28650424a49a1f29d3439169a690cf8  paper.pdf
```

## Appendix A — `Probe296.lean` (verbatim)

```lean
import Mathproofs.Combinatorics

/-! Verification lane math-verify-296: statement printout, axiom audit,
and statement-fidelity probes for the Lean content of PR #296.
Not part of the repository's Lean library. -/

open TernaryCover

/-! ## 1. Exact statements of the headline theorems -/
#check @TernaryCover.ternaryHamming12_burningNumber_ten
#check @TernaryCover.ternaryHamming25_burningNumber_eighteen
#check @OneCenterBudget.small_residual_le3
#check @OneCenterBudget.small_residual_le5
#check @FullSignatureResidual.nine_normalized_columns
#check @FullSignatureResidual.permuted_nine_full_signatures
#check @FullSignatureResidual.full_signature_literal_residual_le16
#check @TernaryPhaseBridge.balanced_prefix_all_k

/-! Statement-level definitions -/
#print TernaryCover.HasHammingBurningCover
#print TernaryCover.words
#print TernaryCover.hamming
#print TernaryContingency.differenceWord
#print TernaryContingency.diff
#print TernaryContingency.tally
#print TernaryContingency.wordCounts
#print OneCenterBudget.good
#print OneCenterBudget.goodColor
#print BalancedNine.Band
#print FullSignatureResidual.normalizeColumns
#print FullSignatureResidual.Column

/-! ## 2. Axioms of the headline theorems -/
#print axioms TernaryCover.ternaryHamming12_burningNumber_ten
#print axioms TernaryCover.ternaryHamming25_burningNumber_eighteen
#print axioms OneCenterBudget.small_residual_le3
#print axioms OneCenterBudget.small_residual_le5
#print axioms FullSignatureResidual.nine_normalized_columns
#print axioms FullSignatureResidual.permuted_nine_full_signatures
#print axioms FullSignatureResidual.nine_full_signatures_literal
#print axioms FullSignatureResidual.full_signature_literal_residual_le16
#print axioms TernaryPhaseBridge.balanced_prefix_all_k

/-! ## 3. Sweep: axioms of every constant declared in the 25 PR modules -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let prMods : Array Name := #[
    `Mathproofs.Combinatorics.FullSignatureResidual,
    `Mathproofs.Combinatorics.FullSignatureResidualAdapter,
    `Mathproofs.Combinatorics.FullSignatureResidualBounded,
    `Mathproofs.Combinatorics.HammingBurningAnchors,
    `Mathproofs.Combinatorics.HammingBurningCaseReduction,
    `Mathproofs.Combinatorics.HammingBurningCertificates,
    `Mathproofs.Combinatorics.HammingBurningCoverMass,
    `Mathproofs.Combinatorics.HammingBurningExact12,
    `Mathproofs.Combinatorics.HammingBurningExact25,
    `Mathproofs.Combinatorics.HammingBurningNumerical,
    `Mathproofs.Combinatorics.TernaryBandDisjoint,
    `Mathproofs.Combinatorics.TernaryBandMarginals,
    `Mathproofs.Combinatorics.TernaryCartesianBudget,
    `Mathproofs.Combinatorics.TernaryColumnGrouping,
    `Mathproofs.Combinatorics.TernaryContingency,
    `Mathproofs.Combinatorics.TernaryContingencyNumeric,
    `Mathproofs.Combinatorics.TernaryForcedRows,
    `Mathproofs.Combinatorics.TernaryInitialBands,
    `Mathproofs.Combinatorics.TernaryMultinomial,
    `Mathproofs.Combinatorics.TernaryOneCenterBudget,
    `Mathproofs.Combinatorics.TernaryPairConvolution,
    `Mathproofs.Combinatorics.TernaryPairConvolutionCover,
    `Mathproofs.Combinatorics.TernarySmallResidual,
    `Mathproofs.Combinatorics.TernarySmallResidual4,
    `Mathproofs.Combinatorics.TernarySmallResidual5]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut perMod : Array (Name × Nat) := prMods.map (·, 0)
  let mut total := 0
  let mut theorems := 0
  let mut axiomDecls : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let some k := prMods.findIdx? (· == modName) | continue
    total := total + 1
    perMod := perMod.modify k (fun (m, c) => (m, c + 1))
    if ci matches .thmInfo _ then theorems := theorems + 1
    if ci matches .axiomInfo _ then axiomDecls := axiomDecls.push n
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
    let bad := axs.filter (fun a => !std.contains a)
    unless bad.isEmpty do nonstd := nonstd.push (n, bad)
  for (m, c) in perMod do
    logInfo m!"constants in {m}: {c}"
  logInfo m!"SWEEP: {total} constants ({theorems} theorems) in {prMods.size} PR modules"
  logInfo m!"SWEEP: axiom declarations in PR modules: {axiomDecls}"
  logInfo m!"SWEEP: union of axioms used by all PR constants: {used.qsort (·.toString < ·.toString)}"
  logInfo m!"SWEEP: constants depending on a non-standard axiom: {nonstd.size} {nonstd.toList.take 20}"

/-! ## 4. Statement-fidelity probes -/
namespace Probe296

/-- `words n` is exactly the set of length-`n` ternary words. -/
theorem words_complete (n : Nat) (w : List Digit) : w ∈ words n ↔ w.length = n :=
  TernaryContingency.mem_words_iff_length w n

/-- `hamming` counts the positions (of the common prefix) where two words differ;
for equal-length words this is the Hamming distance. -/
theorem hamming_eq_mismatches (x y : List Digit) :
    hamming x y = ((List.zip x y).filter (fun p => decide (p.1 ≠ p.2))).length := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons p ps ih =>
    cases y with
    | nil => rfl
    | cons q qs =>
      rw [hamming, ih qs, List.zip_cons_cons, List.filter_cons]
      by_cases h : p = q <;> simp [h, bit, Nat.add_comm]

/-- The difference word records `w_j - c_j (mod 3)` coordinatewise. -/
theorem difference_symbol (p q : Digit) :
    TernaryContingency.symCode (TernaryContingency.diff p q) =
      (TernaryContingency.symCode q + 3 - TernaryContingency.symCode p) % 3 :=
  TernaryContingency.diff_code p q

/-- Sanity of the ball-cover definition on H(1,3) = K₃ (burning number 2). -/
theorem k3_not_one : ¬ HasHammingBurningCover 1 1 := by
  rintro ⟨c, hc, hcov⟩
  have h0 := hc 0
  generalize hx : c 0 = x at h0
  match x, h0 with
  | [d], _ =>
    have key : ∀ y : Digit, y ≠ d → False := by
      intro y hy
      obtain ⟨i, hi⟩ := hcov [y] ((words_complete 1 [y]).mpr rfl)
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rw [hx] at hi
      cases d <;> cases y <;> simp_all [hamming, bit]
    cases d
    · exact key .b (by decide)
    · exact key .c (by decide)
    · exact key .a (by decide)

theorem k3_two : HasHammingBurningCover 1 2 := by
  refine ⟨fun _ => [.a], fun _ => rfl, ?_⟩
  intro w hw
  have hl := (words_complete 1 w).mp hw
  match w, hl with
  | [y], _ => exact ⟨0, by cases y <;> simp [hamming, bit]⟩

/-- Problem 12's band predicate is not vacuous: at k = 1 the word equal
to the center violates band 1 (counts (4,0,0) against [1,2]). -/
theorem band_not_vacuous :
    OneCenterBudget.good 1 1 (TernaryContingency.wordCounts
      (TernaryContingency.differenceWord [.a,.a,.a,.a] [.a,.a,.a,.a])) = false := by decide

/-- Tokushige's Problem 12 for k ≤ 5 in finite-list form: any ordered list
u₁,…,u_{3k+1} (here `u i` is the (i+1)-st center) of words of length
n = 3k+1 admits w with every symbol count of w − u_{i+1} in [k+1-(i+1), k+(i+1)]. -/
theorem problem12_le5 (k : Nat) (hk : k ≤ 5) (u : Fin (3*k+1) → List Digit)
    (hu : ∀ i, (u i).length = 3*k+1) :
    ∃ w : List Digit, w.length = 3*k+1 ∧
      ∀ (i : Fin (3*k+1)) (d : Digit),
        k + 1 ≤ TernaryContingency.tally d (TernaryContingency.differenceWord (u i) w) + (i.val+1) ∧
        TernaryContingency.tally d (TernaryContingency.differenceWord (u i) w) ≤ k + (i.val+1) := by
  let centers : Nat → List Digit := fun j =>
    if h : 1 ≤ j ∧ j ≤ 3*k+1 then u ⟨j-1, by omega⟩ else List.replicate (3*k+1) .a
  have hs : ∀ j, (centers j).length = 3*k+1 := by
    intro j
    by_cases h : 1 ≤ j ∧ j ≤ 3*k+1
    · simp only [centers, dif_pos h]; exact hu _
    · simp only [centers, dif_neg h, List.length_replicate]
  obtain ⟨w, hw, hg⟩ := OneCenterBudget.small_residual_le5 k hk centers hs
  refine ⟨w, hw, ?_⟩
  intro i d
  have hi := hg (i.val+1) (by omega)
  have hc : centers (i.val+1) = u i := by
    have h : 1 ≤ i.val+1 ∧ i.val+1 ≤ 3*k+1 := ⟨by omega, by omega⟩
    simp only [centers, dif_pos h]
    congr
  rw [hc] at hi
  simp only [OneCenterBudget.good, OneCenterBudget.goodColor, TernaryContingency.wordCounts,
    Bool.and_eq_true] at hi
  rcases hi with ⟨⟨ha, hb⟩, hcc⟩
  cases d
  · exact of_decide_eq_true ha
  · exact of_decide_eq_true hb
  · exact of_decide_eq_true hcc

/-- The headline burning values as "least k" statements. -/
theorem least12 : HasHammingBurningCover 12 10 ∧ ∀ k, HasHammingBurningCover 12 k → 10 ≤ k :=
  ⟨ternaryHamming12_burningNumber_ten.1, fun k hk =>
    Nat.le_of_not_lt (fun h => ternaryHamming12_burningNumber_ten.2 k h hk)⟩

theorem least25 : HasHammingBurningCover 25 18 ∧ ∀ k, HasHammingBurningCover 25 k → 18 ≤ k :=
  ⟨ternaryHamming25_burningNumber_eighteen.1, fun k hk =>
    Nat.le_of_not_lt (fun h => ternaryHamming25_burningNumber_eighteen.2 k h hk)⟩

end Probe296

#print axioms Probe296.words_complete
#print axioms Probe296.hamming_eq_mismatches
#print axioms Probe296.k3_not_one
#print axioms Probe296.k3_two
#print axioms Probe296.band_not_vacuous
#print axioms Probe296.problem12_le5
#print axioms Probe296.least12
#print axioms Probe296.least25
```

## Appendix B — `Probe296F.lean` and `Sweep296F.lean` (verbatim)

Both files were compiled against the fresh build of §11.5. Neither is part of the repository's Lean library.

`Probe296F.lean`:

```lean
import Mathproofs.Combinatorics.TernaryFourBallBurning
import Mathproofs.Combinatorics.TernaryFourBallLimits

open TernaryCover TokushigeProblem

-- Definitions behind the headline statements, as Lean prints them.
#print TokushigeProblem.Statement
#print TokushigeProblem.g3
#print TokushigeProblem.f3
#print TokushigeProblem.shiftWord
#print TokushigeProblem.addDigit
#print TokushigeProblem.BurningNumberIs
#print TokushigeProblem.ProblemCases789
#print TokushigeProblem.SixBurningNumbers
#print TokushigeProblem.RemainingFourLowerBounds
#print TernaryCover.HasHammingBurningCover
#print FourBall.FineBoundFails

-- Headline theorem statements.
#check @TokushigeProblem.g3_lt_iff
#check @TokushigeProblem.statement_le5
#check @TokushigeProblem.burningNumber_of_statement
#check @TokushigeProblem.burningNumber_20
#check @TokushigeProblem.burningNumber_23
#check @TokushigeProblem.sixBurningNumbers_iff
#check @FourBall.no_cover_of_fine_bound
#check @FourBall.fineBoundFails_15
#check @FourBall.fineBoundFails_18
#check @FourBall.fineBoundFails_21
#check @FourBall.fineBoundFails_24

/-- Probe 1: the headline reads "a burning sequence of length b exists, and every burning
sequence has length at least b". -/
theorem probe_min_20 : HasHammingBurningCover 20 15 ∧ ∀ k, HasHammingBurningCover 20 k → 15 ≤ k :=
  ⟨burningNumber_20.1, fun k hk => Nat.le_of_not_lt fun hlt => burningNumber_20.2 k hlt hk⟩

theorem probe_min_23 : HasHammingBurningCover 23 17 ∧ ∀ k, HasHammingBurningCover 23 k → 17 ≤ k :=
  ⟨burningNumber_23.1, fun k hk => Nat.le_of_not_lt fun hlt => burningNumber_23.2 k hlt hk⟩

/-- Probe 2: the condition `g3 n (u j) w < 3(j+1)` is not vacuous: with `w = u` it fails
at `j = 0` (here `k = 1`, `n = 4`). -/
theorem probe_band_nonvacuous :
    ¬ g3 4 [.a, .a, .a, .a] [.a, .a, .a, .a] < 3 * (0 + 1) := by decide

/-- Probe 3: the four-ball criterion's hypothesis is a strict inequality between the
capacity and the outside count, and it is not vacuous: it fails at `n = 15`. -/
theorem probe_fails_15 :
    ¬ ∀ p : FourBall.Profile, p.total = 15 →
      (ballSlice 15 0 (11-4)).sum <
        mass FourBall.fineStep (PackedBox.inBox (FourBall.caps 15 11)) (FourBall.blocks p)
          (fun _ => 0) :=
  FourBall.not_fine_bound_of_fails FourBall.fineBoundFails_15

open FourBall PackedBox in
/-- Probe 4: the exact numbers quoted in the paper and in the `fineBoundFails_*` docstrings.
Each outside count is the specification-level DP `mass` (equal to the literal word count by
`count_outside_four`), evaluated through `evalSix_mass`; each capacity is `Σ_{r<L-4} |B_r|`. -/
theorem probe_limits_exact :
    mass fineStep (inBox (caps 15 11)) (blocks (0, 0, 0, 3, 6, 6)) (fun _ => 0) = 560790 ∧
    (ballSlice 15 0 7).sum = 594879 ∧
    mass fineStep (inBox (caps 18 13)) (blocks (0, 0, 0, 4, 7, 7)) (fun _ => 0) = 12830769 ∧
    (ballSlice 18 0 9).sum = 24298533 ∧
    mass fineStep (inBox (caps 21 15)) (blocks (0, 0, 0, 5, 8, 8)) (fun _ => 0) = 299535796 ∧
    (ballSlice 21 0 11).sum = 900016103 ∧
    mass fineStep (inBox (caps 24 17)) (blocks (0, 0, 0, 6, 9, 9)) (fun _ => 0) = 7104973680 ∧
    (ballSlice 24 0 13).sum = 31283271005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← evalSix_mass (β := 24) (n := 15) (L := 11) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 3 6 6 rfl]; decide +kernel
  · rw [← fastBallRow_eq_slice]; decide +kernel
  · rw [← evalSix_mass (β := 29) (n := 18) (L := 13) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 4 7 7 rfl]; decide +kernel
  · rw [← fastBallRow_eq_slice]; decide +kernel
  · rw [← evalSix_mass (β := 34) (n := 21) (L := 15) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 5 8 8 rfl]; decide +kernel
  · rw [← fastBallRow_eq_slice]; decide +kernel
  · rw [← evalSix_mass (β := 39) (n := 24) (L := 17) (by decide) (by decide +kernel)
      (by decide +kernel) 0 0 0 6 9 9 rfl]; decide +kernel
  · rw [← fastBallRow_eq_slice]; decide +kernel

open FourBall PackedBox in
/-- Probe 5: the capacities of the two settled dimensions are exactly the numbers in the
certificates, and four reference profiles per dimension (also computed by the independent
Python DP `u4_reference.py`) give the stated outside counts. -/
theorem probe_reference_values :
    (ballSlice 20 0 10).sum = 193198450 ∧ (ballSlice 23 0 12).sum = 7073861382 ∧
    mass fineStep (inBox (caps 20 14)) (blocks (0, 0, 0, 7, 7, 6)) (fun _ => 0) = 316901060 ∧
    mass fineStep (inBox (caps 20 14)) (blocks (1, 2, 3, 5, 5, 4)) (fun _ => 0) = 432000816 ∧
    mass fineStep (inBox (caps 20 14)) (blocks (20, 0, 0, 0, 0, 0)) (fun _ => 0) = 866043750 ∧
    mass fineStep (inBox (caps 20 14)) (blocks (0, 0, 0, 20, 0, 0)) (fun _ => 0) = 349188840 ∧
    mass fineStep (inBox (caps 23 16)) (blocks (0, 0, 0, 8, 8, 7)) (fun _ => 0) = 7509452728 ∧
    mass fineStep (inBox (caps 23 16)) (blocks (1, 2, 3, 6, 6, 5)) (fun _ => 0) = 10262063781 ∧
    mass fineStep (inBox (caps 23 16)) (blocks (23, 0, 0, 0, 0, 0)) (fun _ => 0) = 21525274914 ∧
    mass fineStep (inBox (caps 23 16)) (blocks (4, 4, 4, 4, 4, 3)) (fun _ => 0) = 12832216260 := by
  have h20 := @evalSix_mass 32 20 14 (by decide) (by decide +kernel) (by decide +kernel)
  have h23 := @evalSix_mass 37 23 16 (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← fastBallRow_eq_slice]; decide +kernel
  · rw [← fastBallRow_eq_slice]; decide +kernel
  · rw [← h20 0 0 0 7 7 6 rfl]; decide +kernel
  · rw [← h20 1 2 3 5 5 4 rfl]; decide +kernel
  · rw [← h20 20 0 0 0 0 0 rfl]; decide +kernel
  · rw [← h20 0 0 0 20 0 0 rfl]; decide +kernel
  · rw [← h23 0 0 0 8 8 7 rfl]; decide +kernel
  · rw [← h23 1 2 3 6 6 5 rfl]; decide +kernel
  · rw [← h23 23 0 0 0 0 0 rfl]; decide +kernel
  · rw [← h23 4 4 4 4 4 3 rfl]; decide +kernel

#print axioms TokushigeProblem.g3_lt_iff
#print axioms TokushigeProblem.statement_le5
#print axioms TokushigeProblem.burningNumber_of_statement
#print axioms TokushigeProblem.burningNumber_4
#print axioms TokushigeProblem.burningNumber_16
#print axioms TokushigeProblem.burningNumber_7
#print axioms TokushigeProblem.burningNumber_10
#print axioms TokushigeProblem.burningNumber_13
#print axioms TokushigeProblem.burningNumber_12
#print axioms TokushigeProblem.burningNumber_25
#print axioms TokushigeProblem.burningNumber_22_of_statement7
#print axioms TokushigeProblem.burningNumber_28_of_statement9
#print axioms TokushigeProblem.upper_cover
#print axioms TokushigeProblem.no_cover_of_statement
#print axioms TokushigeProblem.burningNumberIs_of_no_cover
#print axioms FourBall.exists_fine_profile_le
#print axioms FourBall.evalSix_mass
#print axioms TokushigeProblem.burningNumber_20
#print axioms TokushigeProblem.burningNumber_23
#print axioms TokushigeProblem.sixBurningNumbers_iff
#print axioms TokushigeProblem.six_upper_covers
#print axioms FourBall.no_cover_of_fine_bound
#print axioms FourBall.no_cover_of_rows
#print axioms FourBall.Rows20.no_cover_14
#print axioms FourBall.Rows23.no_cover_16
#print axioms FourBall.fineBoundFails_15
#print axioms FourBall.fineBoundFails_18
#print axioms FourBall.fineBoundFails_21
#print axioms FourBall.fineBoundFails_24
#print axioms PackedBox.prun_mass
#print axioms probe_min_20
#print axioms probe_min_23
#print axioms probe_band_nonvacuous
#print axioms probe_fails_15
#print axioms probe_limits_exact
#print axioms probe_reference_values
```

`Sweep296F.lean`:

```lean
import Mathproofs.Combinatorics.TernaryFourBallBurning
import Mathproofs.Combinatorics.TernaryFourBallLimits

/-! Formalization lane math-formalize-296: axiom sweep over every constant declared in the
15 modules this lane added. Not part of the repository's Lean library. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let laneMods : Array Name := #[
    `Mathproofs.Combinatorics.TernaryTokushigeProblem,
    `Mathproofs.Combinatorics.TernaryPackedBox,
    `Mathproofs.Combinatorics.TernaryFourBallReduction,
    `Mathproofs.Combinatorics.TernaryFourBallCheck,
    `Mathproofs.Combinatorics.TernaryFourBallRows20A,
    `Mathproofs.Combinatorics.TernaryFourBallRows20B,
    `Mathproofs.Combinatorics.TernaryFourBallRows20,
    `Mathproofs.Combinatorics.TernaryFourBallRows23A,
    `Mathproofs.Combinatorics.TernaryFourBallRows23B,
    `Mathproofs.Combinatorics.TernaryFourBallRows23C,
    `Mathproofs.Combinatorics.TernaryFourBallRows23D,
    `Mathproofs.Combinatorics.TernaryFourBallRows23E,
    `Mathproofs.Combinatorics.TernaryFourBallRows23,
    `Mathproofs.Combinatorics.TernaryFourBallLimits,
    `Mathproofs.Combinatorics.TernaryFourBallBurning]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut perMod : Array (Name × Nat) := laneMods.map (·, 0)
  let mut total := 0
  let mut thms := 0
  let mut defs := 0
  let mut others := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let some k := laneMods.findIdx? (· == modName) | continue
    total := total + 1
    perMod := perMod.modify k (fun (m, c) => (m, c + 1))
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | .axiomInfo _ => axiomDecls := axiomDecls.push n
    | .opaqueInfo _ => opaques := opaques.push n
    | _ => others := others + 1
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
    let bad := axs.filter (fun a => !std.contains a)
    unless bad.isEmpty do nonstd := nonstd.push (n, bad)
  for (m, c) in perMod do
    logInfo m!"constants in {m}: {c}"
  logInfo m!"SWEEP: {total} constants ({thms} theorems, {defs} definitions, {others} other) in {laneMods.size} lane modules"
  logInfo m!"SWEEP: axiom declarations in lane modules: {axiomDecls}"
  logInfo m!"SWEEP: opaque constants in lane modules: {opaques}"
  logInfo m!"SWEEP: union of axioms used by all lane constants: {used.qsort (·.toString < ·.toString)}"
  logInfo m!"SWEEP: constants depending on a non-standard axiom: {nonstd.size} {nonstd.toList.take 20}"
```

## Appendix C — `Probe296H.lean` and `Sweep296H.lean` (verbatim)

Scratch files of math-formalize2-296, compiled against the fresh build of §12.8. They are not part of the repository's Lean library.

### C.1 `Probe296H.lean`

```lean
import Mathproofs.Combinatorics.TernaryTokushige7
import Mathproofs.Combinatorics.TernaryProductBurning

/-! Formalization lane math-formalize2-296: statement probes for the k = 7 increment and the
burning numbers of tranche 2. Not part of the repository's Lean library. -/

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct Tokushige7

-- Definitions behind the new statements, as Lean prints them.
#print TokushigeProblem.Statement
#print Tokushige7.Remaining7
#print TokushigeProduct.profile
#print TokushigeProduct.typesOf
#print TokushigeProduct.typeOf
#print Tokushige7.shapeOf
#print Tokushige7.typeOrder

-- Every Lean name that the tranche-2 sections of the paper cite.
#check @TokushigeProblem.burningNumber_15
#check @TokushigeProblem.burningNumber_18
#check @TokushigeProblem.burningNumber_21
#check @TwoCentre.no_cover_of_two_centre_bound
#check @TwoCentre.no_cover_of_rows
#check @TwoCentre.Rows15.no_cover_11
#check @TwoCentre.Rows18.no_cover_13
#check @TwoCentre.Blocked
#check @TwoCentre.no_cover_of_blocked
#check @TwoCentre.blocked_of_volume
#check @TwoCentre.blocked_of_separate
#check @ProductHist.blocked_of_product
#check @ProductHist.agree_first_three
#check @ProductHist.count_S_ball
#check @PackedConv.ptail_enc
#check @BlockDist.distP_eq
#check @PackedConv.shapeOK_sound
#check @ProductCheck.H21.no_cover_15
#check @TokushigeProduct.agree_band
#check @BlockProduct.count_inProduct
#check @TokushigeProduct.count_bad
#check @TokushigeProduct.exists_good_word
#check @Tokushige7.cert_sound
#check @Tokushige7.cert_windows
#check @PackedWindows.windowsOK
#check @PackedWindows.tail_pair_conv_le
#check @PackedWindows.domW_mul
#check @PackedWindows.coverOK_sound
#check @PackedWindows.runW_sound
#check @Tokushige7.Remaining7
#check @Tokushige7.statement7_accepted
#check @Tokushige7.statement7_iff_remaining
#check @TokushigeProblem.sixBurningNumbers_iff_remaining24
#check @TokushigeProblem.RemainingLowerBound24
#check @TokushigeProblem.SixBurningNumbers
#check @TokushigeProblem.ProblemCases789
#check @TokushigeProblem.burningNumber_22_of_statement7
#check @TokushigeProblem.burningNumber_28_of_statement9
#check @TokushigeProblem.six_upper_covers

-- Headline statements and the criteria behind them.
#check @Tokushige7.statement7_accepted
#check @Tokushige7.statement7_iff_remaining
#check @Tokushige7.statement7_of_certs
#check @Tokushige7.cert_sound
#check @TokushigeProduct.exists_good_word
#check @TokushigeProblem.burningNumber_15
#check @TokushigeProblem.burningNumber_18
#check @TokushigeProblem.burningNumber_21
#check @TokushigeProblem.sixBurningNumbers_iff_remaining24

/-- Probe 1: the accepted list has 265 distinct shapes; each is a sorted list of parts between
1 and 16 with sum 22, so each is the shape of some profile of size 22. -/
theorem probe_accepted :
    acceptedShapes7.length = 265 ∧ acceptedShapes7.Nodup ∧
      acceptedShapes7.all (fun s => s.sum == 22 && s.all (fun x => 1 ≤ x && x ≤ 16) &&
        (s.zip s.tail).all (fun p => p.1 ≤ p.2)) = true := by
  decide +kernel

/-- Probe 2: `shapeOf` drops the zero entries and sorts the others. -/
theorem probe_shapeOf : shapeOf (fun t => [5, 0, 2, 7, 0, 4, 0, 4, 0].getD t.val 0) = [2, 4, 4, 5, 7] := by
  decide +kernel

/-- A centre sequence whose first three centres have columns of the types
`(0,0)², (0,1)⁴, (0,2)⁴, (1,0)⁵, (1,1)⁷`, so its shape is `[2, 4, 4, 5, 7]`. -/
def uProbe (j : Fin 22) : Word :=
  if j.val = 1 then List.replicate 10 .a ++ List.replicate 12 .b
  else if j.val = 2 then
    List.replicate 2 .a ++ List.replicate 4 .b ++ List.replicate 4 .c ++ List.replicate 5 .a ++
      List.replicate 7 .b
  else List.replicate 22 .a

/-- Probe 2b: `profile` counts the type `3·(u1 - u0) + (u2 - u0)` of each coordinate; for
`uProbe` the nine counts are those named in its docstring. -/
theorem probe_profile :
    (List.finRange 9).map (profile (uProbe 0) (uProbe 1) (uProbe 2)) = [2, 4, 4, 5, 7, 0, 0, 0, 0] := by
  decide +kernel

theorem probe_uProbe_shape : shapeOf (profile (uProbe 0) (uProbe 1) (uProbe 2)) = [2, 4, 4, 5, 7] := by
  decide +kernel

/-- Probe 3: `statement7_accepted` applies to a concrete centre sequence (it is not vacuous). -/
theorem probe_instance : ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (uProbe j) w < 3 * (j.val + 1) :=
  statement7_accepted uProbe (by decide) (by rw [probe_uProbe_shape]; decide +kernel)

/-- Probe 4: the remaining gap is not empty: equal first three centres give the shape `[22]`,
which is not accepted. -/
theorem probe_remaining_nonempty :
    shapeOf (profile (List.replicate 22 .a) (List.replicate 22 .a) (List.replicate 22 .a)) ∉
      acceptedShapes7 := by
  decide +kernel

/-- Probe 5: the exact gap, restated. -/
theorem probe_gap7 : Statement 7 ↔ Remaining7 := statement7_iff_remaining

/-- Probe 6: the five burning numbers of tranche 2 and earlier, as minima. -/
theorem probe_five_of_six : BurningNumberIs 15 12 ∧ BurningNumberIs 18 14 ∧
    BurningNumberIs 20 15 ∧ BurningNumberIs 21 16 ∧ BurningNumberIs 23 17 :=
  ⟨burningNumber_15, burningNumber_18, burningNumber_20, burningNumber_21, burningNumber_23⟩

#print axioms probe_accepted
#print axioms probe_shapeOf
#print axioms probe_profile
#print axioms probe_uProbe_shape
#print axioms probe_instance
#print axioms probe_remaining_nonempty
#print axioms probe_gap7
#print axioms probe_five_of_six
#print axioms Tokushige7.statement7_accepted
#print axioms Tokushige7.statement7_iff_remaining
#print axioms Tokushige7.statement7_of_certs
#print axioms TokushigeProblem.burningNumber_15
#print axioms TokushigeProblem.burningNumber_18
#print axioms TokushigeProblem.burningNumber_21
```

### C.2 `Sweep296H.lean`

```lean
import Mathproofs.Combinatorics.TernaryProductBurning
import Mathproofs.Combinatorics.TernaryTokushige7

/-! Formalization lane math-formalize2-296: axiom sweep over every constant declared in the
80 modules that tranche 2 added or changed (61 before the k = 7 increment, 19 for it). Not part of the repository's Lean library. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let laneMods : Array Name := #[
    `Mathproofs.Combinatorics.TernaryFourBallReduction,
    `Mathproofs.Combinatorics.TernaryTwoCentreReduction,
    `Mathproofs.Combinatorics.TernaryTwoCentreCheck,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows15A,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows15,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18A,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18B,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18C,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18D,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18E,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18F,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18G,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18H,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18I,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18J,
    `Mathproofs.Combinatorics.TernaryTwoCentreRows18,
    `Mathproofs.Combinatorics.TernaryTwoCentreBurning,
    `Mathproofs.Combinatorics.TernaryProfileBlocked,
    `Mathproofs.Combinatorics.TernaryPackedConvolution,
    `Mathproofs.Combinatorics.TernaryBlockDistribution,
    `Mathproofs.Combinatorics.TernaryProductHistogram,
    `Mathproofs.Combinatorics.TernaryProductCheck,
    `Mathproofs.Combinatorics.TernaryProductBanks21A,
    `Mathproofs.Combinatorics.TernaryProductBanks21B,
    `Mathproofs.Combinatorics.TernaryProductBanks21C,
    `Mathproofs.Combinatorics.TernaryProductBanks21D,
    `Mathproofs.Combinatorics.TernaryProductBanks21E,
    `Mathproofs.Combinatorics.TernaryProductBanks21F,
    `Mathproofs.Combinatorics.TernaryProductBanks21G,
    `Mathproofs.Combinatorics.TernaryProductTable21,
    `Mathproofs.Combinatorics.TernaryProductShapes21A,
    `Mathproofs.Combinatorics.TernaryProductShapes21B,
    `Mathproofs.Combinatorics.TernaryProductShapes21C,
    `Mathproofs.Combinatorics.TernaryProductShapes21D,
    `Mathproofs.Combinatorics.TernaryProductShapes21E,
    `Mathproofs.Combinatorics.TernaryProductShapes21F,
    `Mathproofs.Combinatorics.TernaryProductShapes21G,
    `Mathproofs.Combinatorics.TernaryProductShapes21H,
    `Mathproofs.Combinatorics.TernaryProductRows21A,
    `Mathproofs.Combinatorics.TernaryProductRows21B,
    `Mathproofs.Combinatorics.TernaryProductRows21C,
    `Mathproofs.Combinatorics.TernaryProductRows21D,
    `Mathproofs.Combinatorics.TernaryProductRows21E,
    `Mathproofs.Combinatorics.TernaryProductRows21F,
    `Mathproofs.Combinatorics.TernaryProductRows21G,
    `Mathproofs.Combinatorics.TernaryProductRows21H,
    `Mathproofs.Combinatorics.TernaryProductRows21I,
    `Mathproofs.Combinatorics.TernaryProductRows21J,
    `Mathproofs.Combinatorics.TernaryProductRows21K,
    `Mathproofs.Combinatorics.TernaryProductRows21L,
    `Mathproofs.Combinatorics.TernaryProductRows21M,
    `Mathproofs.Combinatorics.TernaryProductRows21N,
    `Mathproofs.Combinatorics.TernaryProductRows21O,
    `Mathproofs.Combinatorics.TernaryProductRows21P,
    `Mathproofs.Combinatorics.TernaryProductRows21Q,
    `Mathproofs.Combinatorics.TernaryProductRows21R,
    `Mathproofs.Combinatorics.TernaryProductRows21S,
    `Mathproofs.Combinatorics.TernaryProductRows21T,
    `Mathproofs.Combinatorics.TernaryProductRows21U,
    `Mathproofs.Combinatorics.TernaryProductRows21,
    `Mathproofs.Combinatorics.TernaryProductBurning,
    `Mathproofs.Combinatorics.TernaryBlockProduct,
    `Mathproofs.Combinatorics.TernaryPackedWindows,
    `Mathproofs.Combinatorics.TernaryTokushigeProduct,
    `Mathproofs.Combinatorics.TernaryTokushige7Check,
    `Mathproofs.Combinatorics.TernaryTokushige7Banks,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksA,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksB,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesA,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesB,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesC,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesD,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesE,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesF,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesG,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesH,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesI,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesJ,
    `Mathproofs.Combinatorics.TernaryTokushige7Accepted,
    `Mathproofs.Combinatorics.TernaryTokushige7]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut perMod : Array (Name × Nat) := laneMods.map (·, 0)
  let mut total := 0
  let mut thms := 0
  let mut defs := 0
  let mut others := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let some k := laneMods.findIdx? (· == modName) | continue
    total := total + 1
    perMod := perMod.modify k (fun (m, c) => (m, c + 1))
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | .axiomInfo _ => axiomDecls := axiomDecls.push n
    | .opaqueInfo _ => opaques := opaques.push n
    | _ => others := others + 1
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
    let bad := axs.filter (fun a => !std.contains a)
    unless bad.isEmpty do nonstd := nonstd.push (n, bad)
  for (m, c) in perMod do
    logInfo m!"constants in {m}: {c}"
  logInfo m!"SWEEP: {total} constants ({thms} theorems, {defs} definitions, {others} other) in {laneMods.size} lane modules"
  logInfo m!"SWEEP: axiom declarations in lane modules: {axiomDecls}"
  logInfo m!"SWEEP: opaque constants in lane modules: {opaques}"
  logInfo m!"SWEEP: union of axioms used by all lane constants: {used.qsort (·.toString < ·.toString)}"
  logInfo m!"SWEEP: constants depending on a non-standard axiom: {nonstd.size} {nonstd.toList.take 20}"
```

## Appendix D — `Probe296I.lean`, `Sweep296I.lean` and `Dump296.lean` (verbatim)

Scratch files of math-formalize3-296, compiled against the fresh build of §13.6. They are not part of the repository's Lean library.

### D.1 `Probe296I.lean`

```lean
import Mathproofs.Combinatorics.TernaryTokushige7
import Mathproofs.Combinatorics.TernaryProductBurning
import Mathproofs.Combinatorics.TernaryFourBallLimits

/-! Formalization lane math-formalize3-296: statement probes for tranche 3 (the k = 7 shapes
with a block of size 17 to 22, and b(H(24,3)) = 18). Not part of the repository's Lean
library. -/

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct Tokushige7

-- Definitions behind the new statements, as Lean prints them.
#print TokushigeProblem.SixBurningNumbers
#print TokushigeProblem.BurningNumberIs
#print TokushigeProblem.RemainingLowerBound24
#print TwoCentre.Blocked
#print ProductMixed.use
#print ProductMixed.fits
#print ProductMixed.jointList
#print ProductMixed.jointSum
#print ProductMixed.JointBankFor
#print ProductMixed.MixedShape
#print ProductMixed.MixedBound
#print ProductMixed.MixedSound
#print ProductMixed.mixedFitOK

-- Every Lean name cited in the paragraphs of the paper that tranche 3 added or changed (22),
-- and four more theorems (`remainingLowerBound24`, `sixBurningNumbers_iff_remaining24`,
-- `blocked_of_mixedUpTo`, `TwoCentre.no_cover_of_blocked`).
#check @TokushigeProblem.burningNumber_24
#check @TokushigeProblem.sixBurningNumbers
#check @TokushigeProblem.remainingLowerBound24
#check @TokushigeProblem.sixBurningNumbers_iff_remaining24
#check @ProductCheck.H24.no_cover_17
#check @ProductCheck.H24.mixed24_blocked
#check @ProductMixed.blocked_of_mixedFit
#check @ProductMixed.blocked_of_mixedCerts
#check @ProductMixed.mixedUpTo_seg
#check @ProductMixed.blocked_of_mixedUpTo
#check @ProductMixed.jointBankFor_of_checks
#check @ProductMixed.mixedSound_of_banks
#check @ProductMixed.table_eq
#check @ProductMixed.jointSum_distRow
#check @ProductHist.blocked_of_testSet
#check @FourBall.fineBoundFails_24
#check @TwoCentre.no_cover_of_blocked
#check @Tokushige7.statement7_accepted
#check @Tokushige7.statement7_iff_remaining
#check @Tokushige7.Remaining7
#check @PackedWindows.windowsOK
#check @PackedWindows.runW_sound
#check @PackedWindows.coverOK_sound
#check @PackedWindows.domW_mul
#check @PackedWindows.tail_pair_conv_le
#check @OneCenterBudget.small_residual_le5

/-- Probe 1: `b(H(24,3)) = 18` read as "a burning sequence of length 18 exists, and every
burning sequence has length at least 18". -/
theorem probe_min_24 : HasHammingBurningCover 24 18 ∧ ∀ k, HasHammingBurningCover 24 k → 18 ≤ k :=
  ⟨burningNumber_24.1, fun k hk => Nat.le_of_not_lt fun hlt => burningNumber_24.2 k hlt hk⟩

/-- Probe 2: the six burning numbers of PR #296, unfolded. -/
theorem probe_six : BurningNumberIs 15 12 ∧ BurningNumberIs 18 14 ∧ BurningNumberIs 20 15 ∧
    BurningNumberIs 21 16 ∧ BurningNumberIs 23 17 ∧ BurningNumberIs 24 18 :=
  sixBurningNumbers

/-- Probe 3: the accepted list has 281 distinct shapes; each is a sorted list of parts between
1 and 22 with sum 22, so each is the shape of some profile of size 22. -/
theorem probe_accepted :
    acceptedShapes7.length = 281 ∧ acceptedShapes7.Nodup ∧
      acceptedShapes7.all (fun s => s.sum == 22 && s.all (fun x => 1 ≤ x && x ≤ 22) &&
        (s.zip s.tail).all (fun p => p.1 ≤ p.2)) = true := by
  decide +kernel

/-- The shapes with at most four parts: the nonzero entries of `a ≤ b ≤ c ≤ d` with sum 22. -/
def shapesUpTo4 : List (List Nat) :=
  (List.range 23).flatMap fun a => (List.range 23).flatMap fun b => (List.range 23).filterMap
    fun c => if a ≤ b ∧ b ≤ c ∧ a + b + c ≤ 22 ∧ c ≤ 22 - a - b - c then
      some ([a, b, c, 22 - a - b - c].filter (· ≠ 0)) else none

/-- Probe 4: the 136 shapes with at most four parts are all accepted. -/
theorem probe_upTo4 : shapesUpTo4.length = 136 ∧ shapesUpTo4.Nodup ∧
    shapesUpTo4.all (· ∈ acceptedShapes7) = true := by
  decide +kernel

/-- Probe 5: three equal first centres give the shape `[22]`, which is now accepted. -/
theorem probe_equal_accepted :
    shapeOf (profile (List.replicate 22 .a) (List.replicate 22 .a) (List.replicate 22 .a)) ∈
      acceptedShapes7 := by
  decide +kernel

/-- A centre sequence whose first three centres have columns of the types
`(0,0)¹⁸, (0,1), (0,2), (1,0), (1,1)`, so its shape is `[1, 1, 1, 1, 18]`. -/
def uGap (j : Fin 22) : Word :=
  if j.val = 1 then List.replicate 18 .a ++ [.a, .a, .b, .b]
  else if j.val = 2 then List.replicate 18 .a ++ [.b, .c, .a, .b]
  else List.replicate 22 .a

theorem probe_gap_shape : shapeOf (profile (uGap 0) (uGap 1) (uGap 2)) = [1, 1, 1, 1, 18] := by
  decide +kernel

/-- Probe 6: the remaining gap is not empty: `uGap` has a shape that is not accepted, so
`Remaining7` constrains it. -/
theorem probe_remaining_nonempty : shapeOf (profile (uGap 0) (uGap 1) (uGap 2)) ∉ acceptedShapes7 := by
  decide +kernel

/-- Probe 6b: every centre of `uGap` has length 22. With probe 6, `uGap` meets both
hypotheses of `Remaining7`, so `Remaining7` is not vacuous. -/
theorem probe_gap_lengths : ∀ j, (uGap j).length = 22 := by
  decide +kernel

/-- Probe 7: the exact gap of Statement 7, restated. -/
theorem probe_gap7 : Statement 7 ↔ Remaining7 := statement7_iff_remaining

/-- A profile as one number. Its five counts are at most 24, so base 25 keeps them apart, and
the lexicographic order of profiles is the order of these numbers. -/
def enc25 (p : TripleMultiplicity) : Nat :=
  (((p.1 * 25 + p.2.1) * 25 + p.2.2.1) * 25 + p.2.2.2.1) * 25 + p.2.2.2.2

/-- Each entry is smaller than the next. -/
def incr : List Nat → Bool
  | a :: b :: t => decide (a < b) && incr (b :: t)
  | _ => true

theorem incr_pairwise : ∀ {l : List Nat}, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: t, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := incr_pairwise h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- Probe 8: the hypothesis of `no_cover_17` is a statement about 1,452 distinct profiles.
The kernel checks in one pass that `enc25` is strictly increasing along the list; comparing all
pairs (`decide` on `Nodup`) needs more than 12 GB. -/
theorem probe_mixed_count : ProductCheck.H24.mixed24.length = 1452 ∧
    ProductCheck.H24.mixed24.Nodup :=
  ⟨by decide +kernel,
    List.Pairwise.of_map enc25 (fun _ _ h e => Nat.ne_of_lt h (congrArg enc25 e))
      (incr_pairwise (by decide +kernel : incr (ProductCheck.H24.mixed24.map enc25) = true))⟩

#print axioms probe_min_24
#print axioms probe_six
#print axioms probe_accepted
#print axioms probe_upTo4
#print axioms probe_equal_accepted
#print axioms probe_gap_shape
#print axioms probe_remaining_nonempty
#print axioms probe_gap_lengths
#print axioms probe_gap7
#print axioms probe_mixed_count
#print axioms TokushigeProblem.burningNumber_24
#print axioms TokushigeProblem.sixBurningNumbers
#print axioms TokushigeProblem.remainingLowerBound24
#print axioms ProductCheck.H24.mixed24_blocked
#print axioms ProductCheck.H24.no_cover_17
#print axioms ProductMixed.blocked_of_mixedFit
#print axioms ProductMixed.blocked_of_mixedCerts
#print axioms ProductMixed.mixedUpTo_seg
#print axioms ProductMixed.blocked_of_mixedUpTo
#print axioms ProductMixed.jointBankFor_of_checks
#print axioms ProductMixed.mixedSound_of_banks
#print axioms Tokushige7.statement7_accepted
#print axioms Tokushige7.statement7_iff_remaining
```

### D.2 `Sweep296I.lean`

```lean
import Mathproofs.Combinatorics.TernaryProductBurning
import Mathproofs.Combinatorics.TernaryTokushige7

/-! Formalization lane math-formalize3-296: axiom sweep over every constant declared in the
116 modules that tranche 3 added or changed. Not part of the repository's Lean library. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let laneMods : Array Name := #[
    `Mathproofs.Combinatorics.TernaryProductBanks24A,
    `Mathproofs.Combinatorics.TernaryProductBanks24B,
    `Mathproofs.Combinatorics.TernaryProductBanks24C,
    `Mathproofs.Combinatorics.TernaryProductBanks24D,
    `Mathproofs.Combinatorics.TernaryProductBanks24E,
    `Mathproofs.Combinatorics.TernaryProductBanks24F,
    `Mathproofs.Combinatorics.TernaryProductBanks24G,
    `Mathproofs.Combinatorics.TernaryProductBanks24H,
    `Mathproofs.Combinatorics.TernaryProductBanks24I,
    `Mathproofs.Combinatorics.TernaryProductBanks24J,
    `Mathproofs.Combinatorics.TernaryProductBanks24K,
    `Mathproofs.Combinatorics.TernaryProductBanks24L,
    `Mathproofs.Combinatorics.TernaryProductBurning,
    `Mathproofs.Combinatorics.TernaryProductCheck,
    `Mathproofs.Combinatorics.TernaryProductHistogram,
    `Mathproofs.Combinatorics.TernaryProductJointBanks24A,
    `Mathproofs.Combinatorics.TernaryProductJointBanks24B,
    `Mathproofs.Combinatorics.TernaryProductJointBanks24C,
    `Mathproofs.Combinatorics.TernaryProductJointBanks24D,
    `Mathproofs.Combinatorics.TernaryProductJointBanks24E,
    `Mathproofs.Combinatorics.TernaryProductJointBanks24F,
    `Mathproofs.Combinatorics.TernaryProductJointTables24,
    `Mathproofs.Combinatorics.TernaryProductMixed24,
    `Mathproofs.Combinatorics.TernaryProductMixed,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24AA,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24AB,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24AC,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24A,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24B,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24C,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24D,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24E,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24F,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24G,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24H,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24I,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24J,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24K,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24L,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24M,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24N,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24O,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24P,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24Q,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24R,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24S,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24T,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24U,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24V,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24W,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24X,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24Y,
    `Mathproofs.Combinatorics.TernaryProductMixedShapes24Z,
    `Mathproofs.Combinatorics.TernaryProductMixedTable24,
    `Mathproofs.Combinatorics.TernaryProductRows21,
    `Mathproofs.Combinatorics.TernaryProductRows24A,
    `Mathproofs.Combinatorics.TernaryProductRows24B,
    `Mathproofs.Combinatorics.TernaryProductRows24C,
    `Mathproofs.Combinatorics.TernaryProductRows24D,
    `Mathproofs.Combinatorics.TernaryProductRows24E,
    `Mathproofs.Combinatorics.TernaryProductRows24F,
    `Mathproofs.Combinatorics.TernaryProductRows24G,
    `Mathproofs.Combinatorics.TernaryProductRows24H,
    `Mathproofs.Combinatorics.TernaryProductRows24I,
    `Mathproofs.Combinatorics.TernaryProductRows24J,
    `Mathproofs.Combinatorics.TernaryProductRows24K,
    `Mathproofs.Combinatorics.TernaryProductRows24,
    `Mathproofs.Combinatorics.TernaryProductShapes24A,
    `Mathproofs.Combinatorics.TernaryProductShapes24B,
    `Mathproofs.Combinatorics.TernaryProductShapes24C,
    `Mathproofs.Combinatorics.TernaryProductShapes24D,
    `Mathproofs.Combinatorics.TernaryProductShapes24E,
    `Mathproofs.Combinatorics.TernaryProductShapes24F,
    `Mathproofs.Combinatorics.TernaryProductShapes24G,
    `Mathproofs.Combinatorics.TernaryProductShapes24H,
    `Mathproofs.Combinatorics.TernaryProductShapes24I,
    `Mathproofs.Combinatorics.TernaryProductShapes24J,
    `Mathproofs.Combinatorics.TernaryProductShapes24K,
    `Mathproofs.Combinatorics.TernaryProductShapes24L,
    `Mathproofs.Combinatorics.TernaryProductShapes24M,
    `Mathproofs.Combinatorics.TernaryProductShapes24N,
    `Mathproofs.Combinatorics.TernaryProductShapes24O,
    `Mathproofs.Combinatorics.TernaryProductShapes24P,
    `Mathproofs.Combinatorics.TernaryProductShapes24Q,
    `Mathproofs.Combinatorics.TernaryProductShapes24R,
    `Mathproofs.Combinatorics.TernaryProductShapes24S,
    `Mathproofs.Combinatorics.TernaryProductShapes24T,
    `Mathproofs.Combinatorics.TernaryProductShapes24U,
    `Mathproofs.Combinatorics.TernaryProductShapes24V,
    `Mathproofs.Combinatorics.TernaryProductShapes24W,
    `Mathproofs.Combinatorics.TernaryProductTable21,
    `Mathproofs.Combinatorics.TernaryProductTable24,
    `Mathproofs.Combinatorics.TernaryProfileBlocked,
    `Mathproofs.Combinatorics.TernaryTokushige7Accepted,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksA,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksB,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksC,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksD,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksE,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksF,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksG,
    `Mathproofs.Combinatorics.TernaryTokushige7BankChecksH,
    `Mathproofs.Combinatorics.TernaryTokushige7BankFacts,
    `Mathproofs.Combinatorics.TernaryTokushige7Banks,
    `Mathproofs.Combinatorics.TernaryTokushige7Check,
    `Mathproofs.Combinatorics.TernaryTokushige7,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesA,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesB,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesC,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesD,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesE,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesF,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesG,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesH,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesI,
    `Mathproofs.Combinatorics.TernaryTokushige7ShapesJ]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut perMod : Array (Name × Nat) := laneMods.map (·, 0)
  let mut total := 0
  let mut thms := 0
  let mut defs := 0
  let mut others := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let some k := laneMods.findIdx? (· == modName) | continue
    total := total + 1
    perMod := perMod.modify k (fun (m, c) => (m, c + 1))
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | .axiomInfo _ => axiomDecls := axiomDecls.push n
    | .opaqueInfo _ => opaques := opaques.push n
    | _ => others := others + 1
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
    let bad := axs.filter (fun a => !std.contains a)
    unless bad.isEmpty do nonstd := nonstd.push (n, bad)
  for (m, c) in perMod do
    logInfo m!"constants in {m}: {c}"
  logInfo m!"SWEEP: {total} constants ({thms} theorems, {defs} definitions, {others} other) in {laneMods.size} lane modules"
  logInfo m!"SWEEP: axiom declarations in lane modules: {axiomDecls}"
  logInfo m!"SWEEP: opaque constants in lane modules: {opaques}"
  logInfo m!"SWEEP: union of axioms used by all lane constants: {used.qsort (·.toString < ·.toString)}"
  logInfo m!"SWEEP: constants depending on a non-standard axiom: {nonstd.size} {nonstd.toList.take 20}"
```

### D.3 `Dump296.lean`

```lean
import Mathproofs.Combinatorics

/-! Dump every constant declared in a `Mathproofs.*` module, for the paper's name check. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, _) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if (`Mathproofs).isPrefixOf m then
        let n' := (privateToUserName? n).getD n
        if !n'.isInternal then
          out := out.push n'.toString
    | none => pure ()
  IO.FS.writeFile "names.txt" (String.intercalate "\n" out.toList ++ "\n")
  logInfo m!"DUMPED {out.size}"
```


## Appendix E — `Probe296J.lean` and `Sweep296J.lean` (verbatim)

Scratch files of math-formalize3r-296, compiled against the fresh build of §14.5. They are not part of the repository's Lean library.

### E.1 `Probe296J.lean`

```lean
import Mathproofs.Combinatorics.TernaryTokushige7Residual

/-! Formalization lane math-formalize3r-296: statement probes for the k = 7 residual reduction.
Not part of the repository's Lean library. Checks over all of `residual7` recurse on the search
tree `residualT` (12 levels), not along the list of 2,444 entries, so the kernel's reduction
stays shallow (`allT`, `bstB`). -/

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open TokushigeSymmetry Tokushige7 Tokushige7Walk

#print TokushigeProblem.Statement
#print Tokushige7.Residual7
#print Tokushige7.Uncertified7
#print Tokushige7.Certified7
#print TokushigeSymmetry.NormalForm
#print TokushigeSymmetry.Lex4
#print TokushigeBlocks.FirstBands
#print Tokushige7Walk.residual7

/-- The reduction, as the library states it. -/
theorem probe_residual_iff : Statement 7 ↔ Residual7 := statement7_iff_residual

/-- `Residual7` unfolded: Statement 7 for the centre sequences with a residual profile. -/
theorem probe_residual_def : Residual7 ↔
    ∀ u : Fin 22 → Word, (∀ j, (u j).length = 22) →
      (List.finRange 9).map (profile (u 0) (u 1) (u 2)) ∈ residual7 →
      ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := Iff.rfl

/-! ## Checks by recursion on the tree -/

/-- `P` holds for every list stored in the tree. -/
def allT (P : List Nat → Bool) : ST → Bool
  | .leaf => true
  | .node l _ v r => allT P l && P v && allT P r

theorem allT_sound (P : List Nat → Bool) :
    ∀ t : ST, allT P t = true → ∀ v ∈ t.vals, P v = true
  | .leaf, _, _, hv => by simp [ST.vals] at hv
  | .node l _ w r, h, v, hv => by
    simp only [allT, Bool.and_eq_true] at h
    simp only [ST.vals, List.mem_append, List.mem_cons] at hv
    rcases hv with hv | rfl | hv
    · exact allT_sound P l h.1.1 v hv
    · exact h.1.2
    · exact allT_sound P r h.2 v hv

theorem not_mem_of_allT {x : List Nat} {t : ST} (h : allT (fun p => decide (p ≠ x)) t = true) :
    x ∉ t.vals := fun hx => of_decide_eq_true (allT_sound _ t h x hx) rfl

/-- The key of a list of counts in base `32` (`key9` for nine counts). -/
def keyL (p : List Nat) : Nat := p.foldl (fun a x => 32 * a + x) 0

/-- The keys lie in `[lo, hi)` and increase strictly from left to right, and each node's key is
`keyL` of its list. -/
def bstB : Nat → Nat → ST → Bool
  | _, _, .leaf => true
  | lo, hi, .node l k v r =>
    Nat.ble lo k && Nat.blt k hi && Nat.beq (keyL v) k && bstB lo k l && bstB (k + 1) hi r

/-- In a tree that passes `bstB`, the keys of the stored lists increase strictly along `vals`. -/
theorem bstB_sound : ∀ (t : ST) (lo hi : Nat), bstB lo hi t = true →
    t.vals.Pairwise (fun a b => keyL a < keyL b) ∧ ∀ v ∈ t.vals, lo ≤ keyL v ∧ keyL v < hi
  | .leaf, _, _, _ => ⟨List.Pairwise.nil, fun _ hv => by simp [ST.vals] at hv⟩
  | .node l k w r, lo, hi, h => by
    simp only [bstB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hlo, hhi⟩, hw⟩, hl⟩, hr⟩ := h
    obtain ⟨pl, bl⟩ := bstB_sound l lo k hl
    obtain ⟨pr, br⟩ := bstB_sound r (k + 1) hi hr
    show (l.vals ++ w :: r.vals).Pairwise _ ∧ ∀ v ∈ l.vals ++ w :: r.vals, _
    refine ⟨List.pairwise_append.mpr ⟨pl, List.pairwise_cons.mpr ⟨fun b hb => ?_, pr⟩, ?_⟩, ?_⟩
    · have := (br b hb).1
      omega
    · intro a ha b hb
      have := (bl a ha).2
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := (br b hb).1
        omega
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · have := bl v hv
        omega
      · rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · have := br v hv
          omega

/-- `residual7` has 2,444 entries, each a list of 9 counts with sum 22, and no two are equal. -/
theorem probe_residual_list :
    residual7.length = 2444 ∧ (∀ p ∈ residual7, p.length = 9 ∧ p.sum = 22) ∧
      residual7.Nodup := by
  refine ⟨residual7_length, fun p hp => of_decide_eq_true
    (allT_sound (fun p => decide (p.length = 9 ∧ p.sum = 22)) residualT (by decide +kernel) p hp),
    ?_⟩
  exact (bstB_sound residualT 0 (32 ^ 9) (by decide +kernel)).1.imp fun h e => by
    subst e
    exact Nat.lt_irrefl _ h

/-- `(a₁, …) ≥ (b₁, …)` lexicographically, as a Boolean. -/
def lexGeB : List Nat → List Nat → Bool
  | a :: as, b :: bs => Nat.blt b a || (Nat.beq a b && lexGeB as bs)
  | _, _ => true

/-- The normal form of `TokushigeSymmetry.NormalForm`, on a list `[n₀, …, n₈]`. -/
def nfB (p : List Nat) : Bool :=
  p.all (fun x => Nat.ble x (p.getD 0 0)) &&
    lexGeB [p.getD 1 0, p.getD 3 0, p.getD 4 0, p.getD 5 0]
      [p.getD 2 0, p.getD 6 0, p.getD 8 0, p.getD 7 0]

/-- Every residual profile is in normal form. -/
theorem probe_residual_all_nf : ∀ p ∈ residual7, nfB p = true :=
  allT_sound nfB residualT (by decide +kernel)

/-! ## The shapes of the residual profiles -/

/-- The 62 shapes of the residual profiles (Appendix B of the paper), each with the
lexicographically first residual profile of that shape. -/
def shapes62 : List (List Nat × List Nat) :=
  [([2, 2, 2, 2, 4, 10], [10, 0, 0, 2, 2, 4, 2, 2, 0]),
   ([2, 2, 2, 2, 7, 7], [7, 0, 0, 2, 2, 7, 2, 2, 0]),
   ([2, 3, 4, 4, 4, 5], [5, 3, 0, 0, 0, 2, 4, 4, 4]),
   ([2, 4, 4, 4, 4, 4], [4, 4, 0, 0, 0, 2, 4, 4, 4]),
   ([1, 1, 4, 4, 4, 4, 4], [4, 4, 0, 0, 1, 1, 4, 4, 4]),
   ([1, 2, 2, 4, 4, 4, 5], [5, 2, 0, 2, 4, 0, 4, 4, 1]),
   ([2, 2, 2, 2, 2, 2, 10], [10, 0, 0, 2, 2, 2, 2, 2, 2]),
   ([2, 2, 2, 2, 2, 4, 8], [8, 2, 0, 2, 4, 2, 2, 0, 2]),
   ([2, 2, 2, 2, 2, 5, 7], [7, 2, 2, 2, 5, 0, 0, 2, 2]),
   ([2, 2, 2, 2, 3, 4, 7], [7, 2, 0, 2, 0, 2, 2, 3, 4]),
   ([2, 2, 2, 2, 3, 5, 6], [6, 2, 0, 2, 0, 2, 2, 5, 3]),
   ([2, 2, 2, 2, 4, 4, 6], [6, 2, 0, 0, 2, 2, 2, 4, 4]),
   ([2, 2, 2, 2, 4, 5, 5], [5, 2, 0, 2, 4, 0, 5, 2, 2]),
   ([2, 2, 2, 3, 4, 4, 5], [5, 0, 0, 3, 2, 2, 2, 4, 4]),
   ([2, 2, 2, 4, 4, 4, 4], [4, 0, 0, 4, 2, 2, 2, 4, 4]),
   ([1, 1, 1, 2, 2, 5, 5, 5], [5, 2, 0, 1, 1, 1, 2, 5, 5]),
   ([1, 1, 1, 2, 4, 4, 4, 5], [5, 2, 0, 1, 1, 1, 4, 4, 4]),
   ([1, 1, 2, 2, 2, 2, 2, 10], [10, 2, 2, 2, 2, 2, 0, 1, 1]),
   ([1, 1, 2, 2, 2, 4, 5, 5], [5, 5, 4, 1, 1, 0, 2, 2, 2]),
   ([1, 1, 2, 2, 4, 4, 4, 4], [4, 4, 1, 0, 2, 2, 4, 4, 1]),
   ([1, 2, 2, 2, 2, 2, 2, 9], [9, 1, 0, 2, 2, 2, 2, 2, 2]),
   ([1, 2, 2, 2, 2, 2, 4, 7], [7, 2, 0, 2, 1, 2, 2, 4, 2]),
   ([1, 2, 2, 2, 2, 2, 5, 6], [6, 2, 0, 2, 1, 2, 2, 2, 5]),
   ([1, 2, 2, 2, 2, 4, 4, 5], [5, 1, 0, 2, 2, 4, 2, 2, 4]),
   ([1, 2, 2, 2, 3, 3, 4, 5], [5, 2, 0, 2, 3, 1, 2, 4, 3]),
   ([1, 2, 2, 2, 3, 4, 4, 4], [4, 2, 1, 2, 0, 3, 4, 2, 4]),
   ([2, 2, 2, 2, 2, 2, 2, 8], [8, 2, 0, 2, 2, 2, 2, 2, 2]),
   ([2, 2, 2, 2, 2, 2, 3, 7], [7, 2, 0, 2, 2, 2, 2, 2, 3]),
   ([2, 2, 2, 2, 2, 2, 4, 6], [6, 2, 0, 2, 2, 2, 2, 2, 4]),
   ([2, 2, 2, 2, 2, 2, 5, 5], [5, 2, 0, 2, 2, 2, 2, 2, 5]),
   ([2, 2, 2, 2, 2, 3, 4, 5], [5, 2, 0, 2, 2, 2, 2, 3, 4]),
   ([2, 2, 2, 2, 2, 4, 4, 4], [4, 2, 0, 2, 2, 2, 2, 4, 4]),
   ([2, 2, 2, 2, 3, 3, 3, 5], [5, 2, 2, 3, 3, 3, 2, 0, 2]),
   ([2, 2, 2, 2, 3, 3, 4, 4], [4, 2, 0, 2, 2, 3, 2, 4, 3]),
   ([1, 1, 1, 1, 1, 2, 4, 4, 7], [7, 1, 1, 2, 4, 4, 1, 1, 1]),
   ([1, 1, 1, 1, 1, 4, 4, 4, 5], [5, 4, 4, 4, 1, 1, 1, 1, 1]),
   ([1, 1, 1, 1, 2, 2, 2, 2, 10], [10, 2, 1, 1, 1, 1, 2, 2, 2]),
   ([1, 1, 1, 1, 2, 2, 2, 4, 8], [8, 1, 1, 2, 2, 2, 1, 1, 4]),
   ([1, 1, 1, 1, 2, 2, 4, 5, 5], [5, 2, 2, 1, 4, 5, 1, 1, 1]),
   ([1, 1, 1, 1, 2, 4, 4, 4, 4], [4, 1, 1, 4, 1, 1, 2, 4, 4]),
   ([1, 1, 1, 2, 2, 2, 2, 2, 9], [9, 2, 2, 2, 2, 2, 1, 1, 1]),
   ([1, 1, 1, 2, 2, 2, 2, 4, 7], [7, 2, 2, 2, 2, 4, 1, 1, 1]),
   ([1, 1, 1, 2, 2, 2, 2, 5, 6], [6, 2, 2, 2, 2, 5, 1, 1, 1]),
   ([1, 1, 1, 2, 2, 2, 4, 4, 5], [5, 2, 1, 2, 4, 1, 2, 4, 1]),
   ([1, 1, 1, 2, 2, 3, 4, 4, 4], [4, 2, 1, 1, 1, 3, 4, 4, 2]),
   ([1, 1, 2, 2, 2, 2, 2, 2, 8], [8, 1, 1, 2, 2, 2, 2, 2, 2]),
   ([1, 1, 2, 2, 2, 2, 2, 3, 7], [7, 2, 2, 2, 2, 2, 1, 1, 3]),
   ([1, 1, 2, 2, 2, 2, 2, 4, 6], [6, 1, 1, 2, 2, 4, 2, 2, 2]),
   ([1, 1, 2, 2, 2, 2, 2, 5, 5], [5, 1, 1, 2, 2, 5, 2, 2, 2]),
   ([1, 1, 2, 2, 2, 2, 3, 4, 5], [5, 1, 1, 2, 4, 2, 2, 2, 3]),
   ([1, 1, 2, 2, 2, 2, 4, 4, 4], [4, 1, 1, 2, 2, 4, 2, 4, 2]),
   ([1, 1, 2, 2, 2, 3, 3, 4, 4], [4, 1, 1, 3, 3, 4, 2, 2, 2]),
   ([1, 2, 2, 2, 2, 2, 2, 2, 7], [7, 2, 1, 2, 2, 2, 2, 2, 2]),
   ([1, 2, 2, 2, 2, 2, 2, 3, 6], [6, 2, 1, 2, 2, 2, 2, 2, 3]),
   ([1, 2, 2, 2, 2, 2, 2, 4, 5], [5, 2, 1, 2, 2, 2, 2, 2, 4]),
   ([1, 2, 2, 2, 2, 2, 3, 3, 5], [5, 2, 1, 2, 2, 2, 3, 3, 2]),
   ([1, 2, 2, 2, 2, 2, 3, 4, 4], [4, 2, 1, 2, 2, 2, 2, 4, 3]),
   ([2, 2, 2, 2, 2, 2, 2, 2, 6], [6, 2, 2, 2, 2, 2, 2, 2, 2]),
   ([2, 2, 2, 2, 2, 2, 2, 3, 5], [5, 2, 2, 2, 2, 3, 2, 2, 2]),
   ([2, 2, 2, 2, 2, 2, 2, 4, 4], [4, 2, 2, 2, 2, 4, 2, 2, 2]),
   ([2, 2, 2, 2, 2, 2, 3, 3, 4], [4, 2, 2, 2, 2, 3, 2, 3, 2]),
   ([2, 2, 2, 2, 2, 3, 3, 3, 3], [3, 2, 2, 3, 2, 2, 2, 3, 3])]

/-- Facts about `shapes62` that the kernel decides directly; a witness is found in `residualT` by
the walk's own lookup (`ST.has`). -/
theorem shapes62_facts :
    (shapes62.map Prod.fst).length = 62 ∧ (shapes62.map Prod.fst).Nodup ∧
      ∀ e ∈ shapes62, (6 ≤ e.1.length ∧ e.1.length ≤ 9) ∧ e.2.length = 9 ∧ sortNZ e.2 = e.1 ∧
        residualT.has (keyL e.2) e.2 = true ∧ e.1 ∉ acceptedShapes7 := by
  decide +kernel

theorem mem_residual_of_has {x : List Nat} {k : Nat} (hl : x.length = 9)
    (h : residualT.has k x = true) : x ∈ residual7 := by
  rcases ST.has_sound h with h0 | h0
  · rw [h0] at hl
    simp at hl
  · exact h0

/-- The shape of every residual profile is one of `shapes62` (a Boolean check by recursion on
the tree, comparing with `eqL`). -/
theorem shape_mem_shapes62 : ∀ p ∈ residual7, sortNZ p ∈ shapes62.map Prod.fst := by
  intro p hp
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp
    (allT_sound (fun p => (shapes62.map Prod.fst).any (eqL (sortNZ p))) residualT
      (by decide +kernel) p hp)
  rw [eqL_eq _ _ he]
  exact hs

/-- The residual profiles have exactly the 62 shapes of `shapes62`, which are distinct and have
6 to 9 parts. -/
theorem probe_residual_shapes :
    (shapes62.map Prod.fst).length = 62 ∧ (shapes62.map Prod.fst).Nodup ∧
      (∀ e ∈ shapes62, 6 ≤ e.1.length ∧ e.1.length ≤ 9) ∧
      (∀ e ∈ shapes62, e.2 ∈ residual7 ∧ sortNZ e.2 = e.1) ∧
      ∀ p ∈ residual7, sortNZ p ∈ shapes62.map Prod.fst := by
  obtain ⟨h1, h2, h3⟩ := shapes62_facts
  exact ⟨h1, h2, fun e he => (h3 e he).1,
    fun e he => ⟨mem_residual_of_has (h3 e he).2.1 (h3 e he).2.2.2.1, (h3 e he).2.2.1⟩,
    shape_mem_shapes62⟩

/-- No residual profile has an accepted shape. -/
theorem probe_residual_unaccepted : ∀ p ∈ residual7, sortNZ p ∉ acceptedShapes7 := by
  intro p hp
  obtain ⟨e, he, hs⟩ := List.mem_map.mp (shape_mem_shapes62 p hp)
  rw [← hs]
  exact (shapes62_facts.2.2 e he).2.2.2.2

/-- So every centre sequence of `Residual7` is one of `Remaining7`. -/
theorem probe_residual_in_remaining (u : Fin 22 → Word)
    (h : (List.finRange 9).map (profile (u 0) (u 1) (u 2)) ∈ residual7) :
    shapeOf (profile (u 0) (u 1) (u 2)) ∉ acceptedShapes7 := by
  rw [shapeOf_eq]
  exact probe_residual_unaccepted _ h

/-- A centre sequence with the first residual profile `[3, 2, 2, 3, 2, 2, 2, 3, 3]`:
`u₀ = a²²`, and `u₁`, `u₂` spell the types column by column. -/
def w1 : Word :=
  [.a, .a, .a, .a, .a, .a, .a, .b, .b, .b, .b, .b, .b, .b, .c, .c, .c, .c, .c, .c, .c, .c]
def w2 : Word :=
  [.a, .a, .a, .b, .b, .c, .c, .a, .a, .a, .b, .b, .c, .c, .a, .a, .b, .b, .b, .c, .c, .c]
def uRes : Fin 22 → Word := fun j =>
  if j.val = 1 then w1 else if j.val = 2 then w2 else List.replicate 22 .a

/-- `Residual7` is not vacuous: `uRes` meets both of its hypotheses, with the first entry of
`residual7`. -/
theorem probe_residual_nonempty :
    (∀ j, (uRes j).length = 22) ∧
      (List.finRange 9).map (profile (uRes 0) (uRes 1) (uRes 2)) = [3, 2, 2, 3, 2, 2, 2, 3, 3] ∧
      residual7.head? = some [3, 2, 2, 3, 2, 2, 2, 3, 3] ∧
      [3, 2, 2, 3, 2, 2, 2, 3, 3] ∈ residual7 := by
  decide +kernel

/-- The normal form of `uRes`'s profile: it is the one that the walk reads. -/
theorem probe_residual_nf : NormalForm (profile (uRes 0) (uRes 1) (uRes 2)) := by
  unfold NormalForm Lex4
  decide +kernel

/-- The centre sequence of the third lane's probe (`Probe296I.lean`): its first three centres
have the shape `[1, 1, 1, 1, 18]`, so it lies in `Remaining7`. -/
def uGap (j : Fin 22) : Word :=
  if j.val = 1 then List.replicate 18 .a ++ [.a, .a, .b, .b]
  else if j.val = 2 then List.replicate 18 .a ++ [.b, .c, .a, .b]
  else List.replicate 22 .a

theorem probe_gap_in_remaining : (∀ j, (uGap j).length = 22) ∧
    shapeOf (profile (uGap 0) (uGap 1) (uGap 2)) ∉ acceptedShapes7 := by
  decide +kernel

/-- No image of its profile under the 18 symmetries is residual, so
`statement7_of_not_residual` gives it a good word. -/
theorem probe_gap_solved :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (uGap j) w < 3 * (j.val + 1) := by
  refine statement7_of_not_residual uGap (by decide +kernel) ?_
  intro d₁ d₂ s
  cases d₁ <;> cases d₂ <;> cases s <;> exact not_mem_of_allT (by decide +kernel)

/-- The unconditional theorem, restated. -/
theorem probe_not_residual : ∀ u : Fin 22 → Word, (∀ j, (u j).length = 22) →
    (∀ (d₁ d₂ : Digit) (s : Bool),
      (List.finRange 9).map (fun t => profile (u 0) (u 1) (u 2)
        (transType (negDigit d₁) (negDigit d₂) (if s then negType t else t))) ∉ residual7) →
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) :=
  statement7_of_not_residual

#print axioms probe_residual_iff
#print axioms probe_residual_def
#print axioms probe_residual_list
#print axioms probe_residual_shapes
#print axioms probe_residual_unaccepted
#print axioms probe_residual_all_nf
#print axioms probe_residual_in_remaining
#print axioms probe_residual_nonempty
#print axioms probe_residual_nf
#print axioms probe_gap_in_remaining
#print axioms probe_gap_solved
#print axioms probe_not_residual
#print axioms Tokushige7.statement7_of_not_residual
#print axioms Tokushige7.statement7_iff_residual
#print axioms Tokushige7.statement7_iff_uncertified
#print axioms Tokushige7.statement7_certified
#print axioms Tokushige7.statement7_blocks
#print axioms Tokushige7.statement7_of_blocks
#print axioms Tokushige7.statement7_accepted
#print axioms Tokushige7.statement7_iff_remaining
#print axioms Tokushige7Walk.good_of_normalForm
#print axioms Tokushige7Walk.allPrefixGood
#print axioms TokushigeBlockCheck.bands_sound
#print axioms TokushigeSymmetry.exists_normal_form
```

### E.2 `Sweep296J.lean`

```lean
import Mathproofs.Combinatorics.TernaryTokushige7Residual

/-! Formalization lane math-formalize3r-296: axiom sweep over every constant declared in the
43 modules that this lane added or changed. Not part of the repository's Lean library. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let laneMods : Array Name := #[
    `Mathproofs.Combinatorics.TernaryTokushigeProduct,
    `Mathproofs.Combinatorics.TernaryTokushige7Check,
    `Mathproofs.Combinatorics.TernaryTokushigeBlocks,
    `Mathproofs.Combinatorics.TernaryTokushigeSymmetry,
    `Mathproofs.Combinatorics.TernaryTokushigeBlockCheck,
    `Mathproofs.Combinatorics.TernaryTokushige7Coalesced,
    `Mathproofs.Combinatorics.TernaryTokushige7Walk,
    `Mathproofs.Combinatorics.TernaryTokushige7WalkData,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs01,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs02,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs03,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs04,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs05,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs06,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs07,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs08,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs09,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs10,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs11,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs12,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs13,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs14,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs15,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs16,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs17,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs18,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs19,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs20,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs21,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs22,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs23,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs24,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs25,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs26,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs27,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs28,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs29,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs30,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs31,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs32,
    `Mathproofs.Combinatorics.TernaryTokushige7Segs33,
    `Mathproofs.Combinatorics.TernaryTokushige7SegsAll,
    `Mathproofs.Combinatorics.TernaryTokushige7Residual]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut perMod : Array (Name × Nat) := laneMods.map (·, 0)
  let mut total := 0
  let mut thms := 0
  let mut defs := 0
  let mut others := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let some k := laneMods.findIdx? (· == modName) | continue
    total := total + 1
    perMod := perMod.modify k (fun (m, c) => (m, c + 1))
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | .axiomInfo _ => axiomDecls := axiomDecls.push n
    | .opaqueInfo _ => opaques := opaques.push n
    | _ => others := others + 1
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
    let bad := axs.filter (fun a => !std.contains a)
    unless bad.isEmpty do nonstd := nonstd.push (n, bad)
  for (m, c) in perMod do
    logInfo m!"constants in {m}: {c}"
  logInfo m!"SWEEP: {total} constants ({thms} theorems, {defs} definitions, {others} other) in {laneMods.size} lane modules"
  logInfo m!"SWEEP: axiom declarations in lane modules: {axiomDecls}"
  logInfo m!"SWEEP: opaque constants in lane modules: {opaques}"
  logInfo m!"SWEEP: union of axioms used by all lane constants: {used.qsort (·.toString < ·.toString)}"
  logInfo m!"SWEEP: constants depending on a non-standard axiom: {nonstd.size} {nonstd.toList.take 20}"
```


## Appendix F — `Probe296L.lean` and `Sweep296L.lean` (verbatim)

Scratch files of `math-formalize4r-296`, compiled against the fresh build of §15.5 (`PROBE_RC=0`, `SWEEP_RC=0`). Not part of the repository's Lean library.

### F.1 `Probe296L.lean`

```lean
import Mathproofs.Combinatorics.TernaryTokushige7JointResidual
import Mathproofs.Combinatorics.TernaryTokushige8
import Mathproofs.Combinatorics.TernaryTokushige9

/-! Formalization lane math-formalize4r-296: statement fidelity and non-vacuity probes for
unconditional Statement 7, unconditional b(H(22,3)) = 16, Statement 8 (180 1D shapes), and
Statement 9 (136 1D shapes). Not part of the repository's Lean library. -/

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open TokushigeSymmetry Tokushige7 Tokushige7Walk TokushigeJointCheck Tokushige1DEnv
open Tokushige8 Tokushige9

#print TokushigeProblem.Statement
#print TokushigeProblem.BurningNumberIs
#print Tokushige7.statement7
#print TokushigeProblem.burningNumber_22
#print Tokushige8.Remaining8
#print Tokushige9.Remaining9

/-! ## Unconditional Statement 7 and b(H(22, 3)) = 16 -/

theorem probe_statement7_def :
    Statement 7 ↔
      ∀ u : Fin 22 → List Digit, (∀ j, (u j).length = 22) →
        ∃ w : List Digit, w.length = 22 ∧
          ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := Iff.rfl

theorem probe_statement7_unconditional :
    ∀ u : Fin 22 → List Digit, (∀ j, (u j).length = 22) →
      ∃ w : List Digit, w.length = 22 ∧
        ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) :=
  Tokushige7.statement7

theorem probe_burningNumber22_def :
    BurningNumberIs 22 16 ↔
      HasHammingBurningCover 22 16 ∧ ∀ l < 16, ¬ HasHammingBurningCover 22 l := Iff.rfl

theorem probe_burningNumber22_unconditional :
    HasHammingBurningCover 22 16 ∧ ∀ l < 16, ¬ HasHammingBurningCover 22 l :=
  TokushigeProblem.burningNumber_22

theorem probe_jointCerts_32 :
    jointCerts.length = 32 ∧
      (jointCerts.map JointCert.shape).Nodup ∧
      ∀ c ∈ jointCerts, c.shape.sum = 22 ∧ (c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ 10))) = true := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    jointCerts.all (fun c => decide (c.shape.sum = 22 ∧
      (c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ 10))) = true)) = true) c hc)

-- Non-vacuity: applying unconditional statement7 directly to the all-zero centre list
def uZero22 : Fin 22 → Word := fun _ => List.replicate 22 Digit.a

theorem probe_nonvacuous_statement7 :
    ∃ w : Word, w.length = 22 ∧
      ∀ j : Fin 22, g3 22 (uZero22 j) w < 3 * (j.val + 1) :=
  Tokushige7.statement7 uZero22 (fun _ => by simp [uZero22])

-- Preserved Tranche 3r theorems remain intact
theorem probe_preserved_k7 :
    (Statement 7 ↔ Residual7) ∧ (Statement 7 ↔ Remaining7) ∧ (Statement 7 ↔ Uncertified7) :=
  ⟨statement7_iff_residual, statement7_iff_remaining, statement7_iff_uncertified⟩

/-! ## Statement 8 (180 accepted 1D shapes) -/

def sortedPos (l : List Nat) : Bool :=
  match l with
  | [] => true
  | x :: xs => decide (1 ≤ x) && go x xs
where
  go (prev : Nat) : List Nat → Bool
    | [] => true
    | y :: ys => decide (prev ≤ y) && go y ys

theorem probe_shapes8_props :
    acceptedShapes8.length = 180 ∧ acceptedShapes8.Nodup ∧
      (acceptedShapes8.all fun s => decide (s.sum = 25 ∧ s.length ≤ 9) && sortedPos s) = true :=
  ⟨acceptedShapes8_length, by decide +kernel, by decide +kernel⟩

-- Concrete centre list for k = 8 with shape [3, 22] ∈ acceptedShapes8 (non-vacuity of statement8_accepted)
def uAcc8 (j : Fin 25) : Word :=
  if j.val = 1 then List.replicate 3 Digit.b ++ List.replicate 22 Digit.a
  else List.replicate 25 Digit.a

theorem probe_uAcc8_shape : shapeOf (profile (uAcc8 0) (uAcc8 1) (uAcc8 2)) = [3, 22] := by
  decide +kernel

theorem probe_uAcc8_solved :
    ∃ w : Word, w.length = 25 ∧ ∀ j : Fin 25, g3 25 (uAcc8 j) w < 3 * (j.val + 1) :=
  statement8_accepted uAcc8 (fun j => by unfold uAcc8; split <;> simp)
    (by rw [probe_uAcc8_shape]; decide +kernel)

-- Concrete centre list for k = 8 with shape [25] ∉ acceptedShapes8 (non-vacuity of Remaining8)
def uRem8 : Fin 25 → Word := fun _ => List.replicate 25 Digit.a

theorem probe_uRem8_not_acc : shapeOf (profile (uRem8 0) (uRem8 1) (uRem8 2)) ∉ acceptedShapes8 := by
  have hs : shapeOf (profile (uRem8 0) (uRem8 1) (uRem8 2)) = [25] := by decide +kernel
  rw [hs]
  decide +kernel

theorem probe_statement8_iff : Statement 8 ↔ Remaining8 := statement8_iff_remaining

/-! ## Statement 9 (136 accepted 1D shapes) -/

theorem probe_shapes9_props :
    acceptedShapes9.length = 136 ∧ acceptedShapes9.Nodup ∧
      (acceptedShapes9.all fun s => decide (s.sum = 28 ∧ s.length ≤ 9) && sortedPos s) = true :=
  ⟨acceptedShapes9_length, by decide +kernel, by decide +kernel⟩

-- Concrete centre list for k = 9 with shape [9, 9, 10] ∈ acceptedShapes9 (non-vacuity of statement9_accepted)
def uAcc9 (j : Fin 28) : Word :=
  if j.val = 1 then List.replicate 9 Digit.b ++ List.replicate 19 Digit.a
  else if j.val = 2 then List.replicate 9 Digit.a ++ List.replicate 9 Digit.b ++ List.replicate 10 Digit.a
  else List.replicate 28 Digit.a

theorem probe_uAcc9_shape : shapeOf (profile (uAcc9 0) (uAcc9 1) (uAcc9 2)) = [9, 9, 10] := by
  decide +kernel

theorem probe_uAcc9_solved :
    ∃ w : Word, w.length = 28 ∧ ∀ j : Fin 28, g3 28 (uAcc9 j) w < 3 * (j.val + 1) :=
  statement9_accepted uAcc9 (fun j => by unfold uAcc9; split <;> (try split) <;> simp)
    (by rw [probe_uAcc9_shape]; decide +kernel)

-- Concrete centre list for k = 9 with shape [28] ∉ acceptedShapes9 (non-vacuity of Remaining9)
def uRem9 : Fin 28 → Word := fun _ => List.replicate 28 Digit.a

theorem probe_uRem9_not_acc : shapeOf (profile (uRem9 0) (uRem9 1) (uRem9 2)) ∉ acceptedShapes9 := by
  have hs : shapeOf (profile (uRem9 0) (uRem9 1) (uRem9 2)) = [28] := by decide +kernel
  rw [hs]
  decide +kernel

theorem probe_statement9_iff : Statement 9 ↔ Remaining9 := statement9_iff_remaining

#print axioms probe_statement7_unconditional
#print axioms probe_burningNumber22_unconditional
#print axioms probe_nonvacuous_statement7
#print axioms probe_jointCerts_32
#print axioms probe_preserved_k7
#print axioms probe_shapes8_props
#print axioms probe_uAcc8_solved
#print axioms probe_uRem8_not_acc
#print axioms probe_statement8_iff
#print axioms probe_shapes9_props
#print axioms probe_uAcc9_solved
#print axioms probe_uRem9_not_acc
#print axioms probe_statement9_iff
```

### F.2 `Sweep296L.lean`

```lean
import Lean
import Mathproofs.Combinatorics.TernaryTokushige7JointResidual
import Mathproofs.Combinatorics.TernaryTokushige8
import Mathproofs.Combinatorics.TernaryTokushige9

/-! Formalization lane math-formalize4r-296: axiom sweep over every constant declared in all
24 modules added by tranche 4. Not part of the repository's Lean library. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let laneMods : Array Name := #[
    `Mathproofs.Combinatorics.TernaryPackedCoeff,
    `Mathproofs.Combinatorics.TernaryTokushigeJoint,
    `Mathproofs.Combinatorics.TernaryTokushigeJointBlocks,
    `Mathproofs.Combinatorics.TernaryTokushigeJointEnv,
    `Mathproofs.Combinatorics.TernaryTokushigeJointCheck,
    `Mathproofs.Combinatorics.TernaryTokushige7JointKernels,
    `Mathproofs.Combinatorics.TernaryTokushige7JointBanks,
    `Mathproofs.Combinatorics.TernaryTokushige7JointBankFacts,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertA,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertB,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertC,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertD,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertE,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertF,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertG,
    `Mathproofs.Combinatorics.TernaryTokushige7JointCertH,
    `Mathproofs.Combinatorics.TernaryTokushige7JointShapes,
    `Mathproofs.Combinatorics.TernaryTokushige7JointResidualData,
    `Mathproofs.Combinatorics.TernaryTokushige7JointResidual,
    `Mathproofs.Combinatorics.TernaryTokushige1DEnv,
    `Mathproofs.Combinatorics.TernaryTokushige8Shapes,
    `Mathproofs.Combinatorics.TernaryTokushige8,
    `Mathproofs.Combinatorics.TernaryTokushige9Shapes,
    `Mathproofs.Combinatorics.TernaryTokushige9]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut perMod : Array (Name × Nat) := laneMods.map (·, 0)
  let mut total := 0
  let mut thms := 0
  let mut defs := 0
  let mut others := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let some k := laneMods.findIdx? (· == modName) | continue
    total := total + 1
    perMod := perMod.modify k (fun (m, c) => (m, c + 1))
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | .axiomInfo _ => axiomDecls := axiomDecls.push n
    | .opaqueInfo _ => opaques := opaques.push n
    | _ => others := others + 1
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
    let bad := axs.filter (fun a => !std.contains a)
    unless bad.isEmpty do nonstd := nonstd.push (n, bad)
  for (m, c) in perMod do
    logInfo m!"constants in {m}: {c}"
  logInfo m!"SWEEP: {total} constants ({thms} theorems, {defs} definitions, {others} other) in {laneMods.size} lane modules"
  logInfo m!"SWEEP: axiom declarations in lane modules: {axiomDecls}"
  logInfo m!"SWEEP: opaque constants in lane modules: {opaques}"
  logInfo m!"SWEEP: union of axioms used by all lane constants: {used.qsort (·.toString < ·.toString)}"
  logInfo m!"SWEEP: constants depending on a non-standard axiom: {nonstd.size} {nonstd.toList.take 20}"
  if !nonstd.isEmpty || !axiomDecls.isEmpty || !opaques.isEmpty then
    throwError "Axiom sweep failed!"
```


## Appendix G — `Probe296M.lean` and `Sweep296M.lean` (verbatim)

Scratch files of `math-formalize5r-296`, compiled under `lean --trust=0` against the fresh build of §16.3 (`PROBE_RC=0`, `SWEEP_RC=0`). Not part of the repository's Lean library.

### G.1 `Probe296M.lean`

```lean
import Mathproofs.Combinatorics.TernaryTokushige7JointResidual
import Mathproofs.Combinatorics.TernaryTokushige8
import Mathproofs.Combinatorics.TernaryTokushige9
import Mathproofs.Combinatorics.TernaryProductBurning
import Mathproofs.Combinatorics.HammingBurningExact12
import Mathproofs.Combinatorics.HammingBurningExact25

/-! Formalization lane math-formalize5r-296: statement fidelity, non-vacuity, shape/walk/split
integrity, and axiom probes for unconditional Statements 7, 8, and 9, b(H(28,3)) = 20, and
ProblemCases789. Not part of the repository's Lean library. -/

open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct
open Tokushige7 Tokushige8 Tokushige9 TokushigeSymmetry TokushigeJointK TokushigeWalkK

-- 1. Unconditional Statement 7, Statement 8, Statement 9 (unfolded to literal quantifiers)
theorem probe_statement7_unconditional :
    ∀ u : Fin 22 → List Digit, (∀ j, (u j).length = 22) →
      ∃ w : List Digit, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) :=
  Tokushige7.statement7

theorem probe_statement8_unconditional :
    ∀ u : Fin 25 → List Digit, (∀ j, (u j).length = 25) →
      ∃ w : List Digit, w.length = 25 ∧ ∀ j : Fin 25, g3 25 (u j) w < 3 * (j.val + 1) :=
  Tokushige8.statement8

theorem probe_statement9_unconditional :
    ∀ u : Fin 28 → List Digit, (∀ j, (u j).length = 28) →
      ∃ w : List Digit, w.length = 28 ∧ ∀ j : Fin 28, g3 28 (u j) w < 3 * (j.val + 1) :=
  Tokushige9.statement9

-- 2. Unconditional ProblemCases789 and burning numbers (including n = 22, 25, 28)
theorem probe_problemCases789 : ProblemCases789 :=
  TokushigeProblem.problemCases789_proved

theorem probe_burningNumber22 :
    HasHammingBurningCover 22 16 ∧ ∀ l < 16, ¬ HasHammingBurningCover 22 l :=
  TokushigeProblem.burningNumber_22

theorem probe_burningNumber25_from_stmt8 :
    HasHammingBurningCover 25 18 ∧ ∀ l < 18, ¬ HasHammingBurningCover 25 l :=
  burningNumber_of_statement 8 (by decide) Tokushige8.statement8

theorem probe_burningNumber28 :
    HasHammingBurningCover 28 20 ∧ ∀ l < 20, ¬ HasHammingBurningCover 28 l :=
  TokushigeProblem.burningNumber_28

theorem probe_sixBurningNumbers : SixBurningNumbers :=
  TokushigeProblem.sixBurningNumbers

-- 3. Discharged Remaining8 / Remaining9 and preserved Tranche-4 statements
theorem probe_remaining8_discharged : Remaining8 := Tokushige8.remaining8_proved
theorem probe_remaining9_discharged : Remaining9 := Tokushige9.remaining9_proved

theorem probe_preserved_tranche4 :
    (Statement 7 ↔ Residual7) ∧ (Statement 8 ↔ Remaining8) ∧ (Statement 9 ↔ Remaining9) :=
  ⟨statement7_iff_residual, statement8_iff_remaining, statement9_iff_remaining⟩

-- 4. k = 8 good/bad shape partition & split-block counts
theorem probe_k8_counts :
    goodShapes8.length = 917 ∧ badShapes8.length = 374 ∧
      goodTree8.vals.length = 917 ∧ badTree8.vals.length = 374 ∧
      res8.length = 1 := by
  decide +kernel

-- 5. k = 9 good/bad shape partition & split-block counts
theorem probe_k9_counts :
    goodShapes9.length = 1463 ∧ badShapes9.length = 731 ∧
      goodTree9.vals.length = 1463 ∧ badTree9.vals.length = 731 ∧
      res9.length = 9 := by
  decide +kernel

-- 6. Non-vacuity on concrete centre lists for k = 8 and k = 9 (including a split-block profile!)
def uZero8 : Fin 25 → Word := fun _ => List.replicate 25 Digit.a
def uZero9 : Fin 28 → Word := fun _ => List.replicate 28 Digit.a

theorem probe_nonvacuous_stmt8 :
    ∃ w : Word, w.length = 25 ∧ ∀ j : Fin 25, g3 25 (uZero8 j) w < 3 * (j.val + 1) :=
  Tokushige8.statement8 uZero8 (fun _ => by simp [uZero8])

theorem probe_nonvacuous_stmt9 :
    ∃ w : Word, w.length = 28 ∧ ∀ j : Fin 28, g3 28 (uZero9 j) w < 3 * (j.val + 1) :=
  Tokushige9.statement9 uZero9 (fun _ => by simp [uZero9])

-- Concrete centre list whose profile is the unique k = 8 split-block profile [5,4,4,2,2,2,2,2,2] ∈ res8
def uSplit8 (j : Fin 25) : Word :=
  if j.val = 1 then
    List.replicate 5 Digit.a ++ List.replicate 4 Digit.a ++ List.replicate 4 Digit.a ++
    List.replicate 2 Digit.b ++ List.replicate 2 Digit.b ++ List.replicate 2 Digit.b ++
    List.replicate 2 Digit.c ++ List.replicate 2 Digit.c ++ List.replicate 2 Digit.c
  else if j.val = 2 then
    List.replicate 5 Digit.a ++ List.replicate 4 Digit.b ++ List.replicate 4 Digit.c ++
    List.replicate 2 Digit.a ++ List.replicate 2 Digit.b ++ List.replicate 2 Digit.c ++
    List.replicate 2 Digit.a ++ List.replicate 2 Digit.b ++ List.replicate 2 Digit.c
  else List.replicate 25 Digit.a

theorem probe_uSplit8_mem_res8 :
    toList9 (profile (uSplit8 0) (uSplit8 1) (uSplit8 2)) ∈ res8 := by
  decide +kernel

theorem probe_uSplit8_solved : Solvable 8 uSplit8 :=
  res8_solvable uSplit8 (fun j => by unfold uSplit8; split <;> (try split) <;> simp) probe_uSplit8_mem_res8

#print axioms probe_statement7_unconditional
#print axioms probe_statement8_unconditional
#print axioms probe_statement9_unconditional
#print axioms probe_problemCases789
#print axioms probe_burningNumber22
#print axioms probe_burningNumber25_from_stmt8
#print axioms probe_burningNumber28
#print axioms probe_sixBurningNumbers
#print axioms probe_remaining8_discharged
#print axioms probe_remaining9_discharged
#print axioms probe_preserved_tranche4
#print axioms probe_k8_counts
#print axioms probe_k9_counts
#print axioms probe_nonvacuous_stmt8
#print axioms probe_nonvacuous_stmt9
#print axioms probe_uSplit8_solved
```

Output (`lean --trust=0 Probe296M.lean`, exit code `0`):
```
'probe_statement7_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_statement8_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_statement9_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_problemCases789' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_burningNumber22' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_burningNumber25_from_stmt8' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_burningNumber28' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_sixBurningNumbers' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_remaining8_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_remaining9_discharged' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_preserved_tranche4' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_k8_counts' does not depend on any axioms
'probe_k9_counts' does not depend on any axioms
'probe_nonvacuous_stmt8' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_nonvacuous_stmt9' depends on axioms: [propext, Classical.choice, Quot.sound]
'probe_uSplit8_solved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### G.2 `Sweep296M.lean`

```lean
import Lean
import Mathproofs.Combinatorics

/-! Formalization lane math-formalize5r-296: axiom sweep over every constant declared in all
134 new/changed Tranche-5 modules under `lean/Mathproofs/Combinatorics/`.
Not part of the repository's Lean library. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let laneMods : Array Name := #[
    `Mathproofs.Combinatorics.TernaryTokushige8AllShapes,
    `Mathproofs.Combinatorics.TernaryTokushige8BankChecksA,
    `Mathproofs.Combinatorics.TernaryTokushige8BankChecksB,
    `Mathproofs.Combinatorics.TernaryTokushige8BankChecksC,
    `Mathproofs.Combinatorics.TernaryTokushige8BankChecksD,
    `Mathproofs.Combinatorics.TernaryTokushige8BankFacts,
    `Mathproofs.Combinatorics.TernaryTokushige8Banks,
    `Mathproofs.Combinatorics.TernaryTokushige8Env1DA,
    `Mathproofs.Combinatorics.TernaryTokushige8Env1DB,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D00,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D01,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D02,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D03,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D04,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D05,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D06,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D07,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D08,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D09,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D10,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D11,
    `Mathproofs.Combinatorics.TernaryTokushige8Env2D12,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert01,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert02,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert03,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert04,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert05,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert06,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert07,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert08,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert09,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert10,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert11,
    `Mathproofs.Combinatorics.TernaryTokushige8JointCert12,
    `Mathproofs.Combinatorics.TernaryTokushige8,
    `Mathproofs.Combinatorics.TernaryTokushige8Shapes1D,
    `Mathproofs.Combinatorics.TernaryTokushige8Split,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk01,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk02,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk03,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk04,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk05,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk06,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk07,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk08,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk09,
    `Mathproofs.Combinatorics.TernaryTokushige8Walk10,
    `Mathproofs.Combinatorics.TernaryTokushige8WalkAll,
    `Mathproofs.Combinatorics.TernaryTokushige8WalkData,
    `Mathproofs.Combinatorics.TernaryTokushige9AllShapes,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksA,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksB,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksC,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksD,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksE,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksF,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksG,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksH,
    `Mathproofs.Combinatorics.TernaryTokushige9BankChecksI,
    `Mathproofs.Combinatorics.TernaryTokushige9BankFacts,
    `Mathproofs.Combinatorics.TernaryTokushige9Banks,
    `Mathproofs.Combinatorics.TernaryTokushige9BankSyms,
    `Mathproofs.Combinatorics.TernaryTokushige9Env1DA,
    `Mathproofs.Combinatorics.TernaryTokushige9Env1DB,
    `Mathproofs.Combinatorics.TernaryTokushige9Env1DC,
    `Mathproofs.Combinatorics.TernaryTokushige9Env1DHi,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D00,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D01,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D02,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D03,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D04,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D05,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D06,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D07,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D08,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D09,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D10,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D11,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D12,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D13,
    `Mathproofs.Combinatorics.TernaryTokushige9Env2D14,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert01,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert02,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert03,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert04,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert05,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert06,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert07,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert08,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert09,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert10,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert11,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert12,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert13,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert14,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert15,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert16,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert17,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert18,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert19,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert20,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert21,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert22,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert23,
    `Mathproofs.Combinatorics.TernaryTokushige9JointCert24,
    `Mathproofs.Combinatorics.TernaryTokushige9,
    `Mathproofs.Combinatorics.TernaryTokushige9Shapes1D,
    `Mathproofs.Combinatorics.TernaryTokushige9Split,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk01,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk02,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk03,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk04,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk05,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk06,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk07,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk08,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk09,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk10,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk11,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk12,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk13,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk14,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk15,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk16,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk17,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk18,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk19,
    `Mathproofs.Combinatorics.TernaryTokushige9Walk20,
    `Mathproofs.Combinatorics.TernaryTokushige9WalkAll,
    `Mathproofs.Combinatorics.TernaryTokushige9WalkData,
    `Mathproofs.Combinatorics.TernaryTokushigeJointK,
    `Mathproofs.Combinatorics.TernaryTokushigeSliceBnB,
    `Mathproofs.Combinatorics.TernaryTokushigeSplitBlocks,
    `Mathproofs.Combinatorics.TernaryTokushigeWalkK]
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut perMod : Array (Name × Nat) := laneMods.map (·, 0)
  let mut total := 0
  let mut thms := 0
  let mut defs := 0
  let mut others := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let some k := laneMods.findIdx? (· == modName) | continue
    total := total + 1
    perMod := perMod.modify k (fun (m, c) => (m, c + 1))
    match ci with
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | .axiomInfo _ => axiomDecls := axiomDecls.push n
    | .opaqueInfo _ => opaques := opaques.push n
    | _ => others := others + 1
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless used.contains a do used := used.push a
    let bad := axs.filter (fun a => !std.contains a)
    unless bad.isEmpty do nonstd := nonstd.push (n, bad)
  logInfo m!"SWEEP: {total} constants ({thms} theorems, {defs} definitions, {others} other) in {laneMods.size} lane modules"
  logInfo m!"SWEEP: modules with 0 constants: {perMod.filter (fun p => p.2 == 0)}"
  logInfo m!"SWEEP: axiom declarations in lane modules: {axiomDecls}"
  logInfo m!"SWEEP: opaque constants in lane modules: {opaques}"
  logInfo m!"SWEEP: union of axioms used by all lane constants: {used.qsort (·.toString < ·.toString)}"
  logInfo m!"SWEEP: constants depending on a non-standard axiom: {nonstd.size} {nonstd.toList.take 20}"
  if !nonstd.isEmpty || !axiomDecls.isEmpty || !opaques.isEmpty then
    throwError "Axiom sweep failed!"
```

Output (`lean Sweep296M.lean`, exit code `0`):
```
SWEEP: 256218 constants (178550 theorems, 77642 definitions, 26 other) in 134 lane modules
SWEEP: modules with 0 constants: []
SWEEP: axiom declarations in lane modules: []
SWEEP: opaque constants in lane modules: []
SWEEP: union of axioms used by all lane constants: [Classical.choice, Quot.sound, propext]
SWEEP: constants depending on a non-standard axiom: 0 []
```
