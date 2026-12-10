# VERIFY-296 — PR #296 verification lane (math-verify-296) and formalization lanes (math-formalize-296, math-formalize2-296)

- **Lane:** `math-verify-296` on bakkie (batch 13 verify+PDF, math-orchestrator 2026-12-09). Run 2026-12-09 to 2026-12-10 (machine local time).
- **PR:** derekblair/math-proofs#296, "Prove Tokushige’s k=7, k=8 and k=9 cases and determine eight Hamming burning numbers". State recorded by `gh pr view 296`: draft, OPEN, base `master`.
- **Head verified:** `peter/hamming-burning-12-ternary-20261204` @ `3a3824be3f440da5e68d11672ed3521502600a3f`. Before committing, `git fetch` confirmed the remote branch was still at this commit.
- **Merge-base with master:** `4d1c100a70299b6366216f0eeb3a2157457daaf5`.
- **Toolchain:** `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`. `lean --version` prints `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679`. The local cache `~/lean-cache/mathlib-56a00585` is at that commit.
- **Formalization lane:** `math-formalize-296` on bakkie, 2026-12-10, the successor to the FAIL-headline verdict below. It added Lean commits `8843345dc` (Tokushige-form statements and reductions) and `dfcd6cad0` (b(H(20,3)) = 15 and b(H(23,3)) = 17) to the same branch, plus the commit that records this update. Before each push, `git fetch` confirmed that the remote branch was at the expected parent. The details are in §11.
- **Second formalization lane:** `math-formalize2-296` on bakkie, 2026-12-10, the successor to the PARTIAL verdict of `math-formalize-296`. It added Lean commits `350d611b5` (b(H(15,3)) = 12 and b(H(18,3)) = 14), `e33821114` (b(H(21,3)) = 16) and `23c1aa266` (`Statement 7` for 265 profile shapes) to the same branch, plus the commit that records this update. Before each push, `git fetch` confirmed that the remote branch was at the expected parent. The details are in §12.

## Current verdict (math-formalize2-296, 2026-12-10): PARTIAL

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

The four-ball criterion provably fails at n = 24 (`FourBall.fineBoundFails_24`). The PR's own `dimension-24/DIM24.md`, like `dimension-21/DIM21.md`, needs product-histogram certificates for most surviving profiles, so the two-centre criterion of §12.2 is not expected to suffice (not checked separately). The product test of §12.4 applies in principle. Its cost was estimated from the PR's certificate `dimension-24/H24-CERT.tsv.gz`, decompressed into scratch (script `f6/mixed24.py`, rerun for this record):

```
mixed rows 1452 distinct mixed shapes 983
sum H*|G|*r 65974935 worst (471420, (4, 5, 11, 2, 2), [0, 3, 4], [4, 2, 2], 291, 540)
```

In 1,452 rows the certificate does not fix the histograms of some small blocks but enumerates them (the set G of admissible histograms), each against all centre histograms (H). Checking these rows as in §12.4 needs about 66 million packed products in the kernel. That is more than 200 times the 286,388 products of all 265 k = 7 certificates, which already take about nine minutes of kernel time. It would also have to run on every CI push. This tranche therefore stopped at n = 21 and turned to target 3.

### 12.13 The exact remaining gap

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
