# VERIFY-296 — PR #296 verification lane (math-verify-296)

- **Lane:** `math-verify-296` on bakkie (batch 13 verify+PDF, math-orchestrator 2026-12-09). Run 2026-12-09 to 2026-12-10 (machine local time).
- **PR:** derekblair/math-proofs#296, "Prove Tokushige’s k=7, k=8 and k=9 cases and determine eight Hamming burning numbers". State recorded by `gh pr view 296`: draft, OPEN, base `master`.
- **Head verified:** `peter/hamming-burning-12-ternary-20261204` @ `3a3824be3f440da5e68d11672ed3521502600a3f`. Before committing, `git fetch` confirmed the remote branch was still at this commit.
- **Merge-base with master:** `4d1c100a70299b6366216f0eeb3a2157457daaf5`.
- **Toolchain:** `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`. `lean --version` prints `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679`. The local cache `~/lean-cache/mathlib-56a00585` is at that commit.

## Verdict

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
| L1 | `small_residual_le5` | **PASS full for k ≤ 5.** Tokushige's g(u_i,w) < i is equivalent to k+1−i ≤ c_s(w−u_i) ≤ k+i for all s ∈ Z₃. This is the elementary equivalence in paper Lemma 1.1; it is *not* formalized, so the Lean statements are in band form. A ℕ-indexed centre sequence subsumes finite lists (entry 0 needs length n but is otherwise unused), and bands with i > 2k are vacuous (`good_late`). A probe derives the `Fin (3k+1)` finite-list form in Lean (§6). |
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
- **Band-form equivalence is informal.** The equivalence between Tokushige's g(u_i,w) < i and the band form is a three-line argument (paper Lemma 1.1), and it is not formalized.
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
