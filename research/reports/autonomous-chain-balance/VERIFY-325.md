# VERIFY-325 — verified proof and paper PDF

**Verdict: PASS at the requested Lean-proof-plus-PDF bar, for the explicitly limited structural-pruning core.**

This does not certify the full 1/3–2/3 conjecture, the dossier's broader poset theorems, or the JavaScript prefix search. One conservative prefix-extrema wording defect is recorded below; it does not invalidate the checked rank-swap/count theorems. The paper uses the corrected implication.

Verified on 2026-12-09 in worktree `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325`.
PR head: `bc82058a153051ce37d0de5a6287b95d6025a8da`; branch was not switched. No commits, pushes, PR operations, or comments were made.

## Scope and exact claims

No PROOF-named file exists in this dossier. The principal sources read were `README.md`, `MajorityStructuralPruning.md`, `MajorityStructuralPruning.lean`, and the relevant companion scope statements.

### PR #325: structural-pruning checkpoint

Let `V` be a type with decidable equality, `n : Nat`, `r : V → V → Prop`, and let `E` be a finite set of equivalences `q : V ≃ Fin n`. The final rules require **exact roster membership**:

`q ∈ E ↔ ∀ a b, r a b → q a < q b`.

For distinct incomparable `i,j`, let `F = {q ∈ E : q i < q j}`, `R = {q ∈ E : q j < q i}`. Write `N = |E|`. The formal statements are:

- `swap_legal`: if `q` is legal, `q i < q j`, every `r`-predecessor of `j` has rank below `i`, and every `r`-successor of `i` has rank above `j`, transposing the ranks of `i,j` preserves legality. The statement explicitly assumes distinctness and both nonrelations.
- `swap_rank_involution`: composing the same transposition twice recovers `q`.
- `one_pred_blocker_swap`: the preceding legality follows if `q z < q i`, each predecessor `a` of `j` satisfies `r a i ∨ a=z ∨ r a z`, and `r i b → r j b` for all `b`.
- `one_succ_blocker_swap`: dually, if `q j < q z`, `r a j → r a i`, and `r i b → r j b ∨ b=z ∨ r z b`, the swap is legal.
- `swap_count_bound`: with forward/reverse membership definitions, a roster containing every legal rank, and a legal swap for each member of `F \ Bad`, the involution yields `|F \ Bad| ≤ |R|`.
- `strict_counterexample_blocker_impossible`: the preceding hypotheses, `|F|+|R|=N`, `3|R|<N`, and `3|Bad|<N` imply `False`.
- `predecessor_rule`: with the exact roster, `z ≠ i`, `Bad={q ∈ E : q i < q z}`, the predecessor/successor inclusions from `one_pred_blocker_swap`, the partition, and both strict count bounds, the conclusion is `False`.
- `successor_rule`: dually, with `j ≠ z`, `Bad={q ∈ E : q z < q j}`, the inclusions from `one_succ_blocker_swap`, the partition, and both strict bounds, the conclusion is `False`.
- `no_blocker_rule`: with exact roster, partition, `3|R|<N`, and inclusions `r a j → r a i` and `r i b → r j b`, the conclusion is `False`; there is no blocker event hypothesis.
- `forward_reverse_partition`: the exact definitions of `F,R` and `i ≠ j` imply `|F|+|R|=|E|`.
- `blocker_contradiction`: for arbitrary finite ambient type `α`, finite sets `F,R,Bad`, partition size `Fintype.card α`, the two strict count bounds and `|F \ Bad|≤|R|` imply `False`.
- `no_blocker_contradiction`: the analogous arithmetic contradiction follows from the partition, `3|R|<Fintype.card α`, and `|F|≤|R|`.

The paper's rank-roster formulation specializes these statements without dropping hypotheses. The formal core permits arbitrary relations `r`; actual finite strict posets are applications. It does not assume a balanced-pair conclusion. The strict reverse bound forces `N>0`, excluding an empty-roster loophole. The final rules take the partition as a hypothesis, but the same module independently derives it from the membership definitions. No accidental vacuity or trivializing extra hypothesis was found.

The informal rules additionally reduce a hypothetical strict counterexample to a transitive majority order and use adjacency to locate a unique extreme blocker on the low-probability side. These reductions, conversion of blocker extrema into the inclusion hypotheses, the degree-distance bound, and the entire search/certificate program remain **written arguments, not assembled Lean theorems**.

### Broader README scope — not promoted by these builds

For an autonomous chain `C` of length `k`, let `r>0` be the number of incomparable outsiders and `m` the number of comparable outsiders. README claims a balanced chain–outsider pair when

`k ≥ max(6, ceil((m+10)/2))`,

and, for `k≥6`, `δ(P) ≥ min(163/486, 1−(m+4)/(k+m+1))`, with no upper bound on `r`. Its Lean companion proves only:

```text
aggregate_tail_cutoff (k m : Nat) (h : m + 10 ≤ 2*k) :
  3*(m+4) ≤ 2*(k+m+1)
next_atom_below_third : 3 * 80 < (243 : Nat)
contraction_changes_witness :
  15 ≤ 3*9 ∧ 3*9 ≤ 2*15 ∧ 2*35 < 3*25
```

The coupling, stochastic domination, binomial-mixture bound, extension counts, and balanced-pair existence are not formalized by those arithmetic statements. The contraction example concerns loss of a particular outside witness, not failure of balanced-pair existence.

README and `MinimalFacetOdds.md` also claim, for distinct minima `v,u`, `A=e(P+v<u)`, `B=e(P+u<v)`, `f=e(P−v)`, `g=e(P−u)`, the inequalities `Bf≤2Ag` and `Ag≤2Bf`; the most likely first minimum then precedes any other minimum with probability at least one third, with a balanced pair for ties. The Lean file checks box-swap injections, finite counting and leading-coefficient lemmas, and arithmetic consequences; identification with the full poset quantities and end-to-end assembly are explicitly outside its formal scope. Other companions are likewise local arithmetic, finite fixtures, or component lemmas. Compiling all 51 files does not certify every accompanying prose theorem.

## Statement fidelity and documented caveat

`MajorityStructuralPruning.md:28` overstates that prefix `cmp` evaluates blocker extrema exactly for every valid completion. Known prefix comparisons can omit future/future relations. For `D=3`, `b=5`, prefix `[1,3]` has valid naturally labelled completion `[1,3,0,0]`, the chain `0<2<3` plus isolated `1`. For `i=0,j=1`, `A=[]` and `B=[2,3]`. The prefix computes `Bmin=[2,3]`; the completed poset has `Bmin=[2]`. This example is a valid bounded-degree completion, not a claimed strict-majority counterexample.

This is a conservative overestimate: the prefix comparison relation is a subrelation of every valid completion on these candidates, so the computed minimal set contains the actual one. Thus a computed extremum count at most one still implies the actual count is at most one. Rule 1's empty-set test is unaffected. The paper records this corrected sufficiency argument; existing source files are deliberately unchanged. A small independent evaluation of the displayed masks and transitivity/degree constraints exited 0 (result copied below).

Historical prose mentions Lean 4.34.1 for this PR and 4.36.0 elsewhere. Those are not the verification used here; the exact repository pin below governed this run.

## Fresh-build environment and clean-state procedure

- Repository pin: `leanprover/lean4:v4.35.0` from `lean/lean-toolchain`.
- Compiler: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- Explicit executable: `/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`; already installed, so no elan installation was attempted.
- Mathlib revision: `56a005855ea17e0b0958f73ec801ae140b0a1679`, matching `lean/lakefile.lean` and `lean/lake-manifest.json`.
- Existing read-only cache: `/home/derekblair/projects/math/math-proofs/lean/.lake/packages/`. Every dependency Git revision was read and matched against this worktree's manifest; Mathlib's own toolchain pin also matched. No Mathlib build, cache download, or package installation occurred.
- All 51 dossier sources were compiled directly from their unchanged contents with `lean -o`, followed by imports of the freshly emitted modules for expanded axiom inspection. Four compiler processes at most were scheduled by this verifier.
- The worktree was searched recursively for same-stem dossier `.olean` files, excluding dependency packages; none were present (`removed_oleans = []`). The task-specific build-output directory was also cleared of its own `.olean` files before compilation; it was fresh. There were no sibling-module imports that could reuse an old dossier proof.
- Project filesystem free space before: `1490850623488` bytes; after: `1490770878464` bytes. This remained far above 100 GB; the runner checks a 110 GB margin before each invocation. Temporary logs, wrappers, and small output artifacts are under `/tmp/math-verify-325-evidence/`; the main project/build working directory is on `/home`.

All commands below used working directory `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325` and this exact environment addition:

```sh
export LEAN_PATH='/tmp/math-verify-325-evidence/build:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/derekblair/projects/math/math-proofs/lean/.lake/packages/Cli/.lake/build/lib/lean'
```

Invocation of the recorded runner:

```sh
python3 /tmp/math-verify-325-evidence/verify_builds.py > /tmp/math-verify-325-evidence/run.log 2>&1
```

Runner exit: 0. Full per-file commands and exits are included below, independent of the temporary log lifetime. Each axiom wrapper is exactly `import <file stem>` followed by `#print axioms <fully qualified name>` for each public theorem/lemma in that source, in source order. The output section lists all those names. Namespace declarations are included in the names; `section` names are not namespaces. One private helper (`RankTailBarrier.sqNonneg`) is not independently exported, and is covered transitively by the public theorem axiom audit.

### Cache revision readback

| Package | Verified Git revision |
|---|---|

| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

| plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |

| LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |

| importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |

| proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |

| aesop | `4a174c490d8707121c4a9290800489f105d85e07` |

| Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |

| batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` |

| Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |


### Every dossier file: build and axiom-audit exits

A build success means fresh elaboration and kernel checking of this source; it is not a claim that a broader prose theorem has been assembled.

| Source file | Build exit | Axiom-audit exit | Public declarations | Build seconds |
|---|---:|---:|---:|---:|

| `AffineWordRegularity.lean` | 0 | 0 | 4 | 2.27 |

| `AutonomousChainArithmetic.lean` | 0 | 0 | 3 | 0.16 |

| `CapDeficit.lean` | 0 | 0 | 2 | 0.4 |

| `CommutingWordClock.lean` | 0 | 0 | 5 | 0.28 |

| `ConditionalFrontier.lean` | 0 | 0 | 2 | 0.37 |

| `ConditionalPrefixPaths.lean` | 0 | 0 | 5 | 1.64 |

| `ConvexMarkedRankCoupling.lean` | 0 | 0 | 3 | 1.25 |

| `CriticalEndpointContraction.lean` | 0 | 0 | 6 | 0.51 |

| `DeletedPrefixRates.lean` | 0 | 0 | 5 | 0.61 |

| `DeletionSlotTransfer.lean` | 0 | 0 | 10 | 0.7 |

| `DetachedAnchorCPC.lean` | 0 | 0 | 4 | 0.62 |

| `DirectedBlockerFixture.lean` | 0 | 0 | 2 | 0.4 |

| `DisconnectedSeparator.lean` | 0 | 0 | 7 | 2.02 |

| `EarlyRelease.lean` | 0 | 0 | 5 | 0.33 |

| `ExactFibonacciSigns.lean` | 0 | 0 | 5 | 0.49 |

| `FibonacciCaps.lean` | 0 | 0 | 3 | 0.65 |

| `FinitePivotRateArithmetic.lean` | 0 | 0 | 5 | 0.33 |

| `FixedAnchorCPCBarriers.lean` | 0 | 0 | 5 | 70.7 |

| `ForcedMinimalStem.lean` | 0 | 0 | 3 | 0.25 |

| `GeneralWindowCoupling.lean` | 0 | 0 | 7 | 0.7 |

| `HeadProbability.lean` | 0 | 0 | 3 | 0.3 |

| `HingeNearTie.lean` | 0 | 0 | 8 | 0.43 |

| `JointRankWindowMLR.lean` | 0 | 0 | 5 | 0.62 |

| `MajorityRunsFixture.lean` | 0 | 0 | 2 | 0.92 |

| `MajorityStructuralPruning.lean` | 0 | 0 | 12 | 2.64 |

| `MinimalFacetOdds.lean` | 0 | 0 | 42 | 4.77 |

| `MixedSpectralThresholds.lean` | 0 | 0 | 5 | 0.72 |

| `NearTieMinima.lean` | 0 | 0 | 5 | 0.56 |

| `OrdinalCPC.lean` | 0 | 0 | 10 | 1.08 |

| `OrientedHeadCutoffArithmetic.lean` | 0 | 0 | 2 | 0.45 |

| `PrimeAdjacencyFixture.lean` | 0 | 0 | 1 | 0.97 |

| `QuantileCapGap.lean` | 0 | 0 | 15 | 4.27 |

| `RankTailBarrier.lean` | 0 | 0 | 5 | 0.74 |

| `RankTiltedOddsArithmetic.lean` | 0 | 0 | 5 | 0.6 |

| `RankWindowMLR.lean` | 0 | 0 | 5 | 0.67 |

| `RegenerationInequality.lean` | 0 | 0 | 2 | 0.28 |

| `ReleaseWordCoupling.lean` | 0 | 0 | 9 | 0.68 |

| `SeparatorFrontier.lean` | 0 | 0 | 4 | 13.55 |

| `SharpBlockOddsArithmetic.lean` | 0 | 0 | 5 | 0.5 |

| `SharperNearTieMinima.lean` | 0 | 0 | 3 | 1.07 |

| `ShiftedWindowLogConcavity.lean` | 0 | 0 | 4 | 0.97 |

| `SternPoset.lean` | 0 | 0 | 11 | 2.03 |

| `TailExchange.lean` | 0 | 0 | 4 | 0.86 |

| `ThinPosetNonTP2.lean` | 0 | 0 | 5 | 7.86 |

| `TwoMinimumCutoffArithmetic.lean` | 0 | 0 | 6 | 0.5 |

| `TwoMinimumCutoffFinite.lean` | 0 | 0 | 2 | 143.72 |

| `TwoSidedFrontier.lean` | 0 | 0 | 3 | 99.89 |

| `VariableCutoffBarrier.lean` | 0 | 0 | 4 | 0.8 |

| `VarianceFacetOdds.lean` | 0 | 0 | 10 | 1.08 |

| `WeightedClosure.lean` | 0 | 0 | 5 | 0.34 |

| `WindowDeletionBarriers.lean` | 0 | 0 | 7 | 15.3 |


Totals: **51/51 builds passed**, **51/51 expanded axiom audits passed**, **300 public theorem/lemma declarations inspected**, **65 axiom-free declarations**; all remaining dependencies are a subset of `propext`, `Classical.choice`, `Quot.sound`.

### Prohibited declarations and build warnings

Exact source scan:

```sh
rg -n '\b(sorry|admit|native_decide|axiom)\b' research/reports/autonomous-chain-balance -g '*.lean'
```

Exit **1**, empty output: **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** `axiom` declaration-token hits. This scans comments as well as executable text. The existing `#print axioms` commands are plural and do not match `axiom`.

Build output contains **0** errors and **0** placeholder-proof warnings. There are **23** ordinary lint warnings, whose location and opening message are listed below; they concern unused variables, simp arguments, tactics, and a deprecated `if_pos` spelling. Full diagnostics remain in the per-file build logs. The PR module has one unused-`hij` warning at line 30. No `sorryAx` or nonstandard axiom occurs in any expanded output.

```text

research/reports/autonomous-chain-balance/DeletedPrefixRates.lean:33:18: warning: Variable name `hh` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
research/reports/autonomous-chain-balance/DeletedPrefixRates.lean:33:31: warning: Variable name `hh'` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean:6:48: warning: This simp argument is unused:
research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean:6:67: warning: This simp argument is unused:
research/reports/autonomous-chain-balance/GeneralWindowCoupling.lean:13:39: warning: Variable name `h` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
research/reports/autonomous-chain-balance/JointRankWindowMLR.lean:18:33: warning: Variable name `ra` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
research/reports/autonomous-chain-balance/MajorityStructuralPruning.lean:30:5: warning: Variable name `hij` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:305:27: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:553:4: warning: Variable name `k` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:554:4: warning: Variable name `k` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
research/reports/autonomous-chain-balance/OrdinalCPC.lean:27:16: warning: This simp argument is unused:
research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:47: warning: this tactic is never executed
research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:43: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.
research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:47: warning: Unused tactic linter: `ring` does nothing.
research/reports/autonomous-chain-balance/TailExchange.lean:8:52: warning: Variable name `hp` is not explicitly referenced.
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:

```


## Full axiom output

The following is the complete stdout/stderr from the expanded per-module `#print axioms` runs. In particular, all twelve PR declarations are included under `MajorityStructuralPruning.lean`.


### AffineWordRegularity.lean

```text
'AffineWord.actual_flags' depends on axioms: [propext]
'AffineWord.genuine_noncommuting' does not depend on any axioms
'AffineWord.backward_cut' depends on axioms: [propext, Quot.sound]
'AffineWord.odd_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### AutonomousChainArithmetic.lean

```text
'MathProofs.Research.AutonomousChain.aggregate_tail_cutoff' depends on axioms: [propext, Quot.sound]
'MathProofs.Research.AutonomousChain.next_atom_below_third' does not depend on any axioms
'MathProofs.Research.AutonomousChain.contraction_changes_witness' does not depend on any axioms
```


### CapDeficit.lean

```text
'CapDeficit.residualCount' depends on axioms: [propext, Quot.sound]
'CapDeficit.deficitCross' depends on axioms: [propext, Quot.sound]
```


### CommutingWordClock.lean

```text
'CommutingWordClock.commutingLetterModes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommutingWordClock.bilinearTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommutingWordClock.cutClockDrop' depends on axioms: [propext, Quot.sound]
'CommutingWordClock.anchorBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommutingWordClock.leadingTie' depends on axioms: [propext]
```


### ConditionalFrontier.lean

```text
'conditional_two_competitors' depends on axioms: [propext, Classical.choice, Quot.sound]
'conditional_one_competitor' depends on axioms: [propext, Quot.sound]
```


### ConditionalPrefixPaths.lean

```text
'ConditionalPrefixPaths.endpoint_factors_cancel' depends on axioms: [propext, Quot.sound]
'ConditionalPrefixPaths.residual_masses' depends on axioms: [propext, Quot.sound]
'ConditionalPrefixPaths.greedy_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConditionalPrefixPaths.exact_hit_counts' depends on axioms: [propext]
'ConditionalPrefixPaths.exact_hit_failure' depends on axioms: [propext]
```


### ConvexMarkedRankCoupling.lean

```text
'ConvexMarkedRankCoupling.reinsert_one' depends on axioms: [propext, Quot.sound]
'ConvexMarkedRankCoupling.reinsert_many' depends on axioms: [propext, Quot.sound]
'ConvexMarkedRankCoupling.relative_rank' depends on axioms: [propext, Quot.sound]
```


### CriticalEndpointContraction.lean

```text
'CriticalEndpointContraction.overlap_bound' depends on axioms: [propext]
'CriticalEndpointContraction.overlap_strict_left' depends on axioms: [propext, Quot.sound]
'CriticalEndpointContraction.exterior_swap_bound' depends on axioms: [propext, Quot.sound]
'CriticalEndpointContraction.exterior_swap_strict' depends on axioms: [propext, Quot.sound]
'CriticalEndpointContraction.marked_counts' does not depend on any axioms
'CriticalEndpointContraction.wrong_midpoint' does not depend on any axioms
```


### DeletedPrefixRates.lean

```text
'DeletedPrefixRates.lower_excess' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.upper_excess' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.split_marginals' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeletedPrefixRates.scaled_hazard_implies_ratio' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.fixed_horizon_barrier' does not depend on any axioms
```


### DeletionSlotTransfer.lean

```text
'centered_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
'slot_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'list_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
'squared_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'transfer_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'threshold_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'threshold_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'deficit_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'surplus_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'quantile_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### DetachedAnchorCPC.lean

```text
'DetachedAnchorCPC.binomial_ratio_decreasing' depends on axioms: [propext, Quot.sound]
'DetachedAnchorCPC.hadamard_reverse_tp2' depends on axioms: [propext]
'DetachedAnchorCPC.row_column_scale' depends on axioms: [propext]
'DetachedAnchorCPC.two_summand_cross' depends on axioms: [propext, Quot.sound]
```


### DirectedBlockerFixture.lean

```text
'MathProofs.Research.DirectedBlockers.dominated_jump_impossible' depends on axioms: [propext, Quot.sound]
'MathProofs.Research.DirectedBlockers.finite_deficit_certificate' depends on axioms: [propext]
```


### DisconnectedSeparator.lean

```text
'DisconnectedSeparator.bounded_range' does not depend on any axioms
'DisconnectedSeparator.large_range' does not depend on any axioms
'DisconnectedSeparator.ratio_bound' does not depend on any axioms
'DisconnectedSeparator.lower_slots' does not depend on any axioms
'DisconnectedSeparator.small_x_exclusion' does not depend on any axioms
'DisconnectedSeparator.lower_middle' does not depend on any axioms
'DisconnectedSeparator.five_margin_fixture' does not depend on any axioms
```


### EarlyRelease.lean

```text
'EarlyRelease.separator_R' does not depend on any axioms
'EarlyRelease.release_cut' does not depend on any axioms
'EarlyRelease.relaxed_shepp' does not depend on any axioms
'EarlyRelease.relaxed_margins' does not depend on any axioms
'EarlyRelease.relaxed_head_bounds' does not depend on any axioms
```


### ExactFibonacciSigns.lean

```text
'exact_core_totals' depends on axioms: [propext]
'exact_core_pair' depends on axioms: [propext]
'step_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'unit_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'core_count_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### FibonacciCaps.lean

```text
'FibonacciCaps.interiorLeft' depends on axioms: [propext, Quot.sound]
'FibonacciCaps.fibStepRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciCaps.bulkOddsThird' depends on axioms: [propext, Quot.sound]
```


### FinitePivotRateArithmetic.lean

```text
'FinitePivotRate.first_sum' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.second_sum' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.third_sum' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.amgm_nat' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.square_rate' depends on axioms: [propext, Quot.sound]
```


### FixedAnchorCPCBarriers.lean

```text
'FixedAnchorCPCBarriers.tail_fixed_anchor_counts' does not depend on any axioms
'FixedAnchorCPCBarriers.translated_pair_prefix_counts' does not depend on any axioms
'FixedAnchorCPCBarriers.fixed_earlier_swap_counts' does not depend on any axioms
'FixedAnchorCPCBarriers.left_probability_reverses' depends on axioms: [propext]
'FixedAnchorCPCBarriers.fixed_rank_endpoint_counts' does not depend on any axioms
```


### ForcedMinimalStem.lean

```text
'ForcedMinimalStem.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedMinimalStem.cannot_exhaust' depends on axioms: [propext, Quot.sound]
'ForcedMinimalStem.chain_fixture' does not depend on any axioms
```


### GeneralWindowCoupling.lean

```text
'GeneralWindowCoupling.contract_expand' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_contract' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_monotone' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_outside' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.release_deadline_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeneralWindowCoupling.hole_capacity' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.shifted_window_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### HeadProbability.lean

```text
'head_breakpoint' does not depend on any axioms
'head_final_bound' does not depend on any axioms
'separator_cubic_sign' does not depend on any axioms
```


### HingeNearTie.lean

```text
'HingeNearTie.sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'HingeNearTie.hinge_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'HingeNearTie.hinge_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'HingeNearTie.exp_taylor_bound' does not depend on any axioms
'HingeNearTie.z_bound' does not depend on any axioms
'HingeNearTie.m_value' does not depend on any axioms
'HingeNearTie.cov_bound' does not depend on any axioms
'HingeNearTie.final_bound' does not depend on any axioms
```


### JointRankWindowMLR.lean

```text
'JointRankWindowMLR.no_collision' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.mixed_release_deadline_nonempty' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.opposite_exclusive_impossible' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.endpoint_nonempty_right' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.endpoint_nonempty_left' depends on axioms: [propext, Quot.sound]
```


### MajorityRunsFixture.lean

```text
'MathProofs.Research.MajorityRuns.dominated_jump_impossible' depends on axioms: [propext, Quot.sound]
'MathProofs.Research.MajorityRuns.exact_fixture' depends on axioms: [propext]
```


### MajorityStructuralPruning.lean

```text
'MajorityStructural.blocker_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.no_blocker_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_rank_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.one_pred_blocker_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.one_succ_blocker_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.strict_counterexample_blocker_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.predecessor_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.successor_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.no_blocker_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.forward_reverse_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### MinimalFacetOdds.lean

```text
'MinimalFacet.wedge_odds' depends on axioms: [propext, Quot.sound]
'MinimalFacet.better_first' depends on axioms: [propext, Quot.sound]
'MinimalFacet.same_first' depends on axioms: [propext, Quot.sound]
'MinimalFacet.edge_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.connected_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_lo' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_hi' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.highFlag_const' does not depend on any axioms
'MinimalFacet.lowFlag_const' does not depend on any axioms
'MinimalFacet.positive_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.highFlag_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.lowFlag_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.posPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.inj_list_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.mem_cart' depends on axioms: [propext, Quot.sound]
'MinimalFacet.length_cart' depends on axioms: [propext, Quot.sound]
'MinimalFacet.nodup_cart' depends on axioms: [propext, Quot.sound]
'MinimalFacet.positive_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.sum_mono' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_add' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_mul' depends on axioms: [propext]
'MinimalFacet.sum_mul_right' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_exchange' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_rectangle' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_upper' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_product_lower' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_area_lower' depends on axioms: [propext, Quot.sound]
'MinimalFacet.triangle_area' depends on axioms: [propext, Quot.sound]
'MinimalFacet.leading_coefficient' depends on axioms: [propext, Quot.sound]
'MinimalFacet.shifted_box' depends on axioms: [propext, Quot.sound]
'MinimalFacet.deletion_boundary_fixture' does not depend on any axioms
'MinimalFacet.exact_half_deletion_fixture' does not depend on any axioms
```


### MixedSpectralThresholds.lean

```text
'MixedSpectralBalance.grid_ports' depends on axioms: [propext]
'MixedSpectralBalance.shared_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedSpectralBalance.commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedSpectralBalance.centered_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedSpectralBalance.primitive_trace_numerator' does not depend on any axioms
```


### NearTieMinima.lean

```text
'NearTieMinima.low_lower' depends on axioms: [propext, Quot.sound]
'NearTieMinima.near_tie_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'NearTieMinima.normalized_high' depends on axioms: [propext, Quot.sound]
'NearTieMinima.near_tie_high' depends on axioms: [propext, Quot.sound]
'NearTieMinima.near_tie' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### OrdinalCPC.lean

```text
'OrdinalCPC.opposed_products' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.one_eq' depends on axioms: [propext]
'OrdinalCPC.pair_le' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.cross_head' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.compose' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.barrier_cpc' does not depend on any axioms
'OrdinalCPC.barrier_lc' does not depend on any axioms
'OrdinalCPC.barrier_after_shuffle' does not depend on any axioms
'OrdinalCPC.family_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrdinalCPC.family_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### OrientedHeadCutoffArithmetic.lean

```text
'OrientedHeadCutoff.cutoffFourFifteenths' depends on axioms: [propext, Quot.sound]
'OrientedHeadCutoff.combine_oriented' depends on axioms: [propext, Quot.sound]
```


### PrimeAdjacencyFixture.lean

```text
'MathProofs.Research.PrimeAdjacencyFixture.exact_fixture' depends on axioms: [propext]
```


### QuantileCapGap.lean

```text
'QuantileCapGap.pointwise_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.covariance_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.entropy_lower_at747' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.exp_series_upper_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.sqrt_035_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.polynomial_rhs_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.final_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.final_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.false_plain_covariance' does not depend on any axioms
'QuantileCapGap.false_normalized_c_covariance' does not depend on any axioms
'QuantileCapGap.false_reference_covariance' does not depend on any axioms
'QuantileCapGap.exp_secant_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.second_kernel_ratio_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.log_115_over32' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.log_product_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### RankTailBarrier.lean

```text
'RankTailBarrier.forward_coefficients' does not depend on any axioms
'RankTailBarrier.reverse_coefficients' does not depend on any axioms
'RankTailBarrier.discrete_failure' does not depend on any axioms
'RankTailBarrier.first_hit_support' does not depend on any axioms
'RankTailBarrier.homogeneous_quadratic_nonneg' depends on axioms: [propext, Quot.sound]
```


### RankTiltedOddsArithmetic.lean

```text
'TiltedOdds.pair_factor' depends on axioms: [propext, Quot.sound]
'TiltedOdds.pair_cov' depends on axioms: [propext, Quot.sound]
'TiltedOdds.cross_sum' depends on axioms: [propext, Quot.sound]
'TiltedOdds.finite_chebyshev' depends on axioms: [propext, Quot.sound]
'TiltedOdds.cutoff257' depends on axioms: [propext, Quot.sound]
```


### RankWindowMLR.lean

```text
'RankWindowMLR.adjacent_cross' depends on axioms: [propext]
'RankWindowMLR.cross_compose' depends on axioms: [propext]
'RankWindowMLR.right_bad_pinned' depends on axioms: [propext, Quot.sound]
'RankWindowMLR.left_bad_pinned' depends on axioms: [propext, Quot.sound]
'RankWindowMLR.marker_cut_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### RegenerationInequality.lean

```text
'regeneration_product_bound' depends on axioms: [propext, Quot.sound]
'two_sided_regeneration_product_bound' depends on axioms: [propext, Quot.sound]
```


### ReleaseWordCoupling.lean

```text
'ReleaseWordCoupling.base_insert' does not depend on any axioms
'ReleaseWordCoupling.retained_insert' does not depend on any axioms
'ReleaseWordCoupling.extra_insert' does not depend on any axioms
'ReleaseWordCoupling.extra_extra_lower_alone' does not depend on any axioms
'ReleaseWordCoupling.extra_extra_upper_alone' does not depend on any axioms
'ReleaseWordCoupling.shifted_release_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReleaseWordCoupling.shifted_release_earlier' does not depend on any axioms
'ReleaseWordCoupling.shifted_deadline_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReleaseWordCoupling.reinsert_marked' depends on axioms: [propext, Quot.sound]
```


### SeparatorFrontier.lean

```text
'separator_quarter_fails' depends on axioms: [propext]
'upper_winner_need_not_first_third' depends on axioms: [propext]
'separator_at_most_three' depends on axioms: [propext, Quot.sound]
'three_requires_large_tail' depends on axioms: [propext, Quot.sound]
```


### SharpBlockOddsArithmetic.lean

```text
'SharpBlock.exchange_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.centered_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.ratio_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.one_step_ratio_decreases' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.minimal_factor_two_fixture' does not depend on any axioms
```


### SharperNearTieMinima.lean

```text
'Sharper.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharper.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharper.nearTie' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### ShiftedWindowLogConcavity.lean

```text
'ShiftedWindowLogConcavity.min_midpoint' depends on axioms: [propext, Quot.sound]
'ShiftedWindowLogConcavity.max_midpoint' depends on axioms: [propext, Quot.sound]
'ShiftedWindowLogConcavity.intersection_midpoint' depends on axioms: [propext, Quot.sound]
'ShiftedWindowLogConcavity.overlap_ratio_logconcave' depends on axioms: [propext]
```


### SternPoset.lean

```text
'SternPoset.exact_flags' depends on axioms: [propext]
'SternPoset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.ray_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.adjacent_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.cross_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.cross_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.exact_critical_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.no_state_collision' depends on axioms: [propext, Quot.sound]
'SternPoset.row_crossing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.central_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.central_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### TailExchange.lean

```text
'TailExchange.exchange_bound' does not depend on any axioms
'TailExchange.exchange_cap' depends on axioms: [propext, Quot.sound]
'TailExchange.scaled_negative' depends on axioms: [propext, Quot.sound]
'TailExchange.children_bound' depends on axioms: [propext, Quot.sound]
```


### ThinPosetNonTP2.lean

```text
'ThinPosetNonTP2.relation_checked' depends on axioms: [propext]
'ThinPosetNonTP2.maximum_incomparability_at_most_four' depends on axioms: [propext]
'ThinPosetNonTP2.ideals_checked' depends on axioms: [propext]
'ThinPosetNonTP2.transfer_counts_checked' depends on axioms: [propext]
'ThinPosetNonTP2.incompatible_betweennesses' does not depend on any axioms
```


### TwoMinimumCutoffArithmetic.lean

```text
'Slot.shepp_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.shepp_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.histogram_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.conditional_ratio_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.rectangular_association' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.decimal_cutoff' depends on axioms: [propext, Quot.sound]
```


### TwoMinimumCutoffFinite.lean

```text
'SlotCone.quarter_finite_check' depends on axioms: [propext]
'SlotCone.cutoff_certificate' depends on axioms: [propext]
```


### TwoSidedFrontier.lean

```text
'two_literal_counts' depends on axioms: [propext]
'mixed_literal_counts' depends on axioms: [propext]
'conditional_group_product_fails' depends on axioms: [propext]
```


### VariableCutoffBarrier.lean

```text
'VariableCutoffBarrier.conditional_counts' does not depend on any axioms
'VariableCutoffBarrier.unconditional_counts' does not depend on any axioms
'VariableCutoffBarrier.conditional_obstruction' does not depend on any axioms
'VariableCutoffBarrier.family_obstruction' does not depend on any axioms
```


### VarianceFacetOdds.lean

```text
'VarianceFacet.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.varianceBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.closeM' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.capUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.nearTie' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.rearrange' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.crossSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.weightedChebyshev' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.cloneCriterion' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### WeightedClosure.lean

```text
'WeightedClosure.arc_nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedClosure.transfer_sum_nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedClosure.nonnegative_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedClosure.inversion_saturation' does not depend on any axioms
'WeightedClosure.saturation_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### WindowDeletionBarriers.lean

```text
'WindowDeletionBarriers.conditional_counts' does not depend on any axioms
'WindowDeletionBarriers.conditional_middle_CPC_fails' depends on axioms: [propext]
'WindowDeletionBarriers.unconditioned_counts' does not depend on any axioms
'WindowDeletionBarriers.no_unconditional_violation' depends on axioms: [propext]
'WindowDeletionBarriers.late_release_counts' does not depend on any axioms
'WindowDeletionBarriers.nonminimal_counts' does not depend on any axioms
'WindowDeletionBarriers.common_failure' does not depend on any axioms
```


## Exact per-file commands and exit codes

The environment and working directory were fixed as specified above. These are the actual argument vectors rendered as shell commands (no Lake rebuild was invoked).


### AffineWordRegularity.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/AffineWordRegularity.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/AffineWordRegularity.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/AffineWordRegularityAxioms.lean
# exit 0
```


### AutonomousChainArithmetic.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/AutonomousChainArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/AutonomousChainArithmetic.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/AutonomousChainArithmeticAxioms.lean
# exit 0
```


### CapDeficit.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/CapDeficit.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/CapDeficit.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/CapDeficitAxioms.lean
# exit 0
```


### CommutingWordClock.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/CommutingWordClock.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/CommutingWordClock.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/CommutingWordClockAxioms.lean
# exit 0
```


### ConditionalFrontier.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ConditionalFrontier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ConditionalFrontier.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ConditionalFrontierAxioms.lean
# exit 0
```


### ConditionalPrefixPaths.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ConditionalPrefixPaths.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ConditionalPrefixPaths.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ConditionalPrefixPathsAxioms.lean
# exit 0
```


### ConvexMarkedRankCoupling.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ConvexMarkedRankCoupling.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ConvexMarkedRankCoupling.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ConvexMarkedRankCouplingAxioms.lean
# exit 0
```


### CriticalEndpointContraction.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/CriticalEndpointContraction.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/CriticalEndpointContraction.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/CriticalEndpointContractionAxioms.lean
# exit 0
```


### DeletedPrefixRates.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/DeletedPrefixRates.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/DeletedPrefixRates.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/DeletedPrefixRatesAxioms.lean
# exit 0
```


### DeletionSlotTransfer.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/DeletionSlotTransfer.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/DeletionSlotTransfer.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/DeletionSlotTransferAxioms.lean
# exit 0
```


### DetachedAnchorCPC.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/DetachedAnchorCPC.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/DetachedAnchorCPCAxioms.lean
# exit 0
```


### DirectedBlockerFixture.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/DirectedBlockerFixture.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/DirectedBlockerFixture.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/DirectedBlockerFixtureAxioms.lean
# exit 0
```


### DisconnectedSeparator.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/DisconnectedSeparator.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/DisconnectedSeparator.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/DisconnectedSeparatorAxioms.lean
# exit 0
```


### EarlyRelease.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/EarlyRelease.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/EarlyRelease.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/EarlyReleaseAxioms.lean
# exit 0
```


### ExactFibonacciSigns.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ExactFibonacciSigns.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ExactFibonacciSigns.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ExactFibonacciSignsAxioms.lean
# exit 0
```


### FibonacciCaps.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/FibonacciCaps.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/FibonacciCaps.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/FibonacciCapsAxioms.lean
# exit 0
```


### FinitePivotRateArithmetic.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/FinitePivotRateArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/FinitePivotRateArithmetic.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/FinitePivotRateArithmeticAxioms.lean
# exit 0
```


### FixedAnchorCPCBarriers.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/FixedAnchorCPCBarriers.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/FixedAnchorCPCBarriers.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/FixedAnchorCPCBarriersAxioms.lean
# exit 0
```


### ForcedMinimalStem.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ForcedMinimalStem.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ForcedMinimalStem.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ForcedMinimalStemAxioms.lean
# exit 0
```


### GeneralWindowCoupling.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/GeneralWindowCoupling.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/GeneralWindowCoupling.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/GeneralWindowCouplingAxioms.lean
# exit 0
```


### HeadProbability.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/HeadProbability.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/HeadProbability.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/HeadProbabilityAxioms.lean
# exit 0
```


### HingeNearTie.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/HingeNearTie.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/HingeNearTie.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/HingeNearTieAxioms.lean
# exit 0
```


### JointRankWindowMLR.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/JointRankWindowMLR.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/JointRankWindowMLR.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/JointRankWindowMLRAxioms.lean
# exit 0
```


### MajorityRunsFixture.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/MajorityRunsFixture.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/MajorityRunsFixture.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/MajorityRunsFixtureAxioms.lean
# exit 0
```


### MajorityStructuralPruning.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/MajorityStructuralPruning.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/MajorityStructuralPruning.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/MajorityStructuralPruningAxioms.lean
# exit 0
```


### MinimalFacetOdds.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/MinimalFacetOdds.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/MinimalFacetOddsAxioms.lean
# exit 0
```


### MixedSpectralThresholds.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/MixedSpectralThresholds.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/MixedSpectralThresholds.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/MixedSpectralThresholdsAxioms.lean
# exit 0
```


### NearTieMinima.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/NearTieMinima.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/NearTieMinima.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/NearTieMinimaAxioms.lean
# exit 0
```


### OrdinalCPC.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/OrdinalCPC.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/OrdinalCPC.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/OrdinalCPCAxioms.lean
# exit 0
```


### OrientedHeadCutoffArithmetic.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/OrientedHeadCutoffArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/OrientedHeadCutoffArithmetic.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/OrientedHeadCutoffArithmeticAxioms.lean
# exit 0
```


### PrimeAdjacencyFixture.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/PrimeAdjacencyFixture.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/PrimeAdjacencyFixture.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/PrimeAdjacencyFixtureAxioms.lean
# exit 0
```


### QuantileCapGap.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/QuantileCapGap.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/QuantileCapGap.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/QuantileCapGapAxioms.lean
# exit 0
```


### RankTailBarrier.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/RankTailBarrier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/RankTailBarrier.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/RankTailBarrierAxioms.lean
# exit 0
```


### RankTiltedOddsArithmetic.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/RankTiltedOddsArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/RankTiltedOddsArithmetic.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/RankTiltedOddsArithmeticAxioms.lean
# exit 0
```


### RankWindowMLR.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/RankWindowMLR.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/RankWindowMLR.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/RankWindowMLRAxioms.lean
# exit 0
```


### RegenerationInequality.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/RegenerationInequality.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/RegenerationInequality.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/RegenerationInequalityAxioms.lean
# exit 0
```


### ReleaseWordCoupling.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ReleaseWordCoupling.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ReleaseWordCoupling.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ReleaseWordCouplingAxioms.lean
# exit 0
```


### SeparatorFrontier.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/SeparatorFrontier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/SeparatorFrontier.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/SeparatorFrontierAxioms.lean
# exit 0
```


### SharpBlockOddsArithmetic.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/SharpBlockOddsArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/SharpBlockOddsArithmetic.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/SharpBlockOddsArithmeticAxioms.lean
# exit 0
```


### SharperNearTieMinima.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/SharperNearTieMinima.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/SharperNearTieMinima.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/SharperNearTieMinimaAxioms.lean
# exit 0
```


### ShiftedWindowLogConcavity.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ShiftedWindowLogConcavity.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ShiftedWindowLogConcavity.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ShiftedWindowLogConcavityAxioms.lean
# exit 0
```


### SternPoset.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/SternPoset.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/SternPoset.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/SternPosetAxioms.lean
# exit 0
```


### TailExchange.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/TailExchange.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/TailExchange.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/TailExchangeAxioms.lean
# exit 0
```


### ThinPosetNonTP2.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/ThinPosetNonTP2.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/ThinPosetNonTP2.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/ThinPosetNonTP2Axioms.lean
# exit 0
```


### TwoMinimumCutoffArithmetic.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/TwoMinimumCutoffArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/TwoMinimumCutoffArithmetic.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/TwoMinimumCutoffArithmeticAxioms.lean
# exit 0
```


### TwoMinimumCutoffFinite.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/TwoMinimumCutoffFinite.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/TwoMinimumCutoffFinite.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/TwoMinimumCutoffFiniteAxioms.lean
# exit 0
```


### TwoSidedFrontier.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/TwoSidedFrontier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/TwoSidedFrontier.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/TwoSidedFrontierAxioms.lean
# exit 0
```


### VariableCutoffBarrier.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/VariableCutoffBarrier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/VariableCutoffBarrier.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/VariableCutoffBarrierAxioms.lean
# exit 0
```


### VarianceFacetOdds.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/VarianceFacetOdds.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/VarianceFacetOdds.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/VarianceFacetOddsAxioms.lean
# exit 0
```


### WeightedClosure.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/WeightedClosure.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/WeightedClosure.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/WeightedClosureAxioms.lean
# exit 0
```


### WindowDeletionBarriers.lean

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance -o /tmp/math-verify-325-evidence/build/WindowDeletionBarriers.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/WindowDeletionBarriers.lean
# exit 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/tmp/math-verify-325-evidence/audit /tmp/math-verify-325-evidence/audit/WindowDeletionBarriersAxioms.lean
# exit 0
```


## Paper and PDF validation

- Source: `research/reports/autonomous-chain-balance/paper.tex`.
- PDF: `research/reports/autonomous-chain-balance/paper.pdf`.
- Absolute PDF path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-325/research/reports/autonomous-chain-balance/paper.pdf`.
- Title: *Zero- and one-blocker pruning in strict-majority orders*.
- Author line: **Derek Blair**.
- Scope: the conditional exact-roster swap/count core, plus explicitly labelled written structural reductions and limits.
- Compiler: existing Tectonic 0.17.0 bundled runtime. The native capability's `~/.local/bin/tectonic` symlink has a missing target; the already-present runtime binary was used instead. No installation was required.
- Initial offline TeX attempt exited **1** because the default TU Latin Modern OpenType font was unavailable. Adding explicit T1 encoding and the already-cached `lmodern` Type 1 fonts resolved it without downloads or installation. Intermediate successful renders exposed line overflow, which was corrected before delivery. The final compile exited **0**, with no overfull/underfull boxes, unresolved references, or missing-character diagnostics. Existing system Fontconfig configuration warnings were nonfatal; no system configuration was changed.
- Compilation command, exit 0:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-325-evidence/pdf-build research/reports/autonomous-chain-balance/paper.tex
cp /tmp/math-verify-325-evidence/pdf-build/paper.pdf research/reports/autonomous-chain-balance/paper.pdf
```

- PDF pages: **7**.
- File size: **73234 bytes**.
- SHA-256: **`78530d4b1d48b1efd64babfdc5885eaf1e9fb2f5c1a1e0566e6cee8814032863`**.
- `pdfinfo`, `pdftotext`, and `pdftoppm` all exited 0. Every rendered page was visually inspected for readable text/math, clipping, overlaps, and pagination; the final rendering has no identified layout defects. Text extraction contains the title, author, theorem statements, verification scope, and references.

Exact inspection commands:

```sh
pdfinfo research/reports/autonomous-chain-balance/paper.pdf
pdftotext -layout research/reports/autonomous-chain-balance/paper.pdf /tmp/math-verify-325-evidence/paper.txt
pdftoppm -scale-to 1400 -png research/reports/autonomous-chain-balance/paper.pdf /tmp/math-verify-325-evidence/render/page
sha256sum research/reports/autonomous-chain-balance/paper.pdf
```

PDF information readback:

```text
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 15:07:23 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           7
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       73234 bytes
Optimized:       no
PDF version:     1.5
```

## Prefix wording example: independent readback

```json
{
  "degree_bound": 3,
  "band": 5,
  "prefix": [
    1,
    3
  ],
  "completion": [
    1,
    3,
    0,
    0
  ],
  "edges": [
    [
      0,
      2
    ],
    [
      0,
      3
    ],
    [
      2,
      3
    ]
  ],
  "prefix_blockers": {
    "A": [],
    "B": [
      2,
      3
    ],
    "Amax": [],
    "Bmin": [
      2,
      3
    ]
  },
  "completion_blockers": {
    "A": [],
    "B": [
      2,
      3
    ],
    "Amax": [],
    "Bmin": [
      2
    ]
  }
}
```

## Sources and reference verification

The paper's mathematical claims are grounded in the checked Lean source and PR-specific prose at the exact head above. Bibliographic context was checked against [Peczarski's 2008 article record](https://openurl.ebsco.com/contentitem/doi%3A10.1007%2Fs11083-008-9081-9?id=ebsco%3Adoi%3A10.1007%2Fs11083-008-9081-9&sid=ebsco%3Aplink%3Acrawler), [Chan–Pak's survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf), and the primary [Aires–Chan–Pak–Panova arXiv record](https://arxiv.org/abs/2609.30888v2). These contextual references are not imported assumptions in the Lean proof. No novelty, priority, or full-conjecture conclusion is drawn from this audit.

## Files changed for harvest

Only these three new uncommitted deliverables are intended for harvest:

1. `research/reports/autonomous-chain-balance/paper.tex`
2. `research/reports/autonomous-chain-balance/paper.pdf`
3. `research/reports/autonomous-chain-balance/VERIFY-325.md`

All pre-existing tracked files are unchanged. Logs, fresh module artifacts, wrapper sources, and PDF renders remain in `/tmp/math-verify-325-evidence/` for local inspection and are not part of the change. No branch switch, commit, push, PR operation, or external comment occurred.
