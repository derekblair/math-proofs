# C₂ₖ-free strong cliques: threshold lowered to Δ ≥ 4k − 2 (k ≤ 9) and ≈ 4.4k (all k), plus a Lean proof of Woodall's cycle theorem

**Status:** `[PROVED IN LEAN, UNCONDITIONAL]`
- Lean 4 v4.33.1, Mathlib `0df444a3`.
- Axioms are within {propext, Classical.choice, Quot.sound}. There is no `sorry`, no `native_decide`, no custom axiom and no SAT step.
- Size: 40 new modules (9,757 lines) on top of 21 unchanged modules of #220.

This PR improves #220, which proved CvBKP Conjecture 7, ω′₂ ≤ (2k − 1)(Δ − k + 1) for C₂ₖ-free graphs, for Δ ≥ 5k − 2. It
lowers that threshold to Δ ≥ f(k), where

- f(k) = 4k − 2 for 3 ≤ k ≤ 9;
- f(k) = ⌊22k/5⌋ − 4 for k ≥ 10.

| k | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 15 | 20 | 50 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| this PR, f(k) | 10 | 14 | 18 | 22 | 26 | 30 | 34 | 40 | 48 | 62 | 84 | 216 |
| #220, 5k − 2 | 13 | 18 | 23 | 28 | 33 | 38 | 43 | 48 | 58 | 73 | 98 | 248 |

Along the way it proves **Woodall's 1972 cycle theorem** in Lean. That result is independent of strong cliques and reusable on its
own; see the separate section below.

Stacked on #220 (and so on #217, #214, #210, #208, #204 and #188). Do not merge without review.

## Exact statements (namespace `KGLow`)

The elaborated statements are in `audit/VERIFY_KGL.md` §4.1 and `audit/BUILD_REPORT.md`.

- **Threshold:** `threshR1 k := if k ≤ 9 then 4 * k - 2 else 22 * k / 5 - 4`. This is a plain definition, so `rfl` gives its
  value at any k.
- **Main theorem** `c2kfree_strongClique_le` (`lean/KGLow/Main.lean`). Assume:
  - `V` is any `Fintype` and `G : SimpleGraph V` has `[DecidableRel G.Adj]`;
  - `3 ≤ k`, `threshR1 k ≤ Δ` and `G.maxDegree ≤ Δ`;
  - `¬ ∃ u (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k`, i.e. no cycle of length exactly 2k (chords allowed);
  - `C : Finset (Sym2 V)`, a set of edges of `G` pairwise at `G.lineGraph.edist ≤ 2`.

  Then `C.card ≤ (2 * k - 1) * (Δ - k + 1)`. There is no other hypothesis. In particular, Woodall's theorem is proved
  inside the package, not assumed.
- **Variants:**
  - `c2kfree_strongClique_le_4k_sub_2`: the explicit form `3 ≤ k ≤ 9`, `4 * k - 2 ≤ Δ`.
  - `c2kfree_strongClique_le_max_form`: the threshold `max (4k − 2) (⌊22k/5⌋ − 4)`. This form is weaker by 1 at k = 8 and 9.
  - `_maxDegree` and `_fin`.
- **k = 4:** `c8free_strongClique_le_d14`. Every C₈-free graph with Δ ≥ 14 has ω′₂ ≤ 7(Δ − 3). Its proof does **not** use
  Woodall's theorem: it uses a K₄,₄-free counting bound and a P₇-free lemma instead.
- **Sharpness:**
  - `hairyKDelta_sharp`: the hairy K₂ₖ₋₁ (K₂ₖ₋₁ with Δ − 2k + 2 pendant edges at each vertex) attains the bound for every
    k ≥ 3 and Δ ≥ 2k − 1.
  - `hairyKDelta_attains_theoremR1` obtains it by applying the main theorem.
  - `boundary_k3_d10`, …, `boundary_k10_d40` check the threshold values (e.g. 40 edges at k = 3, Δ = 10; 77 at k = 4, Δ = 14).
- **Stability and uniqueness:** these hold for Δ ≥ f(k) + 1, and for k = 4 also at Δ ≥ 15 without Woodall's theorem.
  - **Stability** (`c2kfree_strongClique_stability`, with an extra `[DecidableEq V]`): if |C| ≥ (2k − 1)(Δ − k + 1) − (Δ − f(k)) + 1,
    then C is covered by a K₂ₖ₋₁ of G. The same structural description as in #220 holds.
  - **Uniqueness** (`c2kfree_strongClique_unique_extremal`, `_unique_4k_sub_1`, `c8free_strongClique_unique_d15`): if
    |C| = (2k − 1)(Δ − k + 1), then the graph formed by C is isomorphic (`≃g`) to the hairy K₂ₖ₋₁.

## Woodall's theorem (1972), formalized

`lean/KGLow/Woodall_*.lean` (15 modules) imports only Mathlib.
- **`woodall_thm4_cycles`:** let `F : SimpleGraph W` be finite with `n = Fintype.card W ≥ 3` and more than `⌊n²/4⌋` edges
  (`n * n / 4 < F.edgeFinset.card`). Then for every ℓ with `3 ≤ ℓ ≤ (n + 3) / 2`, `F` has a cycle (`Walk.IsCycle`) of length
  exactly ℓ.
- **`woodall_thm4_c2kfree`:** the corollary for k ≥ 3: a C₂ₖ-free graph on n ≥ 4k − 3 vertices has at most ⌊n²/4⌋ edges.

The proof is self-contained (`proof/PROOF_R1.md` §2) and builds these intermediate results. Each one is proved in Lean and is
public in its module, so it can be reused:
- Bondy's pancyclicity lemma for Hamiltonian graphs with more than n²/4 edges (`Woodall_Bondy*`);
- a lemma bounding the degree of vertices outside a longest cycle (`Woodall_ExtDeg`), and its weak-pancyclicity corollary;
- a cycle-length lemma for paths in 2-connected graphs (`Woodall_Vine*`);
- Dirac's circumference bound for 2-connected graphs, and the Erdős–Gallai edge bound for graphs whose cycles are all short
  (`Woodall_Dirac`, `erdos_gallai_cycle_edges_le`).

**Attribution caveat.** This statement is the one usually cited as Woodall (1972), "Sufficient conditions for circuits in
graphs", Proc. London Math. Soc. (3) 24, Theorem 4. It is also in Bollobás, *Extremal Graph Theory*. We did not read the original
paper. Whatever the attribution, the Lean statement above is what is proved.

**Checks specific to Woodall's theorem:**
- The verifier tried three weakened versions, and the build rejected each one:
  - the cycle-length range extended to (n + 3)/2 + 1;
  - the lower end lowered to ℓ ≥ 2;
  - the edge hypothesis weakened to ≥ ⌊n²/4⌋.
- `sorry` placed in either half of the Woodall proof showed up in the main theorem's axioms.
- **Prior formalization:**
  - The pinned Mathlib has no Woodall, Erdős–Gallai cycle, Bondy or Dirac circumference results.
  - A quick web search on 2026-11-30 found other Lean projects with Dirac's and Ore's Hamiltonicity theorems.
  - It also found an Erdős-problems formalization in which a different Woodall theorem is axiomatized, not proved.
  - No formal proof of this theorem was found. That search was not exhaustive.

## What is not covered

- **k ≥ 4 with 2k − 1 ≤ Δ < f(k).** This range stays open.
  - The verifier lowered the threshold by one (f(k) → f(k) − 1, and 4k − 2 → 4k − 3) in the main theorem and inside each module
    that uses it, and every change broke the build. This shows only that **this proof** needs f(k), not that the bound fails
    below it.
  - The method cannot go below about 4.38k for large k (`proof/KGLOW.md` B.2).
- **k = 4 with 7 ≤ Δ ≤ 13.** The brainstorm (`proof/KGLOW.md` §C) rates the cases as follows:
  - Δ = 13 is a small add-on;
  - Δ = 11, 12 would need heavy k = 4-specific case analysis;
  - Δ = 7–10 currently look out of reach both analytically and by SAT under the memory policy.

  None of these is attempted here.
- **Δ ≤ 2k − 2.** The bound can fail there (#185).
- **k = 2** is not treated.
- **k = 3.** Δ ≥ 10 here is the same as #208 and weaker than the series' k = 3 result (Δ ≥ 7 in pure Lean, #214; Δ = 5, 6
  conditional on certified UNSAT, #152 and #217).
- **Stability and uniqueness** start at f(k) + 1, not f(k).

## The proof

`proof/PROOF_R1.md` is the paper proof; the binding fixes are in `proof/PLAN_KGL_ERRATA.md`. As in #220, it uses:
- corrected CCKP Lemma 4.3;
- a Tutte–Berge barrier U with |U| + T ≤ 2k − 1.

**Large T (k − 1 ≤ T ≤ 2k − 1)** uses a "clique-padded" Woodall bound:
- A C₂ₖ-free component on n < 4k − 3 vertices is glued at one vertex to a clique K₄ₖ₋₂₋ₙ. The glued graph is still C₂ₖ-free,
  because the clique is too small for a 2k-cycle and the cut vertex blocks crossing cycles.
- Woodall's theorem is then applied to the result.
- This bound is superadditive over components, and an exact factorization (2T − (2k − 3))(T − (k − 1)) ≥ 0 closes the case at
  Δ ≥ 4k − 2.

**Small T (T ≤ k − 2)** combines three steps:
- a vertex filter on U ("NO-3T") with exact accounting;
- a "staircase" ordering, which lets a weight-2k cycle from #220's `CycleInterp` be realized greedily as an actual 2k-cycle in G;
- Hamilton-cycle averaging (#220's `HamAvg`).

The case arithmetic (`Staircase_Arith`) is pure natural-number algebra. It gives 4k − 2 for k ≤ 9 and ⌊22k/5⌋ − 4 beyond.

## How it was checked

- **Brainstorm and ranking:** `proof/KGLOW.md` ranked six routes and recommended R1, this one, with an estimated 0.85 chance of
  success. The only route rated more likely to succeed (0.95) was a k = 4-only route; R1 includes its result.
- **Plan:**
  - `proof/PROOF_R1.md` and `proof/PLAN_KGL.md`, with a coordinator addendum `proof/BRIEF_KGLPLAN_ADDENDUM.md`: if Woodall's
    theorem could not be proved, find a self-contained substitute. It was not needed.
- **Critique:** a fresh adversarial critique (`proof/CRITIQUE_KGL.md`) gave READY-AFTER-FIXES, with 0 blocking findings.
  - It re-derived Woodall's proof and found it sound.
  - It made 6 major findings. Among them were two wrong algebraic identities in Lemma 7.4 (the inequality itself is true), an
    uncovered case T = 3 in the k = 4 corollary, and an off-by-one in a cycle splice.
  - All were applied as binding errata (`proof/PLAN_KGL_ERRATA.md`).
- **Build** (`audit/BUILD_REPORT.md`, `BUILD_PROGRESS.md`, `PORT_DIFF_LOG.md`):
  - 40 new modules. The 21 reused #220 modules were built from unmodified sources, and their hashes were checked.
  - 3 #220 files were copied under new names, with every diff recorded.
  - A cold replay gave byte-identical `.olean` files.
- **Independent verification** (`audit/VERIFY_KGL.md`, verdict **PASS**):
  - from-scratch rebuild of all 61 modules, with 61/61 `.olean` hashes identical;
  - verbatim axioms;
  - a side-by-side check that the statements say what is claimed, plus its own type audit;
  - a lemma-by-lemma check, and a diff of every copied file against its origin;
  - tamper tests, all rejected or flagged: 2k − 1 → 2k − 2; f(k) − 1 and 4k − 3 in Main, Staircase and LargeT; 14 → 13 at
    k = 4; the three Woodall weakenings; `sorry` propagation.
- **Submitting session's rebuild** (`audit/REBUILD_SUBMITTER.md`):
  - 61/61 modules, with 61/61 `.olean` hashes identical;
  - axioms as in `lean/axioms.out`, 32 declarations, all standard.
- **Memory:** every Lean process stayed under 1000 MiB total VmRSS. The peaks were 924.3 MiB (build), 923.9 MiB (verifier) and
  924.0 MiB (submitter).
  - All memory figures in this dossier are MiB (1 MiB = 1,048,576 bytes), read from the kernel's VmHWM in kB ÷ 1024.
  - During the build, three intermediate iterations exceeded the cap: `Staircase_Refute` 1422 MiB, `Staircase_Case2` 1212 MiB and
    `Sanity_HairyK` 1012 MiB. They were split or simplified to get back under it.

## Reproduce

Run:

```
python3 lean/replay_kgl.py --lean <lean v4.33.1> --mathlib-path "<lake env printenv LEAN_PATH>" --src lean --out <empty dir> \
  --audit lean/audit/CheckAxioms.lean lean/audit/AuditTypes.lean
```

Pin Mathlib to `lean/MATHLIB-REVISION.txt`. The script compiles the 40 `KGLow` modules and the 21 `KGen` modules they import, in
import order. `lean/KGen` holds copies of those 21 files, byte-identical to #220's.

The scripts in `tools/` are the build's drivers. They are kept for transparency, but they hard-code the build machine's paths.

## Prior work

The searches for #220 (2026-11-30, ~04:46–04:52 PST, re-checked ~08:20 PST; see #220's `audit/PRIOR_WORK.md`) found no proof of
CvBKP Conjecture 7 for any k ≥ 3 in any range of Δ. The best published C₂ₖ-free bounds found were:
- 10k²(Δ − 1) (CvBKP);
- (2k − 1)Δ + (2k − 1)² (CCKP).

No new search for strong cliques was run for this PR, only the Woodall formalization check above. The same caveats apply:
- Google Scholar, MathSciNet and zbMATH were not used.
- Paywalled journal versions were not read.
- Very recent or unindexed work cannot be excluded.
