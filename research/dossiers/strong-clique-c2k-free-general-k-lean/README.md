# C₂ₖ-free graphs with Δ ≥ 5k − 2 have strong clique number ≤ (2k − 1)(Δ − k + 1), sharp, for every k ≥ 3 (Lean, unconditional)

**Status:** `[PROVED IN LEAN, UNCONDITIONAL]`
- Proved in Lean 4 v4.33.1 with Mathlib `0df444a3`, for **every k ≥ 3 and every Δ ≥ 5k − 2**.
- Axioms are within {propext, Classical.choice, Quot.sound}. There is no `sorry`, no `native_decide`, no custom axiom and no SAT step.
- The package has 33 modules and 9,458 lines.

This is the conjectured bound of Cames van Batenburg, Kang and Pirot (CvBKP, Conjecture 7), proved here only in the range
Δ ≥ 5k − 2 (see "What is not covered"). We know of no earlier proof of it for any k ≥ 3 in any range of Δ, other than this
series' k = 3 results (see "Prior work").

The PR is based on master, where #217 and its preceding stack are already merged. The Lean package imports only
Mathlib: it contains versioned copies (`KGen.CCKP43M.*`, `KGen.TutteBerge*`, `KGen.Defs`) of the corrected CCKP Lemma 4.3 from
#188 and the Tutte–Berge files from #204. The ports include generalization, module splitting and visibility changes;
`audit/PORT_DIFF_LOG.md` lists every diff, and
`tools/check_port_diff.py` checks them.

## Exact statements

All are in namespace `KGen`. The review's statement checks are recorded in `audit/VERIFY_KG.md` §4.1.

- **Main theorem** `c2kfree_strongClique_le` (`lean/KGen/Main.lean`). Assume:
  - `V` is any `Fintype` and `G : SimpleGraph V` has `[DecidableRel G.Adj]`;
  - `3 ≤ k`, `5 * k - 2 ≤ Δ` and `G.maxDegree ≤ Δ`;
  - `¬ ∃ u (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k`. This means no cycle of length exactly 2k, chords allowed, so it is
    not "induced-C₂ₖ-free";
  - `C : Finset (Sym2 V)` with every `e ∈ C` an edge of `G`, and every two edges of `C` at `G.lineGraph.edist ≤ 2`, i.e.
    `C` is a strong clique.

  Then `C.card ≤ (2 * k - 1) * (Δ - k + 1)`. The variants `_maxDegree` (Δ = `G.maxDegree`) and `_fin` (`V = Fin N`) follow.
  Natural-number subtraction is harmless here, because Δ ≥ 5k − 2 > k.
- **Sharpness** `hairyKDelta_sharp`, for every k ≥ 3 and Δ ≥ 2k − 1: the hairy K₂ₖ₋₁ has maximum degree exactly Δ, has no
  cycle of length 2k, and its edge set is a strong clique of size (2k − 1)(Δ − k + 1). The hairy K₂ₖ₋₁ is K₂ₖ₋₁ with
  Δ − 2k + 2 pendant edges at each vertex. `hairyKDelta_attains_theoremA1` obtains the bound by applying the main theorem.
  So the bound is attained for every k ≥ 3 and Δ ≥ 5k − 2.
- **Stability** `c2kfree_strongClique_stability`, for Δ ≥ 5k − 1, with an extra `[DecidableEq V]`:
  - Suppose `|C| ≥ (2k − 2)Δ − (2k − 1)(k − 1) + 5k − 1`.
  - Then there is a clique U of G on exactly 2k − 1 vertices that meets every edge of C.
  - Every vertex outside U has at most one neighbour in U.
  - Each u ∈ U has at most Δ − (2k − 2) edges of C leaving U.
- **Uniqueness of the extremal case** `c2kfree_strongClique_unique_extremal`, for Δ ≥ 5k − 1: if `|C| = (2k − 1)(Δ − k + 1)`,
  then the graph formed by the edges of C (`(SimpleGraph.fromEdgeSet C).induce` on its non-isolated vertices) is isomorphic
  (`≃g`) to the hairy K₂ₖ₋₁ with parameter Δ.
- **Non-vacuity checks:**
  - `boundary_k3_d13` and `boundary_k4_d18` check the sharp example at the threshold: k = 3, Δ = 13 gives 55 edges, and
    k = 4, Δ = 18 gives 105.
  - `empty_graph_nonvacuity` covers the empty case.
  - `lean/audit/AuditTypes.lean` instantiates the theorems on the hairy clique without `open Classical`.

## What is not covered

- **k ≥ 4 with 2k − 1 ≤ Δ ≤ 5k − 3** stays open here. The threshold 5k − 2 comes from the proof's small-matching case.
  - The verifier changed 5k − 2 to 5k − 3 in each of the five modules that use it. Every change made the build fail.
  - This shows only that this proof needs 5k − 2. It does not show that the bound fails below 5k − 2.
- **Δ ≤ 2k − 2.** The bound can fail there. #185 gives the F_k family at Δ = 2k − 2, and K₄ is a counterexample at k = 3, Δ = 3.
- **k = 2 (C₄-free)** is not treated.
- **The k = 3 overlap.** For k = 3 the theorem gives Δ ≥ 13. That is weaker than the series' k = 3 results:
  - Δ ≥ 7, pure Lean (#214);
  - Δ = 5, 6, conditional on certified-UNSAT CNFs (#152, #217);
  - false at Δ = 4 (#185).
- **Stability and uniqueness** are proved only for Δ ≥ 5k − 1, not at Δ = 5k − 2.

## The proof, and how the Lean differs from the paper

`proof/PROOF_A1.md` is the paper proof. It uses:
- corrected CCKP Lemma 4.3 (the edge set of a strong clique has matching number at most 2k − 1);
- the Tutte–Berge formula, giving a barrier U with |U| + T ≤ 2k − 1;
- a large-matching/small-matching split.

The **large case** (`LargeD_Step3`) is a counting identity.

The **small case** in the Lean proof **differs from the paper proof**:
- It filters U' = {x ∈ U : x has ≥ 2k − 1 clique edges leaving U}.
- When G[U'] is sparse, it builds a cycle of length exactly 2k by Hamilton-cycle averaging and even-weight cycle interpolation
  (`HamAvg`, `CycleInterp_*`, `SmallD_Closure`).
- In the remaining dense case (T = 0, |U| = 2k − 1), it uses a linear-forest path packing lifted to a heavy Hamilton cycle
  (`SmallD_T0Bounds`, `SmallD_Forest`, `SmallD_PermLift`, `SmallD_Refute`).
- `Step5Bipartite` uses a direct K_{k,k} cycle.

The independent verifier checked these replacements lemma by lemma (`audit/VERIFY_KG.md` §4.2). The Lean code is the
authoritative proof. **No separate paper write-up of the Lean route is included.** `PROOF_A1.md` is the human-readable proof of
the same theorem, and a fresh adversarial critique found it sound (`proof/CRITIQUE_KG.md`).

## How it was checked

**Forward-fix provenance (bakkie, 2026-12-04 PST):** The original session claims below are retained as history, not
reconstructed evidence. The five cited `proof/` files remain missing and require the author; the original critique and
verify session identities have not been recovered. `audit/VERIFY_KG.md` instead records the identifiable Neon crossed
review on dominic (2026-11-30, session `neon-review-mp-pr220-20261130`), whose technical checks passed but whose overall
verdict was **FAIL** on dossier completeness. Its six recorded tamper tests do not substantiate the additional original
tamper-test claims below. `audit/BUILD_REPORT.md`, `audit/BUILD_PROGRESS.md`, `lean/axioms.out`, the hash manifests and
`audit/vmhwm_submitter_rebuild.tsv` record the new `fix-mp-pr220` lane's runs, not the original submitter's. Memory peaks
are host-dependent; the original 944.3 MiB figure is not a ceiling for other hosts. Check 9 remains blocked by the missing
author documents.

- **Brainstorm:** `proof/KGEN.md` ranked three routes and chose the general-k theorem.
- **Plan and critique:**
  - The paper proof and Lean plan are `proof/PROOF_A1.md` and `proof/PLAN_KG.md`.
  - A fresh adversarial critique (`proof/CRITIQUE_KG.md`) judged the mathematics sound: 0 blocking or major findings.
    It also searched for counterexamples: exhaustive checks of the small-case lemma at k = 3, 4, and SAT searches.
  - It gave the plan READY-AFTER-FIXES, with 4 major fixes. These were applied as binding errata (`proof/PLAN_KG_ERRATA.md`).
- **Build** (`audit/BUILD_REPORT.md`, `audit/BUILD_PROGRESS.md`):
  - 33 modules.
  - A cold replay with byte-identical `.olean` files.
  - An axiom audit and a hygiene scan.
  - A port-diff audit.
  - Tamper tests.
- **Independent verification** (`audit/VERIFY_KG.md`, verdict **PASS**):
  - from-scratch rebuild of all 33 modules, with 33/33 `.olean` hashes identical;
  - verbatim `#print axioms` output;
  - a side-by-side check that the statements say what is claimed;
  - its own type audit;
  - a lemma-by-lemma check of the new modules, and a raw diff of every ported file against its origin;
  - tamper tests, all rejected or flagged:
    - (2k − 1) → (2k − 2);
    - 5k − 2 → 5k − 3 in each of the five modules that use it;
    - dropping the no-2k-cycle hypothesis or the degree hypothesis;
    - `sorry` in a small-case lemma, which propagates to the main theorem's axioms;
    - weakened small-case hypotheses.
- **Submitting session's rebuild** (`audit/REBUILD_SUBMITTER.md`):
  - 33/33 modules, with 33/33 `.olean` hashes identical;
  - axioms as in `lean/axioms.out`.
- **Memory:** every Lean process stayed under 1000 MiB total VmRSS. The peaks were 940.1 MiB (build), 942.5 MiB (verifier) and
  944.3 MiB (submitter).
  - All memory figures in this dossier are MiB (1 MiB = 1,048,576 bytes), read from the kernel's VmHWM in kB ÷ 1024.
  - One intermediate build iteration of `SmallD_Bounds` reached 1074.9 MiB. It was split (`SmallD_T0Bounds`) to get under the cap.

## Reproduce

Run:

```
python3 lean/replay_kg.py --lean <lean v4.33.1> --mathlib-path "<lake env printenv LEAN_PATH>" --src lean --out <empty dir> \
  --audit lean/audit/CheckAxioms.lean lean/audit/AuditTypes.lean
```

Pin Mathlib to `lean/MATHLIB-REVISION.txt`. The script:
1. compiles the 33 `module` files in import order, using `--setup` JSON from `lean/gen_setup.py`;
2. records per-module VmHWM;
3. writes the `#print axioms` output to `<out>/CheckAxioms.out`.

`tools/check_port_diff.py` checks the documented source ports; `lean/replay_kg.py` drives the rebuild.

## Prior work

The searches (`audit/PRIOR_WORK.md`) ran on 2026-11-30, 04:46–04:52 PST, and were re-checked at about 08:20 PST. They used:
- web search;
- the arXiv API (newest first);
- OpenAlex forward citations of CvBKP (Indag. Math. 2020) and CCKP (JGT 2021), with all titles inspected.

Findings:
- CvBKP Conjecture 7, and CCKP's equivalent form (2k − 1)Δ − C(2k − 1, 2), is described as open everywhere found. No proof was
  found for any k ≥ 3 and any range of Δ, large Δ included.
- The best published C₂ₖ-free bounds found are:
  - 10k²(Δ − 1) (CvBKP Thm 8(ii));
  - (2k − 1)Δ + (2k − 1)² (CCKP Thm 1.5);
  - (2k − 1)(Δ − 1) + 2 under the stronger hypothesis {C₂ₖ, C₂ₖ₊₁, C₂ₖ₊₂}-free (CvBKP Thm 8(iii)).
- The newest related preprint found is Kumar–Mohar–Pragada (arXiv:2607.02698, July 2026), a general Δ² bound. It does not
  address C₂ₖ-free graphs.
- No formalization of strong-clique bounds in any proof assistant was found.
- **Caveats:**
  - Google Scholar, MathSciNet and zbMATH were not used.
  - Paywalled journal versions were not read; the arXiv versions were.
  - OpenAlex citation coverage is incomplete.
  - Unindexed or very recent manuscripts and theses cannot be excluded.

  So "new" here means "not found by these searches".
