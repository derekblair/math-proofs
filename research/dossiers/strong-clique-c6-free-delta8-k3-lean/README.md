# Lean-verified: C₆-free graphs with maximum degree Δ ≥ 8 have strong clique number ≤ 5Δ − 10 (sharp)

**Status:** `[PROVED]` for the exact Lean statements below. Lean 4 v4.33.1 and Mathlib `0df444a3` are used. Axioms are within
{propext, Classical.choice, Quot.sound}, with no `sorry`, `native_decide`, custom axioms, SAT solvers or external certificates.
This adds 20 modules (about 6,400 lines, each ≤ 421 lines) on top of the Δ ≥ 10 development of PR #208, the Δ ≥ 11 development of
PR #204 and the corrected CCKP Lemma 4.3 of PR #188. **This PR is stacked on #208 (and so on #204 and #188).** It extends the
result from Δ ≥ 10 to Δ ≥ 8.
- A separate review session verified it independently (`audit/VERIFY_1C.md`, verdict **PASS**). It checked:
  - a from-scratch rebuild of all 43 modules (#188, #204, #208 and these), with all 20 new `.olean` hashes identical to the build
    (`audit/OLEAN_HASHES_build.sha256`);
  - the axioms of the headline, sharpness and new-lemma declarations;
  - the elaborated statements against Theorem 1C, side by side, including sharpness at Δ = 8 and Δ = 9;
  - every intermediate finite-classification lemma, read against the paper proof for vacuity or hidden weakening;
  - every module forked from #204/#208, against its origin;
  - 13 tamper tests (5 → 4; Δ ≥ 8 → Δ ≥ 7 in the headline and in each case module; dropped hypotheses; `sorry`; weakened
    5-vertex classification).
- The submitting session rebuilt it once more from this PR's checkout (2026-11-29, `lean/replay.sh`). All 43 modules compiled
  with 0 errors and 0 warnings, the axiom output was identical, and all 20 new `.olean` hashes were identical.

## What is proved

The k = 3 case of the strong-clique bound (2k − 1)(Δ − k + 1) for C₂ₖ-free graphs, now for all Δ ≥ 8. In namespace `LD8`
(`lean/LD8/Main.lean`, `Sanity.lean`):

- `c6free_strongClique_le_d8`: let `V` be any `Fintype` and `G : SimpleGraph V` with `G.maxDegree ≤ Δ`, where `8 ≤ Δ`. Suppose `G`
  has no `Walk.IsCycle` of length 6 (chords allowed). Let `C : Finset (Sym2 V)` be edges of `G` that are pairwise at
  `G.lineGraph.edist ≤ 2`. Then `C.card ≤ 5 * Δ - 10`. Since `Δ ≥ 8`, the natural-number subtraction does not truncate.
- `c6free_strongClique_le_maxDegree_d8` (Δ = `G.maxDegree ≥ 8`) and `c6free_strongClique_le_fin_d8` (on `Fin N`) are variants.
- `hairyK5Delta_sharp`: the bound is attained for every Δ ≥ 8 by K₅ with Δ − 4 pendant edges at each vertex, with concrete
  instances `hairyK5Delta8_concrete` (25 vertices, 30 edges) and `hairyK5Delta9_concrete` (30 vertices, 35 edges).
- `empty_graph_nonvacuity_d8` and `extR3_F1_nonvacuity` are non-vacuity checks (the latter for the hypotheses of the new |U| = 3
  machinery).

The headline statements use Mathlib notions only, with no custom predicates and no extra hypotheses (`audit/VERIFY_1C.md` §4).

## Proof outline

`proof/PROOF_1C_D8.md` is the paper proof that the Lean development follows. It went through a plan (`proof/PLAN_1C.md`) and an
adversarial pre-build critique (`proof/CRITIQUE_1C.md`, READY-AFTER-FIXES: 0 blocking; 3 major Lean-plan issues, namely module
size, a non-existent Mathlib lemma `Finset.card_eq_five`, and a malformed non-vacuity statement; 4 minor). All were applied (`audit/BUILD_REPORT.md`), except MINOR-1 and MINOR-2, which are corrected in `proof/PROOF_1C_D8.md` in this commit. An earlier design review had found two of the original pushdown sketches wrong and supplied the fixes
used here. The structure is that of #204/#208: by corrected CCKP Lemma 4.3 the spanning subgraph H of a strong clique has matching
number ≤ 5; take a Tutte–Berge set U with |U| ≤ 5 and bound case by case. Every step that needed Δ ≥ 9 or Δ ≥ 10 is redone:
1. **|U| ≤ 2** (`P5FreeConn`, `P5Free`, `CaseU_Le2_*`): in a C₆-free graph each neighbourhood is P₅-free; an exact P₅-free edge
   bound, a corrected bipartite count between a neighbourhood and the rest, and superadditivity give the needed edge bounds.
   These cases are tight at Δ = 8.
2. **|U| = 3** (`ExtR3`, `FiveVertGe7`, `CaseU3_*`): if H − U has at least 7 edges it lives on one 5-vertex component; a
   classification of 5-vertex graphs with ≥ 7 edges (K₄ plus a pendant edge, K₂ ∨ 3K₁, or containing one of two graphs F₁, F₂)
   closes each case.
3. **|U| = 4** (`CaseU4_*`): the triangle case uses #208's `case_U_eq_4_k3_killer` (valid for Δ ≥ 7); the remaining case gets a
   new algebraic bound at Δ ≥ 8.
4. **|U| = 5** (`CaseU5_*`): an exact form of #208's neighbour-sum bound and a case split on |B| and |N| close Δ ≥ 8.
Everything else is reused from the unchanged `LD3` and `LD10` modules.

## Context and novelty

- The bound (2k − 1)(Δ − k + 1) is the conjectured strong-clique bound for C₂ₖ-free graphs (CvBKP; CCKP; Cranston's survey). Our
  earlier PRs show it fails at Δ = 2k − 2 (#185; at k = 3, Δ = 4 the value is 11 > 10) and holds at k = 3, Δ = 5 (#152).
- With this PR, for k = 3 and Δ ≥ 4, the cases left open in this series of PRs are **Δ = 6 and Δ = 7**.
- The prior-work search in #204 (`audit/PRIOR_WORK_LD3.md` there, 2026-11-29) found no statement of ω′₂ ≤ 5Δ − 10 for C₆-free
  graphs for any range of Δ. No new search was run for this PR. To our knowledge, the Δ = 8, 9 cases and their formalization are new.

## What this does not prove

- Δ = 6 and Δ = 7 are not covered. The |U| ≤ 2 bounds are already tight at Δ = 8, so this argument does not extend to Δ = 7 as is.
- Nothing is claimed for k ≥ 4.

## Reproduce

`lean/replay.sh` compiles #188's `CCKP43`, #204's `LD3`, #208's `LD10` and then the 20 `LD8` modules in dependency order, and diffs
the emitted `#print axioms` lines against `lean/axioms.out`. Set `MATHLIB_LEAN_PATH` to `lake env printenv LEAN_PATH` from a Lake
project pinned to `lean/MATHLIB-REVISION.txt`. Each module needs well under 1 GB of memory and seconds to compile (after Mathlib).

## Files

- `lean/LD8/*.lean`: the 20 modules; `lean/axioms.out`, `lean/replay.sh`, `lean/lean-toolchain`, `lean/MATHLIB-REVISION.txt`.
- `proof/`: `PROOF_1C_D8.md`, `PLAN_1C.md`, `CRITIQUE_1C.md`.
- `audit/`: `BUILD_REPORT.md`, `VERIFY_1C.md`, `OLEAN_HASHES_build.sha256`, `HASHES.sha256`.
