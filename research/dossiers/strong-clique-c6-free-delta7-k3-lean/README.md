# Lean-verified: C₆-free graphs with maximum degree Δ ≥ 7 have strong clique number ≤ 5Δ − 10 (sharp)

**Status:** `[PROVED]` for the exact Lean statements below. Lean 4 v4.33.1 and Mathlib `0df444a3` are used. Axioms are within
{propext, Classical.choice, Quot.sound}, with no `sorry`, `native_decide`, custom axioms, SAT solvers or external certificates.
This adds 36 modules (about 10,500 lines, each ≤ 401 lines) on top of the Δ ≥ 8 development of PR #210, which builds on #208, #204
and #188. **This PR is stacked on #210 (and so on #208, #204 and #188).** It extends the result from Δ ≥ 8 to Δ ≥ 7.
- A separate review session verified it independently (`audit/VERIFY_1D.md`, verdict **PASS**). It checked:
  - a from-scratch rebuild of all 79 modules (#188, #204, #208, #210 and these). All 36 new `.olean` hashes, and all 20 from #210,
    were identical to the build (`audit/OLEAN_HASHES_build.sha256`);
  - the axioms of the headline, sharpness, non-vacuity and new-lemma declarations;
  - the elaborated statements against Theorem 1D, side by side, including sharpness at Δ = 7;
  - all 36 modules, read against the paper proof for vacuity or hidden weakening;
  - 14 tamper tests (5 → 4; Δ ≥ 7 → Δ ≥ 6 in the headline and in every case module; a case bound 25 → 24; a dropped hypothesis;
    `sorry`; and weakening each of four key new lemmas).
- The submitting session rebuilt it once more from this PR's checkout (2026-11-30, `lean/replay.sh`). All 79 modules compiled
  with 0 errors and 0 warnings, the verbatim `#print axioms` output is committed as `lean/axioms.out`, and all 36 new `.olean` hashes (and #210's 20) were
  identical.

## What is proved

The k = 3 case of the strong-clique bound (2k − 1)(Δ − k + 1) for C₂ₖ-free graphs, now for all Δ ≥ 7. In namespace `LD7`
(`lean/LD7/Main.lean`, `Sanity.lean`, `Sanity_K4K4.lean`):

- `c6free_strongClique_le_d7`: let `V` be any `Fintype` and `G : SimpleGraph V` with `G.maxDegree ≤ Δ`, where `7 ≤ Δ`. Suppose `G`
  has no `Walk.IsCycle` of length 6 (chords allowed). Let `C : Finset (Sym2 V)` be edges of `G` that are pairwise at
  `G.lineGraph.edist ≤ 2`. Then `C.card ≤ 5 * Δ - 10`. Since `Δ ≥ 7`, the natural-number subtraction does not truncate.
- `c6free_strongClique_le_maxDegree_d7` (Δ = `G.maxDegree ≥ 7`) and `c6free_strongClique_le_fin_d7` (on `Fin N`) are variants.
- `hairyK5Delta_d7`: the bound is attained for every Δ ≥ 7 by K₅ with Δ − 4 pendant edges at each vertex, with concrete
  instances `hairyK5Delta7_concrete` (20 vertices, 25 edges) and `hairyK5Delta8_concrete`.
- `empty_graph_nonvacuity_d7`, `f1Witness6_d7`, `extR3_forbidden_nonvacuity_d7` and `k4dotK4_nonvacuity_d7` are non-vacuity
  checks for the hypotheses of the headline and of the new case lemmas.

The headline statements use Mathlib notions only, with no custom predicates and no extra hypotheses (`audit/VERIFY_1D.md` §4).

## How the route was chosen and checked

- A route study (`proof/ROUTES_D67.md`) first searched for a counterexample at Δ = 6, 7 and found none. It tested C₆-free
  constructions plus small exact SAT checks, and the hairy K₅ ties the bound. It then ranked three routes. This PR is its top
  route: a purely analytical argument for Δ ≥ 7, with no SAT.
- `proof/PROOF_1D_D7.md` is the paper proof and `proof/PLAN_1D.md` the Lean plan. A fresh adversarial critique
  (`proof/CRITIQUE_1D.md`) returned READY-AFTER-FIXES with 0 blocking findings. It found the new |U| ≤ 2 lemmas sound by its own
  brute force, including an exact check that no relevant 11-vertex configuration with Δ ≤ 7 has ≥ 26 edges. It raised 2 major
  Lean-plan issues (module size; missing context fields and a helper) and 4 minor ones, all applied (`audit/BUILD_REPORT.md`).

## Proof outline

As in #204–#210: by corrected CCKP Lemma 4.3, the spanning subgraph H of a strong clique has matching number ≤ 5. Take a
Tutte–Berge set U with |U| ≤ 5 and bound case by case. At Δ = 8 the |U| ≤ 2 bounds of #210 were tight, so every case is redone for
Δ ≥ 7:
1. **|U| = 5** (`Common2K2`, `CaseU5_*`): a shared 2K₂ → C₆ pattern and a purely algebraic case split. A corollary forbids the
   "ExtR3" five-vertex configuration in the remaining cases.
2. **|U| ≤ 1** (`ExtR3_*`, `CaseU1_D7`, `CaseU0_*`): with ExtR3 forbidden, neighbourhoods become much sparser, giving a sharper
   C₆-free edge bound h₇ = (0, 3, 7, 14, 18, 25) on components.
3. **|U| = 2** (`CaseU2_*`): the only C₆-free, ExtR3-free graph on ≤ 7 vertices with ≥ 12 edges is K₄·K₄ (two K₄'s sharing a
   vertex), which is then ruled out directly.
4. **|U| = 3** (`CaseU3_*`): triangle, K₄-plus-pendant and triangle-free components are handled separately.
5. **|U| = 4** (`CaseU4_*`): a classification of the possible 4-vertex G[U] and of the component C₀ (P₃, K₂, 4K₁, and other
   cases), each closed symbolically.

## Context and novelty

- The bound (2k − 1)(Δ − k + 1) is the conjectured strong-clique bound for C₂ₖ-free graphs (CvBKP; CCKP; Cranston's survey). Our
  earlier PRs show it fails at Δ = 2k − 2 (#185; at k = 3, Δ = 4 the value is 11 > 10) and holds at k = 3, Δ = 5 (#152).
- With this PR, for k = 3 and Δ ≥ 4, the only case left open in this series of PRs is **Δ = 6**.
- The prior-work search in #204 (`audit/PRIOR_WORK_LD3.md` there, 2026-11-29) found no statement of ω′₂ ≤ 5Δ − 10 for C₆-free
  graphs for any range of Δ. No new search was run for this PR. To our knowledge, the Δ = 7 case and its formalization are new.

## What this does not prove

- Δ = 6 is not covered. Several Δ = 7 steps fail at Δ = 6 (the tamper tests that lower Δ ≥ 7 to Δ ≥ 6 all fail). The route study
  plans a SAT-based attack on Δ = 6, but that is not part of this PR.
- Nothing is claimed for k ≥ 4.

## Reproduce

`lean/replay.sh` compiles #188's `CCKP43`, #204's `LD3`, #208's `LD10`, #210's `LD8` and then the 36 `LD7` modules in dependency
order. It then diffs the emitted `#print axioms` lines against `lean/axioms.out`. That file is the verbatim `#print axioms` output
for the 10 printed declarations, taken from the submitting session's rebuild (2026-11-30). Set `MATHLIB_LEAN_PATH` to `lake env printenv LEAN_PATH` from a Lake
project pinned to `lean/MATHLIB-REVISION.txt`. Each module needs well under 1 GB of memory and seconds to compile (after Mathlib).

## Files

- `lean/LD7/*.lean`: the 36 modules; `lean/axioms.out`, `lean/replay.sh`, `lean/lean-toolchain`, `lean/MATHLIB-REVISION.txt`.
- `proof/`: `PROOF_1D_D7.md`, `PLAN_1D.md`, `CRITIQUE_1D.md`, `ROUTES_D67.md`.
- `audit/`: `BUILD_REPORT.md`, `VERIFY_1D.md`, `OLEAN_HASHES_build.sha256`, `HASHES.sha256`.
