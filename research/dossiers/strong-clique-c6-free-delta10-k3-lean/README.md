# Lean-verified: C₆-free graphs with maximum degree Δ ≥ 10 have strong clique number ≤ 5Δ − 10 (sharp)

**Status:** `[PROVED]` for the exact Lean statements below. Lean 4 v4.33.1 and Mathlib `0df444a3` are used. Axioms are within
{propext, Classical.choice, Quot.sound}, with no `sorry`, `native_decide`, custom axioms, SAT solvers or external certificates.
This adds 6 modules (about 2,400 lines) on top of the Δ ≥ 11 development of PR #204, which is built on the corrected CCKP Lemma 4.3
of PR #188. **This PR is stacked on #204 (and so on #188).** It extends the Δ ≥ 11 result by one value of Δ: Δ = 10.
- A separate review session verified it independently (`audit/VERIFY_1B.md`, verdict **PASS**). It checked:
  - a from-scratch rebuild of all 23 modules (#188, #204 and these), with the 6 new `.olean` hashes identical to the build;
  - the axioms of all 31 public declarations;
  - the elaborated statements against Theorem 1B, side by side, including sharpness at Δ = 10;
  - every module forked from #204, line by line against its origin, for weakening;
  - eight tamper tests (5 → 4, Δ ≥ 10 → Δ ≥ 9 in the headline and inside the case modules, dropped hypothesis, `sorry`).
- The submitting session rebuilt it once more from this PR's checkout (2026-11-29, `lean/replay.sh`). All 23 modules compiled
  with 0 errors and 0 warnings, the axiom output was identical, and the 6 new `.olean` hashes were identical.

## What is proved

The k = 3 case of the strong-clique bound (2k − 1)(Δ − k + 1) for C₂ₖ-free graphs, now for all Δ ≥ 10. In namespace `LD10`
(`lean/LD10/Main.lean`, `Sanity.lean`):

- `c6free_strongClique_le_d10`: let `V` be any `Fintype` and `G : SimpleGraph V` with `G.maxDegree ≤ Δ`, where `10 ≤ Δ`. Suppose `G`
  has no `Walk.IsCycle` of length 6 (chords allowed). Let `C : Finset (Sym2 V)` be edges of `G` that are pairwise at
  `G.lineGraph.edist ≤ 2`. Then `C.card ≤ 5 * Δ - 10`. Since `Δ ≥ 10`, the natural-number subtraction does not truncate:
  5Δ − 10 = 5(Δ − 2).
- `c6free_strongClique_le_maxDegree_d10` states the same with Δ = `G.maxDegree ≥ 10`. `c6free_strongClique_le_fin_d10` states it on
  `Fin N`.
- `hairyK5Delta_sharp`: the bound is attained for every Δ ≥ 10, including Δ = 10 (`hairyK5Delta10_concrete`). The graph is K₅ with
  Δ − 4 pendant edges at each vertex: `maxDegree = Δ`, C₆-free, and all its 5Δ − 10 edges pairwise at line-graph distance ≤ 2.
- `empty_graph_nonvacuity_d10` and `k3_killer_nonvacuity_d7` are non-vacuity checks on the hypotheses of the headline and of the new
  |U| = 4 lemma.

The headline statements use Mathlib notions only, with no custom predicates and no extra hypotheses (`audit/VERIFY_1B.md` §4).

## Proof outline

`proof/PROOF_1B_D10.md` is the paper proof that the Lean development follows. It went through a plan (`proof/PLAN_1B.md`) and an
adversarial pre-build critique (`proof/CRITIQUE_1B.md`, READY-AFTER-FIXES: 2 major Lean-level issues, an instance diamond and module
size, plus minor ones). All were applied (`audit/BUILD_REPORT.md`), except the packaged checksum guards (MINOR-1): the committed `lean/replay.sh` rebuilds all 23 modules unconditionally and diffs the axiom output, and does not run `sha256sum -c HASHES.sha256` or check upstream `.olean` availability. The earlier build report records those guards as running in the historical `/workspace/research/STRC6/` execution, not in this commit's script. The structure is that of #204: by corrected CCKP Lemma 4.3 the
spanning subgraph of a strong clique has matching number ≤ 5; take a Tutte–Berge set U with |U| ≤ 5 and bound case by case. Only two
steps of #204 needed Δ ≥ 11 (proof §2), and both are sharpened here:
1. **|U| = 4, one odd component C₀ of H − U** (`CaseU4_K3`, `CaseU4_D10`): at Δ = 10 the old budget fails only when H[C₀] is a
   triangle. Lemma P10-B (`case_U_eq_4_k3_killer`, proof §3) bounds |S| ≤ 5Δ − 10 directly in that configuration for all Δ ≥ 7; otherwise
   |E(H[C₀])| ≤ 2 and #204's |U| = 4 argument closes at Δ ≥ 10.
2. **|U| = 5, no odd components** (`CaseU5_SumBound`, `CaseU5_Algebra_D10`): #204's Theorem 7.5 lost 1 in one sub-branch. Lemma
   P10-A (Lemmas B9–B10, proof §4) keeps that term and tightens the bound to M_a + M_b ≤ d_c + 7 in every branch, which closes Δ ≥ 10.
Everything else is reused verbatim from the unchanged `LD3` modules of #204.

## Context and novelty

- The bound (2k − 1)(Δ − k + 1) is the conjectured strong-clique bound for C₂ₖ-free graphs (CvBKP; CCKP; Cranston's survey). Our
  earlier PRs show it fails at Δ = 2k − 2 (#185; Δ = 4 value 11 > 10) and holds at k = 3, Δ = 5 (#152). CCKP's general theorem gives
  5Δ + 25 at k = 3.
- The prior-work search in #204 (`audit/PRIOR_WORK_LD3.md` there, 2026-11-29) found no statement of ω′₂ ≤ 5Δ − 10 for C₆-free
  graphs for any range of Δ. No new search was run for this PR. To our knowledge, the Δ = 10 case and its formalization are new.

## What this does not prove

- **Δ = 6, 7, 8, 9 remain open here.** Together with the SAT-based Δ = 5 result (PR #152) and the smaller cases, k = 3 is not yet
  settled for all Δ. Plans for Δ ≥ 8 (further lemma strengthening) and for SAT pilots at Δ = 6, 7 are in progress and not part of
  this PR.
- Nothing is claimed for k ≥ 4.

## Reproduce

`lean/replay.sh` compiles #188's `CCKP43`, #204's `LD3` and then the 6 `LD10` modules in dependency order, and diffs the emitted
`#print axioms` lines against `lean/axioms.out`. Set `MATHLIB_LEAN_PATH` to `lake env printenv LEAN_PATH` from a Lake project pinned
to `lean/MATHLIB-REVISION.txt`. Each module needs well under 1 GB of memory and a few seconds to compile (after Mathlib).

## Files

- `lean/LD10/*.lean`: the 6 modules; `lean/axioms.out`, `lean/replay.sh`, `lean/lean-toolchain`, `lean/MATHLIB-REVISION.txt`.
- `proof/`: `PROOF_1B_D10.md`, `PLAN_1B.md`, `CRITIQUE_1B.md`.
- `audit/`: `BUILD_REPORT.md`, `VERIFY_1B.md`, `HASHES.sha256`.
