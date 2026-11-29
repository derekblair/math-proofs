# Lean-verified: C₆-free graphs with maximum degree Δ ≥ 11 have strong clique number ≤ 5Δ − 10 (sharp)

**Status:** `[PROVED]` for the exact Lean statements below. Lean 4 v4.33.1 and Mathlib `0df444a3` are used. Axioms are within
{propext, Classical.choice, Quot.sound}, with no `sorry`, `native_decide`, custom axioms, SAT solvers or external certificates.
There are 10 modules, about 3,700 lines, built on the corrected CCKP Lemma 4.3 development of PR #188 (this PR is stacked on #188).
- A separate review session verified it independently (`audit/VERIFY.md`, verdict **PASS**). It checked:
  - a from-scratch rebuild of both #188 and these modules, with `.olean` hashes identical to the build;
  - the axioms of all headline theorems;
  - the elaborated statements against the paper proof, side by side;
  - sharpness and non-vacuity witnesses;
  - six tamper tests.
- The submitting session rebuilt it once more from this PR's checkout (2026-11-29, `lean/replay.sh`). All 17 modules compiled with
  0 errors and 0 warnings, the axiom output was identical, and the 10 `.olean` hashes were identical.

## What is proved

This is the k = 3 case of the strong-clique bound (2k − 1)(Δ − k + 1) for C₂ₖ-free graphs, for all Δ ≥ 11. In namespace `LD3`
(`lean/LD3/Main.lean`, `Sanity.lean`):

- `c6free_strongClique_le`: let `V` be any `Fintype` and `G : SimpleGraph V` with `G.maxDegree ≤ Δ`, where `11 ≤ Δ`. Suppose `G` has
  no `Walk.IsCycle` of length 6 (chords allowed). Let `C : Finset (Sym2 V)` be edges of `G` that are pairwise at
  `G.lineGraph.edist ≤ 2`. Then `C.card ≤ 5 * Δ - 10`. Since `Δ ≥ 11`, the natural-number subtraction does not truncate:
  5Δ − 10 = 5(Δ − 2).
- `c6free_strongClique_le_maxDegree` states the same with Δ = `G.maxDegree ≥ 11`. `c6free_strongClique_le_fin` states it on `Fin N`.
- `hairyK5Delta_sharp`: the bound is attained for every Δ ≥ 11. The graph is K₅ with Δ − 4 pendant edges at each vertex. It has
  `maxDegree = Δ`, is C₆-free, and all its 5Δ − 10 edges are pairwise at line-graph distance ≤ 2.
- `tutte_berge_exists`: the Tutte–Berge formula, derived here from Mathlib's Tutte 1-factor theorem. It is used in the proof and is
  stated with the local `matchingNumber`, `compHalfSum` and `oddCompCard` (checked in `audit/VERIFY.md` §4).

The headline statements use Mathlib notions only, with no custom predicates (`audit/VERIFY.md` §4.1). No connectivity, nonemptiness
or other extra hypotheses are assumed.

## Proof outline

`proof/PROOF_1A.md` is the paper proof that the Lean development follows. It went through a plan (`proof/PLAN.md`) and an adversarial
pre-build critique (`proof/CRITIQUE.md`, READY-AFTER-FIXES). All 5 major and 6 minor fixes were applied; the deviations are listed in
`audit/BUILD_REPORT.md` §6 and audited in `audit/VERIFY.md` §4.3.
1. Let H be the spanning subgraph of a strong clique. By corrected CCKP Lemma 4.3 (#188), H has matching number at most 5.
2. Take a Tutte–Berge set U, with |U| ≤ 5.
3. Bound the strong clique case by case on |U| ∈ {0..5}. The cases use C₆-free neighbourhood counting, a Kővári–Sós–Turán-type
   count and explicit algebra; there is no `decide` over graphs.

## Context and novelty (please read)

- **The conjecture.** The bound (2k − 1)(Δ − k + 1) is the conjectured strong-clique bound for C₂ₖ-free graphs (Cames van Batenburg
  et al. (CvBKP); also Cho–Choi–Kim–Park (CCKP), and Cranston's survey). It is attained by hairy cliques.
  - Our earlier PRs show the published conjecture fails at Δ = 2k − 2. See the F_k family (#185), and the Δ = 4 value 11 > 10.
  - At k = 3 it holds at Δ = 5 (value 15; #152, SAT-certified and Lean-checked).
- **This PR.** It proves the k = 3 case for every Δ ≥ 11. For comparison, CCKP's general C₂ₖ-free theorem gives
  ω′₂ ≤ (2k − 1)Δ + (2k − 1)² = 5Δ + 25 at k = 3.
- **Novelty.** To our knowledge this is new: no prior statement was found in targeted searches. Those searches were made for Δ = 5
  and Δ = 4 (the k = 3 conjecture was still listed as open in the sources checked, including Cranston's May 2026 survey revision).
  No separate search specific to Δ ≥ 11 has been done. Unindexed and paywalled work may exist. We have not contacted any authors.
- **What remains open at k = 3:** Δ = 6, 7, 8, 9, 10 are not covered here. The bound at Δ = 11 is not claimed to need Δ ≥ 11 for
  truth; it is only where this proof works.

## Reproduce

`lean/replay.sh` compiles the 7 CCKP43 modules from `../strong-clique-cckp-lemma43-lean/lean` and then the 10 LD3 modules, and diffs
the emitted `#print axioms` lines (9) against `lean/axioms.out`.
- Set `MATHLIB_LEAN_PATH` to the `LEAN_PATH` of a Lake project pinned to `lean/MATHLIB-REVISION.txt`, using toolchain
  `lean/lean-toolchain`. `LEAN=`, `OUT=` and `RUN=` (a wrapper prefix) are optional.
- It takes about 1.5 minutes. Anonymous memory per module is ≤ 260 MB measured; total RSS is larger because of file-backed `.olean`
  mappings.
- Re-run 2026-11-29 ~14:59 PST: "axioms identical to the recorded run".

## Files

| Path | Content |
|---|---|
| `lean/LD3/*.lean` | `Defs`, `TutteBergeEasy`, `TutteBerge`, `CommonC6`, `KST`, `CaseU4`, `CaseU5_Accounting`, `CaseU5_Algebra`, `Main`, `Sanity` |
| `lean/axioms.out`, `lean/replay.sh`, `lean/lean-toolchain`, `lean/MATHLIB-REVISION.txt` | recorded axioms, replay script, pins |
| `proof/PROOF_1A.md`, `proof/PLAN.md`, `proof/CRITIQUE.md` | paper proof, formalization plan, and pre-build critique |
| `audit/BUILD_REPORT.md`, `audit/VERIFY.md` | build log and independent verification (PASS) |

`SHA256SUMS` lists every file. Absolute `/workspace/...` and `/tmp/...` paths in the documents refer to our working tree.
