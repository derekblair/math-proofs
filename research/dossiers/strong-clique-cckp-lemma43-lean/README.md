# Lean-verified corrected proof of Lemma 4.3 of Cho–Choi–Kim–Park (matchings inside strong cliques force C₂ₖ)

**Status:** `[PROVED]` for the exact Lean statements below (Lean 4 v4.33.1, Mathlib `0df444a3`; axioms ⊆ {propext,
Classical.choice, Quot.sound}; no `sorry`, `native_decide` or custom axioms; 7 modules, about 4,300 lines). A separate review session
verified it independently (`audit/VERIFY.md`, verdict **PASS**). It checked a from-scratch rebuild, the axioms of all exported
declarations, side-by-side statement fidelity against the paper proof, non-vacuity witnesses, and six tamper tests. The submitting
session rebuilt it once more from a clean copy (2026-11-29) with identical axiom output.

This formalizes the corrected paper proof from draft PR #153 (`proof/CORRECTED_PROOF_v2.md`, included here). That proof had two blind
reviews (PASS-WITH-CHANGES on v1, then PASS on v2).

## What is proved

Lemma 4.3 of E.-K. Cho, I. Choi, R. Kim, B. Park, *The strong clique number of graphs with forbidden cycles* (arXiv:2003.10139v1) is
the key step of their bound ω′₂(G) ≤ (2k − 1)Δ + (2k − 1)² for C₂ₖ-free G. In the Lean files (namespace `CCKP43`):

- `cckp_lemma43`: for any simple graph `G` on any type `V`, `k ≥ 3`, and a finite edge set `M` that is a matching and a strong clique
  (pairwise strongly adjacent edges) with `M.card = 2k`, there is `u` and a walk `p : G.Walk u u` with `p.IsCycle ∧ p.length = 2k`.
- `cckp_lemma43_mathlib` (contrapositive, Mathlib notions only): if `G` has no `Walk.IsCycle` of length `2k`, `k ≥ 3`,
  `C : Finset (Sym2 V)` consists of edges of `G` with pairwise `G.lineGraph.edist ≤ 2`, and `M ⊆ C` is a matching (pairwise
  vertex-disjoint), then `M.card ≤ 2k − 1`.
- Variants `cckp_lemma43_card_le`, `cckp_lemma43_fin` (on `Fin n`) and `cckp_lemma43_subgraph` (via Mathlib's `Subgraph.IsMatching`).
  Proved equivalences connect the local `StrongAdj`/`IsMatchingSet` to `lineGraph.edist ≤ 2` and to `Subgraph.IsMatching`.
- `Sanity.lean` contains kernel-checked witnesses:
  - S1 and S2: the bound is attained. A hairy K₅ has a 5-edge matching for k = 3, and for every k ≥ 3 there is a graph on
    `Fin (4k − 2)` with a matching of 2k − 1 edges.
  - S3: a positive instance with a 6-edge matching, where a cycle of length 6 is produced.
  - S4: a k = 2 counterexample. It is C₄-free with a 4-edge matching inside a strong clique, so `3 ≤ k` cannot be dropped.
  - S5: a subgraph-form instance.

There are no hypotheses on Δ, connectivity, maximality or finiteness of `V`; only `M` is finite. Natural-number subtraction is safe
(`k ≥ 3`). See `audit/VERIFY.md` §4 for the elaborated statements and the side-by-side comparison.

## Relation to the published lemma (please read)

- **Same statement.** The statement matches the preprint's Lemma 4.3 for k ≥ 3, phrased for a matching inside a strong clique.
  The preprint's proof (arXiv v1) has local defects, found by our audits and described in `proof/CORRECTED_PROOF_v2.md` §3:
  - **L1:** the transversal W(x) must exclude x′.
  - **L2:** fixing one maximum transversal W(v) per vertex makes three deductions literally false. A 12-vertex example breaks the
    step at k = 3, and it lifts to k ≥ 4.
  - **L3:** a size typo (|M′| = 2k − 3).
  - **L4a–d:** several compressed or omitted steps.
- **Repairs.** The corrected proof proves Claims 4.4–4.6 in a transversal-free form, then lifts them to every valid transversal.
  This repairs L2; the Lean development follows that proof.
- **The lemma is not false.** The defects are gaps in the written argument. The formalization confirms the statement holds for all
  k ≥ 3, and S4 shows that k ≥ 3 is needed.
- **Scope of what was checked.** We checked only the arXiv v1 TeX source, not the journal version (J. Graph Theory 2021), which may
  already fix these points. We have not contacted the authors.
- **What this does not cover.** It does not formalize the large-Δ theorem that uses the lemma, or any other part of that paper.

## Reproduce

`lean/replay.sh`: set `MATHLIB_LEAN_PATH` to the `LEAN_PATH` of a Lake project pinned to `lean/MATHLIB-REVISION.txt`, using toolchain
`lean/lean-toolchain`. `LEAN=` and `OUT=` are optional. The script compiles the 7 modules in order and diffs the emitted `#print
axioms` lines (50) against `lean/axioms.out`. About 2 minutes; peak RSS about 2 GB, mostly file-backed `.olean` mappings (anonymous
memory ≤ 260 MB measured). Re-run 2026-11-29 ~10:05 PST: "axioms identical to the recorded run".

## Files

| Path | Content |
|---|---|
| `lean/CCKP43/*.lean` | the 7 modules: `Defs`, `Special`, `PathLemma`, `BipartitePath`, `Claims44_45`, `Claim46_Main`, `Sanity` |
| `lean/axioms.out`, `lean/replay.sh` | recorded `#print axioms` output and the replay script |
| `proof/CORRECTED_PROOF_v2.md`, `proof/CORRECTED_PROOF_v2_REVIEW.md`, `proof/PLAN.md` | paper proof, its blind review (PASS), and the formalization plan |
| `audit/VERIFY.md`, `audit/BUILD_REPORT.md` | independent verification (PASS) and the build log |

`SHA256SUMS` lists every file. Absolute `/workspace/...` paths and preprint line numbers in the documents refer to our working tree
and the arXiv v1 TeX source, which is not included.
