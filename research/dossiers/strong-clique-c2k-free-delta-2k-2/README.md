# A C₂ₖ-free family that beats the conjectured strong-clique bound at Δ = 2k − 2 (k ≥ 3)

**Status:** `[PROVED]` for the exact Lean statements below (Lean 4 v4.33.1, Mathlib `0df444a3`; axioms ⊆ {propext, Classical.choice, Quot.sound}).
Independently re-verified by a separate review session (`audit/VERIFY_A.md`, verdict PASS-WITH-CONDITIONS; the conditions are about
external wording, not soundness). To our knowledge new; see *Prior work* below.

## Result

For k ≥ 3 let **G_k** be the graph on 4k − 4 vertices built from K_{2k−2} on U ∪ W minus the edge uv (U = {u, v}, |W| = 2k − 4),
plus two twins x, y each adjacent exactly to u and v, plus one pendant leaf on each w ∈ W. Then G_k is simple and connected,
Δ(G_k) = 2k − 2, G_k has no cycle of length ≥ 2k (in particular no C₂ₖ subgraph), and all of its 2k² − 3k + 2 edges are pairwise
incident or joined by an edge. Hence

  ω′₂(G_k) = 2k² − 3k + 2 = (2k − 1)(Δ − k + 1) + 1.

So the strong-clique bound ω′₂(G) ≤ (2k − 1)(Δ − k + 1) for C₂ₖ-free G fails at Δ = 2k − 2 for every k ≥ 3. That bound appears as
Conjecture 7 of Cames van Batenburg–Kang–Pirot (arXiv:1903.06087), Conjecture 5 of Cho–Choi–Kim–Park (arXiv:2003.10139),
Conjecture 4.1.8 of Cames van Batenburg's 2018 thesis (Δ ≥ max(4, 2k − 2)) and in Cranston's survey (arXiv:2210.05915,
Δ ≥ max{4, 2k − 2}); each stated range includes Δ = 2k − 2 (verbatim quotes and the correspondence table are in `audit/VERIFY_A.md` §1–3).

## Lean statements (`lean/`, namespace `STRC6`)

- `conj7_false_all_k_ge_3` (`GkDisproof.lean`): for every k ≥ 3 there is a graph on `Fin (4k−4)` with max degree ≤ 2k − 2 (attained),
  no cycle of length 2k, and a strong clique of size 2k² − 3k + 2 > (2k − 1)((2k − 2) − k + 1). Axioms: [propext, Quot.sound].
- `conj7_false_mathlib` (`GkBridge.lean`): the same statement phrased with Mathlib's `SimpleGraph.maxDegree`, `Walk.IsCycle` and
  `lineGraph` extended distance ≤ 2. Axioms: [propext, Classical.choice, Quot.sound]. The bridge lemmas
  (`strongAdj_iff_lineGraph_edist_le_two`, `isStrongClique_iff_mathlib`, `hasCycle_iff_exists_walk_isCycle`, `gk_maxDegree_eq`)
  connect the local definitions to Mathlib's.
- Concrete cases by kernel `decide`: k = 3 (11 > 10, C₆-free, Δ = 4) and k = 4 (22 > 21, C₈-free, Δ = 6).
- `lean/axioms_v2.out` is the recorded `#print axioms` output for all exported theorems. No `sorry`, `native_decide` or custom axioms.

## Scope (please read before citing)

1. The construction matters only at **Δ = 2k − 2**. As literally written with no lower bound on Δ, the inequality already fails for
   Δ ≤ 2k − 3 (K_{Δ+1} is C₂ₖ-free and beats it); G_k beats it in the first range the sources call sharp.
2. **Δ ≥ 2k − 1 is not refuted.** Extending G_k gives at best a tie at Δ = 2k − 1 and loses beyond (`checks/ext_check.py`,
   `audit/PRIOR_WORK_ERRATA.md`). The natural repaired conjecture is ω′₂ ≤ (2k − 1)(Δ − k + 1) for Δ ≥ 2k − 1.
3. The typeset journal versions (Indag. Math. 2020; J. Graph Theory 2021) were not read (paywalled); someone with access should
   confirm no proof-stage condition was added there.
4. This is a small explicit construction: the machine check guarantees correctness, not depth.

## Prior work

A targeted search (`audit/PRIOR_WORK.md`, `audit/VERIFY_A.md` §3: the four sources above, versions/errata, citing papers) found
no statement of this family or of a counterexample at Δ = 2k − 2. "To our knowledge new"; no priority claim.

## Reproduce

- Lean: `lean/replay.sh` (set `MATHLIB_LEAN_PATH` to the `LEAN_PATH` of a Lake project pinned to `lean/MATHLIB-REVISION.txt`
  with toolchain `lean/lean-toolchain`); it rebuilds both modules and diffs `#print axioms` against `axioms_v2.out`.
  Peak memory ~3 GB.
- Independent brute force (Python 3, no dependencies): `python3 checks/check_Hk.py` checks k = 3, 4, 5 (degree, edge count,
  strong clique, absence of C₂ₖ, margin +1); `python3 checks/ext_check.py` checks the extensions to Δ = 2k − 2 + t (writes
  `ext_check.json`; the committed copy is the original run). Both re-run cleanly on 2026-11-28. (`check_Hk.py` uses the earlier
  name H_k for the same graph.)

## Files

`SHA256SUMS` lists every file. The independent verifier (`audit/VERIFY_A.md`) checked the frozen first build, which used the name
H_k; the files here are the versioned rebuild with the family renamed G_k (no other change), whose `#print axioms` output matches the
verified build theorem by theorem.
