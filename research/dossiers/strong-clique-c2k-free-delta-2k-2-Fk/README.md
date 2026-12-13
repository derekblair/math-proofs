# A larger C₂ₖ-free family at Δ = 2k − 2: strong cliques exceeding the conjectured bound by k − 2 (k ≥ 3)

**Status:** `[PROVED]` for the exact Lean statements below (Lean 4 v4.33.1, Mathlib `0df444a3`; axioms ⊆ {propext, Classical.choice,
Quot.sound}; no `sorry`, `native_decide` or custom axioms). Independently re-verified by a separate review session
(`audit/VERIFY.md`, verdict PASS: clean rebuild, axiom audit, statement fidelity, tamper tests, independent Python re-check), and
rebuilt once more from a clean copy by the submitting session (2026-11-29, identical axioms). To our knowledge new; see *Prior work*.

This strengthens the companion dossier `strong-clique-c2k-free-delta-2k-2` (PR #148, family G_k, margin +1).

## Result

For k ≥ 3 let **F_k** be the graph on 5k − 7 vertices: A independent with |A| = k − 1; W = {w₀, w₁} an edge; X independent with
|X| = 2k − 4; A complete to W and to X; k − 2 pendant leaves at each vertex of W. Then

- Δ(F_k) = 2k − 2 (attained by every vertex of A ∪ W);
- F_k has **no cycle of length ≥ 2k** (Lean, all k ≥ 3), in particular no C₂ₖ; its longest cycle has length 2k − 1 (brute force, k = 3..6);
- all 2k² − 2k − 1 edges of F_k are pairwise strongly adjacent (line-graph distance ≤ 2).

So ω′₂(F_k) ≥ 2k² − 2k − 1 = (2k − 1)(Δ − k + 1) + (k − 2) at Δ = 2k − 2, beating the conjectured C₂ₖ-free bound
(2k − 1)(Δ − k + 1) by k − 2 and the G_k value 2k² − 3k + 2 by k − 3. For k = 3 (Δ = 4, C₆-free) F_3 has 11 edges, tying G_3;
the margin over G_k is positive from k = 4 (23 vs 22 at Δ = 6). The bound appears as Conjecture 7 of Cames van Batenburg–Kang–Pirot
(arXiv:1903.06087), Conjecture 5 of Cho–Choi–Kim–Park (arXiv:2003.10139) and in Cranston's survey (arXiv:2210.05915); see the
companion dossier for the verbatim quotes and the stated Δ ranges, which include Δ = 2k − 2.

## Lean statements (`lean/`, namespace `STRC6`)

- `fk_conj7_gap_mathlib` (`FkBridge.lean`), for every `k ≥ 3`: there are `G : SimpleGraph (Fin (5k−7))` and `C : Finset (Sym2 _)` with
  `G.maxDegree = 2k − 2`; no `Walk.IsCycle` of length ≥ 2k and none of length exactly 2k; `C` = the edge set of `G`;
  `IsStrongCliqueMathlib G C (2k² − 2k − 1)` (every two members have `G.lineGraph.edist ≤ 2`); `C.card = 2k² − 2k − 1`;
  `(2k − 1)((2k − 2) − k + 1) + (k − 2) = C.card`; `(2k² − 3k + 2) + (k − 3) = C.card`; and `(2k − 1)((2k − 2) − k + 1) < C.card`.
  Axioms: [propext, Classical.choice, Quot.sound].
- `fk_conj7_gap_all_k_ge_3` (`FkDisproof.lean`): the same with the file's local definitions (degree bound + attainment,
  `CycleFree` for all L ≥ 2k, local `IsStrongClique`). Axioms: [propext, Quot.sound].
- Bridge lemmas to Mathlib (`finDeg_eq_degree`, `fk_maxDegree_eq`, `strongAdj_iff_lineGraph_edist_le_two`,
  `isStrongClique_iff_mathlib`, `hasCycle_iff_exists_walk_isCycle`) are the ones from the companion G_k dossier, reused unchanged.
- Kernel `decide` sanity checks: k = 3, 4 (edge count, degrees, strong-clique pairs, no C₆ / C₈) and k = 5 (all but the C₁₀ search,
  which exceeds the heartbeat limit; the general-k theorem covers it).
- `lean/axioms.out`: all 35 `#print axioms` lines emitted during compilation.

General-k statements are proved by real proofs (no `decide` over unbounded k). Natural-number subtraction is safe throughout for k ≥ 3
(checked in `audit/VERIFY.md` §4.2).

## Scope (please read before citing)

1. Like G_k, this concerns **Δ = 2k − 2 only**. Δ ≥ 2k − 1 is not refuted, and nothing here says anything about the true maximum of
   ω′₂ for C₂ₖ-free graphs at Δ = 2k − 2 (F_k is a lower bound; whether 2k² − 2k − 1 is optimal is open to us).
2. The construction was found during our own exploratory analysis (an internal critique of a research outline), then checked by
   brute force for k = 3..6 and formalized. It is a small explicit family: the machine check guarantees correctness, not depth.
3. The paywalled journal versions of the source papers were not read (same caveat as the companion dossier).

## Prior work

The prior-work search in the companion dossier (`strong-clique-c2k-free-delta-2k-2/audit/PRIOR_WORK.md`: the sources above, versions,
errata and citing papers) found no counterexample at Δ = 2k − 2. A further F_k-specific web search (`audit/PRIOR_WORK_Fk.md`:
strong cliques / strong edge-colouring in graphs without long cycles, constructions at Δ = 2k − 2) found nothing that changes this.
Cranston's survey (2026 revision) still lists the conjecture for Δ ≥ max{4, 2k − 2} without a counterexample. Two context notes:
F_k is consistent with the proved bound (2k − 1)(Δ − 1) + 2 for {C₂ₖ, C₂ₖ₊₁, C₂ₖ₊₂}-free graphs (Cames van Batenburg–Kang–Pirot,
Theorem 8(iii)), which F_k satisfies with room to spare; and F_k without its leaves is a subgraph of the classical Kopylov-type
extremal graph K_{k−1} ∨ (independent set + one edge) for circumference ≤ 2k − 1, so the cycle bound uses a well-known mechanism
and the idea may be known informally. "To our knowledge new"; no priority claim.

## Reproduce

- Lean: `lean/replay.sh` (set `MATHLIB_LEAN_PATH` to the `LEAN_PATH` of a Lake project pinned to `lean/MATHLIB-REVISION.txt` with
  toolchain `lean/lean-toolchain`; optional `LEAN=` and `OUT=`). It rebuilds both modules and diffs the emitted `#print axioms` lines
  against `axioms.out`. About 35 s; peak RSS ~2 GB, almost all file-backed `.olean` mappings (anonymous memory ≤ 375 MB measured).
  Re-run 2026-11-29 07:45 PST: "axioms identical to the recorded run".
- Python 3, no dependencies: `python3 checks/check_F.py` (k = 3..6 brute force: degrees, edge count, strong clique, longest cycle;
  output `checks/check_F.out`) and the verifier's independent script `python3 checks/indep_check_F.py` (two separate exhaustive
  cycle-length algorithms plus line-graph diameter; output `checks/indep_check_F.out`). Both re-run cleanly on 2026-11-29.

## Files

`SHA256SUMS` lists every file. `audit/VERIFY.md` (independent verification), `audit/BUILD_REPORT.md` (build log) and
`audit/CANDIDATE_F.md` (original construction note) are records from the working directory and refer to its paths.
