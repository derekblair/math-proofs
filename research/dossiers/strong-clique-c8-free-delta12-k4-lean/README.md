# C₈-free strong cliques: ω′₂ ≤ 7(Δ − 3) for Δ ≥ 12 (k = 4, Lean)

**Status: native, Neon review pending.** Stacked on #237 (Δ ≥ 13). Do not merge.

- Result: CvBKP Conjecture 7 at k = 4 now holds for Δ ≥ 12; #237 had Δ ≥ 13. Every C₈-free graph with maximum degree
  ≤ Δ, Δ ≥ 12, has ω′₂ ≤ 7(Δ − 3). The bound is sharp (hairy K₇; 63 edges at Δ = 12).
- Lean, unconditional. Axioms ⊆ {propext, Classical.choice, Quot.sound}; no `sorry`, `admit`, `native_decide`, SAT, or
  `decide` over graphs (`decide` only on concrete `Fin` data).
- Size: 35 new modules in `lean/K4D12/` (7,642 lines; 5,041 of them are generated case trees for Lemma 7A and Lemma 4.1)
  on top of the K4D13 modules of #237 and the 21 `KGen` + 38 `KGLow` modules of #226, all used unchanged.
- Stability and uniqueness at Δ = 12 are **not** proved (left out; cell |U| = 2, T = 5 is tight at 63, see
  `proof/CRITIQUE_K4D12.md` C5).

## Headline

```lean
theorem K4D12.c8free_strongClique_le_d12
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 12 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

Also: `c8free_strongClique_le_maxDegree_d12`, `c8free_strongClique_le_fin_d12`, `hairyKDelta_attains_d12` (sharp for all
Δ ≥ 12), `boundary_k4_d12` (`KGLow.hairyKDelta 4 12` has 63 edges and maximum degree 12), `empty_graph_nonvacuity_d12`,
and the reusable `c8free_n_le_9_edges_le_27` (C₈-free graphs on ≤ 9 vertices have ≤ 27 edges), `lemma7A_P6`,
`lemma7A_AH` (7-vertex graphs with ≥ 16 edges), `star5` (5-vertex weighted-cycle lemma).

## Proof outline (`proof/PROOF_K4D12.md`)
For Δ ≥ 13 the headline is #237's theorem. At Δ = 12, take #226's Tutte–Berge barrier U with |U| + T ≤ 7:
- **T ≥ 4 (Wall 1):** |C| ≤ 12|U| + h₁₂(T) with h₁₂ = (0, 3, 10, 21, 27, 39, 42, 56); the new entry h₁₂(4) = 27 is
  `Ex9_27` (Dirac on 8 vertices).
- **T = 3:** |U| ≤ 3 gives ≤ 57; |U| = 4 with e(H − U) ≤ 15 gives ≤ 63; otherwise a 7-vertex component K₀ carries ≥ 16
  C-edges, and Proposition 3.1 (`Cell43`, via **Lemma 7A** on 7-vertex graphs with ≥ 16 edges) gives |C| ≤ 61.
- **T ≤ 2 (Wall 2):** #226's NO-3T/staircase argument at Δ = 12. Two equality sub-cases are new: **W2-b**
  (|U| = 7, T = 0) and **W2-a** (|U| = 5, direct C_in accounting). Both are closed by **Lemma 4.1** (`Star5`: a 5-vertex
  non-adjacency graph with ≥ 4 edges has a weight-8 cycle unless it is K₁,₄) plus an explicit C₈ (`W2aCyc`).

Lemma 7A and Lemma 4.1 have hand proofs (§3A, §4A); `checks/lemma7a_hand.py` and `checks/star5_hand.py` confirm the
written case lists are exhaustive. In Lean both are generated `by_cases` trees over adjacency bits (`tools/gen_l7.py`,
`tools/gen_star5.py` + `tools/split_star5.py`), every leaf closed by an explicit path or cycle or a counting
contradiction.

## Provenance and review status
- **Everything is native** (the coordinating session, 2026-11-30): paper proof, plan, critique, hand proofs, Lean build
  and verification. The agy models (Neon, Hydrogen) were quota-locked, so no agy session touched this PR. Decision to
  proceed natively: coordinator, 17:42 PST, under Dee's standing ask.
- **Verification V1–V6 was by the same session, so it is not independent** (`audit/VERIFY_NATIVE.md`).
- `Wall1_D12`, `Wall2_*_D12` and `W2Special` start from copies of #237's `Wall1_D13`/`Wall2_*_D13` adapted to Δ = 12
  (`tools/mk_wall1.py`); see `audit/BUILD_REPORT.md`.
- One deviation from the critique's errata: the Lemma 4.1 hand proof (§4A) was written after `Star5` was built (its
  classification was machine-checked before). Lemma 7A's hand proof preceded all Lean work.
- **Neon review pending (~Dec 2, 11 PM PST):** a fresh Neon review of the proof and a fresh Neon verify of the build will
  run after the agy quota resets; results will be appended here and to the PR.

## Verification (native)
- **V1, cold replay:** `tools/replay.sh` rebuilt all 35 modules from sources into an empty directory; 35/35 `.olean`
  byte-identical to the build (`audit/OLEAN_HASHES_{build,replay}.sha256`). The 72 upstream oleans match #237's manifest
  bit-for-bit (`tools/verify_upstream.py`).
- **V2, axioms:** `lean/axioms.out`, 17 declarations, all `[propext, Classical.choice, Quot.sound]`.
- **V3, hygiene:** no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`
  (`audit/hygiene.out`). The only `set_option`s silence linters.
- **V4, statement fidelity:** `lean/audit/AuditTypes.lean` prints the headline types and restates the headline (and the
  63-edge sharpness at Δ = 12) in plain Mathlib, closed by the theorem (`audit/types.out`).
- **V5, tampers:** 14 tampers, all rejected: threshold 12 → 11 (headline, `Fin` form), bound − 1, cycle 8 → 9, degree
  Δ + 1, h₁₂(4) 27 → 26, Lemma 2.1 27 → 26, Prop. 3.1 40 → 39, Lemma 4.1 hypothesis 4 → 3, W2-a 64 → 63, Lemma 7A
  16 → 15 edges, and removal of C₈-freeness, of the degree bound, and distance ≤ 2 → ≤ 3. A `sorry` inside `star5` and
  one inside `lemma7A_P6` each show up as `sorryAx` in the headline's axioms (`audit/tamper_results.json`). Caveat: the
  12 → 11 rejections show only that this proof needs Δ ≥ 12.
- **V6, portable script:** `lean/replay_k4d12.py` was run end to end on a merged source tree (#226's `lean/KGen`,
  `lean/KGLow`, #237's `lean/K4D13`, this `lean/K4D12`): `REPLAY OK`, 104 modules, K4D12 oleans 35/35 identical to the
  build, same axioms output; see `audit/VERIFY_NATIVE.md`.
- **Memory:** every Lean process stayed under 1000 MiB. Peak for a final module 913.6 MiB (`Wall2_Case2_D12`); highest
  during the build 978.7 MiB (`Wall2_D12` before it was split into three modules).

## Reproduce

```
mkdir S && cp -r <#226 dossier>/lean/KGen <#226 dossier>/lean/KGLow <#237 dossier>/lean/K4D13 lean/K4D12 S/
python3 lean/replay_k4d12.py --lean <lean v4.33.1> --mathlib-path "<lake env printenv LEAN_PATH>" --src S --out <empty dir> \
  --audit lean/audit/AuditAxioms.lean lean/audit/AuditTypes.lean
```

Pin Mathlib to `lean/MATHLIB-REVISION.txt`. `tools/` holds the build's drivers and generators (they hard-code the build
machine's paths); `checks/` holds the Python cross-checks (`checks/CHECKS.sha256`).

## Not covered
k = 4 with 7 ≤ Δ ≤ 11 is still open. Stability and uniqueness at Δ = 12 are not claimed.

## Prior work
No new literature search was run for this PR; #220's search (see its `audit/PRIOR_WORK.md`) applies, with the same caveats.

**Neon peer review (2026-12-03):** audit/NEON_REVIEW_244.md, ACCEPT (0 blocking, 0 major, 6 minor); errata and fixes in proof/CRITIQUE_K4D12.md (docs and replay scripts only; no Lean source or olean changed).
