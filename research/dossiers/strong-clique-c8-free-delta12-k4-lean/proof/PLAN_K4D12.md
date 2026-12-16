# PLAN_K4D12: Lean plan for k = 4, Δ = 12 (stacked on #237)

**Label: native, Neon review pending.** Coordinating session, 2026-11-30. Paper proof: `PROOF_K4D12.md`. Binding errata:
`CRITIQUE_K4D12.md`.

## Headline (statement fidelity target)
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
For Δ ≥ 13 this is `K4D13.c8free_strongClique_le_d13`; the new content is Δ = 12. There are also `_maxDegree_d12` and
`_fin_d12` variants, `boundary_k4_d12` (63 edges, maxDegree 12) and nonvacuity. Stability and uniqueness are out of scope.

## Modules (estimated LOC; all must stay ≤ 1000 MiB, split if > 950 MiB)
| # | Module | Content | Est. LOC | Risk |
|---|---|---|---:|---|
| 1 | `K4D12.TwoConn8` | (D8): 8 vertices with min degree ≥ 4 ⇒ `IsTwoConnected`, then C₈ via `dirac_two_connected_cycle` | 150–250 | medium |
| 2 | `K4D12.Ex9_27` | Lemma 2.1: C₈-free on ≤ 9 vertices ⇒ ≤ 27 edges (min-degree split, K₇ + y) | 200–300 | medium |
| 3 | `K4D12.Wall1A_D12` | table h₁₂ = (0,3,10,21,27,39,42,56), superadditivity, cells T ≥ 4 | 250 (port of Wall1_D13) | low |
| 4 | `K4D12.Lemma7A_*` | Lemma 7A (P6, AH, pendant split) **by hand**, several modules | **800–1500** | **high** (no hand proof exists, §6 of PROOF) |
| 5 | `K4D12.Cell43` | Prop. 3.1 from (F1)–(F3) and Lemma 7A | 300–400 | medium |
| 6 | `K4D12.Star5` | Lemma 4.1 (5-vertex classification) by hand | 200–350 | medium |
| 7 | `K4D12.Wall2_D12` (+ `_Case2`) | Wall-2 arithmetic at Δ = 12; W2-b via Star5; W2-a via a new C_in-explicit accounting and the C₈ construction | 500–700 | medium-high |
| 8 | `K4D12.Main`, `Sanity` | assembly over 36 cells, variants, boundary | 150 | low |
|   | **Total** | | **≈ 2,550–3,900** | |

The upstream modules (21 KGen + 38 KGLow + the #237 K4D13 modules reused, e.g. `Staircase_Realize_Low`, `Arith`
helpers) are imported unchanged.

## Gates (unchanged)
- Every Lean start waits for `sched/memacct.py` effective_free ≥ 0 and then goes through `run_low_lean_candidate_v3.sh`.
- One process at a time, with a 1000 MiB per-module cap.
- Standard axioms only; no `sorry`, `admit` or `native_decide`.
- No `decide` over graphs: the 27,896-graph check for Lemma 7A cannot be moved into the kernel (see CRITIQUE C1).
- Then V1–V6 as for #237, including hypothesis-removal tampers.

## Go / no-go
The build is **NO-GO in this run** until module 4 has a hand proof (CRITIQUE C1, blocking). Modules 1–3 and 6–8 have
complete paper proofs and could be built.

## Outcome (native, 2026-11-30 ~19:00 PST; Neon review pending)
GO (coordinator 17:42). Built as 35 modules: `L7Base`, `L7P6_00..07`, `L7P6`, `L7AH_00..07`, `L7AH`, `L7Gen` (Lemma 7A),
`Cell43` (Prop. 3.1, Lean form |C| ≤ |C avoiding U| + 40), `Ex9_27` (O1), `Wall1_D12`, `Star5Base`, `Star5_A`, `Star5_B`,
`Star5` (Lemma 4.1), `W2aCyc`, `Arith_D12`, `W2Special` (W2-a, W2-b), `Wall2_Case2L_D12`, `Wall2_Case2_D12`, `Wall2_D12`,
`Main`, `Sanity_D12`. Peak 913.8 MiB PassMax (VmHWM 911.2 MiB, `Wall2_Case2_D12`, audit/BUILD_PROGRESS.md). Stability and uniqueness at Δ = 12 omitted (out of scope, C5).
