module

public import K4D11.Wall1_D11
public import K4D11.Wall2_D11
public import K4D11.Cell52
public import K4D11.Cell43S
public import K4D12.Main

/-!
  `K4D11.Main_D11`: **Theorem 1 at `Δ ≥ 11`** (`k = 4`): in any finite `C₈`-free graph with
  maximum degree `≤ Δ`, `11 ≤ Δ`, every strong clique of edges has `≤ 7(Δ - 3)` edges.
  `Δ ≥ 12` is `K4D12.c8free_strongClique_le_d12` (#244); `Δ = 11` is new here
  (`wall1_T_ge_4_d11`, `wall1_T_eq_3_d11` with `sparse43`, `smallT_refute_d11` with
  `cell52_refute`). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

/-- **Theorem 1 (`k = 4, Δ ≥ 11`):** In any finite `C_8`-free simple graph `G` with
`G.maxDegree ≤ Δ` and `11 ≤ Δ`, every strong clique `C` of `E(G)` (pairwise
`G.lineGraph.edist ≤ 2`) satisfies `C.card ≤ 7 * (Δ - 3)`. -/
theorem c8free_strongClique_le_d11
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 11 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) := by
  by_cases h12 : 12 ≤ Δ
  · exact K4D12.c8free_strongClique_le_d12 G h12 hmax hC8 C hC_sub hC_dist
  have hΔ11 : Δ = 11 := by omega
  subst hΔ11
  have hdeg : ∀ x : V, G.degree x ≤ 11 := fun x => (G.degree_le_maxDegree x).trans hmax
  let _ : DecidableEq V := Classical.decEq V
  have hC_sc : KGen.CCKP43M.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (KGen.CCKP43M.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  obtain ⟨U, hUT⟩ := KGen.tutte_berge_exists_strongClique G (by decide : 3 ≤ 4) hC8 C hC_sc
  by_cases hT4 : 4 ≤ KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U
  · exact wall1_T_ge_4_d11 G hC8 C hC_sc hdeg U hUT hT4
  · by_cases hT3 : KGen.compHalfSum (KGen.edgeInducedGraph G C hC_sub) U = 3
    · exact wall1_T_eq_3_d11 G hC8 C hC_sc hdeg U hUT hT3 fun hU4 _ h15 =>
        sparse43 G hC8 C hC_sc U (fun x _ => hdeg x) hU4
          ((K4D12.card_filter_avoid_le_delGraph G C hC_sub U).trans h15)
    · by_contra hgt
      exact smallT_refute_d11 G hC8 C hC_sc U (fun x _ => hdeg x) hUT (by omega) (by omega)
        fun hU5 => cell52_refute G hC8 C hC_sc U (fun x _ => hdeg x) hU5 (by omega) (by omega)

/-- **`Δ = G.maxDegree` specialization (`k = 4, 11 ≤ G.maxDegree`).** -/
theorem c8free_strongClique_le_maxDegree_d11
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 11 ≤ G.maxDegree)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (G.maxDegree - 3) :=
  c8free_strongClique_le_d11 G hΔ le_rfl hC8 C hC_sub hC_dist

/-- **`Fin N` specialization (`k = 4, 11 ≤ Δ`).** -/
theorem c8free_strongClique_le_fin_d11
    {N Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : 11 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3) :=
  c8free_strongClique_le_d11 G hΔ hmax hC8 C hC_sub hC_dist

end
end K4D11
