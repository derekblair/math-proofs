end ClassicalBridge12

/-- **Cells `T ≥ 4` at `Δ = 12`:** `|C| ≤ 12 |U| + h_D12 T ≤ 63`. -/
theorem wall1_T_ge_4_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 12)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC) U ≤ 7)
    (hT : 4 ≤ compHalfSum (edgeInducedGraph G C hC) U) :
    C.card ≤ 63 := by
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC U 12 hdeg
  have h2 := card_delGraph_edges_le_hD12 G hC8 C hC U (by omega)
  have hv : h_D12 4 = 27 ∧ h_D12 5 = 39 ∧ h_D12 6 = 42 ∧ h_D12 7 = 56 := ⟨rfl, rfl, rfl, rfl⟩
  rcases (by omega : compHalfSum (edgeInducedGraph G C hC) U = 4 ∨
      compHalfSum (edgeInducedGraph G C hC) U = 5 ∨ compHalfSum (edgeInducedGraph G C hC) U = 6 ∨
      compHalfSum (edgeInducedGraph G C hC) U = 7) with h | h | h | h <;>
    · rw [h] at h2 hUT; omega

/-- **Cells `T = 3` at `Δ = 12`:** `|C| ≤ 63` (`|U| ≤ 3`: `36 + 21`; `|U| = 4`: `e(H-U) ≤ 15`
gives `48 + 15`, otherwise Proposition 3.1 / `cell43_bound` gives `21 + 40`). -/
theorem wall1_T_eq_3_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hdeg : ∀ x : V, G.degree x ≤ 12)
    (U : Finset V) (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT3 : compHalfSum (edgeInducedGraph G C hC.1) U = 3) :
    C.card ≤ 63 := by
  have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 12 (fun x _ => hdeg x)
  have h2 := card_delGraph_edges_le_hD12 G hC8 C hC.1 U (by omega)
  rw [hT3] at h2
  have hv3 : h_D12 3 = 21 := rfl
  by_cases hU3 : U.card ≤ 3
  · omega
  · have hU4 : U.card = 4 := by omega
    by_cases hE15 : (delGraph (edgeInducedGraph G C hC.1) U).edgeFinset.card ≤ 15
    · omega
    · obtain ⟨K, hK, hKU, hCK⟩ := exists_dense7_comp_of_t3_ge_16 G C hC.1 U hT3 (by omega)
      have hcell := cell43_bound G hC8 C hC hdeg U K hU4 hK hKU (by convert hCK)
      have havoid := card_filter_avoid_le_delGraph G C hC.1 U
      omega

end
end K4D12
