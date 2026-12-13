module

public import K4D12.Main
public import KGLow.Sanity_HairyK

/-!
  `K4D12.Sanity_D12`: anti-vacuity, exact sharpness for all `12 ≤ Δ`
  (`hairyKDelta_attains_d12`), concrete boundary witness at `Δ = 12` (`boundary_k4_d12`,
  `63` edges), and `Fin 0` non-vacuity (`empty_graph_nonvacuity_d12`).
-/

namespace K4D12

open SimpleGraph KGLow

@[expose] public section

/-- **Anti-Vacuity & Exact Sharpness for ALL `12 ≤ Δ`:**
    Instantiates `K4D12.c8free_strongClique_le_maxDegree_d12` directly on `KGLow.hairyKDelta 4 Δ`. -/
theorem hairyKDelta_attains_d12 (Δ : ℕ) (hΔ : 12 ≤ Δ) :
    (hairyKDelta 4 Δ).edgeFinset.card = 7 * (Δ - 3) ∧
    (hairyKDelta 4 Δ).maxDegree = Δ ∧
    (hairyKDelta 4 Δ).edgeFinset.card ≤ 7 * ((hairyKDelta 4 Δ).maxDegree - 3) := by
  have hs := hairyKDelta_sharp 4 Δ (by decide) (by omega)
  have hΔ_max : 12 ≤ (hairyKDelta 4 Δ).maxDegree := by rw [hs.1]; exact hΔ
  have hle := c8free_strongClique_le_maxDegree_d12 (hairyKDelta 4 Δ) hΔ_max hs.2.1
    (hairyKDelta 4 Δ).edgeFinset hs.2.2.1 hs.2.2.2.1
  have hcard : (hairyKDelta 4 Δ).edgeFinset.card = 7 * (Δ - 3) := by
    have h1 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    exact hs.2.2.2.2.trans h1
  exact ⟨hcard, hs.1, hle⟩

/-- **Concrete Boundary Witness at `k = 4, Δ = 12` (`63` edges, `maxDegree = 12`):** -/
theorem boundary_k4_d12 :
    (hairyKDelta 4 12).edgeFinset.card = 63 ∧
    (hairyKDelta 4 12).maxDegree = 12 ∧
    (hairyKDelta 4 12).edgeFinset.card ≤ 7 * ((hairyKDelta 4 12).maxDegree - 3) :=
  hairyKDelta_attains_d12 12 (by decide)

/-- **Empty-Graph (`Fin 0`) Non-Vacuity Check:** instantiates `c8free_strongClique_le_fin_d12`. -/
theorem empty_graph_nonvacuity_d12 (Δ : ℕ) (hΔ : 12 ≤ Δ) :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ 7 * (Δ - 3) := by
  have hdeg : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ := by
    rw [SimpleGraph.maxDegree_bot_eq_zero]; omega
  have hC8 : ¬ ∃ (u : Fin 0) (p : (⊥ : SimpleGraph (Fin 0)).Walk u u),
      p.IsCycle ∧ p.length = 8 := by
    rintro ⟨u, _⟩; exact Fin.elim0 u
  have hle := c8free_strongClique_le_fin_d12 (⊥ : SimpleGraph (Fin 0)) hΔ hdeg hC8
    ∅ (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨hdeg, hle⟩

end
end K4D12
