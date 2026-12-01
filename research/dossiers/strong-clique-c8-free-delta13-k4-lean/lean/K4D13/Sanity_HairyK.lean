module

public import K4D13.Main
public import KGLow.Sanity_HairyK

/-!
  #9 `K4D13.Sanity_HairyK`: Anti-vacuity, exact sharpness for all `13 ≤ Δ`
  (`hairyKDelta_attains_d13`), concrete boundary witness at `Δ = 13` (`boundary_k4_d13`,
  `70` edges on `56` vertices), and `Fin 0` non-vacuity (`empty_graph_nonvacuity_d13`).
-/

namespace K4D13

open SimpleGraph KGLow

@[expose] public section

/-- **Anti-Vacuity & Exact Sharpness for ALL `13 ≤ Δ`:**
    Instantiates `K4D13.c8free_strongClique_le_maxDegree_d13` directly on `KGLow.hairyKDelta 4 Δ`. -/
theorem hairyKDelta_attains_d13 (Δ : ℕ) (hΔ : 13 ≤ Δ) :
    (hairyKDelta 4 Δ).edgeFinset.card = 7 * (Δ - 3) ∧
    (hairyKDelta 4 Δ).maxDegree = Δ ∧
    (hairyKDelta 4 Δ).edgeFinset.card ≤ 7 * ((hairyKDelta 4 Δ).maxDegree - 3) := by
  have hs := hairyKDelta_sharp 4 Δ (by decide) (by omega)
  have hΔ_max : 13 ≤ (hairyKDelta 4 Δ).maxDegree := by rw [hs.1]; exact hΔ
  have hle := c8free_strongClique_le_maxDegree_d13 (hairyKDelta 4 Δ) hΔ_max hs.2.1
    (hairyKDelta 4 Δ).edgeFinset hs.2.2.1 hs.2.2.2.1
  have hcard : (hairyKDelta 4 Δ).edgeFinset.card = 7 * (Δ - 3) := by
    have h1 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    exact hs.2.2.2.2.trans h1
  exact ⟨hcard, hs.1, hle⟩

/-- **Concrete Boundary Witness at `k = 4, Δ = 13` (`70` edges on `56` vertices, `maxDegree = 13`):** -/
theorem boundary_k4_d13 :
    (hairyKDelta 4 13).edgeFinset.card = 70 ∧
    (hairyKDelta 4 13).maxDegree = 13 ∧
    (hairyKDelta 4 13).edgeFinset.card ≤ 7 * ((hairyKDelta 4 13).maxDegree - 3) :=
  hairyKDelta_attains_d13 13 (by decide)

/-- **Empty-Graph (`Fin 0`) Non-Vacuity Check:** instantiates `c8free_strongClique_le_fin_d13`. -/
theorem empty_graph_nonvacuity_d13 (Δ : ℕ) (hΔ : 13 ≤ Δ) :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ 7 * (Δ - 3) := by
  have hdeg : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ := by
    rw [SimpleGraph.maxDegree_bot_eq_zero]; omega
  have hC8 : ¬ ∃ (u : Fin 0) (p : (⊥ : SimpleGraph (Fin 0)).Walk u u),
      p.IsCycle ∧ p.length = 8 := by
    rintro ⟨u, _⟩; exact Fin.elim0 u
  have hle := c8free_strongClique_le_fin_d13 (⊥ : SimpleGraph (Fin 0)) hΔ hdeg hC8
    ∅ (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨hdeg, hle⟩

end
end K4D13
