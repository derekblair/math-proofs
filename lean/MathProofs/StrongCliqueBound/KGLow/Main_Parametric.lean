import MathProofs.StrongCliqueBound.KGLow.LargeT_CPW
import MathProofs.StrongCliqueBound.KGLow.Staircase_Refute

/-!
  #12 `KGLow.Main_Parametric`: Milestone M1 Headline A — Theorem R1 (`threshR1 k ≤ Δ`)
  parametric in `WoodallThm4Prop k` (`E1`-clean, zero `open scoped Classical` in headers,
  `PROOF_R1.md` §7.5).
-/

namespace KGLow

open SimpleGraph KGen

section

/-- **Theorem R1 (Parametric in `WoodallThm4Prop k`):**
For `k ≥ 3`, `Δ ≥ threshR1 k` (`4k - 2` for `k ≤ 9`, `⌊22k / 5⌋ - 4` for `k ≥ 10`),
any `C_{2k}`-free finite simple graph `G` with `G.maxDegree ≤ Δ` and strong clique
`C ⊆ E(G)` satisfies `C.card ≤ (2 * k - 1) * (Δ - k + 1)`. -/
theorem c2kfree_strongClique_le_of_woodall
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hW : WoodallThm4Prop k)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) := by
  have hdeg : ∀ x : V, G.degree x ≤ Δ := fun x => (G.degree_le_maxDegree x).trans hmax
  let _ : DecidableEq V := Classical.decEq V
  have hC_sc : CCKP43.IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (CCKP43.strongAdj_iff_lineGraph_edist_le_two G
        ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  obtain ⟨U, hUT⟩ := tutte_berge_exists_strongClique G hk hC2k C hC_sc
  have hΔ4 : 4 * k - 2 ≤ Δ := Nat.le_trans (four_mul_sub_two_le_threshR1 hk) hΔ
  by_cases hT : k - 1 ≤ compHalfSum (edgeInducedGraph G C hC_sub) U
  · exact largeT_cpw_bound G hk hΔ4 hC2k hW C hC_sub U (fun x _ => hdeg x) hUT hT
  · by_contra hgt
    have hlow : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card := by omega
    exact smallT_refute G hk hΔ hC2k C hC_sc U (fun x _ => hdeg x) hUT (by omega) hlow

/-- **Corollary R1a (Parametric, `3 ≤ k ≤ 9`, exact `4k - 2 ≤ Δ`):** -/
theorem c2kfree_strongClique_le_4k_sub_2_of_woodall
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hk9 : k ≤ 9) (hΔ : 4 * k - 2 ≤ Δ) (hW : WoodallThm4Prop k)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le_of_woodall G hk (by rw [threshR1_eq_4k_sub_2 hk9]; exact hΔ)
    hW hmax hC2k C hC_sub hC_dist

/-- **Uniform `max` Threshold Form (Parametric):** -/
theorem c2kfree_strongClique_le_max_of_woodall
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : max (4 * k - 2) (22 * k / 5 - 4) ≤ Δ) (hW : WoodallThm4Prop k)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le_of_woodall G hk (Nat.le_trans threshR1_le_max hΔ)
    hW hmax hC2k C hC_sub hC_dist

/-- **`Δ = G.maxDegree` Specialization (Parametric):** -/
theorem c2kfree_strongClique_le_maxDegree_of_woodall
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ G.maxDegree) (hW : WoodallThm4Prop k)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (G.maxDegree - k + 1) :=
  c2kfree_strongClique_le_of_woodall G hk hΔ hW le_rfl hC2k C hC_sub hC_dist

/-- **`Fin N` Specialization (Parametric):** -/
theorem c2kfree_strongClique_le_fin_of_woodall
    {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hW : WoodallThm4Prop k)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1) :=
  c2kfree_strongClique_le_of_woodall G hk hΔ hW hmax hC2k C hC_sub hC_dist

end
end KGLow
