import MathProofs.C12Sharp.Statement
import MathProofs.C12Sharp.Witness
import MathProofs.StrongCliqueBound.KGLow.Main

/-! Exact maximum for twelve-cycle-free hosts. The general even-cycle
theorem applies already at 22. The last theorem isolates the PR's range. -/
namespace C12Sharp
open SimpleGraph

/-- Any finite set of pairwise strong edges, in any finite vertex universe. -/
theorem upper {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (lo : 22 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (free : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 12)
    {F : Finset (Sym2 V)} (sub : F ⊆ G.edgeFinset) (pair : Strong G F) :
    F.card ≤ 11 * Δ - 55 := by
  have edges : ∀ e ∈ F, e ∈ G.edgeSet := fun _ h => mem_edgeFinset.mp (sub h)
  have bound := KGLow.c2kfree_strongClique_le_4k_sub_2 (k := 6) (Δ := Δ)
    G (by decide) (by decide) lo (G.maxDegree_le_of_forall_degree_le _ cap)
    free F edges ((strong_iff edges).mp pair)
  change F.card ≤ 11 * (Δ - 6 + 1) at bound
  omega

/-- Exact equality for the construction, independently of the upper bound. -/
theorem attains (Δ : ℕ) (lo : 10 ≤ Δ) : 11 * Δ - 55 ∈ sizes Δ := by
  let r := Δ - 10
  let G := C12HairyElevenWitness.graph r
  refine ⟨C12HairyElevenWitness.V r, inferInstance, G, inferInstance, G.edgeFinset,
    ?_, C12HairyElevenWitness.c12_free r, Finset.Subset.refl _, ?_, ?_⟩
  · intro v
    refine (G.degree_le_maxDegree v).trans ?_
    rw [C12HairyElevenWitness.max_degree]
    omega
  · intro a b c d e f
    exact C12HairyElevenWitness.strong r a b c d (mem_edgeFinset.mp e) (mem_edgeFinset.mp f)
  · rw [C12HairyElevenWitness.edge_count]
    omega

/-- The sharp bound holds at every degree cap from 22 onward. -/
theorem sharp (Δ : ℕ) (lo : 22 ≤ Δ) : IsGreatest (sizes Δ) (11 * Δ - 55) := by
  refine ⟨attains Δ (by omega), ?_⟩
  rintro m ⟨W,f,G,g,F,cap,free,sub,pair,rfl⟩
  exact upper lo cap free sub pair

/-- The headline of PR #189 at its stated threshold. -/
theorem sharp_from_27 (Δ : ℕ) (lo : 27 ≤ Δ) : IsGreatest (sizes Δ) (11 * Δ - 55) :=
  sharp Δ (by omega)

end C12Sharp
