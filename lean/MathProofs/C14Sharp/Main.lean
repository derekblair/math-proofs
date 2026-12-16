import MathProofs.C14Sharp.Statement
import MathProofs.C14Sharp.Witness
import MathProofs.StrongCliqueBound.KGLow.Main

/-! Exact maximum for fourteen-cycle-free hosts. The general even-cycle
theorem applies already at 26. The last theorem isolates the PR's range. -/
namespace C14Sharp
open SimpleGraph

/-- Any finite set of pairwise strong edges, in any finite vertex universe. -/
theorem upper {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (lo : 26 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (free : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 14)
    {F : Finset (Sym2 V)} (sub : F ⊆ G.edgeFinset) (pair : Strong G F) :
    F.card ≤ 13 * Δ - 78 := by
  have edges : ∀ e ∈ F, e ∈ G.edgeSet := fun _ h => mem_edgeFinset.mp (sub h)
  have bound := KGLow.c2kfree_strongClique_le_4k_sub_2 (k := 7) (Δ := Δ)
    G (by decide) (by decide) lo (G.maxDegree_le_of_forall_degree_le _ cap)
    free F edges ((strong_iff edges).mp pair)
  change F.card ≤ 13 * (Δ - 7 + 1) at bound
  omega

/-- Exact equality for the construction, independently of the upper bound. -/
theorem attains (Δ : ℕ) (lo : 12 ≤ Δ) : 13 * Δ - 78 ∈ sizes Δ := by
  let r := Δ - 12
  let G := C14HairyThirteenWitness.graph r
  refine ⟨C14HairyThirteenWitness.V r, inferInstance, G, inferInstance, G.edgeFinset,
    ?_, C14HairyThirteenWitness.c14_free r, Finset.Subset.refl _, ?_, ?_⟩
  · intro v
    refine (G.degree_le_maxDegree v).trans ?_
    rw [C14HairyThirteenWitness.max_degree]
    omega
  · intro a b c d e f
    exact C14HairyThirteenWitness.strong r a b c d (mem_edgeFinset.mp e) (mem_edgeFinset.mp f)
  · rw [C14HairyThirteenWitness.edge_count]
    omega

/-- The sharp bound holds at every degree cap from 26 onward. -/
theorem sharp (Δ : ℕ) (lo : 26 ≤ Δ) : IsGreatest (sizes Δ) (13 * Δ - 78) := by
  refine ⟨attains Δ (by omega), ?_⟩
  rintro m ⟨W,f,G,g,F,cap,free,sub,pair,rfl⟩
  exact upper lo cap free sub pair

/-- The headline of PR #190 at its stated threshold. -/
theorem sharp_from_34 (Δ : ℕ) (lo : 34 ≤ Δ) : IsGreatest (sizes Δ) (13 * Δ - 78) :=
  sharp Δ (by omega)

end C14Sharp
