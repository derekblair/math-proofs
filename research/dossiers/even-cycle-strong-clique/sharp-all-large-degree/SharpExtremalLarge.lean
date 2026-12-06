import MatchingCapAssembly

namespace StrongCliqueWeighted

variable {W : Type*} [DecidableEq W] [Fintype W]

theorem exists_max_edge_matching (H : SimpleGraph W) [DecidableRel H.Adj] :
    ∃ M : Finset (Sym2 W), MaxEdgeMatching H M := by
  classical
  let C := H.edgeFinset.powerset.filter (EdgeMatching H)
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    constructor <;> simp
  obtain ⟨M,hM,h⟩ := Finset.exists_max_image C Finset.card hC
  refine ⟨M,(Finset.mem_filter.mp hM).2,?_⟩
  intro N hN
  exact h N (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hN.1 e he)),hN⟩)

/-- Upper half of the sharp finite strong-clique theorem, with no
explicit maximum matching parameter or matching-size bound. -/
theorem strong_clique_upper_large (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ : ℕ) (hk : 4 ≤ k) (hD : 8*(k-1) ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  obtain ⟨M,hM⟩ := exists_max_edge_matching H
  exact PairPaths.sharp_coupled_large_no_matching_premise G H hHG hS M hM k Δ hk hD hno hd

#print axioms strong_clique_upper_large
end StrongCliqueWeighted
