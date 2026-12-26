import MathProofs.HasseStarForest.PartiteClique

/-!
# Cardinalities of a `k`-partite graph

The codes of a color class are distinct positive integers at most `N`, so the class has at most
`N` vertices (`card_V_le`).  The multicolored cliques are tuples of vertices, one per class, so
there are at most `N ^ k` of them (`mcliqueCount_le`): the bound of §4 of the record.
-/

namespace HasseStarForest.PartiteClique

open scoped BigOperators

variable {k : ℕ} (G : PartiteGraph k)

/-- A color class has at most `N` vertices: its codes are distinct and lie in `[1, N]`. -/
theorem card_V_le (i : Fin k) : Fintype.card (G.V i) ≤ G.N := by
  classical
  have h : Fintype.card (G.V i) = ((Finset.univ : Finset (G.V i)).image (G.code i)).card := by
    rw [Finset.card_image_of_injective _ (G.code_inj i)]
    simp
  rw [h]
  refine le_trans (Finset.card_le_card (s := Finset.univ.image (G.code i))
    (t := Finset.Icc 1 G.N) fun x hx => ?_) ?_
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨x, rfl⟩ := hx
    exact Finset.mem_Icc.2 ⟨G.code_pos i x, G.code_le i x⟩
  · simp [Nat.card_Icc]

/-- **The bound on the source count.**  There are at most `N ^ k` multicolored cliques. -/
theorem mcliqueCount_le : mcliqueCount G ≤ G.N ^ k := by
  classical
  unfold mcliqueCount
  refine le_trans (Fintype.card_subtype_le _) ?_
  rw [Fintype.card_pi]
  calc
    ∏ i, Fintype.card (G.V i) ≤ ∏ _i : Fin k, G.N := Finset.prod_le_prod fun i _ => card_V_le G i
    _ = G.N ^ k := by simp

end HasseStarForest.PartiteClique
