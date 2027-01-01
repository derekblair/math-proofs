import MathProofs.HasseJump.ExpressionProbeRankPool
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Submodularity on pools of tagged vectors

The span of a union is the sum of the spans. For an intersection we
only use inclusion, since distinct tags may give the same vector.
-/

namespace HasseJump.Clique.Search.Probe

variable {V : Type} [DecidableEq V] [Fintype V]

theorem pool_submodular (G : V → V → Prop) [DecidableRel G] (E F : Finset (V × Bool)) :
    poolRank G (E ∩ F) + poolRank G (E ∪ F) ≤ poolRank G E + poolRank G F := by
  let space (A : Finset (V × Bool)) :=
    Submodule.span (ZMod 2) (pairVector G '' (↑A : Set (V × Bool)))
  have mono {A B : Finset (V × Bool)} (h : A ⊆ B) : space A ≤ space B :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))
  have meet : space (E ∩ F) ≤ space E ⊓ space F :=
    le_inf (mono Finset.inter_subset_left) (mono Finset.inter_subset_right)
  have join : space (E ∪ F) = space E ⊔ space F := by
    unfold space
    rw [Finset.coe_union,Set.image_union,Submodule.span_union]
  change Module.finrank (ZMod 2) (space (E ∩ F)) + Module.finrank (ZMod 2) (space (E ∪ F)) ≤
    Module.finrank (ZMod 2) (space E) + Module.finrank (ZMod 2) (space F)
  rw [join,Nat.add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono meet) _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq (space E) (space F))

end HasseJump.Clique.Search.Probe
