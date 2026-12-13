import Mathlib

namespace FranklUpperFiber

/-- In an intersection-closed principal upper fiber of height at most two,
different proper supersets of the bottom have disjoint excess sets. -/
theorem disjoint_excess_of_two_layers {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (H A B : Finset α)
    (ha : A ∈ G) (hb : B ∈ G) (hne : A ≠ B)
    (hha : H ⊂ A) (hhb : H ⊂ B)
    (hclosed : ∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G)
    (hheight : ∀ X ∈ G, ∀ Y ∈ G, H ⊂ X → ¬ X ⊂ Y) :
    Disjoint (A \ H) (B \ H) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hxA := (Finset.mem_sdiff.mp hx).1
  have hxH := (Finset.mem_sdiff.mp hx).2
  have hxB := (Finset.mem_sdiff.mp hy).1
  have hI : A ∩ B ∈ G := hclosed A ha B hb
  have hHI : H ⊂ A ∩ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro y hyH
      exact Finset.mem_inter.mpr ⟨hha.le hyH, hhb.le hyH⟩
    · intro e
      apply hxH
      rw [e]
      exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
  by_cases hEq : A ∩ B = A
  · apply hheight (A ∩ B) hI B hb hHI
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
    intro e
    exact hne (hEq.symm.trans e)
  · exact hheight (A ∩ B) hI A ha hHI
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hEq⟩)

open scoped BigOperators

/-- Exact excess budget, for any specified subcollection of proper containers. -/
theorem card_mul_le_residual_of_two_layers {α : Type*} [DecidableEq α]
    (G C : Finset (Finset α)) (U H : Finset α) (r : ℕ)
    (hCG : C ⊆ G) (hHU : H ⊆ U)
    (hprops : ∀ A ∈ C, H ⊂ A ∧ A ⊆ U ∧ r ≤ (A \ H).card)
    (hclosed : ∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G)
    (hheight : ∀ X ∈ G, ∀ Y ∈ G, H ⊂ X → ¬ X ⊂ Y) :
    C.card * r ≤ U.card - H.card := by
  let E : Finset α → Finset α := fun A => A \ H
  have hDis : (↑C : Set (Finset α)).PairwiseDisjoint E := by
    intro A ha B hb hab
    exact disjoint_excess_of_two_layers G H A B (hCG ha) (hCG hb) hab
      (hprops A ha).1 (hprops B hb).1 hclosed hheight
  have hSub : C.biUnion E ⊆ U \ H := by
    apply Finset.biUnion_subset.mpr
    intro A ha
    exact Finset.sdiff_subset_sdiff (hprops A ha).2.1 (fun _ he => he)
  calc
    C.card * r = ∑ A ∈ C, r := by simp
    _ ≤ ∑ A ∈ C, (E A).card := Finset.sum_le_sum (fun A ha => (hprops A ha).2.2)
    _ = (C.biUnion E).card := (Finset.card_biUnion hDis).symm
    _ ≤ (U \ H).card := Finset.card_mono hSub
    _ = U.card - H.card := Finset.card_sdiff_of_subset hHU

#print axioms disjoint_excess_of_two_layers
#print axioms card_mul_le_residual_of_two_layers
end FranklUpperFiber
