import MathProofs.HasseJump.ExpressionProbeMatch

/-! # Start the search with a basis of the required tags

A single pass inserts precisely the vectors outside the previous span.
Any enumeration order works. The span tests are mathematical predicates
here, with no numerical implementation assumed.
-/

namespace HasseJump.Clique.Search.Probe
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

noncomputable def greedy : List (V × Bool) → Finset (V × Bool)
  | [] => ∅
  | x :: xs =>
    let B := greedy xs
    if Spanned G B x then B else insert x B

theorem greedy_spec (xs : List (V × Bool)) :
    FreeFamily G (greedy G xs) ∧ greedy G xs ⊆ xs.toFinset ∧
    ∀ p ∈ xs, Spanned G (greedy G xs) p := by
  induction xs with
  | nil =>
    rw [greedy]
    have h : LinearIndepOn (ZMod 2) (pairVector G) (↑(∅ : Finset (V × Bool))) := by
      rw [coe_empty]
      exact linearIndepOn_empty _ _
    exact ⟨h,empty_subset _,by simp⟩
  | cons x xs ih =>
    obtain ⟨ind,sub,span⟩ := ih
    simp only [greedy,List.toFinset_cons]
    split
    · rename_i yes
      refine ⟨ind,sub.trans (subset_insert _ _),?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | m
      · exact yes
      · exact span _ m
    · rename_i no
      refine ⟨ind.insert no,insert_subset_insert x sub,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | m
      · exact spanned_mem (mem_insert_self ..)
      · exact (span _ m).trans fun _ h => spanned_mem (mem_insert_of_mem h)

noncomputable def initial (W : Finset V) := greedy G (owners W).toList

theorem initial_valid {W U : Finset V} (sub : W ⊆ U) :
    Matching G W U (initial G W) := by
  obtain ⟨ind,small,span⟩ := greedy_spec G (owners W).toList
  rw [toList_toFinset] at small
  unfold initial
  refine ⟨fun _ m => sub (mem_product.mp (small m)).1,?_,ind,?_⟩
  · exact fun _ hp _ _ miss _ => (miss (mem_product.mp (small hp)).1).elim
  · rw [inter_eq_left.mpr small]
    exact fun p hp => span p (mem_toList.mpr hp)

end HasseJump.Clique.Search.Probe
