import MathProofs.HasseJump.AnchorPadding

/-! # Assigning labelled leaves to occurrences in an owner list

The head of the numbering consists of the owners. The tail records
their children, possibly interleaved. Each owner gets a separate
bijection to the positions carrying its index.
-/

namespace HasseJump.AnchorOrder

abbrev Fiber (xs : List ℕ) (i : ℕ) := {j : Fin xs.length // xs.get j = i}

theorem fiber_card (xs : List ℕ) (i : ℕ) :
    Fintype.card (Fiber xs i) = (xs.filter fun v => decide (v = i)).length := by
  rw [Fintype.card_subtype,HasseTreedepth.FinEnum.card_filter_univ,
    HasseTreedepth.FinEnum.toList_fin]
  have h := congrArg (fun ys : List ℕ => (ys.filter fun v => decide (v = i)).length)
    (List.map_get_finRange xs)
  simpa only [List.filter_map,List.length_map,Function.comp_def] using h

theorem owner_valid (w : Request) (j : Fin (expand w).2.2.length) :
    (expand w).2.2.get j < cutoff (expand w) := by
  have h := List.get_mem (expand w).2.2 j
  rw [cutoff_expand]
  change _ ∈ (List.range (w.1 + w.2.2.2.length)).flatMap (fun i => copies i (amount w i)) at h
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp h
  unfold copies at m
  obtain ⟨_,_,e⟩ := List.mem_map.mp m
  rw [← e]
  exact List.mem_range.mp hi

section
variable {A : Type} {c : ℕ} {xs : List ℕ} {n : A → ℕ}
  (key : A ≃ Fin c) (slot : ∀ a, Fin (n a) ≃ Fiber xs (key a).val)

/-- An owner is addressed directly. A leaf is addressed by its index
in the occurrence list, offset by the number of owners. -/
def address : A ⊕ (Σ a, Fin (n a)) → Fin (c + xs.length)
  | .inl a => ⟨(key a).val,by have := (key a).isLt; omega⟩
  | .inr ⟨a,l⟩ => ⟨c + (slot a l).val.val,Nat.add_lt_add_left (slot a l).val.isLt c⟩

theorem address_bijective (valid : ∀ j, xs.get j < c) :
    Function.Bijective (address key slot) := by
  constructor
  · rintro (a|⟨a,l⟩) (b|⟨b,r⟩) eq
    · have values := congrArg Fin.val eq
      exact congrArg Sum.inl (key.injective (Fin.ext values))
    · have h : (key a).val = c + (slot b r).val.val := congrArg Fin.val eq
      have := (key a).isLt
      omega
    · have h : c + (slot a l).val.val = (key b).val := congrArg Fin.val eq
      have := (key b).isLt
      omega
    · have h : c + (slot a l).val.val = c + (slot b r).val.val := congrArg Fin.val eq
      have same : (slot a l).val = (slot b r).val := Fin.ext (Nat.add_left_cancel h)
      have ab : a = b := key.injective (Fin.ext
        ((slot a l).property.symm.trans ((congrArg xs.get same).trans (slot b r).property)))
      subst b
      have lr : l = r := (slot a).injective (Subtype.ext same)
      subst r
      rfl
  · intro j
    by_cases hj : j.val < c
    · obtain ⟨a,ha⟩ := key.surjective ⟨j.val,hj⟩
      have values := congrArg Fin.val ha
      exact ⟨.inl a,Fin.ext values⟩
    · let i : Fin xs.length := ⟨j.val-c,by have := j.isLt; omega⟩
      obtain ⟨a,ha⟩ := key.surjective ⟨xs.get i,valid i⟩
      have own : xs.get i = (key a).val := (congrArg Fin.val ha).symm
      obtain ⟨l,hl⟩ := (slot a).surjective ⟨i,own⟩
      refine ⟨.inr ⟨a,l⟩,Fin.ext ?_⟩
      change c + (slot a l).val.val = j.val
      rw [hl]
      exact Nat.add_sub_of_le (Nat.le_of_not_lt hj)

end
end HasseJump.AnchorOrder
