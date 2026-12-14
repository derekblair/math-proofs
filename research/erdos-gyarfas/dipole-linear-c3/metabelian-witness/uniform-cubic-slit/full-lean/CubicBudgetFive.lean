import CubicNonzeroCount

namespace OrderTwoSlit
variable {Q : Type*} [AddCommGroup Q]
theorem ratio_excluded_budget_four (u v : Q)
    (hu : u ≠ 0) (h1 : u ≠ v+v) (h2 : v ≠ u+u) :
    collisionWeight u v ≤ 4 := by
  classical
  unfold collisionWeight
  simp only [if_neg h1,if_neg h2]
  by_cases hc : u+u = v+v+v <;> by_cases hd : u = v+v+v
  · have he : u+u = u := hc.trans hd.symm
    exact False.elim (hu (add_left_cancel (he.trans (add_zero u).symm)))
  · simp only [if_pos hc,if_neg hd]
    split <;> decide
  · simp only [if_neg hc,if_pos hd]
    split <;> decide
  · simp only [if_neg hc,if_neg hd]
    split <;> decide

theorem avoid_active_targets_five {F : Type*} [AddCommGroup F] (T : F ≃+ F)
    (u v : Q) (a b : Fin 3 → F) (c d e : F)
    (hu : u ≠ 0) (h1 : u ≠ v+v) (h2 : v ≠ u+u)
    (hc : ∀ z, cub T z = z)
    (start : Fin 5 → F) (hinj : Function.Injective (fun i => difference T (start i))) :
    ∃ i, ∀ y ∈ activeTargets u v a b c d e, difference T (start i) ≠ y := by
  let L := activeTargets u v a b c d e
  have hs : L.length < 5 := by
    exact Nat.lt_succ_of_le ((activeTargets_length u v a b c d e).trans_le (ratio_excluded_budget_four u v hu h1 h2))
  obtain ⟨i,h⟩ := avoid_gaps T hs start hinj (fun _ => false) (fun j => L.get j) hc
  refine ⟨i,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy
  exact hj ▸ h j

#print axioms ratio_excluded_budget_four
#print axioms avoid_active_targets_five
end OrderTwoSlit
