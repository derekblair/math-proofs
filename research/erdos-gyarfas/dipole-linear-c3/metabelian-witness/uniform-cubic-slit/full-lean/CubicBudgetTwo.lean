import CubicBudgetFive

namespace OrderTwoSlit
variable {Q : Type*} [AddCommGroup Q]

theorem three_ratios_excluded_budget_one (u v : Q)
    (hu : u ≠ 0) (h1 : u ≠ v+v) (h2 : v ≠ u+u) (ho : u ≠ -v) :
    collisionWeight u v ≤ 1 := by
  classical
  unfold collisionWeight
  simp only [if_neg h1,if_neg h2,if_neg ho]
  by_cases hc : u+u = v+v+v <;> by_cases hd : u = v+v+v
  · exact False.elim (hu (add_left_cancel ((hc.trans hd.symm).trans (add_zero u).symm)))
  · simp [hc,hd]
  · simp only [if_neg hc,if_pos hd]; decide
  · simp [hc,hd]

theorem avoid_active_targets_two {F : Type*} [AddCommGroup F] (T : F ≃+ F)
    (u v : Q) (a b : Fin 3 → F) (c d e : F)
    (hu : u ≠ 0) (h1 : u ≠ v+v) (h2 : v ≠ u+u) (ho : u ≠ -v)
    (hc : ∀ z, cub T z = z)
    (d0 : F) (hh : difference T d0 ≠ 0) :
    ∃ x, ∀ y ∈ activeTargets u v a b c d e, difference T x ≠ y := by
  let L := activeTargets u v a b c d e
  have hs : L.length < 2 := Nat.lt_succ_of_le
    ((activeTargets_length u v a b c d e).trans_le (three_ratios_excluded_budget_one u v hu h1 h2 ho))
  let start : Fin 2 → F := fun x => if x.val=0 then 0 else d0
  have hinj : Function.Injective (fun i => difference T (start i)) := by
    intro i j he
    have hv : difference T (start i) = difference T (start j) := he
    apply Fin.ext
    by_cases hi : i.val=0 <;> by_cases hj : j.val=0
    · exact hi.trans hj.symm
    · exact False.elim (hh (by simpa only [start,hi,hj,if_true,if_false,difference,map_zero,sub_self] using hv.symm))
    · exact False.elim (hh (by simpa only [start,hi,hj,if_true,if_false,difference,map_zero,sub_self] using hv))
    · have is := i.isLt; have js := j.isLt; omega
  obtain ⟨i,h⟩ := avoid_gaps T hs start hinj (fun _ => false) (fun j => L.get j) hc
  refine ⟨start i,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy
  exact hj ▸ h j

#print axioms three_ratios_excluded_budget_one
#print axioms avoid_active_targets_two
end OrderTwoSlit
