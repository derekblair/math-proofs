import MathProofs.KotzigProduct.Imports

/-! Marshall Hall Jr.'s difference theorem for a finite abelian group.
A moving hole and one reserved hole suffice. The decreasing set `U`
records which occupied rows can still be displaced. -/

namespace KotzigProduct
open Finset

variable {G : Type*} [AddCommGroup G]

private theorem repair (a : G → G) (A : Finset G) (j : G) (hj : j ∉ A)
    (C : G) (U : Finset G) (p w : Equiv.Perm G) (t : G) (ht : t ∈ A)
    (good : ∀ i ∈ A, i ≠ t → w i = p i - a i)
    (balance : p t - a t = C - p j)
    (fresh : ∀ i ∈ A, i ≠ t → ∀ z, z = j ∨ z ∈ U → w i = C - p z → i ∈ U) :
    ∃ p w : Equiv.Perm G, ∀ i ∈ A, w i = p i - a i := by
  classical
  induction U using Finset.strongInductionOn generalizing p w t with
  | _ U ih =>
    have tj : t ≠ j := fun e => hj (e ▸ ht)
    by_cases hit : ∃ s ∈ A, s ≠ t ∧ w s = C - p j
    · obtain ⟨s,hs,st,ws⟩ := hit
      have sj : s ≠ j := fun e => hj (e ▸ hs)
      have su := fresh s hs st j (.inl rfl) ws
      let p' := (Equiv.swap j s).trans p
      let w' := (Equiv.swap t s).trans w
      have step : p' s - a s = C - p' j := by
        have b := (good s hs st).symm.trans ws
        simp only [p', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [sub_eq_iff_eq_add.mp b]
        abel
      refine ih (U.erase s) (erase_ssubset su) p' w' s hs ?_ step ?_
      · intro i hi ne
        by_cases it : i = t
        · subst i
          simp only [w', p', Equiv.trans_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne tj st.symm, ws, balance]
        have ij : i ≠ j := fun e => hj (e ▸ hi)
        simpa only [p', w', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne it ne,
          Equiv.swap_apply_of_ne_of_ne ij ne] using good i hi it
      · intro i hi ne z hz eq
        have zs : z ≠ s := by
          rcases hz with rfl | hz
          · exact sj.symm
          · exact (mem_erase.mp hz).1
        by_cases it : i = t
        · subst i
          have old : w' t = C - p j := by simpa [w'] using ws
          have e : p' z = p' s := by
            have h : p' z = p j := sub_right_injective (eq.symm.trans old)
            simpa [p'] using h
          exact (zs (p'.injective e)).elim
        refine mem_erase.mpr ⟨ne, fresh i hi it (Equiv.swap j s z) (.inr ?_) ?_⟩
        · by_cases zj : z = j
          · simpa [zj] using su
          · rw [Equiv.swap_apply_of_ne_of_ne zj zs]
            exact (mem_erase.mp (hz.resolve_left zj)).2
        · simpa only [w', p', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne it ne] using eq
    · let s := w.symm (C - p j)
      refine ⟨p, (Equiv.swap t s).trans w, ?_⟩
      intro i hi
      by_cases it : i = t
      · subst i
        simp [s, balance]
      have is : i ≠ s := by
        rintro rfl
        exact hit ⟨_, hi, it, w.apply_symm_apply _⟩
      simpa only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne it is] using good i hi it

private theorem partial_hall (a : G → G) (j : G) (A : Finset G) (hj : j ∉ A) :
    ∃ p w : Equiv.Perm G, ∀ i ∈ A, w i = p i - a i := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, Equiv.refl _, by simp⟩
  | @insert t A _ ih =>
    obtain ⟨p,w,h⟩ := ih (fun e => hj (mem_insert_of_mem e))
    apply repair a (insert t A) j hj (p t - a t + p j) A p w t (mem_insert_self _ _)
    · intro i hi ne
      exact h i ((mem_insert.mp hi).resolve_left ne)
    · exact (add_sub_cancel_right _ _).symm
    · intro i hi ne _ _ _
      exact (mem_insert.mp hi).resolve_left ne

/-- A list indexed by the group is the pointwise difference of two
permutations precisely when its sum vanishes. -/
theorem hall_iff [Fintype G] (a : G → G) :
    (∑ i, a i) = 0 ↔ ∃ p w : Equiv.Perm G, ∀ i, w i = p i - a i := by
  classical
  have total (p w : Equiv.Perm G) : (∑ i, (p i - w i)) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp p id).trans (Equiv.sum_comp w id).symm
  constructor
  · intro zero
    obtain ⟨p,w,h⟩ := partial_hall a 0 (univ.erase 0) (notMem_erase _ _)
    have rest (i : G) (hi : i ≠ 0) : p i - w i - a i = 0 := by
      rw [h i (mem_erase.mpr ⟨hi,mem_univ _⟩), sub_sub_cancel, sub_self]
    have last : p 0 - w 0 - a 0 = 0 := by
      have he : (∑ i, (p i - w i - a i)) = 0 := by
        rw [sum_sub_distrib, total, zero, sub_self]
      rwa [sum_eq_single 0 (fun i _ hi => rest i hi) (by simp)] at he
    refine ⟨p,w,fun i => ?_⟩
    by_cases hi : i = 0
    · subst i
      rw [← sub_eq_zero.mp last, sub_sub_cancel]
    · exact h i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  · rintro ⟨p,w,h⟩
    simpa only [h, sub_sub_cancel] using total p w

end KotzigProduct
