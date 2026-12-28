import MathProofs.DyadicRank.MomentFloorSlates

/-! Use two distinct summands for each side of the maximum.
Even at arity two the proper splits are different. -/
namespace DyadicRank.MomentFloor
open Finset
open MomentTrace (extra)
variable {I : Type} [DecidableEq I] {A : Finset I}

theorem pair_le (cost : Finset I → ℕ) {B C : Finset I}
    (hb : B ⊆ A) (hc : C ⊆ A) (hd : B ≠ C) :
    cost B + cost C ≤ 1 + ∑ U ∈ A.powerset, cost U := by
  have h : ({B,C} : Finset (Finset I)) ⊆ A.powerset := by
    intro U hu
    rcases mem_insert.mp hu with he|he
    · rw [he]; exact mem_powerset.mpr hb
    · rw [mem_singleton.mp he]; exact mem_powerset.mpr hc
  calc
    _ = ∑ U ∈ ({B,C} : Finset (Finset I)), cost U := by rw [sum_pair hd]
    _ ≤ ∑ U ∈ A.powerset, cost U := sum_le_sum_of_subset h
    _ ≤ _ := Nat.le_add_left _ _

theorem lower_sum (ha : A ≠ ∅) (b : ℕ) (L R : ℕ → ℕ)
    (hl : Monotone L) (hr : Monotone R) (cost : Finset I → ℕ)
    (hL : ∀ B ⊆ A, B ≠ ∅ → mult A B b * L B.card ≤ cost B)
    (hR : ∀ B ⊆ A, A \ B ≠ ∅ → mult A B b * R (A \ B).card ≤ cost B) :
    max (L A.card + R A.card)
      (b ^ extra (A.card-1) * (L (A.card-1) + R (A.card-1))) ≤
        1 + ∑ B ∈ A.powerset, cost B := by
  have h₁ := hL A (Subset.refl A) ha
  have h₂ := hR ∅ (empty_subset _) (by simpa using ha)
  simp [mult] at h₁ h₂
  have h := (Nat.add_le_add h₁ h₂).trans (pair_le cost (Subset.refl A) (empty_subset A) ha)
  refine max_le h ?_
  by_cases hz : A.card-1 = 0
  · rw [extra,ite_eq_left hz,pow_zero,one_mul]
    exact (Nat.add_le_add (hl (Nat.sub_le _ _)) (hr (Nat.sub_le _ _))).trans h
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ha
  have he : A.erase i ≠ ∅ := nonempty_iff_ne_empty.mp
    (card_pos.mp (by rw [card_erase_of_mem hi]; omega))
  have hd : A \ A.erase i ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨i,mem_sdiff.mpr ⟨hi,by simp⟩⟩
  have hs : A \ {i} = A.erase i := by
    ext j
    rw [mem_sdiff,mem_singleton,mem_erase]
    exact and_comm
  have hn : A.erase i ≠ {i} := by
    intro e
    have hm : i ∈ A.erase i := by rw [e]; exact mem_singleton_self i
    exact (mem_erase.mp hm).1 rfl
  have hx := hL (A.erase i) (erase_subset _ _) he
  have hy := hR {i} (singleton_subset_iff.mpr hi) (by rw [hs]; exact he)
  rw [mult,ite_eq_right (not_or.mpr ⟨he,hd⟩),card_erase_of_mem hi] at hx
  rw [mult,hs,ite_eq_right (not_or.mpr ⟨singleton_ne_empty _,he⟩),card_erase_of_mem hi] at hy
  rw [extra,ite_eq_right hz,show A.card-1+1 = A.card by omega,Nat.mul_add]
  exact (Nat.add_le_add hx hy).trans
    (pair_le cost (erase_subset _ _) (singleton_subset_iff.mpr hi) hn)

end DyadicRank.MomentFloor
