import Lean

namespace ThresholdRowMoments

def energy (p : Int → Int) : List Int → Int
  | [] => 0
  | s :: ss => p s * p s + energy p ss

theorem self_product_nonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg hn hn

theorem energy_nonneg (p : Int → Int) : (xs : List Int) → 0 ≤ energy p xs
  | [] => by simp [energy]
  | s::ss => Int.add_nonneg (self_product_nonneg _) (energy_nonneg p ss)

theorem energy_zero_iff (p : Int → Int) :
    (xs : List Int) → (energy p xs = 0 ↔ ∀ s ∈ xs, p s = 0)
  | [] => by simp [energy]
  | s::ss => by
    constructor
    · intro h
      have hn := energy_nonneg p ss
      have hs := self_product_nonneg (p s)
      change p s * p s + energy p ss = 0 at h
      have hsq : p s * p s = 0 := by omega
      have ht : energy p ss = 0 := by omega
      have hz : p s = 0 := (Int.mul_eq_zero.mp hsq).elim id id
      intro t hm
      simp only [List.mem_cons] at hm
      rcases hm with he | he
      · exact he.symm ▸ hz
      · exact (energy_zero_iff p ss).mp ht t he
    · intro h
      have h0 : p s = 0 := h s (by simp)
      have ht : energy p ss = 0 := (energy_zero_iff p ss).mpr
        (fun t ht => h t (List.mem_cons_of_mem s ht))
      simp [energy,h0,ht]

#print axioms energy_nonneg
#print axioms energy_zero_iff
end ThresholdRowMoments
