import Lean

theorem radix_sep (m hi lo : Int) (hm : 0 < m) (hlo : -m < lo) (hhi : lo < m) :
    m*hi+lo = 0 ↔ hi=0 ∧ lo=0 := by
  constructor
  · intro h
    by_cases hp : 0 < hi
    · have p : 1 ≤ hi := by omega
      have q : m*1 ≤ m*hi := Int.mul_le_mul_of_nonneg_left p (by omega)
      simp at q
      omega
    · by_cases hn : hi < 0
      · have p : hi ≤ -1 := by omega
        have q : m*hi ≤ m*(-1) := Int.mul_le_mul_of_nonneg_left p (by omega)
        simp at q
        omega
      · have hz : hi=0 := by omega
        subst hi
        simp_all
  · rintro ⟨rfl,rfl⟩
    simp

theorem zeros_difference (a : Int) :
    (if a < 1 then (1:Int) else 0) - (if a < 0 then 1 else 0)
      = (if a=0 then 1 else 0) := by
  split <;> split <;> split <;> omega

#print axioms radix_sep
#print axioms zeros_difference
