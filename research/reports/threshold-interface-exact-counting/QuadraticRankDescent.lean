import Lean

namespace QuadraticRankDescent

theorem nonempty_child (a b pa pb c : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < a+b)
    (za : a = 0 → pa = 0) (zb : b = 0 → pb = 0)
    (h : 3*(pa+pb) ≤ c*(a+b)) :
    (0 < a ∧ 3*pa ≤ c*a) ∨ (0 < b ∧ 3*pb ≤ c*b) := by
  rw [Int.mul_add, Int.mul_add] at h
  by_cases ea : a = 0
  · have hpa := za ea
    rw [ea, hpa, Int.mul_zero, Int.mul_zero, Int.zero_add, Int.zero_add] at h
    exact Or.inr ⟨by omega, h⟩
  · by_cases eb : b = 0
    · have hpb := zb eb
      rw [eb, hpb, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero] at h
      exact Or.inl ⟨by omega, h⟩
    · by_cases hs : 3*pa ≤ c*a
      · exact Or.inl ⟨by omega, hs⟩
      · exact Or.inr ⟨by omega, by omega⟩

#print axioms nonempty_child
end QuadraticRankDescent
