import Lean

theorem triangle_grade (r m k l : Int)
    (hm : 0 < m) (lo : -m < r) (hi : r < m) :
    r + m * (l-k) < 0 ↔ l < k ∨ (l = k ∧ r < 0) := by
  constructor
  · intro h
    by_cases hlt : l < k
    · exact Or.inl hlt
    by_cases heq : l = k
    · subst l
      exact Or.inr ⟨rfl, by simpa using h⟩
    · have hstep : 1 ≤ l-k := by omega
      have hprod : m * 1 ≤ m * (l-k) :=
        Int.mul_le_mul_of_nonneg_left hstep (by omega)
      simp at hprod
      omega
  · intro h
    rcases h with hlt | ⟨heq, hneg⟩
    · have hstep : l-k ≤ -1 := by omega
      have hprod : m * (l-k) ≤ m * (-1) :=
        Int.mul_le_mul_of_nonneg_left hstep (by omega)
      simp at hprod
      omega
    · subst l
      simpa using hneg

theorem xor_mask_cancel (i j k : Nat) :
    ((i ^^^ k) ^^^ k, k ^^^ (j ^^^ k)) = (i, j) := by
  have aux (a b : Nat) : (a ^^^ b) ^^^ b = a := by
    rw [Nat.xor_assoc]
    simp
  rw [aux, Nat.xor_comm k (j ^^^ k), aux]

theorem signed_step_is_equality (a : Int) :
    ((if a ≥ 0 then (1 : Int) else 0) - (if a ≥ 1 then 1 else 0)) =
    (if a = 0 then 1 else 0) := by
  split <;> split <;> split <;> omega

#print axioms triangle_grade
#print axioms xor_mask_cancel
#print axioms signed_step_is_equality

theorem grade_crossing (p b : Int) (hb0 : 0 ≤ b) (hb3 : b ≤ 3) :
    (p < 0 ∧ 0 ≤ 2*p+b) ↔ (p = -1 ∧ (b = 2 ∨ b = 3)) := by
  omega

theorem grade_crossing_is_equality (p b q : Int)
    (hb : 0 ≤ b ∧ b ≤ 3) (hq : q = 2 ∨ q = 3) :
    4*p+b = -4+q ↔ p = -1 ∧ b = q := by
  omega

theorem strict_threshold_via_pivot (u c p : Int)
    (hp : p ≤ c) (hmax : u ≤ c → u ≤ p) :
    (u < c) ↔ ((p = c ∧ u < p) ∨ (p < c ∧ u ≤ p)) := by
  constructor
  · intro hu
    by_cases heq : p = c
    · exact Or.inl ⟨heq, by omega⟩
    · exact Or.inr ⟨by omega, hmax (by omega)⟩
  · omega

#print axioms grade_crossing
#print axioms grade_crossing_is_equality
#print axioms strict_threshold_via_pivot
