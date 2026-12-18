import Lean
namespace ModularRank
theorem modular_exact (x M : Int) : x % M = 0 ↔ ∃ z : Int, x=z*M := by
  constructor
  · intro h
    refine ⟨x/M,?_⟩
    have hq := Int.ediv_mul_add_emod x M
    omega
  · intro h
    obtain ⟨z,rfl⟩ := h
    exact Int.emod_eq_zero_of_dvd ⟨z,by rw [Int.mul_comm]⟩

theorem cancel_constant (c x M : Int) (h : c%M=0) :
    (c+x)%M = x%M := by
  rw [Int.add_emod,h,Int.zero_add,Int.emod_emod]

theorem bounded_modular (x M m : Int) (hM : 0<M)
    (hlo : -(m*M) ≤ x) (hhi : x ≤ m*M) :
    x%M=0 ↔ ∃ z : Int, -m≤z ∧ z≤m ∧ x=z*M := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (modular_exact x M).mp h
    refine ⟨z,?_,?_,hz⟩
    · by_cases hbound : -m ≤ z
      · exact hbound
      · have hr : z < -m := by omega
        have hh := Int.mul_lt_mul_of_pos_right hr hM
        rw [Int.neg_mul] at hh
        omega
    · by_cases hbound : z ≤ m
      · exact hbound
      · have hr : m < z := by omega
        have hh := Int.mul_lt_mul_of_pos_right hr hM
        omega
  · rintro ⟨z,_,_,hz⟩
    exact (modular_exact x M).mpr ⟨z,hz⟩

theorem nested_pair_inverse (u v : Int) : (u+v)-u=v := by omega
theorem two_sum_inverse (c d u v : Int) :
    (c+u-c=u) ∧ (d+u+v-d-u=v) := by omega

#print axioms modular_exact
#print axioms cancel_constant
#print axioms bounded_modular
#print axioms nested_pair_inverse
#print axioms two_sum_inverse
end ModularRank
