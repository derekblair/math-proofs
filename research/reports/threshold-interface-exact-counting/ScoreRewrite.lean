import Lean

namespace ScoreRewrite

theorem preserves_integer_cut (S T E M : Int) (hm : 0 < M)
    (he0 : 0 ≤ E) (he1 : E < M) :
    (T ≤ S ↔ M*T ≤ M*S+E) := by
  constructor
  · intro h
    have h0 : M*T ≤ M*S := Int.mul_le_mul_of_nonneg_left h (by omega)
    omega
  · intro h
    by_cases hn : T ≤ S
    · exact hn
    · have hs : S+1 ≤ T := by omega
      have h0 : M*(S+1) ≤ M*T := Int.mul_le_mul_of_nonneg_left hs (by omega)
      rw [Int.mul_add, Int.mul_one] at h0
      omega

theorem bounded_nonzero_residue (D M q : Int)
    (hm : 0 < M) (hd : -M < D ∧ D < M) (hz : D ≠ 0) :
    M*q+D ≠ 0 := by
  intro h
  by_cases hq : q=0
  · exact hz (by simpa [hq] using h)
  · by_cases hp : 0<q
    · have h0 : M*1 ≤ M*q := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      simp at h0
      omega
    · have h0 : M*q ≤ M*(-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      simp at h0
      omega

#print axioms preserves_integer_cut
#print axioms bounded_nonzero_residue
end ScoreRewrite
