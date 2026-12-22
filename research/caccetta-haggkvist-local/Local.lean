import Init.Omega
namespace CaccettaLocal
/-- Arithmetic from double counting: Tᵢ is the number of underlying
triangles with i underlying edges (so T₃ is triangle count). -/
theorem goodman_counts
    (n m T₁ T₂ T₃ degSq inc wedge : Int)
    (hd : degSq = 2*m + 2*wedge)
    (hi : inc = m*(n-2))
    (hw : wedge = T₂+3*T₃)
    (ht : inc = T₁+2*T₂+3*T₃) :
    3*T₃ = degSq - n*m + T₁ := by
  rw [Int.mul_sub, Int.mul_comm m n, Int.mul_comm m 2] at hi
  omega

theorem hard_budget
    (n d T variance P R B : Int)
    (hid : 3*T = n*d*(4*d-n) + variance + P)
    (hsp : T = R + B)
    (hB : 3*B ≤ n*d*(d-1))
    (hnd : 0 ≤ n*d)
    (hn : n ≤ 3*d) :
    n*d + P + variance ≤ 3*R := by
  have key : 0 ≤ (n*d)*(3*d-n) := Int.mul_nonneg hnd (by omega)
  rw [Int.mul_sub] at hid hB key
  have eq : (n*d)*(4*d) = (n*d)*d + (n*d)*(3*d) := by
    calc
      (n*d)*(4*d) = (n*d)*(d+3*d) := by congr 1; omega
      _ = (n*d)*d + (n*d)*(3*d) := Int.mul_add _ _ _
  rw [eq] at hid
  rw [Int.mul_one] at hB
  omega

/-- Subtraction of the local minimum sum from the global identity,
with moments kept as exact separate terms. -/
theorem general_budget
    (n δ M A2 AB2 B2 T P R B excess variance extra : Int)
    (hid : 3*T = A2 + AB2 + B2 - n*M + P)
    (hsp : T = R+B)
    (hB : 3*B ≤ A2-M)
    (hAB : AB2 = (2*δ)*M+excess)
    (hBB : B2 = δ*M+variance+extra) :
    (3*δ-n+1)*M + P + excess + variance + extra ≤ 3*R := by
  rw [Int.add_mul, Int.sub_mul, Int.one_mul]
  have h : (3*δ)*M = (2*δ)*M + δ*M := by
    calc
      (3*δ)*M = ((2*δ)+δ)*M := by congr 1; omega
      _ = (2*δ)*M + δ*M := Int.add_mul _ _ _
  rw [h]
  omega

#print axioms general_budget
#print axioms goodman_counts
#print axioms hard_budget
end CaccettaLocal
