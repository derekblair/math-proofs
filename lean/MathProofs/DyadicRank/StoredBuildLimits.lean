import MathProofs.DyadicRank.StoredCutDirect

/-! Compare the two emitted bodies with the original rectangle
allowances. Both include copied leaves and the final two gates.
The coordinate table is priced separately in either case. -/
namespace DyadicRank.StoredBuild

theorem direct_limit (a b : ℕ) {j p R : ℕ} (hj : j ≤ p) (hr : 1 ≤ R) :
    1+a*(1+b*(2+2+1+(1+j*(1+R*(2+2+1+1)+1))+1+1)+1)+2 ≤
      4*((a+b+1)*((a+b+1)*R)*(4*p+10)) := by
  calc
    _ = 3+2*a+8*a*b+j*(a*b*(2+6*R)) := by ring
    _ ≤ 3+2*a+8*a*b+p*(a*b*(2+6*R)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
    _ ≤ 4*(1+a*(1+b*(3+p*(2*R+2)+1)+1)) :=
      (Nat.le_add_right _ (1+6*a+a*b*(8+p*(6+2*R)))).trans_eq (by ring)
    _ ≤ _ := Nat.mul_le_mul_left 4 (StoredCut.directLimit a b p hr)

theorem tuple_limit (a b : ℕ) {j p R : ℕ} (hj : j ≤ p) (hr : 1 ≤ R) :
    1+R^j*((1+a*(2+(1+j*(2+1))+1+1))+(1+b*(2+(1+j*(2+1))+1+1))+1+1)+2 ≤
      4*((a+b+1)*R^p*(4*p+10)) := by
  calc
    _ = 3+R^j*(4+(a+b)*(5+3*j)) := by ring
    _ ≤ 3+R^p*(4+(a+b)*(5+3*p)) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.pow_le_pow_right hr hj)
        (Nat.add_le_add_left (Nat.mul_le_mul_left (a+b) (show 5+3*j ≤ 5+3*p by omega)) _)) _
    _ ≤ 4*((a+b)*(R^p*(p+3))+4*R^p+1) :=
      (Nat.le_add_right _ (1+R^p*(12+(a+b)*(7+p)))).trans_eq (by ring)
    _ ≤ _ := Nat.mul_le_mul_left 4 (by
      simpa only [zero_add] using StoredCut.expandedLimit 0 (a+b) p hr)

end DyadicRank.StoredBuild
