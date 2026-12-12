import Lean
namespace FibonacciCaps
-- If l = a/b and r = c/d, restrictions .6 ≤ l,r ≤ 2/3 force both
-- endpoint reversals below 1/3. These lemmas certify integer certificates.
theorem interiorLeft (a b c d : Nat) (hb : 0 < b) (hd : 0 < d)
    (hl : 3*b ≤ 5*a) (hr : 3*c ≤ 2*d) :
    3*(b*d+b*c) < 3*(b*d)+2*(a*d)+2*(b*c)+a*c := by
  have h1 : 3*(b*d) ≤ 5*(a*d) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right d hl
  have h2 : 3*(b*c) ≤ 2*(b*d) := by
    simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left b hr
  simp only [Nat.mul_add]
  have hbd : 0 < b*d := Nat.mul_pos hb hd
  omega

-- The normalized messages stay in [3/5,2/3] on input [0,1].
theorem fibStepRange (a b : Nat) (ha : a ≤ b) :
    3*(3*b+2*a) ≤ 5*(2*b+a) ∧
    3*(2*b+a) ≤ 2*(3*b+2*a) := by omega

-- A certified bound strictly below the balance threshold for bulk reverse odds.
theorem bulkOddsThird (a b c d : Nat) (hb : 0 < b) (hd : 0 < d)
    (hl : 3*a ≤ 2*b) (hr : 3*c ≤ 2*d) :
    3*(a*c) < b*d+a*c := by
  have h := Nat.mul_le_mul hl hr
  have he1 : (3*a)*(3*c) = 9*(a*c) := by
    change (3*a)*(3*c) = (3*3)*(a*c)
    ac_rfl
  have he2 : (2*b)*(2*d) = 4*(b*d) := by
    change (2*b)*(2*d) = (2*2)*(b*d)
    ac_rfl
  rw [he1,he2] at h
  have hbd : 0 < b*d := Nat.mul_pos hb hd
  omega
end FibonacciCaps
#print axioms FibonacciCaps.interiorLeft
#print axioms FibonacciCaps.fibStepRange
#print axioms FibonacciCaps.bulkOddsThird
