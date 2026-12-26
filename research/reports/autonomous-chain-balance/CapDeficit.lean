import Std
namespace CapDeficit
theorem residualCount (a b t : Nat) :
    (b+1-t) - min (min a b + 1) (b+1-t) = b - min a b - t := by
  omega

theorem deficitCross (f c d a y : Nat)
    (hc : c ≤ f) (hd : d = a+y) (h : c*d ≤ f*a) :
    f*y ≤ (f-c)*d := by
  have h1 : f*d = f*a + f*y := by rw [hd, Nat.mul_add]
  have h2 : f*d = c*d + (f-c)*d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

#print axioms residualCount
#print axioms deficitCross
end CapDeficit
