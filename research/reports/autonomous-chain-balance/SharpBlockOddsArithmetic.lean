import Std
namespace SharpBlock
theorem exchange_denominator (s t : Int) (h : s+2 ≤ t) :
    s*t < (s+1)*(t-1) := by
  have H : (s+1)*(t-1) = s*t + (t-s-1) := by grind
  omega
theorem centered_factor (s t v : Int) :
    (s+v)*(t+v) = s*t + v*(s+t+v) := by grind
theorem ratio_exchange (s t v : Int) (hs : 0 ≤ s)
    (hv : 0 ≤ v) (h : s+2 ≤ t) :
    (s+1+v)*(t-1+v)*(s*t) ≤ (s+v)*(t+v)*((s+1)*(t-1)) := by
  have hK : 0 ≤ v*(s+t+v) := Int.mul_nonneg hv (by omega)
  have hm := Int.mul_le_mul_of_nonneg_left
    (show s*t ≤ (s+1)*(t-1) from by have H := exchange_denominator s t h; omega) hK
  have H₁ := centered_factor s t v
  have H₂ := centered_factor (s+1) (t-1) v
  grind
theorem one_step_ratio_decreases (s v : Int) (hv : 0 ≤ v) :
    (s+1+v)*s ≤ (s+v)*(s+1) := by
  have h : (s+v)*(s+1) = (s+1+v)*s + v := by grind
  omega
#print axioms exchange_denominator
#print axioms centered_factor
#print axioms ratio_exchange
#print axioms one_step_ratio_decreases
def countA (m k : Nat) := ((List.range k).map (fun j => (m-j+1)*(m-j+2))).sum
def countB (m k : Nat) := ((List.range k).map (fun j => (j+1)*(m-j+1))).sum
def countD (k : Nat) := ((List.range k).map (fun j => (j+1)*(j+2))).sum
theorem minimal_factor_two_fixture :
    countA 10 3 = 332 ∧ countB 10 3 = 58 ∧ countD 3 = 20 ∧
    countA 10 3 * countD 3 < 2 * (countB 10 3)^2 := by decide +kernel
#print axioms minimal_factor_two_fixture
end SharpBlock
