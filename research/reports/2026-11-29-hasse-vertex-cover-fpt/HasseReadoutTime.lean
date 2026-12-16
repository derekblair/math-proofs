import HasseReadoutTrace

/-! Uniform bound for the division phase alone. The two input
magnitudes are supplied in the layout of `prepared`. -/
namespace HasseCounting.Stack.Div
open HasseVertexCoverFPT

def divisionFactor (k : ℕ) := ticks (reconstructionFactor k+2) (reconstructionFactor k+2)

theorem division_primitive : Nat.Primrec divisionFactor := by
  have c := Nat.Primrec.const
  have a := plus reconstruction_primitive (c 2)
  exact plus (times a (plus (times (c 4) a) (c 5))) (c 1)

theorem ticks_bound (r t : ℕ) (ht : 1 ≤ t) :
    ticks (r*t+2) (r*t+2) ≤ ticks (r+2) (r+2)*t^2 := by
  have x : r*t+2 ≤ (r+2)*t := by rw [Nat.add_mul]; omega
  have y : 4*(r*t+2)+5 ≤ (4*(r+2)+5)*t := by
    rw [Nat.add_mul _ 5,Nat.mul_assoc 4]
    omega
  have h := Nat.mul_le_mul x y
  rw [Nat.mul_mul_mul_comm (r+2) t,← pow_two] at h
  have l : 1 ≤ t^2 := Nat.succ_le_of_lt (by positivity)
  unfold ticks
  rw [Nat.add_mul _ 1 (t^2),Nat.one_mul]
  exact Nat.add_le_add h l

theorem final_time (I : Input) (k : ℕ) :
    let b := reconstructionFactor k*(I.n+1)^3
    ticks (b+2) (b+2) ≤ divisionFactor k*((encodeInput I).length+1)^6 := by
  intro b
  apply (ticks_bound (reconstructionFactor k) ((I.n+1)^3) (Nat.succ_le_of_lt (by positivity))).trans
  rw [← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [input_length]; omega) 6)

end HasseCounting.Stack.Div
