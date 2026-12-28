import URMMemoryPass

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
open Forest.Stream Linker.Allocation.Growth

/-- Any fixed power preserves the parameter dependence. -/
theorem power (k t L p : ℕ) (two : 2 ≤ L) :
    (ceiling k t L)^p ≤ ceiling ((k+270)*p) t L := by
  have base : k*p ≤ (k+270)*p := Nat.mul_le_mul_right p (by omega)
  have expo : (k+270)*(t+1)*(Nat.log 2 (t+2)+1)*p ≤
      ((k+270)*p+270)*(t+1)*(Nat.log 2 (t+2)+1) := by
    calc
      _ = ((k+270)*p)*(t+1)*(Nat.log 2 (t+2)+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  unfold ceiling
  rw [mul_pow,← pow_mul,← pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < L) base)
    (Nat.pow_le_pow_right (by decide : 0 < 2) expo)

theorem include_input {k t L Z : ℕ} (two : 2 ≤ L) (paid : Z ≤ ceiling k t L) :
    L+Z ≤ ceiling (k+5+5) t L := by
  have inc : L ≤ ceiling (k+5) t L := by
    unfold ceiling
    calc
      L = L^1 := by rw [pow_one]
      _ ≤ L^(k+5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _)
        (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have a := Spool.amplify k t L two
  have b := Spool.amplify (k+5) t L two
  omega

def degree (k p : ℕ) := (k+5+5+270)*((p+1)*2)+5+5

theorem absorb_square {k t L Z : ℕ} (two : 2 ≤ L)
    (paid : Z ≤ ceiling k t L) (p : ℕ) :
    let u := (L+Z)^(p+1)
    53*(u*u) ≤ ceiling (degree k p) t L := by
  let j := (k+5+5+270)*((p+1)*2)
  have h : (L+Z)^((p+1)*2) ≤ ceiling j t L :=
    (Nat.pow_le_pow_left (include_input two paid) _).trans
      (power (k+5+5) t L ((p+1)*2) two)
  rw [pow_mul,pow_two] at h
  have a := Spool.amplify j t L two
  have b := Spool.amplify (j+5) t L two
  change 53*((L+Z)^(p+1)*(L+Z)^(p+1)) ≤ ceiling (j+5+5) t L
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.include_input
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.absorb_square
