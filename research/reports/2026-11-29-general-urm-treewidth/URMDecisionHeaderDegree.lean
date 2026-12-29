import URMDecisionHeaderSpace
import URMJobUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Linker.Allocation.Growth

/-- The base is at least two, and each extra degree contributes
at least two to the binary exponent. -/
theorem degree_step (d t R : ℕ) (two : 2 ≤ R) :
    8*ceiling d t R ≤ ceiling (d+1) t R := by
  let v := Nat.log 2 (t+2)+1
  have log : 2 ≤ v := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t+2)
    by_contra bad
    have e : Nat.log 2 (t+2) = 0 := by unfold v at bad; omega
    rw [e] at h
    have impossible : t+2 < 2 := h
    omega
  let e := (d+270)*(t+1)*v
  have exp : e+2 ≤ (d+1+270)*(t+1)*v := by
    have step := Nat.mul_le_mul (show 1 ≤ t+1 by omega) log
    calc
      _ ≤ e + (t+1)*v := Nat.add_le_add_left (by omega) _
      _ = _ := by unfold e; ring
  calc
    _ = (R^d*2)*2^(e+2) := by
      change 8*(R^d*2^e) = _
      rw [pow_add]
      ring
    _ ≤ ceiling (d+1) t R := by
      rw [ceiling,pow_succ R]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ two)
        (Nat.pow_le_pow_right (by decide : 0 < 2) exp)

theorem three_degrees (d t R : ℕ) (two : 2 ≤ R) :
    511*ceiling d t R+38 ≤ ceiling (d+3) t R := by
  have large : 64 ≤ ceiling d t R := by
    have exp := Nat.mul_le_mul
      (Nat.mul_le_mul (show 6 ≤ d+270 by omega) (show 1 ≤ t+1 by omega))
      (show 1 ≤ Nat.log 2 (t+2)+1 by omega)
    have one : 1 ≤ R^d := by
      have pos : 0 < R := by omega
      exact Nat.succ_le_of_lt (pow_pos pos d)
    exact Nat.mul_le_mul one (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
  have a := degree_step d t R two
  have b := degree_step (d+1) t R two
  have c := degree_step (d+2) t R two
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.degree_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.three_degrees
