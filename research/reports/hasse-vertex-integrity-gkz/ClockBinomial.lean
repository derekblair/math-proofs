import Mathlib

namespace ClockBinomial

theorem reflected_asc {p f c : ℕ} (hf : f+c+1=p) (u : ℕ) :
    ((f+1).ascFactorial u : ZMod p) =
      (-1 : ZMod p)^u * (c.descFactorial u : ZMod p) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.ascFactorial_succ, Nat.descFactorial_succ]
    push_cast
    have castIH : (((f+1).ascFactorial u : ℕ) : ZMod p) =
      (-1 : ZMod p)^u * (c.descFactorial u : ZMod p) := ih
    rw [castIH]
    by_cases h : u≤c
    · have hc : f+1+u+(c-u)=p := by omega
      have e : ((f+1+u : ℕ) : ZMod p) = -((c-u : ℕ) : ZMod p) := by
        apply eq_neg_of_add_eq_zero_left
        simp only [← Nat.cast_add, hc, ZMod.natCast_self]
      push_cast at e
      rw [e,pow_succ]
      ring
    · have z : c.descFactorial u=0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [z]

/-- One pad chain of length p−1−c implements the desired binomial
capacity c modulo p, with a sign depending only on ordinary occupancy. -/
theorem capacity_choose {p f c u : ℕ} [Fact p.Prime] (hf : f+c+1=p) (hu : u<p) :
    ((f+u).choose u : ZMod p) =
      (-1 : ZMod p)^u * (c.choose u : ZMod p) := by
  have h := reflected_asc hf u
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  have nz : (u.factorial : ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff _ _).mp z
    exact (not_le_of_gt hu) ((Fact.out : Nat.Prime p).dvd_factorial.mp d)
  apply mul_left_cancel₀ nz
  calc
    (u.factorial : ZMod p) * ((f+u).choose u : ZMod p) =
      (-1 : ZMod p)^u * ((u.factorial : ZMod p) * (c.choose u : ZMod p)) := h
    _ = _ := by ring

#print axioms reflected_asc
#print axioms capacity_choose
end ClockBinomial
