import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace ClosedDensity

theorem interior_lower :
    (8:Nat)^8 * 12^24 > 2^2 * 5^5 * 4^4 * 20^20 := by decide

def tiltedNum (s u : Nat) := s*(s*s+s*u+u*u)

def negativeAt (a d s u : Nat) : Prop :=
    (tiltedNum s u)^a * (d-a)^(2*(d-a))*u^d <
      s^d * (d-2*a)^(d-2*a)*d^d*u^(3*a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 20000 in
theorem strengthened_ends :
    negativeAt 1813 5000 14 3 ∧ negativeAt 2361 5000 6 5 := by
  unfold negativeAt
  decide

theorem derivative_end_signs :
    3^3*(5000-1813)^2 < tiltedNum 14 3*(5000-2*1813)^2 ∧
    tiltedNum 6 5*(5000-2*2361)^2 < 5^3*(5000-2361)^2 := by decide

#print axioms strengthened_ends
#print axioms derivative_end_signs

/-- Independence probability cannot drop by a factor larger than n²
between consecutive nonzero cycle densities. -/
theorem ratio_bound {n a b c d : Nat} (ha:1≤a) (hb:1≤b) (hc:c≤n) (hd:d≤n) :
    c*d ≤ (n*n)*(a*b) := by
  have h := Nat.mul_le_mul hc hd
  have h1 : 1≤a*b := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_trans h
  simpa using Nat.mul_le_mul_left (n*n) h1

private theorem sum_upper (g : List Nat) (h : ∀ x ∈ g, x≤3) :
    g.sum ≤ 3*g.length := by
  induction g with
  | nil => decide
  | cons a t ih =>
    have h1 := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons]
    omega

/-- Hitting the density-one-third lower bound on a cycle forces all
cyclic gaps to be exactly three. -/
theorem tight_gaps (g : List Nat) (h : ∀ x ∈ g, x≤3)
    (e : g.sum = 3*g.length) : g = List.replicate g.length 3 := by
  induction g with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ t, x≤3 := fun x hx => h x (by simp [hx])
    have hs := sum_upper t ht
    simp only [List.sum_cons, List.length_cons] at e
    have h' : a=3 := by omega
    have e' : t.sum = 3*t.length := by omega
    calc
      a::t = 3 :: List.replicate t.length 3 := by simpa [h'] using congrArg (List.cons 3) (ih ht e')
      _ = List.replicate (a::t).length 3 := by
        simp only [List.length_cons, List.replicate_succ]

theorem blocks_enough (L : Nat) (h : 15≤L) :
    2*(L/3+1) ≤ L-3 := by omega

#print axioms interior_lower
#print axioms ratio_bound
#print axioms tight_gaps
#print axioms blocks_enough
end ClosedDensity
