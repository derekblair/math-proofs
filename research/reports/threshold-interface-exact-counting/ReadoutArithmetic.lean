import Lean
namespace ExactReadout

def parity (n : Nat) : Int := if n % 2 = 0 then 0 else 1

def diff (f : Nat → Int) : Nat → Int := fun n => f (n+1) - f n

def iterDiff : Nat → (Nat → Int) → Nat → Int
  | 0, f => f
  | k+1, f => diff (iterDiff k f)

theorem parityShift (n : Nat) : parity (n+1) = 1-parity n := by
  unfold parity
  by_cases h : n % 2 = 0
  · have hh : (n+1) % 2 ≠ 0 := by omega
    simp [h, hh]
  · have hh : (n+1) % 2 = 0 := by omega
    simp [h, hh]

theorem diffParity (n : Nat) : diff parity (n+1) = - diff parity n := by
  unfold diff
  rw [parityShift (n+1)]
  have h := parityShift n
  omega

theorem iterParity (t n : Nat) :
    iterDiff (t+1) parity n = (-2 : Int)^t * diff parity n := by
  induction t generalizing n with
  | zero => simp [iterDiff]
  | succ t ih =>
      change iterDiff (t+1) parity (n+1) - iterDiff (t+1) parity n = _
      rw [ih, ih, diffParity, Int.pow_succ, ← Int.mul_sub, Int.mul_assoc]
      congr 1
      omega

theorem sharpParity (t : Nat) : iterDiff (t+1) parity 0 = (-2 : Int)^t := by
  rw [iterParity]
  simp [diff, parity]

-- A strict separator among parity-compatible thresholds is equivalent to a short
-- half-open interval in the integer grid, including ties at its upper endpoint.
theorem adjacentGrid (lo hi tau : Int) (hs : (lo < tau ∧ tau ≤ hi)) :
    ¬(lo ≥ tau) ∧ hi ≥ tau := by omega

-- A nonzero prime-power coefficient has a per-channel factor budget.
theorem weightedSlot {d t base growth digit envelope : Nat}
    (hcount : t ≤ base + growth * digit) (hmax : d * growth ≤ envelope) :
    d * t ≤ d * base + envelope * digit := by
  have h := Nat.mul_le_mul_left d hcount
  rw [Nat.mul_add, ← Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right digit hmax) _)

theorem weightedTotal (D : Nat) (xs : List (Nat × Nat × Nat))
    (h : ∀ x ∈ xs, x.1 ≤ x.2.1 + D * x.2.2) :
    (xs.map Prod.fst).sum ≤ (xs.map (fun x => x.2.1)).sum +
       D * (xs.map (fun x => x.2.2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x.1 ≤ x.2.1 + D*x.2.2 := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

end ExactReadout
#print axioms ExactReadout.sharpParity
#print axioms ExactReadout.adjacentGrid

#print axioms ExactReadout.weightedSlot
#print axioms ExactReadout.weightedTotal
