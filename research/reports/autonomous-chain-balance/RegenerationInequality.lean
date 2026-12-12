import Std.Tactic

/-- Prefix disagreements survive the next checkpoint with at most
    (C-1)/C of their mass. Integer masses may share any common denominator. -/
theorem regeneration_product_bound (C : Nat) (m : Nat → Nat)
    (step : ∀ t, C * m (t+1) ≤ (C-1) * m t) :
    ∀ t, C^t * m t ≤ (C-1)^t * m 0 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        C ^ (t+1) * m (t+1) = C^t * (C * m (t+1)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ C^t * ((C-1) * m t) := Nat.mul_le_mul_left _ (step t)
        _ = (C-1) * (C^t * m t) := by ac_rfl
        _ ≤ (C-1) * ((C-1)^t * m 0) := Nat.mul_le_mul_left _ ih
        _ = (C-1)^(t+1) * m 0 := by rw [Nat.pow_succ]; ac_rfl

/-- For two-sided truncation, add the two one-sided disagreement masses. -/
theorem two_sided_regeneration_product_bound (C : Nat) (l r : Nat → Nat)
    (hl : ∀ t, C * l (t+1) ≤ (C-1) * l t)
    (hr : ∀ t, C * r (t+1) ≤ (C-1) * r t) (t : Nat) :
    C^t * (l t + r t) ≤ (C-1)^t * (l 0 + r 0) := by
  simpa [Nat.mul_add] using Nat.add_le_add
    (regeneration_product_bound C l hl t) (regeneration_product_bound C r hr t)

#print axioms regeneration_product_bound
#print axioms two_sided_regeneration_product_bound
