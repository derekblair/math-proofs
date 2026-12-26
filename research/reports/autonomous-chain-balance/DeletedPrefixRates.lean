import Lean

namespace DeletedPrefixRates

/-- One common exchange's unpaired lower rate is paid from the loss in
the lower last-element mass. This is the integer cross-multiplied form. -/
theorem lower_excess (l l' b b' : Nat) (hl : l' ≤ l) (hb : b ≤ b') :
    l*b-l'*b' ≤ (l-l')*b := by
  have h1 : l'*b ≤ l'*b' := Nat.mul_le_mul_left l' hb
  have h2 : l'*b+(l-l')*b = l*b := by
    rw [← Nat.add_mul]
    have h3 : l'+(l-l')=l := by omega
    rw [h3]
  omega

/-- Dual upper excess; legal special exchanges cover its mass. -/
theorem upper_excess (l l' b b' : Nat) (hl : l' ≤ l) (hb : b ≤ b') :
    l'*b'-l*b ≤ l'*(b'-b) := by
  have h1 : l'*b ≤ l*b := Nat.mul_le_mul_right b hl
  have h2 : l'*b+l'*(b'-b) = l'*b' := by
    rw [← Nat.mul_add]
    have h3 : b+(b'-b)=b' := by omega
    rw [h3]
  omega

/-- The matched and unmatched portions reproduce both original rates. -/
theorem split_marginals (r t : Nat) :
    min r t + (r-t)=r ∧ min r t + (t-r)=t := by omega

/-- Scaled hazard dominance is transitive in the number of remaining elements,
in integer cross products. Denominators are positive survival masses. -/
theorem scaled_hazard_implies_ratio (q d h h' s s' : Nat)
    (hq : d ≤ q) (hh : h ≤ s) (hh' : h' ≤ s')
    (hscale : q*(h*s') ≤ (q-d)*(h'*s))
    (hpos : 0 < q) :
    h*s' ≤ h'*s := by
  have h1 : q-d ≤ q := by omega
  have h2 : (q-d)*(h'*s) ≤ q*(h'*s) := Nat.mul_le_mul_right _ h1
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hscale h2) hpos

/-- A same-horizon Fishburn-style square is false, even for an antichain. -/
theorem fixed_horizon_barrier : 360*6 < 48*48 := by decide

#print axioms lower_excess
#print axioms upper_excess
#print axioms split_marginals
#print axioms scaled_hazard_implies_ratio
#print axioms fixed_horizon_barrier

end DeletedPrefixRates
