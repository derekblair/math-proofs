import Std.Tactic

theorem live_multiplicity_bound (j : Nat) :
    (if 2 ≤ j then j else 0) ≤ j * (j - 1) := by
  split
  · rename_i h
    have hk : 1 ≤ j - 1 := by omega
    simpa using (Nat.mul_le_mul_left j hk)
  · exact Nat.zero_le _

theorem mean_cap_controls_bad_mass (cap n_bad total : Nat)
    (h : cap * n_bad ≤ total) :
    (cap + 1) * n_bad ≤ total + n_bad := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem residualize_unary_gate (f : Bool → Int) (b : Bool) :
    f b = f false + (if b then 1 else 0) * (f true - f false) := by
  cases b <;> simp <;> omega

#print axioms live_multiplicity_bound
#print axioms mean_cap_controls_bad_mass
#print axioms residualize_unary_gate
