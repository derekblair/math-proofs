import Mathlib

namespace IdealPadEntropyConverse

/-- Abstract normalized cumulative converse. The monotonic normalized
quantity is a premise supplied by a conditional Han inequality; the
layer increments are the separate information/support premises. -/
theorem normalized_telescope (J m : ℕ)
    (d : ℕ → ℕ) (ell : ℕ → ℚ) (g : ℕ → ℕ → ℚ)
    (dpos : ∀ i < J, 0 < d i)
    (dtop : ∀ i < J, d i ≤ m)
    (dmono : Monotone d)
    (han : ∀ j ≤ J, ∀ {s t : ℕ}, 0 < s → s ≤ t → t ≤ m →
      g j s / (s : ℚ) ≤ g j t / (t : ℚ))
    (gain : ∀ i < J, g (i+1) (d i) ≥ g i (d i) + ell i)
    (base : ∀ s ≤ m, 0 ≤ g 0 s) :
    (∑ i ∈ Finset.range J, ell i / (d i : ℚ)) ≤ g J m / (m : ℚ) := by
  have aux : ∀ j ≤ J, ∀ t ≤ m,
      (∀ i < j, d i ≤ t) →
      (∑ i ∈ Finset.range j, ell i / (d i : ℚ)) ≤ g j t / (t : ℚ) := by
    intro j
    induction j with
    | zero =>
      intro _ t ht _
      simpa using div_nonneg (base t ht) (Nat.cast_nonneg t)
    | succ j ih =>
      intro hj t ht hd
      have hjJ : j < J := by omega
      have hdt := hd j (by omega)
      have hdj := dpos j hjJ
      have hdq : 0 < (d j : ℚ) := by exact_mod_cast hdj
      have hind := ih (by omega) (d j) (dtop j hjJ)
        (fun i hi => dmono hi.le)
      have hgain : (g j (d j) + ell j) / (d j : ℚ) ≤
          g (j+1) (d j) / (d j : ℚ) :=
        div_le_div_of_nonneg_right (gain j hjJ) hdq.le
      have hh := han (j+1) hj hdj hdt ht
      calc
        _ = (∑ i ∈ Finset.range j, ell i / (d i : ℚ)) + ell j / (d j : ℚ) :=
          Finset.sum_range_succ _ j
        _ ≤ g j (d j) / (d j : ℚ) + ell j / (d j : ℚ) :=
          add_le_add_left hind _
        _ = (g j (d j) + ell j) / (d j : ℚ) := (add_div _ _ _).symm
        _ ≤ g (j+1) (d j) / (d j : ℚ) := hgain
        _ ≤ g (j+1) t / (t : ℚ) := hh
  exact aux J le_rfl m le_rfl dtop

#print axioms normalized_telescope
end IdealPadEntropyConverse
