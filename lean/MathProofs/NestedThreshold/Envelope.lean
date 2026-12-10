/-!
# Arithmetic envelope of the nested threshold site frontier

These are the integer lemmas of PR #137's dossier
`research/dossiers/nested-threshold-site-frontier/`: `low`, `optimum`, `low_capped`,
`one_high_compare`, `lower`, `boundary_mix` and `parity_floor` from `AllParityEnvelope.lean`
(namespace `PhysicalAllParity`), and `occupancy` from `Frontier.lean` (namespace
`PhysicalFrontier`). Statements and proofs are unchanged; only the namespace differs. The
dossier files stay as they were, outside the `lean/` package.

Here `c` is the privacy threshold `C = (number of disclosed sites) + 1`, `f` the number of
site outages and `u` the site cap. With `B = 6c + 12f`,
`low c f u = max (2c + c % 2 + 4f) (max ⌈(B - u)/2⌉ (B - 3u))` (natural-number subtraction
and floor division), and `optimum c f u` is the claimed optimum: `3c + 1 + 4f` below
`c + 2f` sites and `min (3c + 4f) (low c f u)` from there on.
-/

namespace NestedThreshold

/-- The all-low capsule floor `M₀ = max (2c + c % 2 + 4f) (max ⌈(B - u)/2⌉ (B - 3u))`. -/
def low (c f u : Nat) : Nat :=
  max (2*c+c%2+4*f) (max ((6*c+12*f+1-u)/2) (6*c+12*f-3*u))

/-- The claimed minimum number of capsule positions on at most `u` sites. -/
def optimum (c f u : Nat) : Nat :=
  if u < c+2*f then 3*c+1+4*f else min (3*c+4*f) (low c f u)

theorem low_capped (c f u m : Nat)
    (s : 2*c+c%2+4*f ≤ m)
    (p : 6*c+12*f ≤ 2*m+u)
    (t : 6*c+12*f ≤ m+3*u) : low c f u ≤ m := by
  unfold low
  omega

theorem one_high_compare (c f u m : Nat)
    (ratio : 2*f ≤ c)
    (s : 5*c+8*f ≤ 2*m)
    (p : 4*c+7*f ≤ m+u) :
    min (3*c+4*f) (low c f u) ≤ m := by
  by_cases h : 3*c+4*f ≤ m
  · exact Nat.le_trans (Nat.min_le_left _ _) h
  · have hlow : low c f u ≤ m := by
      apply low_capped
      · omega
      · by_cases hu : u ≤ 2*c+2*f <;> omega
      · omega
    exact Nat.le_trans (Nat.min_le_right _ _) hlow

/-- The five per-`h` bounds (`h` high domains) imply the claimed optimum. -/
theorem lower (c f u m h : Nat) (one : 1 ≤ c) (ratio : 2*f ≤ c)
    (h4 : h ≤ 4)
    (h0 : h = 0 → c+2*f ≤ u ∧ 2*c+c%2+4*f ≤ m ∧ 6*c+12*f ≤ 2*m+u ∧
      6*c+12*f ≤ m+3*u)
    (h1 : h = 1 → c+2*f ≤ u ∧ 5*c+8*f ≤ 2*m ∧ 4*c+7*f ≤ m+u)
    (h2 : h = 2 → c+2*f ≤ u ∧ 3*c+4*f ≤ m)
    (h3 : h = 3 → c+f ≤ u ∧ 3*c+1+4*f ≤ m)
    (h4' : h = 4 → c+f ≤ u ∧ 4*c+4*f ≤ m) :
    c+f ≤ u ∧ optimum c f u ≤ m := by
  have hs : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hs with hh | hh | hh | hh | hh
  · obtain ⟨a,b,d,e⟩ := h0 hh
    have hl := low_capped c f u m b d e
    exact ⟨by omega, by simpa [optimum, Nat.not_lt_of_ge a] using (Nat.le_trans (Nat.min_le_right (3*c+4*f) (low c f u)) hl)⟩
  · obtain ⟨a,b,d⟩ := h1 hh
    exact ⟨by omega, by simpa [optimum, Nat.not_lt_of_ge a] using (one_high_compare c f u m ratio b d)⟩
  · obtain ⟨a,b⟩ := h2 hh
    exact ⟨by omega, by simpa [optimum, Nat.not_lt_of_ge a] using (Nat.le_trans (Nat.min_le_left (3*c+4*f) (low c f u)) b)⟩
  · obtain ⟨a,b⟩ := h3 hh
    refine ⟨a, ?_⟩
    unfold optimum
    split
    · exact b
    · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · obtain ⟨a,b⟩ := h4' hh
    refine ⟨a, ?_⟩
    unfold optimum
    split
    · omega
    · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)

/-- The rounding identity used by the one-triple repair. -/
theorem boundary_mix (c f u m : Nat)
    (small : u < 2*c+c%2+4*f)
    (pair : m = (6*c+12*f+1-u)/2)
    (triple : 6*c+12*f ≤ m+3*u)
    (over : 12*c+24*f < 5*m) :
    6*c+12*f+1 = 2*m+u ∧ 5*m ≤ 12*c+24*f+3 := by
  omega

/-- Equal pair floors force equality of all four thresholds when their
sum is 2c, which is impossible if c is odd. -/
theorem parity_floor (c k0 k1 k2 k3 : Nat)
    (e01 : c ≤ k0+k1) (e02 : c ≤ k0+k2) (e03 : c ≤ k0+k3)
    (e12 : c ≤ k1+k2) (e13 : c ≤ k1+k3) (e23 : c ≤ k2+k3) :
    2*c+c%2 ≤ k0+k1+k2+k3 := by omega

/-- Occupancy: a site holding `s` positions contributes `s(s-1)/2` pair incidences. -/
theorem occupancy (s : Nat) (one : 1 ≤ s) (four : s ≤ 4) :
    s ≤ s*(s-1)/2+1 ∧ 2*s ≤ s*(s-1)/2+3 ∧
      3*s ≤ s*(s-1)/2+6 := by
  have hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl | rfl | rfl <;> decide

end NestedThreshold
