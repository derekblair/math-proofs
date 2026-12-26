import Std

/-- Integer-count core of the conditional two-competitor obstruction.
    Q is the joint success count, P the conditioning count, E the total.
    U and V bound the two conditional failure counts. -/
theorem conditional_two_competitors (E P Q U V s : Nat)
    (hp : 2 * E < 3 * P) (hu : 3 * U < E) (hv : 3 * V < E)
    (hxyz : (P - U) * (P - V) ≤ P * Q)
    (hslide : s * Q + P ≤ E) : s < 2 := by
  have ha : P < 2 * (P - U) := by omega
  have hb : P < 2 * (P - V) := by omega
  have pp : 0 < P := by omega
  have step₁ := Nat.mul_lt_mul_of_pos_right ha pp
  have step₂ := Nat.mul_lt_mul_of_pos_left hb (show 0 < 2 * (P - U) by omega)
  have hprod : P * P < (2 * (P - U)) * (2 * (P - V)) := Nat.lt_trans step₁ step₂
  have hfactor : (2 * (P - U)) * (2 * (P - V)) = 4 * ((P - U) * (P - V)) := by
    calc
      _ = (2 * 2) * ((P - U) * (P - V)) := by ac_rfl
      _ = _ := rfl
  rw [hfactor] at hprod
  have hscale := Nat.mul_le_mul_left 4 hxyz
  have hlast : 4 * (P * Q) = P * (4 * Q) := by ac_rfl
  have hstrict := Nat.lt_of_lt_of_le hprod hscale
  rw [hlast] at hstrict
  have hq : P < 4 * Q := Nat.lt_of_mul_lt_mul_left hstrict
  by_cases hs : 2 ≤ s
  · have htwo : 2 * Q ≤ s * Q := Nat.mul_le_mul_right Q hs
    omega
  · omega

/-- With a single frontier competitor, no incomparable terminal slot survives. -/
theorem conditional_one_competitor (E P Q U s : Nat)
    (hp : 2 * E < 3 * P) (hu : 3 * U < E)
    (hone : P - U ≤ Q) (hslide : s * Q + P ≤ E) : s = 0 := by
  cases s with
  | zero => rfl
  | succ s =>
    have hh : 1 * Q ≤ (s + 1) * Q := Nat.mul_le_mul_right Q (by omega)
    omega

#print axioms conditional_two_competitors
#print axioms conditional_one_competitor
