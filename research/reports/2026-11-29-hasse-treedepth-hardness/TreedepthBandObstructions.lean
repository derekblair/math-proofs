import Mathlib

namespace TreedepthBandObstructions

/-- A single color/vertex flower in a surviving band has exactly its target
petal count when its nonstick component has no foreign labels. -/
theorem one_flower_size {p b chosen : ℕ} (hb : b < p)
    (hchosen : chosen < p) (hdvd : p ∣ p-b+chosen) :
    chosen = b := by
  obtain ⟨j,hj⟩ := hdvd
  have hpos : 0 < p-b+chosen := by omega
  have hless : p-b+chosen < 2*p := by omega
  have hjpos : 0 < j := by
    by_contra hn
    have hj0 : j=0 := by omega
    simp [hj0] at hj
    omega
  have hjone : j≤1 := by
    by_contra hn
    have h2 : 2≤j := by omega
    have hm := Nat.mul_le_mul_left p h2
    omega
  have h1 : j=1 := by omega
  simp [h1] at hj
  omega

/-- In the mixed edge band, write each stalk-containing component as
one p-block per flower plus its extra petals and foreign labels.
The prime exceeds the entire pool of extras. A surviving component
cannot contain any of the extras. -/
theorem no_extra_in_merged_component {p flowers petals foreign : ℕ}
    (one : flowers ≤ petals)
    (small : (petals-flowers)+foreign < p)
    (hdvd : p ∣ p*flowers + (petals-flowers)+foreign) :
    petals = flowers ∧ foreign=0 := by
  have h : (p*flowers + (petals-flowers)+foreign) % p = 0 :=
    Nat.mod_eq_zero_of_dvd hdvd
  have h0 : ((petals-flowers)+foreign) % p = 0 := by
    calc
      _ = (p*flowers+((petals-flowers)+foreign)) % p := by
        simp
      _ = 0 := by simpa [Nat.add_assoc] using h
  rw [Nat.mod_eq_of_lt small] at h0
  omega

/-- Every nonempty component consisting solely of foreign labels has
too few vertices to survive the prime divisibility test. -/
theorem small_component_cancels {p a : ℕ} (pos : 0 < a) (small : a < p) :
    ¬ p ∣ a := by
  intro hd
  have hh := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mod_eq_of_lt small] at hh
  omega

#print axioms one_flower_size
#print axioms no_extra_in_merged_component
#print axioms small_component_cancels
end TreedepthBandObstructions
