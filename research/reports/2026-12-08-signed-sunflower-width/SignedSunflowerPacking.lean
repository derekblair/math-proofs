import Mathlib

open Finset BigOperators

namespace SignedSunflowerPacking

/-- A finite covering by at most m neighbourhoods, each of size at most b. -/
theorem cover_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (S : Finset ι) (N : ι → Finset α) (m b : ℕ)
    (hcover : U ⊆ S.biUnion N) (hm : S.card ≤ m)
    (hb : ∀ i ∈ S, (N i).card ≤ b) :
    U.card ≤ m * b := by
  calc
    U.card ≤ (S.biUnion N).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ S, (N i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, b := Finset.sum_le_sum hb
    _ = S.card * b := by simp
    _ ≤ m * b := Nat.mul_le_mul_right b hm

/-- Four classes with known individual cardinality bounds. -/
theorem four_class_bound (p q r s : ℕ)
    (hp : p ≤ 8) (hq : q ≤ 8) (hr : r ≤ 28) (hs : s ≤ 28) :
    p + q + r + s ≤ 72 := by omega

theorem near_width (D k : ℕ) (hD : 75 ≤ D) (hk : D - 2 ≤ k) :
    73 ≤ k := by omega

/-- Arithmetic of the padded signed-set recurrence with the improved (2,1) bound. -/
theorem fourth_budget_bound (p q r s t : ℕ)
    (hp : p ≤ 58) (hq : q ≤ 58) (hr : r ≤ 356)
    (hs : s ≤ 436) (ht : t ≤ 356) :
    p + q + r + s + t ≤ 1264 := by omega

theorem near_width_four (D k : ℕ) (hD : 1268 ≤ D) (hk : D - 3 ≤ k) :
    1265 ≤ k := by omega

#print axioms SignedSunflowerPacking.fourth_budget_bound
#print axioms SignedSunflowerPacking.near_width_four
#print axioms SignedSunflowerPacking.cover_bound
#print axioms SignedSunflowerPacking.four_class_bound
#print axioms SignedSunflowerPacking.near_width

end SignedSunflowerPacking
