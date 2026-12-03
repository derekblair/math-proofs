import Mathlib

open scoped Pointwise

namespace EGAffinePatch

/-- Normalized three-list obstruction for a complete affine patch.
The ambient graph only supplies the literal cycles corresponding to this
disjointness hypothesis. -/
theorem deleted_at_least_two_p_sub_one
    {p : ℕ} (hp : p.Prime) (A B C : Finset (ZMod p))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (h : Disjoint (A + B) C) :
    2 * p - 1 ≤ (p - A.card) + (p - B.card) + (p - C.card) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hall (S : Finset (ZMod p)) : S.card ≤ p := by
    simpa [ZMod.card] using (Finset.card_le_univ S)
  have hsum : (A + B).card + C.card ≤ p := by
    simpa [Finset.card_union_of_disjoint h] using hall ((A + B) ∪ C)
  have hAc := hall A
  have hBc := hall B
  have hCc := hall C
  have hpos := Finset.card_pos.mpr hc
  have hab := ZMod.cauchy_davenport hp ha hb
  rcases le_total p (A.card + B.card - 1) with hbig | hsmall
  · rw [min_eq_left hbig] at hab
    omega
  · rw [min_eq_right hsmall] at hab
    omega

/-- Apply the normalized result to the seven-sheet occurrence. -/
theorem seven_sheet_thirteen
    (A B C : Finset (ZMod 7))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (h : Disjoint (A + B) C) :
    13 ≤ (7 - A.card) + (7 - B.card) + (7 - C.card) := by
  simpa using
    deleted_at_least_two_p_sub_one (p := 7) (by decide) A B C ha hb hc h

end EGAffinePatch

#print axioms EGAffinePatch.deleted_at_least_two_p_sub_one
#print axioms EGAffinePatch.seven_sheet_thirteen
