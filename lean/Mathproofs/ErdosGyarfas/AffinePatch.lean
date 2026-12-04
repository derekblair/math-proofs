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

/-- The local obstruction before normalization, with three arbitrary nonzero
  coefficients and a translation. The graph still has to provide these
  forbidden triples; this result does not assume a graph automorphism. -/
theorem affine_deleted_at_least_two_p_sub_one
    {p : ℕ} (hp : p.Prime) (A B C : Finset (ZMod p))
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (a b c d : ZMod p) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (forbid : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, a * x + b * y + d ≠ c * z) :
    2 * p - 1 ≤ (p - A.card) + (p - B.card) + (p - C.card) := by
  letI : Fact p.Prime := ⟨hp⟩
  let f : ZMod p ↪ ZMod p := ⟨fun x => a * x, fun _ _ h => mul_left_cancel₀ ha0 h⟩
  let g : ZMod p ↪ ZMod p := ⟨fun y => b * y, fun _ _ h => mul_left_cancel₀ hb0 h⟩
  let k : ZMod p ↪ ZMod p := ⟨fun z => c * z - d, by
    intro z z' heq
    have heq' : c * z + -d = c * z' + -d := by
      simpa only [sub_eq_add_neg] using heq
    exact mul_left_cancel₀ hc0 (add_right_cancel heq')⟩
  have hn (S : Finset (ZMod p)) (e : ZMod p ↪ ZMod p) (hs : S.Nonempty) :
      (S.map e).Nonempty := by
    obtain ⟨s, hs⟩ := hs
    exact ⟨e s, Finset.mem_map.mpr ⟨s, hs, rfl⟩⟩
  have hd : Disjoint (A.map f + B.map g) (C.map k) := by
    refine Finset.disjoint_left.mpr ?_
    intro u huA huC
    obtain ⟨v, hv, w, hw, hvw⟩ := Finset.mem_add.mp huA
    obtain ⟨x, hx, hxf⟩ := Finset.mem_map.mp hv
    obtain ⟨y, hy, hyg⟩ := Finset.mem_map.mp hw
    obtain ⟨z, hz, hzk⟩ := Finset.mem_map.mp huC
    change a * x = v at hxf
    change b * y = w at hyg
    change c * z - d = u at hzk
    exact forbid x hx y hy z hz (calc
      a * x + b * y + d = v + w + d := by rw [hxf, hyg]
      _ = u + d := by rw [hvw]
      _ = c * z := (sub_eq_iff_eq_add.mp hzk).symm)
  simpa only [Finset.card_map] using
    deleted_at_least_two_p_sub_one hp (A.map f) (B.map g) (C.map k)
      (hn A f ha) (hn B g hb) (hn C k hc) hd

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

#print axioms EGAffinePatch.affine_deleted_at_least_two_p_sub_one
