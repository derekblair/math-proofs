import Mathlib
set_option linter.deprecated false

namespace AnchorGapInterleavings
open Finset

/-- A two-word order-preserving shuffle in a gap is coded by the subset
of labeled output positions allotted to the first word. -/
theorem one_gap_masks (m n : ℕ) :
    Nat.card {s : Finset (Fin (m+n)) // s.card = m} = (m+n).choose m := by
  classical
  let P := (univ : Finset (Fin (m+n))).powersetCard m
  have he : {s : Finset (Fin (m+n)) // s.card = m} ≃ (↑P : Set (Finset (Fin (m+n)))) :=
    Equiv.subtypeEquivRight (fun s => by simp [P])
  rw [Nat.card_congr he, Nat.card_eq_fintype_card]
  simp [P]

/-- Exact discrete completion weighting preserves both sides of the
balance interval; fibers may have weight zero. -/
theorem weighted_fibers {I : Type*} (F : Finset I)
    (N D weight : I → ℕ)
    (h : ∀ i ∈ F, D i ≤ 3 * N i ∧ 3 * N i ≤ 2 * D i) :
    (∑ i ∈ F, weight i * D i) ≤ 3 * (∑ i ∈ F, weight i * N i) ∧
      3 * (∑ i ∈ F, weight i * N i) ≤ 2 * (∑ i ∈ F, weight i * D i) := by
  simp only [mul_sum]
  constructor
  · apply sum_le_sum
    intro i hi
    simpa only [mul_left_comm] using Nat.mul_le_mul_left (weight i) (h i hi).1
  · apply sum_le_sum
    intro i hi
    simpa only [mul_left_comm] using Nat.mul_le_mul_left (weight i) (h i hi).2

#print axioms one_gap_masks
#print axioms weighted_fibers

open Relation

/-- A path excursion outside the retained induced set can only exit and
reenter through named anchors. The reduced graph retains ordinary within-set
generators and the full reachability relation between retained anchors. -/
def reduced {V : Type*} (E : V → V → Prop) (keep anchor : V → Prop) (x y : V) : Prop :=
  keep x ∧ keep y ∧ (E x y ∨ (anchor x ∧ anchor y ∧ ReflTransGen E x y))

theorem assemble_reach {V : Type*} {E : V → V → Prop} {keep anchor : V → Prop}
    (exit : ∀ {x y}, E x y → keep x → ¬ keep y → anchor x)
    (enter : ∀ {x y}, E x y → ¬ keep x → keep y → anchor y)
    {x y : V} (hx : keep x) (hy : keep y) :
    ReflTransGen (reduced E keep anchor) x y ↔ ReflTransGen E x y := by
  classical
  constructor
  · intro p
    clear hy
    induction p with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e.2.2 with g | ⟨_,_,h⟩
      · exact ih.tail g
      · exact ih.trans h
  · intro p
    have step : ∀ {y}, ReflTransGen E x y →
        (if keep y then ReflTransGen (reduced E keep anchor) x y else
          ∃ a, keep a ∧ anchor a ∧ ReflTransGen (reduced E keep anchor) x a ∧ ReflTransGen E a y) := by
      intro y h
      induction h with
      | refl => exact if_pos hx ▸ (ReflTransGen.refl (a := x))
      | @tail u v _ e ih =>
        by_cases hu : keep u <;> by_cases hv : keep v
        · rw [if_pos hu] at ih
          rw [if_pos hv]
          exact ih.tail ⟨hu,hv,Or.inl e⟩
        · rw [if_pos hu] at ih
          rw [if_neg hv]
          exact ⟨u,hu,exit e hu hv,ih,.single e⟩
        · rw [if_neg hu] at ih
          rw [if_pos hv]
          obtain ⟨a,ha,ha',hpath,hopen⟩ := ih
          exact hpath.tail ⟨ha,hv,Or.inr ⟨ha',enter e hu hv,hopen.tail e⟩⟩
        · rw [if_neg hu] at ih
          rw [if_neg hv]
          obtain ⟨a,ha,ha',hpath,hopen⟩ := ih
          exact ⟨a,ha,ha',hpath,hopen.tail e⟩
    simpa [hy] using step p

#print axioms assemble_reach
end AnchorGapInterleavings
