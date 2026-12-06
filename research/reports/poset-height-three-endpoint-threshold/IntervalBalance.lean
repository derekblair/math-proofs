import IntervalCanonicalThreshold
import PosetTwinBalance

namespace IntervalBalance

open IntervalEndpointSeparator IntervalCanonicalThreshold PosetTwinBalance

variable {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]

/-- Canonical coordinates without any requirement that equal interval
types belong to the same label. -/
structure Coordinates (P : Type*) [LT P] extends Representation P where
  magnitude : ℕ
  left_pos : ∀ x, 1 ≤ left x
  right_top : ∀ x, right x ≤ magnitude
  left_surj : ∀ i, 1 ≤ i → i ≤ magnitude → ∃ x, left x = i
  right_surj : ∀ i, 1 ≤ i → i ≤ magnitude → ∃ x, right x = i

noncomputable def middleLabels (D : Coordinates P) : Finset P :=
  Finset.univ.filter (fun x => 1 < D.left x ∧ D.right x < D.magnitude)

theorem height_three_balance (D : Coordinates P)
    (h3 : ∃ u x v : P, u < x ∧ x < v)
    (h4 : ¬∃ u x y v : P, u < x ∧ x < y ∧ y < v)
    (hsize : 2*((2*(middleLabels D).card+1)/3)+4 ≤ D.magnitude) :
    ∃ x y : P, x ≠ y ∧ ¬x < y ∧ ¬y < x ∧
      (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2 := by
  classical
  by_cases H : ∀ x y, D.left x = D.left y → D.right x = D.right y → x = y
  · let C : Canonical P := ⟨D.toRepresentation, D.magnitude, D.left_pos,
      D.right_top, D.left_surj, D.right_surj, fun {x y} => H x y⟩
    exact improved_balance_height_three C h3 h4 hsize
  · push Not at H
    obtain ⟨x,y,hl,hr,hn⟩ := H
    have hxy : ¬ x < y := by
      intro h
      have hh := D.toRepresentation.lt_iff.1 h
      have hv := D.valid x
      omega
    have hyx : ¬ y < x := by
      intro h
      have hh := D.toRepresentation.lt_iff.1 h
      have hv := D.valid y
      omega
    refine ⟨x,y,hn,hxy,hyx,?_⟩
    rw [coordinate_twins D.toRepresentation hn.symm hl.symm hr.symm]
    norm_num

#print axioms height_three_balance
end IntervalBalance
