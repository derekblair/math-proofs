import MathProofs.DyadicRank.StoredCutStock

/-! Expand the pointwise product once over tuples of strip indices.
Two independent shore sums replace the ordered endpoint products.
The common coordinate table is charged once for the rectangle. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
open scoped Classical
variable {I K V : Type} [CommRing K]

theorem factorPoint (s t : Finset V) (a : Rect V K) (u v : V → K) :
    (∑ j : Index a, (∑ x ∈ s, u x * first a x j) * ∑ y ∈ t, v y * second a y j) =
      ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y := by
  simp_rw [point_eq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun j _ => by ring

def crossCost (s t : Finset V) (c : V → ℕ) (p R : ℕ) :=
  ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(p*R) + (s.card+t.card)*(R^p*(p+3)) + 4*R^p + 1

theorem expand {s t : Finset V} {c : V → ℕ} {p R : ℕ} (a : Rect V (Scalar I K))
    (u v : V → Scalar I K) (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (hr : 1 ≤ R) (hl : a.length ≤ p) (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    Can ∅ (crossCost s t c p R) (∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y) := by
  obtain ⟨W,hW,he⟩ := bothStock a u v hu hv hl hw
  have hc := total univ (fun j : Index a =>
    (∑ x ∈ s, u x * first a x j) * ∑ y ∈ t, v y * second a y j) (fun j _ => he j)
  rw [card_univ,factorPoint] at hc
  have hj := (index_le a R (fun w h => (hw w h).1)).trans (Nat.pow_le_pow_right hr hl)
  refine (hc.release hW).raise ?_
  unfold crossCost
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1) _).trans_eq ?_
  ring

end DyadicRank.StoredCut
