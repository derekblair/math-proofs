import CubeNorm

open scoped BigOperators
open Finset
namespace CubeExtension
variable {d : ℕ}
set_option maxHeartbeats 900000

def anyHoleCount (w : Vertex d → Bool) : ℤ :=
  ∑ x, if w x then 1 else 0

def anyRetain (w : Vertex d → Bool) (x : Vertex d) : ℤ :=
  if w x then 0 else 1

def anyLayerScore (e : Vertex d → Fin d → Bool) (w : Vertex d → Bool) : ℤ :=
  (∑ x, ∑ i, if w x = w (flip x i) then isign (e x i) else 0) + 2 * anyHoleCount w

theorem general_layer_bound (e : Vertex d → Fin d → Bool) (sym : Sym e)
    (fr : ∀ i j, i < j → ∀ x, oddFace (face e x i j) = true)
    (w : Vertex d → Bool) (r : ℤ) (r0 : 0 ≤ r)
    (legal : ∀ x i, w x = true → w (flip x i) = true → e x i = false) :
    (2*r+1) * anyLayerScore e w ≤
      ((d:ℤ)+r*(r+1))*(Fintype.card (Vertex d):ℤ) +
      (2*(2*r+1)-((d:ℤ)+r*(r+1)))*anyHoleCount w := by
  let live := (univ : Finset (Vertex d)).filter (fun x => w x = false)
  let f := anyRetain w
  let t := ffOp e f
  have comp : (live.card : ℤ) + anyHoleCount w = (Fintype.card (Vertex d):ℤ) := by
    calc
      _ = (∑ x : Vertex d, ((if w x = false then (1:ℤ) else 0) + (if w x then 1 else 0))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [live, anyHoleCount]
      _ = _ := by
        have hh (x : Vertex d) : (if w x = false then (1:ℤ) else 0) + (if w x then 1 else 0) = 1 := by
          cases w x <;> decide
        simp_rw [hh, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
  have fcard : (∑ x, f x ^ 2) = (live.card : ℤ) := by
    have hh (x : Vertex d) : f x ^ 2 = if w x = false then (1:ℤ) else 0 := by
      cases h : w x <;> norm_num [f, anyRetain, h]
    simp_rw [hh]
    rw [← Finset.sum_filter]
    simp [live]
  have moment : (∑ x ∈ live, t x ^ 2) ≤ (d:ℤ) * (live.card : ℤ) := by
    calc
      _ ≤ ∑ x, t x ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ live) (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        change (∑ x, ffOp e f x ^ 2) = _
        rw [ff_moment e sym fr, fcard]
  have q (x : Vertex d) : (2*r+1)*t x ≤ t x ^ 2 + r*(r+1) := by
    by_cases h : t x ≤ r
    · have a : 0 ≤ r-t x := by omega
      have b : 0 ≤ r+1-t x := by omega
      nlinarith [mul_nonneg a b]
    · have a : 0 ≤ t x-r := by omega
      have b : 0 ≤ t x-(r+1) := by omega
      nlinarith [mul_nonneg a b]
  have L : (2*r+1)*(∑ x ∈ live, t x) ≤ ((d:ℤ)+r*(r+1))*(live.card : ℤ) := by
    have hh := Finset.sum_le_sum (s := live) (fun x _ => q x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hh
    calc
      _ ≤ (∑ x ∈ live, t x ^ 2) + (live.card:ℤ)*(r*(r+1)) := hh
      _ ≤ (d:ℤ)*(live.card:ℤ) + (live.card:ℤ)*(r*(r+1)) := add_le_add_left moment _
      _ = _ := by ring
  have cut :
      (∑ x, ∑ i, if w x = w (flip x i) then isign (e x i) else 0)
        ≤ ∑ x ∈ live, t x := by
    change _ ≤ ∑ x ∈ univ.filter (fun x => w x = false), t x
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    cases hx : w x
    · simp only [hx, true_iff, if_true]
      change _ ≤ ∑ i, isign (e x i) * f (flip x i)
      apply Finset.sum_le_sum
      intro i _
      cases hy : w (flip x i) <;> simp [f, anyRetain, hx, hy]
    · simp only [hx, Bool.true_eq_false, if_false]
      apply Finset.sum_nonpos
      intro i _
      cases hy : w (flip x i)
      · simp [hx, hy]
      · simp [hx, hy, legal x i hx hy, isign]
  have K := mul_le_mul_of_nonneg_left cut (show 0 ≤ 2*r+1 by omega)
  unfold anyLayerScore
  rw [← comp]
  calc
    _ ≤ (2*r+1)*(∑ x ∈ live, t x) + (2*r+1)*(2*anyHoleCount w) := by
      rw [mul_add]
      exact add_le_add_left K _
    _ ≤ ((d:ℤ)+r*(r+1))*(live.card:ℤ) + (2*r+1)*(2*anyHoleCount w) :=
      add_le_add_left L _
    _ = _ := by ring

#print axioms general_layer_bound
end CubeExtension

