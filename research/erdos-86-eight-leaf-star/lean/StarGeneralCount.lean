import StarGeneral

open scoped BigOperators
open Finset
namespace CubeExtension
variable {d : ℕ}
set_option maxHeartbeats 900000

def starInd (b : Bool) : ℤ := if b then 1 else 0

def starLeafPositive (e : Vertex d → Fin d → Bool) : ℤ :=
  ∑ i, ∑ x, if x i = false then starInd (e x i) else 0

theorem star_count_directed (e : Vertex d → Fin d → Bool) (es : Sym e) :
    (∑ x, ∑ i, starInd (e x i)) = 2 * starLeafPositive e := by
  rw [Finset.sum_comm]
  unfold starLeafPositive
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have sw :
      (∑ x : Vertex d, if x i = true then starInd (e x i) else 0)
      = ∑ x : Vertex d, if x i = false then starInd (e x i) else 0 := by
    rw [← (flipEquiv i).sum_comp (fun x => if x i = true then starInd (e x i) else 0)]
    apply Finset.sum_congr rfl
    intro x _
    change (if flip x i i = true then starInd (e (flip x i) i) else 0) = _
    rw [← es x i]
    cases h : x i <;> simp [flip, h]
  have sp (x : Vertex d) :
      starInd (e x i) = (if x i = false then starInd (e x i) else 0) +
        (if x i = true then starInd (e x i) else 0) := by cases h : x i <;> simp [h]
  calc
    _ = ∑ x : Vertex d, ((if x i = false then starInd (e x i) else 0) +
        (if x i = true then starInd (e x i) else 0)) := Finset.sum_congr rfl (fun x _ => sp x)
    _ = _ := by rw [Finset.sum_add_distrib, sw, two_mul]

theorem general_layer_bound_count (e t : Vertex d → Fin d → Bool) (es : Sym e) (ts : Sym t)
    (fr : ∀ i j, i < j → ∀ x, oddFace (face e x i j) = true)
    (w : Vertex d → Bool) (r : ℤ) (r0 : 0 ≤ r)
    (even : ∀ x i, oddFace (e x i, t x i, w x, w (flip x i)) = false)
    (free : ∀ x i, (e x i, t x i, w x, w (flip x i)) ≠ (true,true,true,true)) :
    (2*r+1) * (2*(starLeafPositive e + starLeafPositive t + anyHoleCount w) -
          (d:ℤ)*(Fintype.card (Vertex d):ℤ)) ≤
      ((d:ℤ)+r*(r+1))*(Fintype.card (Vertex d):ℤ) +
      (2*(2*r+1)-((d:ℤ)+r*(r+1)))*anyHoleCount w := by
  have bv (a b c d : Bool) (h : oddFace (a,b,c,d) = false) :
      starInd a + starInd b = (if c=d then isign a else 0)+1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide
  have legal (x : Vertex d) (i : Fin d) (h : w x = true) (hh : w (flip x i) = true) :
      e x i = false := by
    have p := even x i
    have q := free x i
    rw [h, hh] at p q
    cases ex : e x i <;> cases tx : t x i <;> simp_all [oddFace]
  have point (x : Vertex d) (i : Fin d) :
      (if w x = w (flip x i) then isign (e x i) else 0) =
         starInd (e x i) + starInd (t x i) - 1 := by
    have h := bv _ _ _ _ (even x i)
    omega
  have link : anyLayerScore e w = 2*(starLeafPositive e + starLeafPositive t + anyHoleCount w) -
      (d:ℤ)*(Fintype.card (Vertex d):ℤ) := by
    unfold anyLayerScore
    simp_rw [point, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [star_count_directed e es, star_count_directed t ts]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [← link]
  exact general_layer_bound e es fr w r r0 legal

#print axioms general_layer_bound_count
end CubeExtension
