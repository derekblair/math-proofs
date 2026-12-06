import StarEightGraph

open scoped BigOperators
open Finset
namespace CubeExtension
set_option maxHeartbeats 900000

theorem star_nine_upper_1372 (e t : Vertex 8 → Fin 8 → Bool) (es : Sym e) (ts : Sym t)
    (fr : ∀ i j, i < j → ∀ x, oddFace (face e x i j) = true)
    (w : Vertex 8 → Bool)
    (even : ∀ x i, oddFace (e x i, t x i, w x, w (flip x i)) = false)
    (free : ∀ x i, (e x i, t x i, w x, w (flip x i)) ≠ (true,true,true,true)) :
    starLeafPositive e + starLeafPositive t + anyHoleCount w ≤ 1372 := by
  have bv (a b c d : Bool) (h : oddFace (a,b,c,d) = false) :
      starInd a + starInd b = (if c=d then isign a else 0)+1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide
  have legal (x : Vertex 8) (i : Fin 8) (h : w x = true) (hh : w (flip x i) = true) :
      e x i = false := by
    have p := even x i
    have q := free x i
    rw [h, hh] at p q
    cases ex : e x i <;> cases tx : t x i <;> simp_all [oddFace]
  have point (x : Vertex 8) (i : Fin 8) :
      (if w x = w (flip x i) then isign (e x i) else 0) =
         starInd (e x i) + starInd (t x i) - 1 := by
    have h := bv _ _ _ _ (even x i)
    omega
  have hcard : (Fintype.card (Vertex 8):ℤ)=256 := by simp
  have link : anyLayerScore e w =
      2*(starLeafPositive e + starLeafPositive t + anyHoleCount w)-2048 := by
    unfold anyLayerScore
    simp_rw [point, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [star_count_directed e es, star_count_directed t ts]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hcard]
    ring
  have hf := general_layer_bound e es fr w 2 (by decide) legal
  rw [link, hcard] at hf
  norm_num at hf
  have hs := score_le_weights e w legal
  rw [link] at hs
  have he := weight_eq 0 e es w
  rw [zero_add] at he
  have h0 := side_upper e es fr 0 w
  have h1 := side_upper e es fr 1 w
  change 6*sideWeight 0 e w ≤ _ at h0
  change 6*sideWeight 1 e w ≤ _ at h1
  have ck := all_holes w
  omega

#print axioms star_nine_upper_1372
end CubeExtension
