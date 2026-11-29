import Mathlib
namespace FranklTwoPlanes

def r (x : ℚ) : ℚ := x^2*(1-x)
def f (x : ℚ) : ℚ := (r x)^2

theorem factorCap (x : ℚ) (hx : 0 ≤ x) : r x ≤ 4/27 := by
  have h : 0 ≤ (x-2/3)^2*(x+1/3) := by positivity
  have eq : 4/27-r x = (x-2/3)^2*(x+1/3) := by unfold r; ring
  linarith

theorem factorMono (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2/3) :
    r x ≤ r y := by
  have hA : 0 ≤ x+y := by linarith
  have hB : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hC : 0 ≤ 2*x+y := by linarith
  have hD : 0 ≤ (2-3*y)*(x+y) := mul_nonneg (by linarith) hA
  have hE : 0 ≤ (y-x)*(2*x+y) := mul_nonneg hB hC
  have hc : 0 ≤ x+y-x^2-x*y-y^2 := by nlinarith only [hD,hE]
  have hd := mul_nonneg hB hc
  have he : r y-r x = (y-x)*(x+y-x^2-x*y-y^2) := by unfold r; ring
  linarith

theorem fMono (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2/3) :
    f x ≤ f y := by
  have h0 : 0 ≤ r x := by unfold r; exact mul_nonneg (sq_nonneg x) (by linarith)
  unfold f
  exact pow_le_pow_left₀ h0 (factorMono x y hx hxy hy) 2

theorem complementary (x : ℚ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    f x + f (1-x) ≤ 1/32 := by
  let w := x*(1-x)
  have hw0 : 0 ≤ w := mul_nonneg hx (by linarith)
  have hw : w ≤ 1/4 := by dsimp [w]; nlinarith only [sq_nonneg (x-1/2)]
  have hq : 0 ≤ (1/4-w)*(2*w*(1/4-w)+1/8) := by positivity
  have he : 1/32-(f x+f (1-x)) = (1/4-w)*(2*w*(1/4-w)+1/8) := by
    dsimp [w,f,r]; ring
  linarith

theorem twoCap (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) :
    f x+f y ≤ 1/32 := by
  have big (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (hbig : 2/3 < a) :
      f a+f b ≤ 1/32 := by
    have hfa : f a ≤ (4/27)^2 := by
      unfold f
      exact pow_le_pow_left₀ (by unfold r; exact mul_nonneg (sq_nonneg _) (by linarith)) (factorCap a ha) 2
    have hfb := fMono b (1/3) hb (by linarith) (by norm_num)
    norm_num [f,r] at hfb
    norm_num at hfa
    have hfbb : f b ≤ 4/729 := hfb
    linarith only [hfa,hfbb]
  by_cases hxa : x ≤ 2/3
  · by_cases hya : y ≤ 2/3
    · by_cases hxb : 1/3 ≤ x
      · have H := complementary x hx (by linarith)
        have Y := fMono y (1-x) hy (by linarith) (by linarith)
        linarith
      · have H := complementary (1/3) (by norm_num) (by norm_num)
        have X := fMono x (1/3) hx (by linarith) (by norm_num)
        have Y := fMono y (2/3) hy hya le_rfl
        have eq : (1:ℚ)-1/3=2/3 := by norm_num
        rw [eq] at H
        linarith
    · simpa [add_comm] using big y x hy hx (by linarith) (lt_of_not_ge hya)
  · exact big x y hx hy hxy (lt_of_not_ge hxa)

theorem oneLipschitz (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    f y ≤ f x+(y-x) := by
  have hy0 : 0 ≤ y := by linarith
  have hq : x+y-x^2-x*y-y^2 ≤ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy0]
  have hgap : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hu : r y-r x ≤ 2*(y-x) := by
    have heq : r y-r x = (x+y-x^2-x*y-y^2)*(y-x) := by unfold r; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hq hgap
  have hs : 0 ≤ r x+r y := by
    unfold r
    exact add_nonneg (mul_nonneg (sq_nonneg x) (by linarith))
      (mul_nonneg (sq_nonneg y) (by linarith))
  have hsU : r x+r y ≤ 8/27 := by linarith [factorCap x hx,factorCap y hy0]
  have h1 := mul_le_mul_of_nonneg_right hu hs
  have h2 := mul_le_mul_of_nonneg_left hsU (show 0 ≤ 2*(y-x) by positivity)
  have hE : f y-f x=(r y-r x)*(r x+r y) := by unfold f; ring
  linarith only [h1,h2,hE,hgap]

theorem shift (x h : ℚ) (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hh : 0 ≤ h) (hh2 : h ≤ 1/2) :
    x^4*(1-x+h)^2 ≤ f x+h := by
  have h3 : x^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hx h1 3
  have h4 : x^4 ≤ 1 := by
    simpa using pow_le_pow_left₀ hx h1 4
  have hQ : 0 ≤ x*(1-x) := mul_nonneg hx (by linarith)
  have hQ4 : x*(1-x) ≤ 1/4 := by
    nlinarith only [sq_nonneg (x-1/2)]
  have hU : x^4*(1-x) ≤ 1/4 := by
    calc
      x^4*(1-x) = x^3*(x*(1-x)) := by ring
      _ ≤ 1*(x*(1-x)) := mul_le_mul_of_nonneg_right h3 hQ
      _ ≤ 1/4 := by simpa using hQ4
  have ha := mul_le_mul_of_nonneg_left hU (show 0 ≤ 2*h by positivity)
  have hb := mul_le_mul_of_nonneg_right h4 (sq_nonneg h)
  have hc := mul_le_mul_of_nonneg_right hh2 hh
  have he : x^4*(1-x+h)^2-f x = 2*h*(x^4*(1-x))+x^4*h^2 := by
    unfold f r
    ring
  linarith only [ha,hb,hc,he]

theorem margin81 :
    let n : ℚ := 100000
    (16/27)*(27/1000-(1027/1000)/n)*(1-12/n-192/n^2) > 1/64+65/(3*n) := by norm_num
theorem margin80 :
    let n : ℚ := 200000
    (16/27)*(2/75-(77/75)/n)*(1-12/n-192/n^2) > 1/64+65/(3*n) := by norm_num

end FranklTwoPlanes
#print axioms FranklTwoPlanes.twoCap
#print axioms FranklTwoPlanes.margin81
#print axioms FranklTwoPlanes.margin80

#print axioms FranklTwoPlanes.oneLipschitz
#print axioms FranklTwoPlanes.shift
