
namespace AgrawalIV1
open Real

/-- A uniform lower bound on curvature controls both sides of each chord.
The two endpoint values need not have any particular sign. -/
theorem curvature_chord_bound {l u x C B : ℝ} {f : ℝ → ℝ}
    (hlu : l<u) (hxL : l≤x) (hxU : x≤u) (hC : 0≤C)
    (hconv : ConvexOn ℝ (Set.Icc l u) (fun y => f y+C*y^2/2))
    (hfl : f l≤B) (hfu : f u≤B) :
    f x ≤ B+C*(u-l)^2/8 := by
  let a : ℝ := (u-x)/(u-l)
  let b : ℝ := (x-l)/(u-l)
  have hd : 0<u-l := sub_pos.2 hlu
  have ha : 0≤a := div_nonneg (sub_nonneg.2 hxU) hd.le
  have hb : 0≤b := div_nonneg (sub_nonneg.2 hxL) hd.le
  have hs : a+b=1 := by dsimp [a,b]; field_simp [hd.ne']; ring
  have hx : a*l+b*u=x := by dsimp [a,b]; field_simp [hd.ne']; ring
  have hm := hconv.2 (Set.left_mem_Icc.mpr hlu.le) (Set.right_mem_Icc.mpr hlu.le) ha hb hs
  simp only [smul_eq_mul,hx] at hm
  have hB : a*f l+b*f u≤B := by
    have := add_le_add (mul_le_mul_of_nonneg_left hfl ha) (mul_le_mul_of_nonneg_left hfu hb)
    rwa [←add_mul,hs,one_mul] at this
  have hv : a*l^2+b*u^2-x^2=(x-l)*(u-x) := by
    dsimp [a,b]
    field_simp [hd.ne']
    ring
  have hk : (x-l)*(u-x)≤(u-l)^2/4 := by nlinarith [sq_nonneg (2*x-l-u)]
  have hfin := mul_le_mul_of_nonneg_left (hv.symm ▸ hk) (show 0≤C/2 by positivity)
  linarith

#print axioms curvature_chord_bound

end AgrawalIV1
