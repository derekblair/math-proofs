namespace AgrawalIV1
open Real

/-- Lower deviance from three terms in the upper count half. -/
theorem poissonDev_atanh_right {y m : ℝ} (hm : 0 < m) (hmy : m ≤ y) :
    let S := y+m
    let q := (y-m)/S
    S*((1+q)*atanh3 q-q) ≤ poissonDev y m := by
  dsimp only
  let S := y+m
  let q := (y-m)/S
  have hy := hm.trans_le hmy
  have hS : 0 < S := by dsimp [S]; positivity
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.2 hmy) hS.le
  have hq1 : q < 1 := (div_lt_one hS).2 (by dsimp [S]; linarith)
  have hB : S*q=y-m := by dsimp [q]; field_simp [hS.ne']
  have hA : S*(1+q)=2*y := by dsimp [S] at *; linarith only [hB,show (y+m)*(1+q)=(y+m)+(y+m)*q by ring]
  have hC : S*(1-q)=2*m := by dsimp [S] at *; linarith only [hB,show (y+m)*(1-q)=(y+m)-(y+m)*q by ring]
  have hP : 0 < 1+q := by linarith
  have hQ : 0 < 1-q := by linarith
  have hR : (1+q)/(1-q)=y/m := by
    apply (div_eq_div_iff hQ.ne' hm.ne').2
    have h1 : S*((1+q)*m)=2*y*m := by rw [←mul_assoc,hA]
    have h2 : S*(y*(1-q))=2*y*m := by rw [mul_left_comm,hC]; ring
    exact mul_left_cancel₀ hS.ne' (h1.trans h2.symm)
  have hL : log (y/m)=log (1+q)-log (1-q) := by
    rw [←hR,log_div hP.ne' hQ.ne']
  have H := mul_le_mul_of_nonneg_left (atanh3_bounds hq hq1).1 (by positivity : 0 ≤ 1+q)
  have HH := mul_le_mul_of_nonneg_left (sub_le_sub_right H q) hS.le
  change S*((1+q)*atanh3 q-q) ≤ _
  refine HH.trans_eq ?_
  unfold poissonDev
  rw [mul_sub,←mul_assoc,hA,hB,hL]
  ring

/-- Below the mean, the upper atanh error is multiplied by 1-q.
It cancels the potentially singular factor in the denominator. -/
theorem poissonDev_atanh_left {y m : ℝ} (hy : 0 < y) (hym : y ≤ m) :
    let S := y+m
    let q := (m-y)/S
    S*(q-(1-q)*atanh3 q-q^7/(7*(1+q))) ≤ poissonDev y m := by
  dsimp only
  let S := y+m
  let q := (m-y)/S
  have hm := hy.trans_le hym
  have hS : 0 < S := by dsimp [S]; positivity
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.2 hym) hS.le
  have hq1 : q < 1 := (div_lt_one hS).2 (by dsimp [S]; linarith)
  have hB : S*q=m-y := by dsimp [q]; field_simp [hS.ne']
  have hA : S*(1-q)=2*y := by dsimp [S] at *; linarith only [hB,show (y+m)*(1-q)=(y+m)-(y+m)*q by ring]
  have hC : S*(1+q)=2*m := by dsimp [S] at *; linarith only [hB,show (y+m)*(1+q)=(y+m)+(y+m)*q by ring]
  have hP : 0 < 1+q := by linarith
  have hQ : 0 < 1-q := by linarith
  have hR : (1-q)/(1+q)=y/m := by
    apply (div_eq_div_iff hP.ne' hm.ne').2
    have h1 : S*((1-q)*m)=2*y*m := by rw [←mul_assoc,hA]
    have h2 : S*(y*(1+q))=2*y*m := by rw [mul_left_comm,hC]; ring
    exact mul_left_cancel₀ hS.ne' (h1.trans h2.symm)
  have hL : log (y/m)=log (1-q)-log (1+q) := by
    rw [←hR,log_div hQ.ne' hP.ne']
  have hF : (1-q)*(q^7/(7*(1-q^2)))=q^7/(7*(1+q)) := by
    rw [show 1-q^2=(1-q)*(1+q) by ring]
    field_simp [hP.ne',hQ.ne']
  have H := mul_le_mul_of_nonneg_left (atanh3_bounds hq hq1).2 hQ.le
  rw [mul_add,hF] at H
  have HH := mul_le_mul_of_nonneg_left (sub_le_sub_left H q) hS.le
  change S*(q-(1-q)*atanh3 q-q^7/(7*(1+q))) ≤ _
  refine (le_of_eq (by ring :
    S*(q-(1-q)*atanh3 q-q^7/(7*(1+q)))=
    S*(q-((1-q)*atanh3 q+q^7/(7*(1+q)))))).trans (HH.trans_eq ?_)
  unfold poissonDev
  rw [mul_sub,hB,←mul_assoc,hA,hL]
  ring

#print axioms poissonDev_atanh_right
#print axioms poissonDev_atanh_left
end AgrawalIV1
