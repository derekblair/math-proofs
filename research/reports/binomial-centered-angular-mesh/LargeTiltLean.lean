namespace BinomialAngularKL
open Real Set AgrawalIV1
open scoped BigOperators

private theorem half_power_scalar {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    2-a ≤ 2/√a-1 := by
  have hs : 0 < √a := sqrt_pos.2 ha
  have H : (3-a)*√a ≤ 2 := by
    have hh : 0 ≤ (1-√a)^2*(2+√a) := by positivity
    have he : (1-√a)^2*(2+√a)=2-(3-a)*√a := by
      calc
        _ = 2-(3-(√a)^2)*√a := by ring
        _ = _ := by rw [sq_sqrt ha.le]
    rw [he] at hh
    linarith only [hh]
  apply (le_sub_iff_add_le).2
  exact (le_div_iff₀ hs).2 (by convert H using 1 <;> ring)

private theorem one_sample_interior {a p : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hp : 0 < p) (hp1 : p < 1) :
    p^a+(1-p)^a ≤ 2-a := by
  have C := (Real.concaveOn_rpow ha.le ha1).2
    (show p ∈ Ici 0 from hp.le) (show 1-p ∈ Ici 0 from sub_nonneg.2 hp1.le)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul,show (1/2:ℝ)*p+(1/2)*(1-p)=1/2 by ring] at C
  have E := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (log 2)) ha.le
    (sub_nonneg.2 ha1) (show a+(1-a)=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,
    exp_log (show (0:ℝ)<2 by norm_num)] at E
  have hEq : 2*(1/2:ℝ)^a=exp ((1-a)*log 2) := by
    calc
      2*(1/2:ℝ)^a = exp (log 2)*exp (a*(-log 2)) := by
        rw [exp_log (show (0:ℝ) < 2 by norm_num),rpow_def_of_pos (by norm_num : 0 < (1/2:ℝ)),
          log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),log_one,zero_sub]
        congr 2 <;> ring
      _ = exp ((1-a)*log 2) := by
        rw [←exp_add]
        congr 1
        ring
  calc
    p^a+(1-p)^a ≤ 2*(1/2:ℝ)^a := by linarith only [C]
    _ = exp ((1-a)*log 2) := hEq
    _ ≤ 2-a := by linarith only [E]

theorem agrawal_IV1_large_tilt {n : ℕ} (hn : 1 ≤ n) {p x : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 5/6 ≤ x) (hx : x < 1) :
    tiltedSum n p x ≤ 2/√(1-x)-1 := by
  let a := 1-x
  have ha : 0 < a := sub_pos.2 hx
  have ha1 : a ≤ 1/6 := by dsimp [a]; linarith
  have hscalar := half_power_scalar ha (show a ≤ 1 by linarith)
  change tiltedSum n p x ≤ 2/√a-1
  rcases eq_or_lt_of_le hp with rfl | hp
  · rw [tiltedSum_zero]
    exact (show (1:ℝ) ≤ 2-a by linarith).trans hscalar
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · rw [tiltedSum_one]
    exact (show (1:ℝ) ≤ 2-a by linarith).trans hscalar
  by_cases hN : 2 ≤ n
  · let T := sqrt (a*n)
    have H := centered_poisson_reduction hN hp hp1 hx
    have G := JointCover.large_tilt_guard hN ha ha1 hp hp1
    change sqrt a * tiltedSum n p x ≤ angularKernelIntegral (T*angle p) +
      angularKernelIntegral (T*(π/2-angle p)) +
      sqrt a*(angularMeshError (n:ℝ)+p^(T^2)+(1-p)^(T^2)) at H
    unfold JointCover.guard centeredEndpoint at G
    change angularKernelIntegral (T*angle p)+angularKernelIntegral (T*(π/2-angle p))+
      sqrt a*(1+angularMeshError (n:ℝ)+(p^(T^2)+(1-p)^(T^2))) < 2 at G
    apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ (sqrt_pos.2 ha)).2
    linarith only [H,G]
  · have hn1 : n=1 := by omega
    subst n
    have he0 := centered_endpoint_zero (n:=1) (by norm_num) (x:=x) hp hp1
    have he1 := centered_endpoint_top (n:=1) (by norm_num) (x:=x) hp hp1
    have he : tiltedSum 1 p x = p^a+(1-p)^a := by
      unfold tiltedSum
      norm_num [Finset.sum_range_succ,he0,he1,a]
      ring
    rw [he]
    exact (one_sample_interior ha (by linarith) hp hp1).trans hscalar

#print axioms agrawal_IV1_large_tilt
end BinomialAngularKL
