import AngularKernel
import ArcMesh
import BinomialTilt

namespace BinomialAngularKL
open Real

private theorem rational_weight_sqrt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    q*√(p/q)=√p*√q := by
  rw [sqrt_div hp]
  have hs : 0 < √q := sqrt_pos.2 hq
  field_simp [hs.ne']
  rw [sq_sqrt hq.le]
  ring

theorem bernKL_ge_angle_sq {p q : ℝ} (hp : 0<p) (hp1 : p<1) (hq : 0<q) (hq1 : q<1) :
    (angle q-angle p)^2 ≤ bernKL q p := by
  have hp' : 0<1-p := by linarith
  have hq' : 0<1-q := by linarith
  let A := q*√(p/q)+(1-q)*√((1-p)/(1-q))
  have hsqle : √q ≤ 1 := (sqrt_le_left (show (0:ℝ)≤1 by norm_num)).2 (by simpa using hq1.le)
  have hsple : √p ≤ 1 := (sqrt_le_left (show (0:ℝ)≤1 by norm_num)).2 (by simpa using hp1.le)
  have hsinQ : sin (arcsin (√q)) = √q := sin_arcsin (by linarith [sqrt_nonneg q]) hsqle
  have hsinP : sin (arcsin (√p)) = √p := sin_arcsin (by linarith [sqrt_nonneg p]) hsple
  have hc_1 : cos (angle q-angle p) = A := by
    dsimp [angle,A]
    rw [cos_sub,cos_arcsin,cos_arcsin,sq_sqrt hq.le,sq_sqrt hp.le,
      hsinQ, hsinP, rational_weight_sqrt hp.le hq, rational_weight_sqrt hp'.le hq']
    ring
  have hlog : -(bernKL q p)/2 ≤ log A := by
    have h := log_affinity_jensen
      (u:=√(p/q)) (v:=√((1-p)/(1-q)))
      (by positivity) (by positivity) hq.le hq1.le
    have hL : q*log (√(p/q))+(1-q)*log (√((1-p)/(1-q))) = -(bernKL q p)/2 := by
      unfold bernKL
      rw [log_sqrt (by positivity),log_sqrt (by positivity),log_div hp.ne' hq.ne',
        log_div hp'.ne' hq'.ne',log_div hq.ne' hp.ne',log_div hq'.ne' hp'.ne']
      ring
    exact hL ▸ h
  have ha (z : ℝ) (hz : 0<z) (h1 : z<1) : 0 ≤ angle z ∧ angle z < π/2 := by
    unfold angle
    have hs : √z < 1 := (sqrt_lt' (by norm_num)).2 (by simpa using h1)
    exact ⟨arcsin_nonneg.2 (sqrt_nonneg _),arcsin_lt_pi_div_two.2 hs⟩
  have ht : |angle q-angle p| < π/2 := by
    refine abs_lt.2 ⟨?_,?_⟩ <;> linarith [(ha q hq hq1).1,(ha q hq hq1).2,(ha p hp hp1).1,(ha p hp hp1).2]
  have h := angle_sq_le_neg_two_log_cos (abs_nonneg _) ht
  rw [sq_abs,cos_abs,hc_1] at h
  linarith

#print axioms bernKL_ge_angle_sq
end BinomialAngularKL
