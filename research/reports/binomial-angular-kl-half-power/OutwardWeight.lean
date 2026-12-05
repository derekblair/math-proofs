import Mathlib
import ArcMesh
import SelfMode

namespace BinomialAngularKL
open Real Set

private theorem outward_angle_deriv {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    HasDerivAt angle (1/(2*√(q*(1-q)))) q := by
  have hsq : 0 < √q := sqrt_pos.2 h₀
  have hs1 : √q < 1 := (sqrt_lt' (by norm_num)).2 (by simpa using h₁)
  have h := (hasDerivAt_arcsin (by linarith) hs1.ne).comp q (hasDerivAt_sqrt h₀.ne')
  have he : 1 / √(1 - √q ^ 2) * (1 / (2 * √q)) = 1/(2*√(q*(1-q))) := by
    rw [sq_sqrt h₀.le, sqrt_mul h₀.le]
    ring
  rw [he] at h
  exact h

/-- A left outward cell contains at least the angular density at its right endpoint times its width. -/
theorem left_outward_density {u v : ℝ} (h₀ : 0 ≤ u) (huv : u < v) (h₁ : v ≤ 1/2) :
    (v-u) / (2 * √(v*(1-v))) ≤ angle v - angle u := by
  have hc : ContinuousOn angle (Icc u v) :=
    (continuous_arcsin.comp continuous_sqrt).continuousOn
  have hd : DifferentiableOn ℝ angle (Ioo u v) := by
    intro t ht
    exact (outward_angle_deriv (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope angle huv hc hd
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht₁ : t < 1 := by linarith [ht.2]
  rw [(outward_angle_deriv ht₀ ht₁).deriv] at he
  have hp : t*(1-t) ≤ v*(1-v) := by
    have hh := mul_nonneg (show 0 ≤ v-t by linarith [ht.2])
      (show 0 ≤ 1-v-t by linarith [ht.2])
    nlinarith
  have htp : 0 < 2*√(t*(1-t)) := by positivity
  have hm := one_div_le_one_div_of_le htp
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hp) (by norm_num : (0:ℝ) ≤ 2))
  rw [he] at hm
  have hdifference : 0 < v-u := sub_pos.mpr huv
  have hvp : 0 < 2*√(v*(1-v)) :=
    mul_pos (by norm_num) (sqrt_pos.2 (mul_pos (by linarith) (by linarith)))
  rw [div_le_div_iff₀ hvp hdifference] at hm
  apply (div_le_iff₀ hvp).2
  simpa using hm

/-- Reflected right outward density estimate. -/
theorem right_outward_density {u v : ℝ} (h₀ : 1/2 ≤ u) (huv : u < v) (h₁ : v ≤ 1) :
    (v-u) / (2 * √(u*(1-u))) ≤ angle v - angle u := by
  have h := left_outward_density (u := 1-v) (v := 1-u)
    (by linarith) (by linarith) (by linarith)
  rw [angle_reflection (by linarith : 0 ≤ u) (by linarith : u ≤ 1),
    angle_reflection (by linarith : 0 ≤ v) h₁,
    show (1-u)-(1-v)=v-u by ring, show (1-u)*(1-(1-u))=u*(1-u) by ring] at h
  linarith

private theorem prefactor_identity {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (hQ : q < 1) :
    1 / √(2 * π * n * q * (1-q)) =
      √(2*n/π) * ((1/n) / (2*√(q*(1-q)))) := by
  have hp := Real.pi_pos
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, div_pow, div_pow ((1 : ℝ) / n), mul_pow (2:ℝ), div_pow (1:ℝ)]
  simp only [one_pow, sq_sqrt (by positivity : 0 ≤ 2*π*n*q*(1-q)),
    sq_sqrt (by positivity : 0 ≤ 2*n/π), sq_sqrt (by positivity : 0 ≤ q*(1-q))]
  field_simp

/-- Interior binomial self-mode mass is dominated by the outward angular cell. -/
theorem binomial_outward_weight (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (let n : ℝ := (k+l : ℕ)
     let q : ℝ := (k : ℝ)/n
     ((k+l).choose k : ℝ) * q^k * ((l : ℝ)/n)^l ≤
       √(2*n/π) * (if q ≤ 1/2 then angle q-angle (q-1/n)
                                  else angle (q+1/n)-angle q)) := by
  dsimp only
  let n : ℝ := (k+l : ℕ)
  let q : ℝ := (k : ℝ)/n
  change ((k+l).choose k : ℝ) * q^k * ((l : ℝ)/n)^l ≤
    √(2*n/π) * (if q ≤ 1/2 then angle q-angle (q-1/n) else angle (q+1/n)-angle q)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hnEq : n = (k : ℝ)+l := by dsimp [n]; push_cast; rfl
  have hn : 0 < n := by linarith
  have hq : 0 < q := div_pos (by linarith) hn
  have hQ : q < 1 := (div_lt_one hn).mpr (by linarith)
  have hcompl : ((l : ℝ)/n) = 1-q := by dsimp [q]; field_simp; linarith
  have H := binomial_self_mode_le k l hk hl
  change ((k+l).choose k : ℝ) * q^k * ((l : ℝ)/n)^l ≤
    1 / √(2 * π * n * q * ((l : ℝ)/n)) at H
  rw [hcompl, prefactor_identity hn hq hQ] at H
  rw [hcompl]
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  split_ifs with h
  · have hu : 0 ≤ q-1/n := by
      dsimp [q]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right hk1 hn.le)
    convert left_outward_density hu (show q-1/n < q by linarith [one_div_pos.mpr hn]) h using 1; ring
  · have hv : q+1/n ≤ 1 := by
      have hl' := div_le_div_of_nonneg_right hl1 hn.le
      linarith [hcompl]
    convert right_outward_density (le_of_not_ge h)
      (show q < q+1/n by linarith [one_div_pos.mpr hn]) hv using 1; ring

#print axioms binomial_outward_weight
end BinomialAngularKL
