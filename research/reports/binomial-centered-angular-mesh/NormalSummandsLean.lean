
open Real

namespace AgrawalIV1

/-- Reciprocal square-root enclosure for the variance correction. -/
theorem invSqrt_le_one_add {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/3) :
    (sqrt (1-s))⁻¹ ≤ 1+s := by
  have hs0 : 0 < 1-s := by linarith
  have hs2 : s*s ≤ (1/3)*s := mul_le_mul_of_nonneg_right hs' hs
  have hprod : 0 ≤ s*(1-s-s*s) :=
    mul_nonneg hs (by linarith)
  have hsq : 1 ≤ (1+s)^2*(1-s) := by nlinarith only [hprod]
  have ho : 0 ≤ (1+s)*sqrt (1-s) := by positivity
  have hh : ((1+s)*sqrt (1-s))^2 = (1+s)^2*(1-s) := by
    rw [mul_pow, Real.sq_sqrt hs0.le]
  have hle : 1 ≤ (1+s)*sqrt (1-s) := by nlinarith only [hh, hsq, ho]
  rw [← one_div]
  exact (div_le_iff₀ (Real.sqrt_pos.2 hs0)).2 hle

/-- A multiplicative lower variance enclosure bounds the normalized mass prefactor. -/
theorem normal_prefactor {V W s : ℝ} (hV : 0 < V) (hs : 0 ≤ s) (hs' : s ≤ 1/3)
    (hW : V*(1-s) ≤ W) : sqrt V / sqrt W ≤ 1+s := by
  have h0 : 0 < 1-s := by linarith
  have hW0 : 0 < W := (mul_pos hV h0).trans_le hW
  calc
    sqrt V / sqrt W ≤ sqrt V / sqrt (V*(1-s)) :=
      div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) (sqrt_le_sqrt hW)
    _ = (sqrt (1-s))⁻¹ := by
      rw [Real.sqrt_mul hV.le]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hV)]
    _ ≤ 1+s := invSqrt_le_one_add hs hs'

theorem normal_prefactor_right {V W r : ℝ} (hV : 0 < V) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hW : V*(1-r^2/4) ≤ W) : sqrt V / sqrt W ≤ 1+r/12 := by
  have hr2 : r*r ≤ (1/3)*r := mul_le_mul_of_nonneg_right hr' hr
  have hr3 : r^2/4 ≤ 1/3 := by nlinarith
  exact (normal_prefactor hV (by positivity) hr3 hW).trans (by nlinarith)

/-- Local tilted mass on the left, with its Stirling normalization already extracted. -/
theorem normal_envelope_left {w Y z r : ℝ} (hr : 0 ≤ r) (hw : w ≤ 1+r)
    (hz : z ≤ Y) : w * exp (-Y) ≤ exp (-z) + r * exp (-z) := by
  calc
    w * exp (-Y) ≤ (1+r) * exp (-Y) :=
      mul_le_mul_of_nonneg_right hw (exp_nonneg _)
    _ ≤ (1+r) * exp (-z) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hz)) (by linarith)
    _ = _ := by ring

/-- Local tilted mass on the right. The exponent and Stirling corrections are
charged separately, avoiding multiplication of their errors. -/
theorem normal_envelope_right {w Y z r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hz : 0 ≤ z) (hw : w ≤ 1+r/12) (hY : z/(1+r) ≤ Y) :
    w * exp (-Y) ≤ exp (-z) + (r/12 + z*r) * exp (-(3*z/4)) := by
  set q := z/(1+r) with hq
  have hp : 0 < 1+r := by linarith
  have hq0 : 0 ≤ q := div_nonneg hz hp.le
  have hqle : q ≤ z := (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg hz hr])
  have hqge : 3*z/4 ≤ q := (le_div_iff₀ hp).2 (by
    nlinarith [mul_le_mul_of_nonneg_left hr' hz])
  have hdiff : z-q ≤ z*r := by
    have he : q*(1+r)=z := div_mul_cancel₀ _ hp.ne'
    nlinarith [mul_le_mul_of_nonneg_right hqle hr]
  have hexp : exp (-q) ≤ exp (-(3*z/4)) := exp_le_exp.mpr (neg_le_neg hqge)
  have hrem : exp (-q) ≤ exp (-z) + (z*r)*exp (-(3*z/4)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (q-z)) (exp_nonneg (-q))
    rw [← Real.exp_add, show q-z + -q = -z by ring] at h
    have hmm := mul_le_mul hdiff hexp (exp_nonneg _) (mul_nonneg hz hr)
    nlinarith only [h, hmm]
  calc
    w * exp (-Y) ≤ (1+r/12) * exp (-Y) :=
      mul_le_mul_of_nonneg_right hw (exp_nonneg _)
    _ ≤ (1+r/12) * exp (-q) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hY)) (by linarith)
    _ = exp (-q) + (r/12)*exp (-q) := by ring
    _ ≤ exp (-z) + (r/12+z*r)*exp (-(3*z/4)) := by
      linarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ r/12 by linarith)]

#print axioms invSqrt_le_one_add
#print axioms normal_prefactor
#print axioms normal_prefactor_right
#print axioms normal_envelope_left
#print axioms normal_envelope_right

end AgrawalIV1

namespace AgrawalIV1

open Real Stirling BinomialAngularKL

/-- The normalized Poisson mode bound follows from Stirling's lower bound. -/
theorem poissonMode_mul_sqrt_le_one {k : ℕ} (hk : 0 < k) :
    poissonMode k * sqrt (2 * π * (k:ℝ)) ≤ 1 := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hscaled : sqrt (2 * π * (k:ℝ)) ≤ scaledFactorial k := by
    rw [scaledFactorial_stirling hk,
      show 2 * π * (k:ℝ) = π * (2*(k:ℝ)) by ring, Real.sqrt_mul Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_right (sqrt_pi_le_stirlingSeq hk.ne') (sqrt_nonneg _)
  have he : exp (-(k:ℝ)) * exp (k:ℝ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hs : poissonMode k * scaledFactorial k = 1 := by
    unfold poissonMode scaledFactorial
    rw [show (k:ℝ)^k/(k.factorial:ℝ)*exp (-(k:ℝ))*
        ((k.factorial:ℝ)/(k:ℝ)^k*exp (k:ℝ)) =
        ((k:ℝ)^k/(k.factorial:ℝ)*((k.factorial:ℝ)/(k:ℝ)^k)) *
          (exp (-(k:ℝ))*exp (k:ℝ)) by ring, he]
    field_simp
  exact (mul_le_mul_of_nonneg_left hscaled (poissonMode_nonneg _)).trans_eq hs

/-- Stirling prefactor for an interior binomial self-mode. -/
theorem selfMode_stirling_bound {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    let n : ℝ := (k:ℝ) + (l:ℝ)
    let u : ℝ := (k:ℝ)/n
    selfMode k l ≤ 1 / sqrt (2*π*(n*u*(1-u))) := by
  let n : ℝ := (k:ℝ)+(l:ℝ)
  let u : ℝ := (k:ℝ)/n
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have hn : 0 < n := by dsimp [n]; positivity
  have hkfac : 0 < 2*π*(k:ℝ) := by positivity
  have hOne : 1-u = (l:ℝ)/n := by dsimp [u,n]; field_simp; ring
  have hKu : n*u=(k:ℝ) := by dsimp [u]; field_simp
  have hcoord : n*u*(1-u) = (k:ℝ)*((l:ℝ)/n) := by rw [hKu,hOne]
  have hroot : sqrt (n/(l:ℝ)) / sqrt (2*π*(k:ℝ)) = 1 / sqrt (2*π*(n*u*(1-u))) := by
    rw [hcoord, ← Real.sqrt_div (by positivity : 0 ≤ n/(l:ℝ)), ← sqrt_one,
      ← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
    congr 1
    have hp := Real.pi_pos
    field_simp
  have hP : poissonMode k ≤ 1 / sqrt (2*π*(k:ℝ)) :=
    (le_div_iff₀ (Real.sqrt_pos.2 hkfac)).2 (poissonMode_mul_sqrt_le_one hk)
  change selfMode k l ≤ 1 / sqrt (2*π*(n*u*(1-u)))
  calc
    selfMode k l ≤ poissonMode k * sqrt (n/(l:ℝ)) := by
      simpa [n] using selfMode_le_poissonMode k l hl
    _ ≤ (1 / sqrt (2*π*(k:ℝ))) * sqrt (n/(l:ℝ)) :=
      mul_le_mul_of_nonneg_right hP (Real.sqrt_nonneg _)
    _ = _ := by rw [← hroot]; ring

theorem binMass_self_eq_selfMode {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    binMass ((k:ℝ)/((k:ℝ)+(l:ℝ))) k l = selfMode k l := by
  unfold binMass selfMode
  push_cast
  rw [show 1-(k:ℝ)/((k:ℝ)+(l:ℝ))=(l:ℝ)/((k:ℝ)+(l:ℝ)) by
    have hkr : (0:ℝ) < k := by exact_mod_cast hk
    have hlr : (0:ℝ) < l := by exact_mod_cast hl
    field_simp
    <;> ring]

#print axioms poissonMode_mul_sqrt_le_one
#print axioms selfMode_stirling_bound
#print axioms binMass_self_eq_selfMode

end AgrawalIV1

namespace AgrawalIV1

open Real BinomialAngularKL

/-- Gaussian-normalized binomial tilted mass for an interior count. -/
noncomputable def normalWeight (p b : ℝ) (k l : ℕ) : ℝ :=
  let n : ℝ := (k:ℝ)+l
  sqrt (2*π) * sqrt (n*(p*(1-p))) *
    (binMass p k l * exp ((1-b)*n*bernKL ((k:ℝ)/n) p))

private theorem normalWeight_eq {p b : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) :
    let n : ℝ := (k:ℝ)+l
    let u := (k:ℝ)/n
    normalWeight p b k l = (sqrt (2*π)*sqrt (n*(p*(1-p)))*selfMode k l) *
      exp (-(b*n*normalKL u p)) := by
  have h := binomial_tilt p (1-b) k l hp (by linarith) (by omega)
  dsimp at h ⊢
  unfold normalWeight
  dsimp
  rw [h, binMass_self_eq_selfMode hk hl]
  rw [show -(1-(1-b)) = -b by ring, ← mul_assoc]
  simp only [show normalKL = bernKL from rfl, neg_mul]

private theorem stirling_norm_le {p : ℝ} {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) :
    let n : ℝ := (k:ℝ)+l
    let u := (k:ℝ)/n
    sqrt (2*π)*sqrt (n*(p*(1-p)))*selfMode k l ≤
      sqrt (n*(p*(1-p))) / sqrt (n*(u*(1-u))) := by
  let n : ℝ := (k:ℝ)+l
  let u := (k:ℝ)/n
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hlr : (0:ℝ) < l := by exact_mod_cast hl
  have hn : 0 < n := by dsimp [n]; positivity
  have hu : 0 < u := div_pos hkr hn
  have hu1 : u < 1 := (div_lt_one hn).2 (by dsimp [n]; linarith)
  have hW : 0 < n*(u*(1-u)) := mul_pos hn (mul_pos hu (sub_pos.2 hu1))
  have hpi : 0 < 2*π := by positivity
  change _ ≤ sqrt (n*(p*(1-p))) / sqrt (n*(u*(1-u)))
  calc
    _ ≤ sqrt (2*π)*sqrt (n*(p*(1-p))) * (1/sqrt (2*π*(n*(u*(1-u))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := selfMode_stirling_bound hk hl
      dsimp at h
      convert h using 3
      ring
    _ = _ := by
      rw [sqrt_mul hpi.le]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hpi), ne_of_gt (Real.sqrt_pos.2 hW)]

/-- Actual binomial summand on the local left half of the lattice. -/
theorem normalWeight_left {p b r : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hu : (k:ℝ)/((k:ℝ)+l) = p-p*(1-p)*r) :
    let v := p*(1-p)
    let n : ℝ := (k:ℝ)+l
    let t := sqrt (n*v)*r
    let z := b*t^2/2
    normalWeight p b k l ≤ exp (-z) + r * exp (-z) := by
  let v := p*(1-p)
  let n : ℝ := (k:ℝ)+l
  let z := b*(sqrt (n*v)*r)^2/2
  have hn : 0 < n := by dsimp [n]; positivity
  have hv : 0 < v := mul_pos hp (by linarith)
  have hnv := mul_pos hn hv
  have hW : n*v*(1-r) ≤ n*((p-v*r)*(1-(p-v*r))) := by
    simpa [v,mul_assoc] using
      mul_le_mul_of_nonneg_left (normalVar_window_left hp hp' hr hr') hn.le
  have hpf : sqrt (2*π)*sqrt (n*v)*selfMode k l ≤ 1+r := by
    apply (stirling_norm_le (p:=p) hk hl).trans
    rw [hu]
    exact normal_prefactor hnv hr hr' hW
  have hkl : (v*r)^2/(2*v) ≤ normalKL (p-v*r) p := by
    have h := normalKL_window_left hp hp' hr hr'
    dsimp [v]
    convert h using 2
    ring
  have hz : z = (b*n)*((v*r)^2/(2*v)) := by
    dsimp [z]
    rw [mul_pow, sq_sqrt hnv.le]
    field_simp [hv.ne']
    <;> ring
  have hY : z ≤ b*n*normalKL ((k:ℝ)/n) p := by
    rw [hz, show (k:ℝ)/n = p-v*r from hu]
    exact mul_le_mul_of_nonneg_left hkl (mul_nonneg hb hn.le)
  change normalWeight p b k l ≤ exp (-z) + r*exp (-z)
  rw [normalWeight_eq hp hp' hk hl]
  exact normal_envelope_left hr hpf hY

/-- Actual binomial summand on the local right half of the lattice. -/
theorem normalWeight_right {p b r : ℝ} {k l : ℕ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 0 < k) (hl : 0 < l) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1/3)
    (hu : (k:ℝ)/((k:ℝ)+l) = p+p*(1-p)*r) :
    let v := p*(1-p)
    let n : ℝ := (k:ℝ)+l
    let t := sqrt (n*v)*r
    let z := b*t^2/2
    normalWeight p b k l ≤ exp (-z) + (r/12+z*r)*exp (-(3*z/4)) := by
  let v := p*(1-p)
  let n : ℝ := (k:ℝ)+l
  let z := b*(sqrt (n*v)*r)^2/2
  have hn : 0 < n := by dsimp [n]; positivity
  have hv : 0 < v := mul_pos hp (by linarith)
  have hnv := mul_pos hn hv
  have hW : n*v*(1-r^2/4) ≤ n*((p+v*r)*(1-(p+v*r))) := by
    simpa [v,mul_assoc] using
      mul_le_mul_of_nonneg_left (normalVar_window_right hp hp' hr) hn.le
  have hpf : sqrt (2*π)*sqrt (n*v)*selfMode k l ≤ 1+r/12 := by
    apply (stirling_norm_le (p:=p) hk hl).trans
    rw [hu]
    exact normal_prefactor_right hnv hr hr' hW
  have hkl : (v*r)^2/(2*(v*(1+r))) ≤ normalKL (p+v*r) p :=
    normalKL_window_right hp hp' hr hr'
  have hr1 : 0 < 1+r := by linarith
  have hz : z/(1+r) = (b*n)*((v*r)^2/(2*(v*(1+r)))) := by
    dsimp [z]
    rw [mul_pow, sq_sqrt hnv.le]
    field_simp [hv.ne', hr1.ne']
    <;> ring
  have hY : z/(1+r) ≤ b*n*normalKL ((k:ℝ)/n) p := by
    rw [hz, show (k:ℝ)/n = p+v*r from hu]
    exact mul_le_mul_of_nonneg_left hkl (mul_nonneg hb hn.le)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  change normalWeight p b k l ≤ exp (-z) + (r/12+z*r)*exp (-(3*z/4))
  rw [normalWeight_eq hp hp' hk hl]
  exact normal_envelope_right hr hr' hz0 hpf hY

#print axioms normalWeight_left
#print axioms normalWeight_right
end AgrawalIV1
