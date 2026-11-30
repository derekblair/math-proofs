
namespace AgrawalIV1
open Real Stirling BigOperators

/-- Poisson probability at the empirical self-mode. -/
noncomputable def poissonMode (k : ℕ) : ℝ :=
  (k:ℝ)^k/(k.factorial:ℝ)*exp (-(k:ℝ))

private noncomputable def scaledFactorial (m : ℕ) : ℝ :=
  (m.factorial:ℝ)/(m:ℝ)^m*exp (m:ℝ)

private theorem poissonMode_nonneg (k : ℕ) : 0 ≤ poissonMode k := by
  unfold poissonMode
  positivity

private theorem scaledFactorial_pos {m : ℕ} (hm : 0 < m) : 0 < scaledFactorial m := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold scaledFactorial
  positivity

private theorem scaledFactorial_stirling {m : ℕ} (hm : 0 < m) :
    scaledFactorial m = stirlingSeq m * sqrt (2*(m:ℝ)) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hs : exp (m:ℝ) = (exp 1)^m := by rw [← Real.exp_nat_mul]; simp
  unfold scaledFactorial
  rw [hs,stirlingSeq,div_pow]
  field_simp [hmr.ne']

/-- Exact factor identity, including the zero-count endpoint. -/
theorem selfMode_times_scaledFactorial (k l : ℕ) (hl : 0 < l) :
    selfMode k l * scaledFactorial l = poissonMode k * scaledFactorial (k+l) := by
  let n := k+l
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
  have hchoose : (n.choose k:ℝ)*(k.factorial:ℝ)*(l.factorial:ℝ) =
      (n.factorial:ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n:=n) (show k ≤ n by dsimp [n]; omega)
    rw [show n-k=l by dsimp [n]; omega] at hh
    exact_mod_cast hh
  have hex : exp (-(k:ℝ))*exp (n:ℝ) = exp (l:ℝ) := by
    rw [← exp_add]
    congr 1
    simp [n]
  have hpow : (n:ℝ)^n = (n:ℝ)^k*(n:ℝ)^l := by
    change (n:ℝ)^(k+l) = _
    rw [pow_add]
  calc
    _ = (n.choose k:ℝ)*(k:ℝ)^k*(l.factorial:ℝ)*exp (l:ℝ)/(n:ℝ)^n := by
      unfold selfMode scaledFactorial
      change ((n.choose k:ℝ)*((k:ℝ)/(n:ℝ))^k*((l:ℝ)/(n:ℝ))^l) *
        ((l.factorial:ℝ)/(l:ℝ)^l*exp (l:ℝ)) = _
      rw [div_pow,div_pow,hpow]
      field_simp [hlr.ne',hnr.ne']
    _ = _ := by
      unfold poissonMode scaledFactorial
      change _ = (k:ℝ)^k/(k.factorial:ℝ)*exp (-(k:ℝ)) *
        ((n.factorial:ℝ)/(n:ℝ)^n*exp (n:ℝ))
      calc
        _ = (k:ℝ)^k/(k.factorial:ℝ)*((n.factorial:ℝ)/(n:ℝ)^n) *
              exp (l:ℝ) := by
          rw [← hchoose]
          have hkf : (0:ℝ) < (k.factorial:ℝ) := by positivity
          field_simp [hkf.ne',hnr.ne']
        _ = _ := by rw [← hex]; ring

/-- Comparison with the Poisson self-mode. Stirling-sequence
monotonicity supplies the same factor as the logarithmic trapezoid
argument, without an integral. -/
theorem selfMode_le_poissonMode (k l : ℕ) (hl : 0 < l) :
    selfMode k l ≤ poissonMode k * sqrt (((k+l:ℕ):ℝ)/(l:ℝ)) := by
  let n := k+l
  have hn : 0 < n := by dsimp [n]; omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlr : 0 < (l:ℝ) := by exact_mod_cast hl
  have he : sqrt (2*(n:ℝ)) = sqrt (2*(l:ℝ))*sqrt ((n:ℝ)/(l:ℝ)) := by
    rw [← sqrt_mul (by positivity : (0:ℝ) ≤ 2*(l:ℝ))]
    congr 1
    field_simp [hlr.ne']
  have hs : stirlingSeq n ≤ stirlingSeq l := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have hh := stirlingSeq'_antitone (show j ≤ j+k by omega)
    simpa [Function.comp_def,Nat.succ_eq_add_one,n,hj,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
  have hf : scaledFactorial n ≤ scaledFactorial l * sqrt ((n:ℝ)/(l:ℝ)) := by
    rw [scaledFactorial_stirling hn,scaledFactorial_stirling hl,he,mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have hh := mul_le_mul_of_nonneg_left hf (poissonMode_nonneg k)
  rw [← selfMode_times_scaledFactorial k l hl] at hh
  apply le_of_mul_le_mul_right _ (scaledFactorial_pos hl)
  calc
    selfMode k l * scaledFactorial l ≤ poissonMode k*(scaledFactorial l*sqrt ((n:ℝ)/(l:ℝ))) := hh
    _ = _ := by ring

#print axioms selfMode_times_scaledFactorial
#print axioms selfMode_le_poissonMode
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

/-- Finite Poisson quantity used by the written large-n certificate.
The 1,600-term head is enough for the binomial transfer. -/
noncomputable def poissonTiltedHead (q a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 1600, poissonMode k * exp (-a*poissonDev (k:ℝ) q)

def PoissonHeadGuard : Prop :=
  ∀ q a : ℝ, 0 < q → q ≤ 800 → 1/6 ≤ a → a ≤ 7/8 →
    poissonTiltedHead q a ≤ (197/200:ℝ)*rateBound a

private theorem selfMode_le_poisson_uniform {n k : ℕ}
    (hn : 55000 ≤ n) (hk : k < 1600) :
    selfMode k (n-k) ≤ (203/200:ℝ)*poissonMode k := by
  have hkn : k < n := by omega
  have hl : 0 < n-k := by omega
  have hin := selfMode_le_poissonMode k (n-k) hl
  rw [Nat.add_sub_of_le hkn.le] at hin
  have hnr : (55000:ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (k:ℝ) ≤ 1600 := by exact_mod_cast hk.le
  have hlR : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast hl
  have hr : (n:ℝ)/((n-k:ℕ):ℝ) ≤ (203/200:ℝ)^2 := by
    apply (div_le_iff₀ hlR).2
    rw [Nat.cast_sub hkn.le]
    norm_num
    linarith
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 203/200)] at hs
  exact hin.trans ((mul_le_mul_of_nonneg_left hs (poissonMode_nonneg k)).trans_eq (by ring))

private theorem rateBound_one_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    1 ≤ rateBound a := by
  unfold rateBound
  have hs := Real.sqrt_le_sqrt ha₁
  rw [Real.sqrt_one] at hs
  have ht : (2:ℝ) ≤ 2/√a := (le_div_iff₀ (sqrt_pos.2 ha)).2 (by linarith)
  linarith

/-- The entire large-sample sparse binomial range follows from a
single finite Poisson-head certificate. All transfer and discarded
binomial tail terms are part of this theorem. -/
theorem large_n_sparse_of_poissonHead {n : ℕ} {p a : ℝ}
    (hn : 55000 ≤ n) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (hguard : PoissonHeadGuard) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  have hn₀ : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn₀
  have hp₁ : p < 1 := by linarith
  have ha₀ : 0 < a := by linarith
  have haU : a ≤ 1 := by linarith
  let q := (n:ℝ)*p
  have hq₀ : 0 < q := mul_pos hnr hp
  have hqn : q < (n:ℝ) := by
    unfold q
    simpa using mul_lt_mul_of_pos_left hp₁ hnr
  have haQ : q ≤ (n:ℝ)/2 := by
    unfold q
    linarith [mul_le_mul_of_nonneg_left hp₂ hnr.le]
  have hvar' : q*(1-q/(n:ℝ)) ≤ 400 := by
    unfold q
    rw [show (n:ℝ)*p/(n:ℝ)=p by field_simp [hnr.ne']]
    exact hvar
  have hqU := (sparse_intensity_caps hnr hq₀.le haQ hvar').1
  have hP := hguard q a hq₀ hqU ha ha₁
  let f (k : ℕ) := countMass n p k * exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))
  let S := Finset.range (n+1)
  have hs : S.filter (fun k : ℕ ↦ k < 1600) = Finset.range 1600 := by
    ext k
    simp only [S,Finset.mem_filter,Finset.mem_range]
    omega
  have hneg : S.filter (fun k : ℕ ↦ ¬ k < 1600) = S.filter (fun k : ℕ ↦ 1600 ≤ k) := by
    simp only [not_lt]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun k : ℕ ↦ k < 1600) f
  rw [hs,hneg] at hsplit
  have htail := binomial_sparse_index_tail hn₀ hp hp₁ hqU ha haU
  have hhead : ∑ k ∈ Finset.range 1600, f k ≤ (203/200:ℝ)*poissonTiltedHead q a := by
    unfold poissonTiltedHead
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk₀ := Finset.mem_range.mp hk
    have hkn : k ≤ n := by omega
    have hkr : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have h := tilted_count_eq_head (a:=a) hn₀ hkn hp hp₁
    change f k = selfMode k (n-k)*exp (-a*countKL (n:ℝ) k q) at h
    rw [h, ←mul_assoc]
    apply mul_le_mul (selfMode_le_poisson_uniform hn hk₀)
    · exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (poissonDev_le_countKL hkr hqn) (by linarith))
    · exact (exp_pos _).le
    · exact mul_nonneg (by norm_num) (poissonMode_nonneg k)
  change ∑ k ∈ S, f k ≤ _
  rw [← hsplit]
  change ∑ k ∈ S.filter (fun k : ℕ ↦ 1600 ≤ k), f k < _ at htail
  have hMain := hhead.trans (mul_le_mul_of_nonneg_left hP (by norm_num))
  have hTarget := rateBound_one_le ha₀ haU
  have hSum := add_le_add hMain htail.le
  norm_num at hSum
  linarith only [hSum,hTarget]

#print axioms selfMode_le_poisson_uniform
#print axioms large_n_sparse_of_poissonHead
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators

private theorem poissonDev_increases_rate_right {y L U : ℝ} (hy : 0 ≤ y)
    (hL : 0 < L) (hyL : y ≤ L) (hLU : L ≤ U) :
    poissonDev y L ≤ poissonDev y U := by
  have hU := hL.trans_le hLU
  have h := obsLog_move hy hU hL
  have hr : 0 ≤ 1-y/L := sub_nonneg.mpr ((div_le_one hL).2 hyL)
  have he : y*(U/L-1)+L-U = (L-U)*(1-y/L) := by
    field_simp [hL.ne']
    ring
  have hn : (L-U)*(1-y/L) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLU) hr
  unfold poissonDev
  linarith

theorem poissonDev_clamp_min {y L U q : ℝ} (hy : 0 ≤ y)
    (hq : 0 < q) (hL : L ≤ q) (hU : q ≤ U) :
    poissonDev y (max L (min y U)) ≤ poissonDev y q := by
  have hlU := hL.trans hU
  by_cases hyL : y < L
  · rw [min_eq_left (hyL.le.trans hlU),max_eq_left hyL.le]
    exact poissonDev_increases_rate_right hy (lt_of_le_of_lt hy hyL) hyL.le hL
  by_cases hUy : U < y
  · rw [min_eq_right hUy.le,max_eq_right hlU]
    exact poissonDev_decreases_left hq hU hUy.le
  rw [min_eq_left (le_of_not_gt hUy),max_eq_right (le_of_not_gt hyL),poissonDev_self]
  exact poissonDev_nonneg hy hq

def poissonCap : ℕ := 800*1024
noncomputable def poissonCellFit (j k : ℕ) : ℝ :=
  max (coarseIntensityLo j) (min (k:ℝ) (coarseIntensityHi poissonCap j))

noncomputable def poissonBox (j : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 1600, poissonMode k * exp (-a*poissonDev (k:ℝ) (poissonCellFit j k))

theorem poissonHead_le_box {j : ℕ} {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (hL : coarseIntensityLo j ≤ q) (hU : q ≤ coarseIntensityHi poissonCap j) :
    poissonTiltedHead q a ≤ poissonBox j a := by
  unfold poissonTiltedHead poissonBox
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (poissonMode_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (poissonDev_clamp_min (Nat.cast_nonneg k) hq hL hU) (by linarith))

/-- The fixed three rates and their two rational lower tangents for
the Poisson auxiliary bound, at the /32 mesh. -/
def PoissonSecantGuard : Prop := ∀ j : ℕ, 0 < j → j ≤ 906 → (j-1)^2 < poissonCap →
    poissonBox j (rateLo 10) ≤ (197/200:ℝ)*tangentLine (39/64) (rateLo 10) ∧
    poissonBox j (rateLo 32) ≤ (197/200:ℝ)*min
      (tangentLine (39/64) (rateLo 32)) (tangentLine (29/32) (rateLo 32)) ∧
    poissonBox j (rateLo 56) ≤ (197/200:ℝ)*tangentLine (29/32) (rateLo 56)

private theorem poissonBox_secant (j : ℕ) {q u v a : ℝ}
    (hq : 0 < q) (huv : u < v) (hua : u ≤ a) (hav : a ≤ v) (ha : 0 < a)
    (h₀ : poissonBox j u ≤ (197/200:ℝ)*tangentLine q u)
    (h₁ : poissonBox j v ≤ (197/200:ℝ)*tangentLine q v) :
    poissonBox j a ≤ (197/200:ℝ)*rateBound a := by
  let m := fun k : ℕ ↦ (200/197:ℝ)*poissonMode k
  let d := fun k : ℕ ↦ poissonDev (k:ℝ) (poissonCellFit j k)
  have he (x : ℝ) : rateMoment m d (Finset.range 1600) 0 x =
      (200/197:ℝ)*poissonBox j x := by
    unfold rateMoment poissonBox
    rw [add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [m,d]
    ring
  have hm : ∀ k ∈ Finset.range 1600, 0 ≤ m k :=
    fun k _ ↦ mul_nonneg (by norm_num) (poissonMode_nonneg k)
  have h0 : rateMoment m d (Finset.range 1600) 0 u ≤ tangentLine q u := by
    rw [he]
    linarith
  have h1 : rateMoment m d (Finset.range 1600) 0 v ≤ tangentLine q v := by
    rw [he]
    linarith
  have hf := secant_tangent_guard m d (Finset.range 1600) 0 q u v a hm hq huv hua hav ha h0 h1
  rw [he] at hf
  linarith

/-- The finite, scaled three-rate guard is enough for the whole
continuous Poisson-head domain used by the large-n transfer. -/
theorem poissonHeadGuard_of_secants (h : PoissonSecantGuard) : PoissonHeadGuard := by
  intro q a hq hq₁ ha ha₁
  have hc : q ≤ (poissonCap:ℝ)/1024 := by norm_num [poissonCap]; exact hq₁
  obtain ⟨j,hj,hj₁,hjcap,hL,hU⟩ :=
    coarse_intensity_grid_cover hq hc (by norm_num [poissonCap])
  obtain ⟨h0,h1,h2⟩ := h j hj hj₁ hjcap
  have h1l := h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 197/200))
  have h1r := h1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 197/200))
  refine (poissonHead_le_box (by linarith) hq hL hU).trans ?_
  by_cases hs : a ≤ rateLo 32
  · exact poissonBox_secant j (by norm_num) (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) hs (by linarith) h0 h1l
  · exact poissonBox_secant j (by norm_num) (by norm_num [rateLo])
      (le_of_not_ge hs) (by norm_num [rateLo]; linarith) (by linarith) h1r h2

#print axioms poissonDev_clamp_min
#print axioms poissonHeadGuard_of_secants
end AgrawalIV1
