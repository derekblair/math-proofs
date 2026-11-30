
namespace AgrawalIV1
open Real BigOperators

noncomputable def tangentLine (q a : ℝ) : ℝ := 3/q-1-a/q^3

/-- A rational tangent is below the square-root target. The proof is
the factorization t³−3t+2=(t−1)²(t+2), not differentiation. -/
theorem tangentLine_le_target {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    tangentLine q a ≤ rateBound a := by
  let s := sqrt a
  have hs : 0 < s := sqrt_pos.2 ha
  have hsq : s^2=a := sq_sqrt ha.le
  have h := mul_nonneg (sq_nonneg (s-q)) (show 0 ≤ s+2*q by positivity)
  have hf : (s-q)^2*(s+2*q)=s^3-3*q^2*s+2*q^3 := by ring
  rw [hf,pow_succ s 2,hsq] at h
  have he : tangentLine q a = (3*q^2-a)/q^3-1 := by
    unfold tangentLine
    field_simp [hq.ne']
    ring
  rw [he]
  unfold rateBound
  apply sub_le_sub_right
  apply (div_le_div_iff₀ (pow_pos hq _) hs).2
  change (3*q^2-a)*s ≤ 2*q^3
  linarith

section
variable {ι : Type*}
variable (m d : ι → ℝ)

noncomputable def rateMoment (S : Finset ι) (c a : ℝ) : ℝ :=
    (∑ k ∈ S, m k * exp (-a*d k)) + c

theorem rateMoment_chord (S : Finset ι) (c u v t : ℝ)
    (hm : ∀ k ∈ S, 0 ≤ m k) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    rateMoment m d S c ((1-t)*u+t*v) ≤ (1-t)*rateMoment m d S c u+t*rateMoment m d S c v := by
  have hx (k : ι) :
      exp (-((1-t)*u+t*v)*d k) ≤ (1-t)*exp (-u*d k)+t*exp (-v*d k) := by
    have h := convexOn_exp.2
      (show -u*d k ∈ Set.univ from Set.mem_univ _)
      (show -v*d k ∈ Set.univ from Set.mem_univ _)
      (sub_nonneg.mpr ht₁) ht (show (1-t)+t=1 by ring)
    simp only [smul_eq_mul] at h
    rwa [show (1-t)*(-u*d k)+t*(-v*d k) = -((1-t)*u+t*v)*d k by ring] at h
  have hsum :
      ∑ k ∈ S, m k * exp (-((1-t)*u+t*v)*d k) ≤
      ∑ k ∈ S, m k * ((1-t)*exp (-u*d k)+t*exp (-v*d k)) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hx k) (hm k hk)
  have hrewrite :
      (∑ k ∈ S, m k * ((1-t)*exp (-u*d k)+t*exp (-v*d k))) =
      (1-t)*(∑ k ∈ S, m k*exp (-u*d k)) +
        t*(∑ k ∈ S, m k*exp (-v*d k)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hrewrite] at hsum
  unfold rateMoment
  linarith only [hsum]

/-- Certify an entire closed rate interval from two numerical
comparisons against a common rational tangent. -/
theorem secant_tangent_guard (S : Finset ι) (c q u v a : ℝ)
    (hm : ∀ k ∈ S, 0 ≤ m k) (hq : 0 < q) (huv : u < v)
    (hua : u ≤ a) (hav : a ≤ v) (ha : 0 < a)
    (h₀ : rateMoment m d S c u ≤ tangentLine q u)
    (h₁ : rateMoment m d S c v ≤ tangentLine q v) :
    rateMoment m d S c a ≤ rateBound a := by
  let t := (a-u)/(v-u)
  have hvu : 0 < v-u := sub_pos.mpr huv
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hua) hvu.le
  have ht₁ : t ≤ 1 := (div_le_one hvu).2 (by linarith)
  have he : (1-t)*u+t*v=a := by
    dsimp [t]
    field_simp [hvu.ne']
    ring
  have h := rateMoment_chord m d S c u v t hm ht ht₁
  rw [he] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht₁))
    (mul_le_mul_of_nonneg_left h₁ ht)).trans ?_)
  have hl : (1-t)*tangentLine q u+t*tangentLine q v =
      tangentLine q ((1-t)*u+t*v) := by unfold tangentLine; ring
  rw [hl,he]
  exact tangentLine_le_target hq ha
end

#print axioms tangentLine_le_target
#print axioms secant_tangent_guard
end AgrawalIV1


namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

def tangentNumerator (q : ℚ) (A : ℕ) : ℤ :=
  ⌊(3/q-1-((A:ℚ)/65536)/q^3)*(2:ℚ)^80⌋

theorem tangentNumerator_sound (q : ℚ) (r : ℕ) :
    (tangentNumerator q (rateScaled r):ℝ)/(2:ℝ)^80 ≤ tangentLine (q:ℝ) (rateLo r) := by
  let A := rateScaled r
  let v : ℚ := (3/q-1-((A:ℚ)/65536)/q^3)*(2:ℚ)^80
  have h : ((⌊v⌋:ℤ):ℚ) ≤ v := Int.floor_le v
  have hR : ((((⌊v⌋:ℤ):ℚ)):ℝ) ≤ (v:ℝ) := Rat.cast_le.mpr h
  dsimp only [v] at hR
  push_cast at hR
  unfold tangentNumerator tangentLine
  rw [rateLo_eq_scaled]
  apply (div_le_iff₀ (by positivity)).2
  rw [show (2:ℝ)^16=65536 by norm_num]
  simpa [A] using hR

def secantRow (i j r : ℕ) : ℕ :=
  rowFastNumerator (blockHi i) r (fastCellMass i) (cellDev i j)

noncomputable def boxRateMoment (i j : ℕ) (a : ℝ) : ℝ :=
  rateMoment (selfModeCap (blockLo i))
    (fun k : ℕ ↦ countKL (blockHi i:ℝ) k
      (max (intensityLo j) (min (k:ℝ) (intensityHi (intensityCap i) j))))
    (Finset.range (min (blockHi i) 1599 +1)) ((1/2:ℝ)^64) a

private theorem boxRate_le_tangent_of_row (i j r : ℕ) (q : ℚ)
    (hj : 0 < j) (hjcap : (j-1)^2 < intensityCap i)
    (hnum : (secantRow i j r:ℤ) ≤ tangentNumerator q (rateScaled r)) :
    boxRateMoment i j (rateLo r) ≤ tangentLine (q:ℝ) (rateLo r) := by
  change censusEnvelope i j r ≤ _
  have h := censusEnvelope_le_rowFast i j r (fastCellMass i) (cellDev i j)
    (fun k _ ↦ modeMassFast_sound censusLogLo censusLogHi (blockLo i) k
      (fun l hl ↦ (censusLog_bounds l hl).1) (fun l hl ↦ (censusLog_bounds l hl).2)) (by
        intro k hk
        have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact cellDev_sound i j k hj hjcap (hn.trans (min_le_left _ _)))
  have hh : (secantRow i j r:ℝ) ≤ (tangentNumerator q (rateScaled r):ℝ) := by
    exact_mod_cast hnum
  exact h.trans ((div_le_div_of_nonneg_right hh (by positivity)).trans
    (tangentNumerator_sound q r))

/-- One row at the shared rate is compared to both rational tangents. -/
def SecantGuard (q₀ q₁ : ℚ) : Prop := ∀ i < 210, ∀ j : ℕ, 0 < j → j ≤ 1811 →
    (j-1)^2 < intensityCap i →
    (secantRow i j 10:ℤ) ≤ tangentNumerator q₀ (rateScaled 10) ∧
    (secantRow i j 32:ℤ) ≤ min (tangentNumerator q₀ (rateScaled 32))
      (tangentNumerator q₁ (rateScaled 32)) ∧
    (secantRow i j 56:ℤ) ≤ tangentNumerator q₁ (rateScaled 56)

private theorem boxRate_secant (i j : ℕ) (q : ℚ) (u v a : ℝ)
    (hq : 0 < q) (huv : u < v) (hua : u ≤ a) (hav : a ≤ v) (ha : 0 < a)
    (h₀ : boxRateMoment i j u ≤ tangentLine (q:ℝ) u)
    (h₁ : boxRateMoment i j v ≤ tangentLine (q:ℝ) v) :
    boxRateMoment i j a ≤ rateBound a := by
  unfold boxRateMoment at *
  exact secant_tangent_guard _ _ _ _ _ _ _ _ (fun _ _ ↦ selfModeCap_nonneg _ _)
    (by exact_mod_cast hq) huv hua hav ha h₀ h₁

/-- Continuous sparse-middle bound from only three checked rates per
intensity box. The row proposition remains a separate computation. -/
theorem middle_sparse_of_secants {n : ℕ} {p a : ℝ} {q₀ q₁ : ℚ}
    (hn : 0 < n) (hn' : n ≤ 54999)
    (hp : 0 < p) (hp₂ : p ≤ 1/2) (hvar : (n:ℝ)*p*(1-p) ≤ 400)
    (ha : 1/6 ≤ a) (ha₁ : a ≤ 7/8)
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hguard : SecantGuard q₀ q₁) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨i,hi,hL,hH⟩ := block_cover n hn hn'
  have hLambda := intensity_le_cap hL hH hp hp₂ hvar
  have hcap : intensityCap i ≤ 800*4096 := by
    unfold intensityCap
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hcapR : (intensityCap i:ℝ) ≤ 800*4096 := by exact_mod_cast hcap
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨j,hj,hj₁,hjcap,hlo,hhi⟩ := intensity_grid_cover (mul_pos hnr hp) hLambda hcap
  have hN : 0 < (blockHi i:ℝ) := lt_of_lt_of_le hnr (by exact_mod_cast hH)
  have hm : min (j*j) (intensityCap i) ≤ blockHi i*2048 :=
    (min_le_right _ _).trans (by unfold intensityCap; exact min_le_left _ _)
  have hmR : (min (j*j) (intensityCap i):ℝ) ≤ (blockHi i:ℝ)*2048 := by exact_mod_cast hm
  have hupper : intensityHi (intensityCap i) j < (blockHi i:ℝ) := by
    unfold intensityHi
    linarith
  have ha₀ : 0 < a := by linarith
  have hm := binomial_middle_le_block (a:=a) (a₀:=a) hn hL hH hp (by linarith)
    (by linarith) hlo hhi hupper ha₀.le le_rfl ha (by linarith)
  change _ ≤ boxRateMoment i j a at hm
  obtain ⟨h0,h1,h2⟩ := hguard i hi j hj hj₁ hjcap
  have hh0 := boxRate_le_tangent_of_row i j 10 q₀ hj hjcap h0
  have hh1 := boxRate_le_tangent_of_row i j 32 q₀ hj hjcap
    (h1.trans (min_le_left _ _))
  have hh1' := boxRate_le_tangent_of_row i j 32 q₁ hj hjcap
    (h1.trans (min_le_right _ _))
  have hh2 := boxRate_le_tangent_of_row i j 56 q₁ hj hjcap h2
  by_cases hh : a ≤ rateLo 32
  · exact hm.trans (boxRate_secant i j q₀ _ _ _ hq₀ (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) hh ha₀ hh0 hh1)
  · exact hm.trans (boxRate_secant i j q₁ _ _ _ hq₁ (by norm_num [rateLo])
      (le_of_not_ge hh) (by norm_num [rateLo]; linarith) ha₀ hh1' hh2)

#print axioms tangentNumerator_sound
#print axioms middle_sparse_of_secants
end AgrawalIV1
