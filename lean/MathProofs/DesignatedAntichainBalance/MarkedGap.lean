import MathProofs.DesignatedAntichainBalance.MarkedGapPolytope
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# All-Moment Harmonic Inequality and Moment-Cone Cuts for Actual Marked Gaps

Completes Engine B (`balance-marked-gap-all-moments.md`, `balance-nine-actual-marked-gaps.md`,
`balance-unilateral-triple-pin-moment-cone.md`) unconditionally on `orderPolytope Q` for any finite
poset `Q`:
- `polyExpect_gap_rpow`: layer-cake identity `E_Q[G_E^r] = ∫_{Ioi 0} r t^(r-1) S_E(t) dt` (`r > 0`),
- `polyExpect_gap_rpow_pos`: `0 < E_Q[G_E^r]` whenever `∀ d ∈ E, d < m₀`,
- `marked_gap_all_moment_harmonic`: for any finite family `E : Fin k → Finset Q` (`k ≥ 1`,
  `∀ i, ∀ d ∈ E i, d < m₀`) and any real `r > 0`,
  `(∑ i, (E_Q[G_{E i}^r])^(-(1/r)))⁻¹ ≤ (E_Q[G_{⋃ E i}^r])^(1/r)`,
- `marked_gap_rank1_harmonic` & `marked_gap_rank1_product`: `r = 1` harmonic and product cuts,
- `marked_gap_rank2_harmonic` & `marked_gap_rank2_two`: `r = 2` square-root harmonic cuts,
- `marked_gap_sq_le_two_sq_mean`: `E_Q[G_E^2] ≤ 2 * (E_Q[G_E])^2`,
- `marked_gap_quad_envelope`: `Q_i * C ≤ (C + S_i)^2`,
- `marked_gap_cauchy_sq`: general Cauchy-Schwarz on `orderPolytope Q`,
- `marked_gap_reverse_moment`: `W_ij^2 * C ≤ 4 * (C + S_i)^2 * W_ji`,
- `marked_gap_pure_pair_cauchy`: `(D_ij + K_ij)^2 ≤ 4 * A_i * K_ij` and `L_i^2 ≤ 4 * C * A_i`.
-/

namespace DesignatedAntichainBalance

open Finset MeasureTheory Set PosetSharedMiddle
open scoped ENNReal

section OneDimMatchedExponential

/-- Integrability of `t ↦ r * t^(r-1) * exp(-(c * t))` on `(0, ∞)` (`r > 0, c > 0`). -/
theorem integrableOn_rpow_exp_mul {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => r * t ^ (r - 1) * Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume := by
  have hgam : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (r - 1)) (Ioi (0 : ℝ)) volume :=
    Real.GammaIntegral_convergent hr
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ (r - 1))
      (Ioi (0 : ℝ)) volume := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (r - 1)) 0 hc).2 (by simpa using hgam)
    simpa [Function.comp_def] using h
  have hconst : IntegrableOn
      (fun t : ℝ => (r * c ^ (-(r - 1))) * (Real.exp (-(c * t)) * (c * t) ^ (r - 1)))
      (Ioi (0 : ℝ)) volume := hcomp.const_mul _
  refine hconst.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  dsimp only
  rw [Real.mul_rpow hc.le ht0.le]
  have hcancel : c ^ (-(r - 1)) * c ^ (r - 1) = 1 := by
    rw [← Real.rpow_add hc]; simp
  calc (r * c ^ (-(r - 1))) * (Real.exp (-(c * t)) * (c ^ (r - 1) * t ^ (r - 1)))
      = r * (c ^ (-(r - 1)) * c ^ (r - 1)) * t ^ (r - 1) * Real.exp (-(c * t)) := by ring
    _ = r * t ^ (r - 1) * Real.exp (-(c * t)) := by rw [hcancel, mul_one]

/-- Exact value `∫_{Ioi 0} r * t^(r-1) * exp(-(c * t)) = Γ(r + 1) / c^r` (`r > 0, c > 0`). -/
theorem integral_rpow_exp_mul {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t)) =
      Real.Gamma (r + 1) / c ^ r := by
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => r * u ^ (r - 1) * Real.exp (-u)) 0 hc
  simp only [mul_zero, smul_eq_mul] at h1
  have hlhs : (∫ t in Ioi (0 : ℝ), r * (c * t) ^ (r - 1) * Real.exp (-(c * t))) =
      c ^ (r - 1) * ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [Real.mul_rpow hc.le ht0.le]; ring
  have hrhs : (∫ u in Ioi (0 : ℝ), r * u ^ (r - 1) * Real.exp (-u)) = Real.Gamma (r + 1) := by
    have hgam := Real.Gamma_eq_integral hr
    rw [Real.Gamma_add_one hr.ne', hgam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [hlhs, hrhs] at h1
  have hcpow : c ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hinv : c⁻¹ * Real.Gamma (r + 1) / c ^ (r - 1) = Real.Gamma (r + 1) / c ^ r := by
    have hmul : c * c ^ (r - 1) = c ^ r := by
      calc c * c ^ (r - 1) = c ^ (1 : ℝ) * c ^ (r - 1) := by rw [Real.rpow_one]
        _ = c ^ (1 + (r - 1)) := (Real.rpow_add hc _ _).symm
        _ = c ^ r := by ring_nf
    rw [div_eq_div_iff hcpow (Real.rpow_pos_of_pos hc r).ne']
    calc c⁻¹ * Real.Gamma (r + 1) * c ^ r
        = c⁻¹ * Real.Gamma (r + 1) * (c * c ^ (r - 1)) := by rw [hmul]
      _ = (c⁻¹ * c) * Real.Gamma (r + 1) * c ^ (r - 1) := by ring
      _ = Real.Gamma (r + 1) * c ^ (r - 1) := by rw [inv_mul_cancel₀ hc.ne', one_mul]
  calc (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t)))
      = (c ^ (r - 1) * ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t))) /
          c ^ (r - 1) := by rw [mul_div_cancel_left₀ _ hcpow]
    _ = c⁻¹ * Real.Gamma (r + 1) / c ^ (r - 1) := by rw [h1]
    _ = Real.Gamma (r + 1) / c ^ r := hinv

private lemma integrableOn_rpow_bounded_antitone {S : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hSnn : ∀ t, 0 ≤ S t) (hSle1 : ∀ t, S t ≤ 1)
    (hSanti : Antitone S) (hSzero : ∀ t, 1 < t → S t = 0) :
    IntegrableOn (fun t : ℝ => r * t ^ (r - 1) * S t) (Ioi (0 : ℝ)) volume := by
  have h01 : IntegrableOn (fun t : ℝ => r * t ^ (r - 1) * S t) (Ioc (0 : ℝ) 1) volume := by
    have hdom : IntegrableOn (fun t : ℝ => r * t ^ (r - 1)) (Ioc (0 : ℝ) 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul r
    refine hdom.mono' (((measurable_const.mul (measurable_id.pow_const _)).mul
      hSanti.measurable).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    have hpos : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_of_nonneg (mul_nonneg hpos (hSnn t))]
    exact mul_le_of_le_one_right hpos (hSle1 t)
  have h1inf : IntegrableOn (fun t : ℝ => r * t ^ (r - 1) * S t) (Ioi (1 : ℝ)) volume := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi 1) volume).congr_fun
      (fun t ht => by simp [hSzero t ht]) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h01.union h1inf

/-- **Single-Crossing Prefix Dominance** for a bounded log-concave survival function `S` matched
in `r`-th moment to `t ↦ exp(-(c * t))`: for every `u ≥ 0`,
`0 ≤ ∫ t in Ioc 0 u, r * t^(r-1) * (S t - exp(-(c * t)))`. -/
theorem logConcave_prefix_integral_nonneg {S : ℝ → ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hS0 : S 0 = 1) (hSnn : ∀ t, 0 ≤ S t) (hSle1 : ∀ t, S t ≤ 1)
    (hSanti : Antitone S) (hSzero : ∀ t, 1 < t → S t = 0)
    (hSlc : ∀ t₁ t₂ θ : ℝ, 0 < θ → θ < 1 →
      S t₁ ^ (1 - θ) * S t₂ ^ θ ≤ S ((1 - θ) * t₁ + θ * t₂))
    (hmatch : ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * S t =
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t)))
    {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ∫ t in Ioc (0 : ℝ) u, r * t ^ (r - 1) * (S t - Real.exp (-(c * t))) := by
  let g (t : ℝ) : ℝ := r * t ^ (r - 1) * (S t - Real.exp (-(c * t)))
  have hSint := integrableOn_rpow_bounded_antitone hr hSnn hSle1 hSanti hSzero
  have hEint := integrableOn_rpow_exp_mul hr hc
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    (hSint.sub hEint).congr_fun (fun t _ => by dsimp only [g, Pi.sub_apply]; ring) measurableSet_Ioi
  have htotal0 : ∫ t in Ioi (0 : ℝ), g t = 0 := by
    have heq : (∫ t in Ioi (0 : ℝ), g t) =
        (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * S t) -
        (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t))) := by
      rw [← integral_sub hSint hEint]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [g]; ring
    rw [heq, hmatch, sub_self]
  let A : Set ℝ := {t : ℝ | 0 < t ∧ S t ≤ Real.exp (-(c * t))}
  have hA_ne : A.Nonempty := ⟨2, by norm_num, by rw [hSzero 2 (by norm_num)]; positivity⟩
  have hA_bdd : BddBelow A := ⟨0, fun t ht => ht.1.le⟩
  have hA_up : ∀ {t₁ t₂ : ℝ}, t₁ ∈ A → t₁ < t₂ → S t₂ ≤ Real.exp (-(c * t₂)) := by
    intro t₁ t₂ ⟨ht₁_pos, ht₁_le⟩ h12
    have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos h12
    let θ : ℝ := t₁ / t₂
    have hθ0 : 0 < θ := div_pos ht₁_pos ht₂_pos
    have hθ1 : θ < 1 := (div_lt_one ht₂_pos).2 h12
    have hcomb : (1 - θ) * 0 + θ * t₂ = t₁ := by
      simp [θ, div_mul_cancel₀ _ ht₂_pos.ne']
    have hlc := hSlc 0 t₂ θ hθ0 hθ1
    rw [hS0, Real.one_rpow, one_mul, hcomb] at hlc
    have hexp_eq : Real.exp (-(c * t₁)) = Real.exp (-(c * t₂)) ^ θ := by
      rw [← Real.exp_mul]; congr 1
      dsimp only [θ]; field_simp [ht₂_pos.ne']
    have hpow_le : S t₂ ^ θ ≤ Real.exp (-(c * t₂)) ^ θ :=
      hlc.trans (ht₁_le.trans (le_of_eq hexp_eq))
    exact (Real.rpow_le_rpow_iff (hSnn t₂) (Real.exp_pos _).le hθ0).1 hpow_le
  let t₀ : ℝ := sInf A
  by_cases hut : u ≤ t₀
  · rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
    have hlt : t < t₀ := lt_of_lt_of_le ht.2 hut
    have hnotA : t ∉ A := fun hmem => not_lt.2 (csInf_le hA_bdd hmem) hlt
    have hgt : Real.exp (-(c * t)) < S t := by
      by_contra hle; push Not at hle; exact hnotA ⟨ht.1, hle⟩
    exact mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)) (by linarith)
  · push Not at hut
    have hsplit : (∫ t in Ioc (0 : ℝ) u, g t) + (∫ t in Ioi u, g t) =
        ∫ t in Ioi (0 : ℝ), g t := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set (Set.Ioi_subset_Ioi hu)),
        Set.Ioc_union_Ioi_eq_Ioi hu]
    have htail_nonpos : ∫ t in Ioi u, g t ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
      have ht_gt : t₀ < t := lt_trans hut ht
      obtain ⟨t₁, ht₁A, ht₁_lt⟩ := (csInf_lt_iff hA_bdd hA_ne).1 ht_gt
      have hle := hA_up ht₁A ht₁_lt
      have ht_pos : 0 < t := lt_of_le_of_lt hu ht
      have hfac : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht_pos.le _)
      exact mul_nonpos_of_nonneg_of_nonpos hfac (sub_nonpos.2 hle)
    show 0 ≤ ∫ t in Ioc (0 : ℝ) u, g t
    linarith

/-- **Antitone-Weight Replacement Inequality** via Tonelli layer-cake integration: replacing `S`
by its `r`-th-moment-matched exponential `exp(-(c * t))` inside `∫_{Ioi 0} r t^(r-1) S(t) K(t) dt`
can only decrease the integral whenever `K` is bounded, nonnegative, and antitone. -/
theorem integral_rpow_sub_exp_mul_antitone_nonneg {S K : ℝ → ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (hS0 : S 0 = 1) (hSnn : ∀ t, 0 ≤ S t) (hSle1 : ∀ t, S t ≤ 1)
    (hSanti : Antitone S) (hSzero : ∀ t, 1 < t → S t = 0)
    (hSlc : ∀ t₁ t₂ θ : ℝ, 0 < θ → θ < 1 →
      S t₁ ^ (1 - θ) * S t₂ ^ θ ≤ S ((1 - θ) * t₁ + θ * t₂))
    (hmatch : ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * S t =
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t)))
    (hKnn : ∀ t, 0 ≤ K t) (hKanti : Antitone K) :
    0 ≤ ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * (S t - Real.exp (-(c * t))) * K t := by
  let g (t : ℝ) : ℝ := r * t ^ (r - 1) * (S t - Real.exp (-(c * t)))
  have hSint := integrableOn_rpow_bounded_antitone hr hSnn hSle1 hSanti hSzero
  have hEint := integrableOn_rpow_exp_mul hr hc
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    (hSint.sub hEint).congr_fun (fun t _ => by dsimp only [g, Pi.sub_apply]; ring) measurableSet_Ioi
  have htotal0 : ∫ t in Ioi (0 : ℝ), g t = 0 := by
    have heq : (∫ t in Ioi (0 : ℝ), g t) =
        (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * S t) -
        (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c * t))) := by
      rw [← integral_sub hSint hEint]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [g]; ring
    rw [heq, hmatch, sub_self]
  by_cases hK0 : K 0 = 0
  · have hzero : ∀ t ∈ Ioi (0 : ℝ), g t * K t = 0 := fun t ht => by
      have h1 : K t ≤ 0 := hK0 ▸ hKanti ht.le
      have h2 : K t = 0 := le_antisymm h1 (hKnn t)
      simp [h2]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
  have hK0_pos : 0 < K 0 := lt_of_le_of_ne (hKnn 0) (Ne.symm hK0)
  -- Apply Fubini on `((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 (K 0))))`!
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let μy : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (K 0))
  let F : ℝ → ℝ → ℝ := fun t y => if y < K t then g t else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μt.prod μy) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < K p.1} :=
      measurableSet_lt measurable_snd (hKanti.measurable.comp measurable_fst)
    have hg_meas : Measurable g :=
      (measurable_const.mul (measurable_id.pow_const _)).mul
        (hSanti.measurable.sub (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id).neg))
    exact ((hg_meas.comp measurable_fst).indicator hset).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun p => by
        by_cases hp : p.2 < K p.1 <;> simp [Function.uncurry, F, hp])
  have hF_int : Integrable (Function.uncurry F) (μt.prod μy) := by
    have hdom : Integrable (fun p : ℝ × ℝ => |g p.1| * (1 : ℝ)) (μt.prod μy) :=
      hg_int.norm.mul_prod (integrableOn_const (by simp : volume (Ioo (0 : ℝ) (K 0)) ≠ ∞))
    refine hdom.mono' hF_meas (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry, F]
    split_ifs <;> simp
  have hswap := integral_integral_swap (μ := μt) (ν := μy) hF_int
  have hlhs : (∫ t, ∫ y, F t y ∂μy ∂μt) = ∫ t in Ioi (0 : ℝ), g t * K t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hKt_le : K t ≤ K 0 := hKanti ht.le
    have hKt_nn : 0 ≤ K t := hKnn t
    have hset : (Ioo (0 : ℝ) (K 0)) ∩ {y : ℝ | y < K t} = Ioo (0 : ℝ) (K t) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_of_lt_of_le h2 hKt_le⟩, h2⟩⟩
    have heq : (fun y : ℝ => F t y) = ({y : ℝ | y < K t}).indicator (fun _ => g t) := by
      funext y; by_cases hy : y < K t <;> simp [F, hy]
    have hmeas_lt : MeasurableSet {y : ℝ | y < K t} :=
      measurableSet_lt measurable_id measurable_const
    calc (∫ y in Ioo (0 : ℝ) (K 0), F t y)
        = ∫ y in Ioo (0 : ℝ) (K 0) ∩ {y : ℝ | y < K t}, g t := by
          rw [heq, setIntegral_indicator hmeas_lt]
      _ = ∫ _y in Ioo (0 : ℝ) (K t), g t := by rw [hset]
      _ = (volume (Ioo (0 : ℝ) (K t))).toReal * g t := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = g t * K t := by
          rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hKt_nn, mul_comm]
  rw [← hlhs, hswap]
  refine setIntegral_nonneg measurableSet_Ioo fun y hy => ?_
  let U : Set ℝ := {t : ℝ | 0 < t ∧ y < K t}
  have heq_in : (∫ t in Ioi (0 : ℝ), F t y) = ∫ t in U, g t := by
    have hU_eq : Ioi (0 : ℝ) ∩ {t : ℝ | y < K t} = U := by ext t; simp [U]
    have hmeas : MeasurableSet {t : ℝ | y < K t} :=
      measurableSet_lt measurable_const hKanti.measurable
    have heq : (fun t : ℝ => F t y) = ({t : ℝ | y < K t}).indicator g := by
      funext t; by_cases ht : y < K t <;> simp [F, ht]
    rw [heq, setIntegral_indicator hmeas, hU_eq]
  rw [heq_in]
  by_cases hUne : U.Nonempty
  · by_cases hUbdd : BddAbove U
    · let u : ℝ := sSup U
      have hu_nn : 0 ≤ u := by
        obtain ⟨t₁, ht₁⟩ := hUne
        exact ht₁.1.le.trans (le_csSup hUbdd ht₁)
      have hsub1 : Ioo (0 : ℝ) u ⊆ U := by
        intro t ht
        obtain ⟨t₁, ht₁U, ht_lt⟩ := (lt_csSup_iff hUbdd hUne).1 ht.2
        exact ⟨ht.1, lt_of_lt_of_le ht₁U.2 (hKanti ht_lt.le)⟩
      have hsub2 : U ⊆ Ioc (0 : ℝ) u := fun t ht => ⟨ht.1, le_csSup hUbdd ht⟩
      have hae : (U : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) u := by
        have h1 : (Ioo (0 : ℝ) u : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) u := Ioo_ae_eq_Ioc
        refine Filter.EventuallyEq.trans ?_ h1
        rw [Filter.EventuallyEq, ae_iff]
        have hdiff : {t : ℝ | (t ∈ U) ≠ (t ∈ Ioo (0 : ℝ) u)} ⊆ {u} := by
          intro t ht
          by_cases htu : t = u
          · exact htu
          · exfalso; apply ht; apply propext
            exact ⟨fun h => ⟨(hsub2 h).1, lt_of_le_of_ne (hsub2 h).2 htu⟩, fun h => hsub1 h⟩
        exact measure_mono_null hdiff (measure_singleton u)
      rw [setIntegral_congr_set hae]
      exact logConcave_prefix_integral_nonneg hr hc hS0 hSnn hSle1 hSanti hSzero hSlc hmatch hu_nn
    · -- `U` is unbounded above: since `K` is antitone, `U = Ioi 0`!
      have hU_eq : U = Ioi (0 : ℝ) := by
        apply Set.Subset.antisymm (fun t ht => ht.1)
        intro t ht
        have hnot := hUbdd
        rw [bddAbove_def] at hnot; push Not at hnot
        obtain ⟨t₁, ht₁U, ht_lt⟩ := hnot t
        exact ⟨ht, lt_of_lt_of_le ht₁U.2 (hKanti ht_lt.le)⟩
      rw [hU_eq, htotal0]
  · rw [Set.not_nonempty_iff_eq_empty.1 hUne, setIntegral_empty]

end OneDimMatchedExponential

section MarkedGapMainTheorems

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- Layer-cake `r`-th moment identity on `orderPolytope Q` for any real `r > 0`. -/
theorem polyExpect_gap_rpow {r : ℝ} (hr : 0 < r) (m₀ : Q) (E : Finset Q)
    (hE : ∀ d ∈ E, d ≤ m₀) :
    polyExpect (fun x => gap m₀ E x ^ r) =
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * gapSurvival m₀ E t := by
  have hzero_tail : (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * gapSurvival m₀ E t) =
      ∫ t in Ioo (0 : ℝ) 1, r * t ^ (r - 1) * gapSurvival m₀ E t := by
    have hint := integrableOn_rpow_bounded_antitone hr (gapSurvival_nonneg m₀ E)
      (gapSurvival_le_one m₀ E) (gapSurvival_antitone m₀ E)
      (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ E ht)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))
        (fun t ht => by simp [gapSurvival_eq_zero_of_one_lt m₀ E ht]),
      integral_zero, add_zero, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hzero_tail]
  let μx : Measure (Q → ℝ) := volume.restrict (orderPolytope Q)
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : (Q → ℝ) → ℝ → ℝ := fun x t => if t ≤ gap m₀ E x then r * t ^ (r - 1) else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μx.prod μt) := by
    have hset : MeasurableSet {p : (Q → ℝ) × ℝ | p.2 ≤ gap m₀ E p.1} :=
      measurableSet_le measurable_snd ((continuous_gap m₀ E).measurable.comp measurable_fst)
    have hfn : Measurable fun p : (Q → ℝ) × ℝ => r * p.2 ^ (r - 1) :=
      measurable_const.mul (measurable_snd.pow_const _)
    exact (hfn.indicator hset).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun p => by
        by_cases hp : p.2 ≤ gap m₀ E p.1 <;> simp [Function.uncurry, F, hp])
  have hF_int : Integrable (Function.uncurry F) (μx.prod μt) := by
    have hdom_t0 : IntegrableOn (fun t : ℝ => r * t ^ (r - 1)) (Ioc (0 : ℝ) 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul r
    have hdom_t : IntegrableOn (fun t : ℝ => r * t ^ (r - 1)) (Ioo (0 : ℝ) 1) volume :=
      hdom_t0.mono_set Set.Ioo_subset_Ioc_self
    have hdom : Integrable (fun p : (Q → ℝ) × ℝ => (1 : ℝ) * (r * p.2 ^ (r - 1))) (μx.prod μt) :=
      (integrableOn_const volume_orderPolytope_ne_top).mul_prod hdom_t
    refine hdom.mono' hF_meas ?_
    have hmem : ∀ᵐ p : (Q → ℝ) × ℝ ∂(μx.prod μt), p ∈ orderPolytope Q ×ˢ Ioo (0 : ℝ) 1 := by
      dsimp only [μx, μt]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_orderPolytope.prod measurableSet_Ioo)
    filter_upwards [hmem] with p ⟨_, ht⟩
    show ‖F p.1 p.2‖ ≤ (1 : ℝ) * (r * p.2 ^ (r - 1))
    have hnn : 0 ≤ r * p.2 ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)
    dsimp only [F]; split_ifs
    · rw [Real.norm_of_nonneg hnn, one_mul]
    · rw [norm_zero, one_mul]; exact hnn
  have hswap := integral_integral_swap (μ := μx) (ν := μt) hF_int
  have hlhs : (∫ x, ∫ t, F x t ∂μt ∂μx) = ∫ x in orderPolytope Q, gap m₀ E x ^ r := by
    refine setIntegral_congr_fun measurableSet_orderPolytope fun x hx => ?_
    have hg0 : 0 ≤ gap m₀ E x := gap_nonneg hE hx
    have hg1 : gap m₀ E x ≤ 1 := gap_le_one hx
    have hset : Ioo (0 : ℝ) 1 ∩ {t : ℝ | t ≤ gap m₀ E x} = Ioc (0 : ℝ) (gap m₀ E x) \ {1} := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_sdiff,
        Set.mem_Ioc, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b.ne⟩,
             fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, lt_of_le_of_ne (c.trans hg1) b⟩, c⟩⟩
    have heq : (fun t : ℝ => F x t) =
        ({t : ℝ | t ≤ gap m₀ E x}).indicator (fun t => r * t ^ (r - 1)) := by
      funext t; by_cases ht : t ≤ gap m₀ E x <;> simp [F, ht]
    have hmeas_le : MeasurableSet {t : ℝ | t ≤ gap m₀ E x} :=
      measurableSet_le measurable_id measurable_const
    calc (∫ t in Ioo (0 : ℝ) 1, F x t)
        = ∫ t in Ioo (0 : ℝ) 1 ∩ {t : ℝ | t ≤ gap m₀ E x}, r * t ^ (r - 1) := by
          rw [heq, setIntegral_indicator hmeas_le]
      _ = ∫ t in Ioc (0 : ℝ) (gap m₀ E x) \ {1}, r * t ^ (r - 1) := by rw [hset]
      _ = ∫ t in Ioc (0 : ℝ) (gap m₀ E x), r * t ^ (r - 1) :=
          setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton 1))
      _ = ∫ t in (0 : ℝ)..(gap m₀ E x), r * t ^ (r - 1) :=
          (intervalIntegral.integral_of_le hg0).symm
      _ = r * ∫ t in (0 : ℝ)..(gap m₀ E x), t ^ (r - 1) := intervalIntegral.integral_const_mul _ _
      _ = gap m₀ E x ^ r := by
          rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hr.ne',
            sub_zero, mul_div_cancel₀ _ hr.ne']
  have hrhs : (∫ t, ∫ x, F x t ∂μx ∂μt) =
      ∫ t in Ioo (0 : ℝ) 1,
        r * t ^ (r - 1) * (volume (orderPolytope Q ∩ {x | t ≤ gap m₀ E x})).toReal := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    have heq : (fun x : Q → ℝ => F x t) =
        ({x : Q → ℝ | t ≤ gap m₀ E x}).indicator (fun _ => r * t ^ (r - 1)) := by
      funext x; by_cases hx : t ≤ gap m₀ E x <;> simp [F, hx]
    rw [heq, setIntegral_indicator
      (measurableSet_le measurable_const (continuous_gap m₀ E).measurable),
      setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  unfold polyExpect gapSurvival polyProb
  rw [← hlhs, hswap, hrhs, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring

/-- Strict positivity of every positive moment `E_Q[G_E^r] > 0` whenever `∀ d ∈ E, d < m₀`. -/
theorem polyExpect_gap_rpow_pos {r : ℝ} (hr : 0 < r) (m₀ : Q) (E : Finset Q)
    (hE : ∀ d ∈ E, d < m₀) : 0 < polyExpect (fun x => gap m₀ E x ^ r) := by
  -- First `0 < polyExpect (gap m₀ E)` directly from `card_linExt_addSlot1`!
  have hmean_pos : 0 < polyExpect (gap m₀ E) := by
    have hcard := card_linExt_addSlot1 m₀ E hE
    have hpos1 : (0 : ℝ) < (Nat.card (LinExt (AddSlot1 Q m₀ E hE)) : ℝ) := by
      exact_mod_cast card_linExt_pos (α := AddSlot1 Q m₀ E hE)
    have hpos2 : (0 : ℝ) < ((Fintype.card Q + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q) : ℝ) :=
      mul_pos (by positivity) (by exact_mod_cast card_linExt_pos (α := Q))
    nlinarith
  have hnn : 0 ≤ polyExpect (fun x => gap m₀ E x ^ r) := by
    unfold polyExpect
    refine div_nonneg ?_ volume_orderPolytope_toReal_pos.le
    exact setIntegral_nonneg measurableSet_orderPolytope fun x hx =>
      Real.rpow_nonneg (gap_nonneg (fun d hd => (hE d hd).le) hx) r
  by_contra hle; push Not at hle
  have hzero : ∫ x in orderPolytope Q, gap m₀ E x ^ r = 0 := by
    have heq : polyExpect (fun x => gap m₀ E x ^ r) = 0 := le_antisymm hle hnn
    unfold polyExpect at heq
    exact (div_eq_zero_iff.1 heq).resolve_right volume_orderPolytope_toReal_pos.ne'
  have hint : IntegrableOn (fun x => gap m₀ E x ^ r) (orderPolytope Q) volume :=
    ((continuous_gap m₀ E).rpow_const fun _ => Or.inr hr.le).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have hae : (fun x => gap m₀ E x ^ r) =ᵐ[volume.restrict (orderPolytope Q)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_orderPolytope fun x hx =>
        Real.rpow_nonneg (gap_nonneg (fun d hd => (hE d hd).le) hx) r) hint).1 hzero
  have hae0 : (gap m₀ E) =ᵐ[volume.restrict (orderPolytope Q)] 0 := by
    filter_upwards [hae, ae_restrict_of_forall_mem measurableSet_orderPolytope
      fun x hx => gap_nonneg (fun d hd => (hE d hd).le) hx] with x hx0 hgx
    have h1 : gap m₀ E x ^ r = 0 := hx0
    exact (Real.rpow_eq_zero hgx hr.ne').1 h1
  have hmean0 : polyExpect (gap m₀ E) = 0 := by
    unfold polyExpect; rw [integral_congr_ae hae0]; simp
  linarith

/-- **All-Moment Harmonic Inequality for Actual Marked Gaps** (`balance-marked-gap-all-moments.md`):
for any `k ≥ 1` lower-marked subsets `E i ⊆ {d | d < m₀}` with union `B_E = ⋃ i, E i`
(so `gap m₀ B_E = min_i gap m₀ (E i)`) and any real `r > 0`:
`(∑ i, (E_Q[G_{E i}^r])^(-(1/r)))⁻¹ ≤ (E_Q[G_{B_E}^r])^(1/r)`. -/
theorem marked_gap_all_moment_harmonic [DecidableEq Q] {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    (m₀ : Q) (E : Fin k → Finset Q) (hE : ∀ i, ∀ d ∈ E i, d < m₀) :
    (∑ i : Fin k, (polyExpect (fun x => gap m₀ (E i) x ^ r) ^ (1 / r))⁻¹)⁻¹ ≤
      polyExpect (fun x => gap m₀ (Finset.univ.biUnion E) x ^ r) ^ (1 / r) := by
  let B_E : Finset Q := Finset.univ.biUnion E
  have hBE : ∀ d ∈ B_E, d < m₀ := by
    intro d hd; obtain ⟨i, _, hdi⟩ := Finset.mem_biUnion.1 hd; exact hE i d hdi
  have hM_pos : ∀ i : Fin k, 0 < polyExpect (fun x => gap m₀ (E i) x ^ r) ^ (1 / r) := fun i =>
    Real.rpow_pos_of_pos (polyExpect_gap_rpow_pos hr m₀ (E i) (hE i)) _
  have hG_pos : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c (i : Fin k) : ℝ :=
    Real.Gamma (r + 1) ^ (1 / r) / (polyExpect (fun x => gap m₀ (E i) x ^ r) ^ (1 / r))
  have hc_pos : ∀ i : Fin k, 0 < c i := fun i => div_pos (Real.rpow_pos_of_pos hG_pos _) (hM_pos i)
  have hmatch : ∀ i : Fin k,
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * gapSurvival m₀ (E i) t =
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(c i * t)) := by
    intro i
    rw [← polyExpect_gap_rpow hr m₀ (E i) (fun d hd => (hE i d hd).le),
      integral_rpow_exp_mul hr (hc_pos i)]
    have hc_pow : c i ^ r = Real.Gamma (r + 1) / polyExpect (fun x => gap m₀ (E i) x ^ r) := by
      dsimp only [c]
      rw [Real.div_rpow (Real.rpow_nonneg hG_pos.le _) (hM_pos i).le,
        ← Real.rpow_mul hG_pos.le, ← Real.rpow_mul (polyExpect_gap_rpow_pos hr m₀ (E i) (hE i)).le,
        one_div_mul_cancel hr.ne', Real.rpow_one, Real.rpow_one]
    rw [hc_pow, div_div_cancel₀ hG_pos.ne']
  -- Step 1: By joint tail association, `gapSurvival m₀ B_E t ≥ ∏ i, gapSurvival m₀ (E i) t`:
  have hsurv_ge : ∀ t : ℝ, (∏ i : Fin k, gapSurvival m₀ (E i) t) ≤ gapSurvival m₀ B_E t := by
    intro t
    have hassoc := prob_all_gap_ge_prod m₀ E hE (fun _ => t)
    refine hassoc.trans (le_of_eq ?_)
    unfold gapSurvival polyProb; congr 3
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hall⟩
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      refine ⟨hx, ?_⟩
      rw [gap_biUnion hne E hx, Finset.le_inf'_iff]
      intro i _; exact hall i
    · rintro ⟨hx, hbi⟩
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      rw [gap_biUnion hne E hx, Finset.le_inf'_iff] at hbi
      exact ⟨hx, fun i => hbi i (Finset.mem_univ i)⟩
  -- Step 2: Replace `gapSurvival m₀ (E i)` by `exp(-(c i * t))` one index at a time (`j = 0..k`):
  let mix (j : ℕ) (t : ℝ) : ℝ :=
    ∏ i : Fin k, if i.val < j then Real.exp (-(c i * t)) else gapSurvival m₀ (E i) t
  have hmix_step : ∀ j : ℕ, j < k →
      (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix (j + 1) t) ≤
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix j t := by
    intro j hj
    let j0 : Fin k := ⟨j, hj⟩
    let K (t : ℝ) : ℝ :=
      ∏ i ∈ Finset.univ.erase j0,
        if i.val < j then Real.exp (-(c i * t)) else gapSurvival m₀ (E i) t
    have hK_nn : ∀ t, 0 ≤ K t := fun t => Finset.prod_nonneg fun i _ => by
      split_ifs; exact (Real.exp_pos _).le; exact gapSurvival_nonneg _ _ _
    have hK_le1 : ∀ t, 0 ≤ t → K t ≤ 1 := fun t ht => by
      calc K t ≤ ∏ _i ∈ Finset.univ.erase j0, (1 : ℝ) :=
            Finset.prod_le_prod₀
              (fun i _ => by split_ifs; exact (Real.exp_pos _).le; exact gapSurvival_nonneg _ _ _)
              (fun i _ => by
                split_ifs
                · exact Real.exp_le_one_iff.2 (by nlinarith [hc_pos i])
                · exact gapSurvival_le_one _ _ _)
        _ = 1 := Finset.prod_const_one
    have hK_anti : Antitone K := fun a b hab =>
      Finset.prod_le_prod₀
        (fun i _ => by split_ifs; exact (Real.exp_pos _).le; exact gapSurvival_nonneg _ _ _)
        (fun i _ => by
          split_ifs
          · exact Real.exp_le_exp.2 (by nlinarith [hc_pos i])
          · exact gapSurvival_antitone _ _ hab)
    have hmix_j : ∀ t, mix j t = gapSurvival m₀ (E j0) t * K t := fun t => by
      dsimp only [mix, K]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      simp [j0]
    have hmix_j1 : ∀ t, mix (j + 1) t = Real.exp (-(c j0 * t)) * K t := fun t => by
      dsimp only [mix, K]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
      have hcongr : ∀ i ∈ Finset.univ.erase j0,
          (if i.val < j + 1 then Real.exp (-(c i * t)) else gapSurvival m₀ (E i) t) =
          (if i.val < j then Real.exp (-(c i * t)) else gapSurvival m₀ (E i) t) := by
        intro i hi
        have hne : i.val ≠ j := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
        have hiff : i.val < j + 1 ↔ i.val < j := by omega
        simp [hiff]
      rw [Finset.prod_congr rfl hcongr]; simp [j0]
    have hdiff_nn := integral_rpow_sub_exp_mul_antitone_nonneg hr (hc_pos j0)
      (gapSurvival_zero m₀ (E j0) (fun d hd => (hE j0 d hd).le))
      (gapSurvival_nonneg m₀ (E j0)) (gapSurvival_le_one m₀ (E j0))
      (gapSurvival_antitone m₀ (E j0)) (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ (E j0) ht)
      (fun t₁ t₂ θ h0 h1 => gapSurvival_logConcave m₀ (E j0) h0 h1)
      (hmatch j0) hK_nn hK_anti
    have hint1 : IntegrableOn (fun t => r * t ^ (r - 1) * mix j t) (Ioi (0 : ℝ)) volume := by
      have hdom := integrableOn_rpow_bounded_antitone hr (gapSurvival_nonneg m₀ (E j0))
        (gapSurvival_le_one m₀ (E j0)) (gapSurvival_antitone m₀ (E j0))
        (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ (E j0) ht)
      have hmeas : Measurable fun t : ℝ => r * t ^ (r - 1) * (gapSurvival m₀ (E j0) t * K t) :=
        (measurable_const.mul (measurable_id.pow_const _)).mul
          ((gapSurvival_antitone m₀ (E j0)).measurable.mul hK_anti.measurable)
      refine hdom.mono' (hmeas.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun t => by dsimp only; rw [hmix_j t]))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [hmix_j t]
      have h1 : 0 ≤ r * t ^ (r - 1) * gapSurvival m₀ (E j0) t :=
        mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg ht.le _)) (gapSurvival_nonneg _ _ _)
      rw [← mul_assoc, Real.norm_of_nonneg (mul_nonneg h1 (hK_nn t))]
      exact mul_le_of_le_one_right h1 (hK_le1 t ht.le)
    have hint2 : IntegrableOn (fun t => r * t ^ (r - 1) * mix (j + 1) t) (Ioi (0 : ℝ)) volume := by
      have hdom := integrableOn_rpow_exp_mul hr (hc_pos j0)
      have hmeas : Measurable fun t : ℝ => r * t ^ (r - 1) * (Real.exp (-(c j0 * t)) * K t) :=
        (measurable_const.mul (measurable_id.pow_const _)).mul
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg).mul
            hK_anti.measurable)
      refine hdom.mono' (hmeas.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun t => by dsimp only; rw [hmix_j1 t]))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [hmix_j1 t]
      have h1 : 0 ≤ r * t ^ (r - 1) * Real.exp (-(c j0 * t)) :=
        mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le
      rw [← mul_assoc, Real.norm_of_nonneg (mul_nonneg h1 (hK_nn t))]
      exact mul_le_of_le_one_right h1 (hK_le1 t ht.le)
    have hsub_eq : (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix j t) -
        (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix (j + 1) t) =
        ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * (gapSurvival m₀ (E j0) t - Real.exp (-(c j0 * t))) *
          K t := by
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [hmix_j t, hmix_j1 t]; ring
    linarith
  have hmix_chain : ∀ j : ℕ, j ≤ k →
      (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix j t) ≤
      ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix 0 t := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hmix_step j (by omega)).trans (ih (by omega))
  have hmix_k : (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix k t) ≤
      polyExpect (fun x => gap m₀ B_E x ^ r) := by
    rw [polyExpect_gap_rpow hr m₀ B_E (fun d hd => (hBE d hd).le)]
    have h0_le : (∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * mix 0 t) ≤
        ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * gapSurvival m₀ B_E t := by
      have hint_l : IntegrableOn (fun t => r * t ^ (r - 1) * mix 0 t) (Ioi (0 : ℝ)) volume := by
        have hdom := integrableOn_rpow_bounded_antitone hr (gapSurvival_nonneg m₀ B_E)
          (gapSurvival_le_one m₀ B_E) (gapSurvival_antitone m₀ B_E)
          (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ B_E ht)
        have hanti0 : Antitone (mix 0) := fun a b hab => Finset.prod_le_prod₀
          (fun i _ => by simp [gapSurvival_nonneg])
          (fun i _ => by simp [gapSurvival_antitone m₀ (E i) hab])
        refine hdom.mono' (((measurable_const.mul (measurable_id.pow_const _)).mul
          hanti0.measurable).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
        have hnn0 : 0 ≤ mix 0 t := Finset.prod_nonneg fun i _ => by simp [gapSurvival_nonneg]
        have hfac : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht.le _)
        rw [Real.norm_of_nonneg (mul_nonneg hfac hnn0)]
        have hle0 : mix 0 t ≤ gapSurvival m₀ B_E t := by
          simpa [mix] using hsurv_ge t
        exact mul_le_mul_of_nonneg_left hle0 hfac
      have hint_r := integrableOn_rpow_bounded_antitone hr (gapSurvival_nonneg m₀ B_E)
        (gapSurvival_le_one m₀ B_E) (gapSurvival_antitone m₀ B_E)
        (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ B_E ht)
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioi fun t ht => ?_
      have hfac : 0 ≤ r * t ^ (r - 1) := mul_nonneg hr.le (Real.rpow_nonneg ht.le _)
      exact mul_le_mul_of_nonneg_left (by simpa [mix] using hsurv_ge t) hfac
    exact (hmix_chain k le_rfl).trans h0_le
  -- Step 3: Evaluate `∫_{Ioi 0} r * t^(r-1) * mix k t = Γ(r + 1) / (∑ c i)^r`:
  let Csum : ℝ := ∑ i : Fin k, c i
  have hCsum_pos : 0 < Csum :=
    Finset.sum_pos (fun i _ => hc_pos i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hmix_k_eq : ∀ t : ℝ, mix k t = Real.exp (-(Csum * t)) := fun t => by
    calc mix k t = ∏ i : Fin k, Real.exp (-(c i * t)) :=
          Finset.prod_congr rfl fun i _ => by simp [i.isLt]
      _ = Real.exp (∑ i : Fin k, -(c i * t)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(Csum * t)) := by
          congr 1; rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hfinal_r : Real.Gamma (r + 1) / Csum ^ r ≤ polyExpect (fun x => gap m₀ B_E x ^ r) := by
    rw [← integral_rpow_exp_mul hr hCsum_pos]
    simpa only [hmix_k_eq] using hmix_k
  -- Cancel `Γ(r + 1)` and take `(1 / r)`-th power!
  have hSinv_pos : 0 < ∑ i : Fin k, (polyExpect (fun x => gap m₀ (E i) x ^ r) ^ (1 / r))⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.2 (hM_pos i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hCsum_eq : Csum = Real.Gamma (r + 1) ^ (1 / r) *
      ∑ i : Fin k, (polyExpect (fun x => gap m₀ (E i) x ^ r) ^ (1 / r))⁻¹ := by
    dsimp only [Csum, c]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  have hcancel : Real.Gamma (r + 1) / Csum ^ r =
      ((∑ i : Fin k, (polyExpect (fun x => gap m₀ (E i) x ^ r) ^ (1 / r))⁻¹)⁻¹) ^ r := by
    rw [hCsum_eq, Real.mul_rpow (Real.rpow_nonneg hG_pos.le _) hSinv_pos.le,
      ← Real.rpow_mul hG_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one,
      div_mul_eq_div_div, div_self hG_pos.ne', one_div, Real.inv_rpow hSinv_pos.le]
  rw [hcancel] at hfinal_r
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.2 hSinv_pos.le) r) hfinal_r
    (show 0 ≤ 1 / r by positivity)
  rwa [← Real.rpow_mul (inv_nonneg.2 hSinv_pos.le), mul_one_div_cancel hr.ne',
    Real.rpow_one] at hpow

/-- **Rank-1 Harmonic Inequality** (`r = 1` specialization of `marked_gap_all_moment_harmonic`). -/
theorem marked_gap_rank1_harmonic [DecidableEq Q] {k : ℕ} (hk : 0 < k)
    (m₀ : Q) (E : Fin k → Finset Q) (hE : ∀ i, ∀ d ∈ E i, d < m₀) :
    (∑ i : Fin k, (polyExpect (gap m₀ (E i)))⁻¹)⁻¹ ≤
      polyExpect (gap m₀ (Finset.univ.biUnion E)) := by
  have h := marked_gap_all_moment_harmonic hk (r := 1) zero_lt_one m₀ E hE
  simpa using h

/-- **Rank-1 Product Inequality** for two lower-marked subsets `E₁, E₂ ⊆ {d | d < m₀}`:
`(E[G₁] - E[B]) * (E[G₂] - E[B]) ≤ E[B]^2`, where `B = gap m₀ (E₁ ∪ E₂)`. -/
theorem marked_gap_rank1_product [DecidableEq Q] (m₀ : Q) (E₁ E₂ : Finset Q)
    (hE₁ : ∀ d ∈ E₁, d < m₀) (hE₂ : ∀ d ∈ E₂, d < m₀) :
    (polyExpect (gap m₀ E₁) - polyExpect (gap m₀ (E₁ ∪ E₂))) *
      (polyExpect (gap m₀ E₂) - polyExpect (gap m₀ (E₁ ∪ E₂))) ≤
      polyExpect (gap m₀ (E₁ ∪ E₂)) ^ 2 := by
  have h := marked_gap_rank1_harmonic (k := 2) (by norm_num) m₀
    (fun i : Fin 2 => if i = 0 then E₁ else E₂)
    (fun i => by fin_cases i; exact hE₁; exact hE₂)
  have hbi : (Finset.univ.biUnion fun i : Fin 2 => if i = 0 then E₁ else E₂) = E₁ ∪ E₂ := by
    ext d; simp [Fin.exists_fin_two]
  rw [hbi, Fin.sum_univ_two] at h
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h
  have hp1 : 0 < polyExpect (gap m₀ E₁) := by
    simpa using polyExpect_gap_rpow_pos (r := 1) zero_lt_one m₀ E₁ hE₁
  have hp2 : 0 < polyExpect (gap m₀ E₂) := by
    simpa using polyExpect_gap_rpow_pos (r := 1) zero_lt_one m₀ E₂ hE₂
  have hsum_pos : 0 < (polyExpect (gap m₀ E₁))⁻¹ + (polyExpect (gap m₀ E₂))⁻¹ := by positivity
  have h1 : 1 ≤ polyExpect (gap m₀ (E₁ ∪ E₂)) *
      ((polyExpect (gap m₀ E₁))⁻¹ + (polyExpect (gap m₀ E₂))⁻¹) := by
    have := mul_le_mul_of_nonneg_right h hsum_pos.le
    rwa [inv_mul_cancel₀ hsum_pos.ne'] at this
  have h2 : polyExpect (gap m₀ E₁) * polyExpect (gap m₀ E₂) ≤
      polyExpect (gap m₀ (E₁ ∪ E₂)) * (polyExpect (gap m₀ E₁) + polyExpect (gap m₀ E₂)) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos hp1 hp2).le
    have hsimp : polyExpect (gap m₀ (E₁ ∪ E₂)) *
        ((polyExpect (gap m₀ E₁))⁻¹ + (polyExpect (gap m₀ E₂))⁻¹) *
        (polyExpect (gap m₀ E₁) * polyExpect (gap m₀ E₂)) =
        polyExpect (gap m₀ (E₁ ∪ E₂)) * (polyExpect (gap m₀ E₁) + polyExpect (gap m₀ E₂)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    linarith
  nlinarith

/-- **Rank-2 Square-Root Harmonic Inequality** (`r = 2` specialization). -/
theorem marked_gap_rank2_harmonic [DecidableEq Q] {k : ℕ} (hk : 0 < k)
    (m₀ : Q) (E : Fin k → Finset Q) (hE : ∀ i, ∀ d ∈ E i, d < m₀) :
    (∑ i : Fin k, (Real.sqrt (polyExpect (fun x => gap m₀ (E i) x ^ 2)))⁻¹)⁻¹ ≤
      Real.sqrt (polyExpect (fun x => gap m₀ (Finset.univ.biUnion E) x ^ 2)) := by
  have h := marked_gap_all_moment_harmonic hk (r := 2) (by norm_num) m₀ E hE
  have hsq : ∀ y : ℝ, y ^ ((1 : ℝ) / 2) = Real.sqrt y := fun y => (Real.sqrt_eq_rpow y).symm
  have hpow2 : ∀ (x : Q → ℝ) (F : Finset Q), gap m₀ F x ^ (2 : ℝ) = gap m₀ F x ^ (2 : ℕ) :=
    fun x F => Real.rpow_two _
  simpa only [hsq, hpow2] using h

/-- **Second-Moment Log-Concavity Bound**:
`E_Q[G_E^2] ≤ 2 * (E_Q[G_E])^2` for any `E ⊆ {d < m₀}`. -/
theorem marked_gap_sq_le_two_sq_mean (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d < m₀) :
    polyExpect (fun x => gap m₀ E x ^ 2) ≤ 2 * polyExpect (gap m₀ E) ^ 2 := by
  let S := gapSurvival m₀ E
  have hmean_pos : 0 < polyExpect (gap m₀ E) := by
    simpa using polyExpect_gap_rpow_pos (r := 1) zero_lt_one m₀ E hE
  let c : ℝ := (polyExpect (gap m₀ E))⁻¹
  have hc_pos : 0 < c := inv_pos.2 hmean_pos
  have hmatch : ∫ t in Ioi (0 : ℝ), (1 : ℝ) * t ^ ((1 : ℝ) - 1) * S t =
      ∫ t in Ioi (0 : ℝ), (1 : ℝ) * t ^ ((1 : ℝ) - 1) * Real.exp (-(c * t)) := by
    rw [← polyExpect_gap_rpow (r := 1) zero_lt_one m₀ E (fun d hd => (hE d hd).le),
      integral_rpow_exp_mul zero_lt_one hc_pos]
    have hgam2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    simp only [Real.rpow_one, hgam2, c, div_inv_eq_mul, one_mul]
  have hpref : ∀ u : ℝ, 0 ≤ u →
      0 ≤ ∫ t in Ioc (0 : ℝ) u, (S t - Real.exp (-(c * t))) := fun u hu => by
    have h := logConcave_prefix_integral_nonneg (r := 1) zero_lt_one hc_pos
      (gapSurvival_zero m₀ E (fun d hd => (hE d hd).le))
      (gapSurvival_nonneg m₀ E) (gapSurvival_le_one m₀ E) (gapSurvival_antitone m₀ E)
      (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ E ht)
      (fun t₁ t₂ θ h0 h1 => gapSurvival_logConcave m₀ E h0 h1) hmatch hu
    simpa using h
  let g (t : ℝ) : ℝ := S t - Real.exp (-(c * t))
  have hSint : IntegrableOn S (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_rpow_bounded_antitone (r := 1) zero_lt_one
      (gapSurvival_nonneg m₀ E) (gapSurvival_le_one m₀ E) (gapSurvival_antitone m₀ E)
      (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ E ht)
  have hEint : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume := by
    simpa using integrableOn_rpow_exp_mul (r := 1) zero_lt_one hc_pos
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := hSint.sub hEint
  have htot0 : ∫ t in Ioi (0 : ℝ), g t = 0 := by
    rw [integral_sub hSint hEint]
    have hm : ∫ t in Ioi (0 : ℝ), S t = ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) := by
      simpa using hmatch
    linarith
  have htail_le0 : ∀ u : ℝ, 0 ≤ u → ∫ t in Ioi u, g t ≤ 0 := fun u hu => by
    have hsplit : (∫ t in Ioc (0 : ℝ) u, g t) + (∫ t in Ioi u, g t) =
        ∫ t in Ioi (0 : ℝ), g t := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi hu)),
        Set.Ioc_union_Ioi_eq_Ioi hu]
    linarith [hpref u hu]
  -- Integrate `u ↦ ∫_{Ioi u} g t` over `u ∈ Ioi 0` by Fubini!
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t u => if u < t then g t else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hg_meas : Measurable g :=
      (gapSurvival_antitone m₀ E).measurable.sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)
    exact ((hg_meas.comp measurable_fst).indicator hset).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun p => by
        by_cases hp : p.2 < p.1 <;> simp [Function.uncurry, F, hp])
  have hS2int : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ ((2 : ℝ) - 1) * S t)
      (Ioi (0 : ℝ)) volume :=
    integrableOn_rpow_bounded_antitone (r := 2) (by norm_num)
      (gapSurvival_nonneg m₀ E) (gapSurvival_le_one m₀ E) (gapSurvival_antitone m₀ E)
      (fun t ht => gapSurvival_eq_zero_of_one_lt m₀ E ht)
  have hE2int : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ ((2 : ℝ) - 1) * Real.exp (-(c * t)))
      (Ioi (0 : ℝ)) volume := integrableOn_rpow_exp_mul (r := 2) (by norm_num) hc_pos
  have htg_int : IntegrableOn (fun t : ℝ => t * |g t|) (Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ ((2 : ℝ) - 1) * S t +
        (2 : ℝ) * t ^ ((2 : ℝ) - 1) * Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume := hS2int.add hE2int
    have hg_abs_meas : Measurable fun t : ℝ => |g t| :=
      continuous_abs.measurable.comp ((gapSurvival_antitone m₀ E).measurable.sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg))
    refine hdom.mono' (measurable_id.mul hg_abs_meas).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.rpow_one, Real.norm_of_nonneg (mul_nonneg ht.le (abs_nonneg _))]
    have habs : |g t| ≤ S t + Real.exp (-(c * t)) := by
      calc |S t - Real.exp (-(c * t))| ≤ |S t| + |Real.exp (-(c * t))| := abs_sub _ _
        _ = S t + Real.exp (-(c * t)) := by
            rw [abs_of_nonneg (gapSurvival_nonneg _ _ _), abs_of_pos (Real.exp_pos _)]
    have hnn : 0 ≤ S t + Real.exp (-(c * t)) :=
      add_nonneg (gapSurvival_nonneg _ _ _) (Real.exp_pos _).le
    have ht0 : 0 < t := ht
    nlinarith
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_, ?_⟩
    · have heq : (fun u : ℝ => Function.uncurry F (t, u)) = (Iio t).indicator (fun _ => g t) := by
        funext u; by_cases hu : u < t <;> simp [F, hu]
      rw [heq]
      refine (integrable_indicator_iff measurableSet_Iio).2 ?_
      have hfin : μ (Iio t) < ∞ := by
        rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm]
        change volume (Ioo (0 : ℝ) t) < ∞
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      exact integrableOn_const hfin.ne
    · refine htg_int.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      have heq : (fun u : ℝ => ‖Function.uncurry F (t, u)‖) =
          (Iio t).indicator (fun _ => |g t|) := by
        funext u; by_cases hu : u < t <;> simp [F, hu]
      dsimp only
      rw [heq, setIntegral_indicator measurableSet_Iio]
      have hinter : Ioi (0 : ℝ) ∩ Iio t = Ioo (0 : ℝ) t := rfl
      rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.le]
  have hswap := integral_integral_swap (μ := μ) (ν := μ) hF_int
  have hlhs : (∫ t, ∫ u, F t u ∂μ ∂μ) = ∫ t in Ioi (0 : ℝ), t * g t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have heq : (fun u : ℝ => F t u) = (Iio t).indicator (fun _ => g t) := by
      funext u; by_cases hu : u < t <;> simp [F, hu]
    rw [heq, setIntegral_indicator measurableSet_Iio]
    have hinter : Ioi (0 : ℝ) ∩ Iio t = Ioo (0 : ℝ) t := rfl
    rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ht.le]
  have hrhs_le0 : (∫ u, ∫ t, F t u ∂μ ∂μ) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun u hu => ?_
    have heq : (fun t : ℝ => F t u) = (Ioi u).indicator g := by
      funext t; by_cases ht : u < t <;> simp [F, ht]
    rw [heq, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hu.le)]
    exact htail_le0 u hu.le
  have hle0 : ∫ t in Ioi (0 : ℝ), t * g t ≤ 0 := by rw [← hlhs, hswap]; exact hrhs_le0
  have hsq_eq : polyExpect (fun x => gap m₀ E x ^ 2) =
      2 * ∫ t in Ioi (0 : ℝ), t * S t := by
    have h := polyExpect_gap_rpow (r := 2) (by norm_num) m₀ E (fun d hd => (hE d hd).le)
    have hpow : ∀ x : Q → ℝ, gap m₀ E x ^ (2 : ℝ) = gap m₀ E x ^ (2 : ℕ) :=
      fun x => Real.rpow_two _
    simp only [hpow] at h
    rw [h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.rpow_one]; ring
  have hexp_eq : 2 * ∫ t in Ioi (0 : ℝ), t * Real.exp (-(c * t)) =
      2 * polyExpect (gap m₀ E) ^ 2 := by
    have h := integral_rpow_exp_mul (r := 2) (by norm_num) hc_pos
    have hgam3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [Real.Gamma_add_one (by norm_num), show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
    rw [hgam3, Real.rpow_two] at h
    have hl : (∫ t in Ioi (0 : ℝ), (2 : ℝ) * t ^ ((2 : ℝ) - 1) * Real.exp (-(c * t))) =
        2 * ∫ t in Ioi (0 : ℝ), t * Real.exp (-(c * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have h1 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h1, Real.rpow_one]; ring
    rw [hl] at h
    rw [h]; dsimp only [c]; rw [inv_pow, div_inv_eq_mul]
  have hsub : (∫ t in Ioi (0 : ℝ), t * S t) - (∫ t in Ioi (0 : ℝ), t * Real.exp (-(c * t))) =
      ∫ t in Ioi (0 : ℝ), t * g t := by
    have h1a : IntegrableOn (fun t : ℝ => (2 : ℝ)⁻¹ * ((2 : ℝ) * t ^ ((2 : ℝ) - 1) * S t))
        (Ioi (0 : ℝ)) volume := hS2int.const_mul ((2 : ℝ)⁻¹)
    have h1 : IntegrableOn (fun t : ℝ => t * S t) (Ioi (0 : ℝ)) volume :=
      h1a.congr_fun (fun t _ => by
        dsimp only
        have h1 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h1, Real.rpow_one]; ring) measurableSet_Ioi
    have h2a : IntegrableOn
        (fun t : ℝ => (2 : ℝ)⁻¹ * ((2 : ℝ) * t ^ ((2 : ℝ) - 1) * Real.exp (-(c * t))))
        (Ioi (0 : ℝ)) volume := hE2int.const_mul ((2 : ℝ)⁻¹)
    have h2 : IntegrableOn (fun t : ℝ => t * Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume :=
      h2a.congr_fun (fun t _ => by
        dsimp only
        have h1 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h1, Real.rpow_one]; ring) measurableSet_Ioi
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [g]; ring
  linarith

/-- **Quadratic Envelope** (`balance-unilateral-triple-pin-moment-cone.md`):
for `E₁ ⊆ E₂ ⊆ {d < m₀}`, with `C = E[B^2]/2`, `Q₁ = E[G₁^2]/2`, `S₁ = E[G₁ B - B^2/2]`:
`Q₁ * C ≤ (C + S₁)^2`. -/
theorem marked_gap_quad_envelope (m₀ : Q) (E₁ E₂ : Finset Q)
    (hE₁ : ∀ d ∈ E₁, d < m₀) (hE₂ : ∀ d ∈ E₂, d < m₀) :
    (polyExpect (fun x => gap m₀ E₁ x ^ 2) / 2) * (polyExpect (fun x => gap m₀ E₂ x ^ 2) / 2) ≤
      (polyExpect (fun x => gap m₀ E₁ x * gap m₀ E₂ x)) ^ 2 := by
  have h1 := marked_gap_sq_le_two_sq_mean m₀ E₁ hE₁
  have h2 := marked_gap_sq_le_two_sq_mean m₀ E₂ hE₂
  have hcov := expect_gap_mul_ge m₀ E₁ E₂ hE₁ hE₂
  have hm1 : 0 ≤ polyExpect (gap m₀ E₁) :=
    (show 0 < polyExpect (gap m₀ E₁) by
      simpa using polyExpect_gap_rpow_pos (r := 1) zero_lt_one m₀ E₁ hE₁).le
  have hm2 : 0 ≤ polyExpect (gap m₀ E₂) :=
    (show 0 < polyExpect (gap m₀ E₂) by
      simpa using polyExpect_gap_rpow_pos (r := 1) zero_lt_one m₀ E₂ hE₂).le
  have hsq1 : 0 ≤ polyExpect (fun x => gap m₀ E₁ x ^ 2) / 2 := by
    unfold polyExpect
    exact div_nonneg
      (div_nonneg (setIntegral_nonneg measurableSet_orderPolytope fun _ _ => sq_nonneg _)
        volume_orderPolytope_toReal_pos.le) (by norm_num)
  have hsq2 : 0 ≤ polyExpect (fun x => gap m₀ E₂ x ^ 2) / 2 := by
    unfold polyExpect
    exact div_nonneg
      (div_nonneg (setIntegral_nonneg measurableSet_orderPolytope fun _ _ => sq_nonneg _)
        volume_orderPolytope_toReal_pos.le) (by norm_num)
  calc (polyExpect (fun x => gap m₀ E₁ x ^ 2) / 2) * (polyExpect (fun x => gap m₀ E₂ x ^ 2) / 2)
      ≤ polyExpect (gap m₀ E₁) ^ 2 * polyExpect (gap m₀ E₂) ^ 2 := by nlinarith
    _ = (polyExpect (gap m₀ E₁) * polyExpect (gap m₀ E₂)) ^ 2 := by ring
    _ ≤ (polyExpect (fun x => gap m₀ E₁ x * gap m₀ E₂ x)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hm1 hm2) hcov 2

/-- **Cauchy-Schwarz on `orderPolytope Q`** for any two continuous functions `f, g : (Q → ℝ) → ℝ`:
`(E_Q[f * g])^2 ≤ E_Q[f^2] * E_Q[g^2]`. -/
theorem polyExpect_cauchy_sq {f g : (Q → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    polyExpect (fun x => f x * g x) ^ 2 ≤
      polyExpect (fun x => f x ^ 2) * polyExpect (fun x => g x ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ polyExpect (fun x => (t * f x + g x) ^ 2) := fun t => by
    unfold polyExpect
    refine div_nonneg ?_ volume_orderPolytope_toReal_pos.le
    exact setIntegral_nonneg measurableSet_orderPolytope fun x _ => sq_nonneg _
  have hf2 : IntegrableOn (fun x => f x ^ 2) (orderPolytope Q) volume :=
    (hf.pow 2).continuousOn.integrableOn_compact isCompact_orderPolytope
  have hg2 : IntegrableOn (fun x => g x ^ 2) (orderPolytope Q) volume :=
    (hg.pow 2).continuousOn.integrableOn_compact isCompact_orderPolytope
  have hfg : IntegrableOn (fun x => f x * g x) (orderPolytope Q) volume :=
    (hf.mul hg).continuousOn.integrableOn_compact isCompact_orderPolytope
  let A := polyExpect (fun x => f x ^ 2)
  let B := polyExpect (fun x => f x * g x)
  let C := polyExpect (fun x => g x ^ 2)
  have hexp : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
    have hq := hquad t
    have hrew : polyExpect (fun x => (t * f x + g x) ^ 2) = A * t ^ 2 + 2 * B * t + C := by
      dsimp only [A, B, C]
      unfold polyExpect
      have heq : (∫ x in orderPolytope Q, (t * f x + g x) ^ 2) =
          t ^ 2 * (∫ x in orderPolytope Q, f x ^ 2) +
          2 * t * (∫ x in orderPolytope Q, f x * g x) +
          (∫ x in orderPolytope Q, g x ^ 2) := by
        have h1 : (fun x : Q → ℝ => (t * f x + g x) ^ 2) =
            fun x => (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 := by
          funext x; ring
        rw [h1, integral_add (f := fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x))
          (g := fun x => g x ^ 2) ((hf2.const_mul _).add (hfg.const_mul _)) hg2,
          integral_add (f := fun x => t ^ 2 * f x ^ 2) (g := fun x => 2 * t * (f x * g x))
            (hf2.const_mul _) (hfg.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [heq]; ring
    linarith
  by_cases hA : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hexp t; rw [hA] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hlin (-(C + 1) / (2 * B))
      have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hne]
      linarith
    change B ^ 2 ≤ A * C
    rw [hA, hB0]; norm_num
  · have hA_nn : 0 ≤ A := by
      unfold A polyExpect
      refine div_nonneg ?_ volume_orderPolytope_toReal_pos.le
      exact setIntegral_nonneg measurableSet_orderPolytope fun x _ => sq_nonneg _
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have hmin := hexp (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- **Reverse-Order Moment Inequality** (`balance-nine-actual-marked-gaps.md`):
for `E_i, E_j ⊆ B_E ⊆ {d < m₀}` and `H_ij = E_i ∪ E_j`:
`W_ij^2 * C ≤ 4 * (E[G_i * B])^2 * W_ji`. -/
theorem marked_gap_reverse_moment [DecidableEq Q] (m₀ : Q) (E_i E_j B_E : Finset Q)
    (hEi : ∀ d ∈ E_i, d < m₀) (hEj : ∀ d ∈ E_j, d < m₀) (hB : ∀ d ∈ B_E, d < m₀) :
    let G_i := gap m₀ E_i
    let G_j := gap m₀ E_j
    let H_ij := gap m₀ (E_i ∪ E_j)
    let B := gap m₀ B_E
    let W_ij := polyExpect (fun x => G_i x * H_ij x - H_ij x ^ 2 / 2)
    let W_ji := polyExpect (fun x => G_j x * H_ij x - H_ij x ^ 2 / 2)
    let C := polyExpect (fun x => B x ^ 2) / 2
    W_ij ^ 2 * C ≤ 4 * polyExpect (fun x => G_i x * B x) ^ 2 * W_ji := by
  intro G_i G_j H_ij B W_ij W_ji C
  have hW_nn : 0 ≤ W_ij := by
    unfold W_ij polyExpect
    refine div_nonneg ?_ volume_orderPolytope_toReal_pos.le
    refine setIntegral_nonneg measurableSet_orderPolytope fun x hx => ?_
    have hle : H_ij x ≤ G_i x := gap_antitone Finset.subset_union_left hx
    have h0 : 0 ≤ H_ij x := gap_nonneg (fun d hd => by
      rcases Finset.mem_union.1 hd with h | h; exact (hEi d h).le; exact (hEj d h).le) hx
    nlinarith
  have hW_le : W_ij ≤ polyExpect (fun x => G_i x * H_ij x) := by
    unfold W_ij polyExpect
    refine div_le_div_of_nonneg_right ?_ volume_orderPolytope_toReal_pos.le
    have h1 : IntegrableOn (fun x => G_i x * H_ij x - H_ij x ^ 2 / 2) (orderPolytope Q) volume :=
      (((continuous_gap m₀ E_i).mul (continuous_gap m₀ (E_i ∪ E_j))).sub
        (((continuous_gap m₀ (E_i ∪ E_j)).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have h2 : IntegrableOn (fun x => G_i x * H_ij x) (orderPolytope Q) volume :=
      ((continuous_gap m₀ E_i).mul
        (continuous_gap m₀ (E_i ∪ E_j))).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    refine setIntegral_mono_on h1 h2 measurableSet_orderPolytope fun x _ => ?_
    nlinarith [sq_nonneg (H_ij x)]
  have hWji_ge : polyExpect (fun x => H_ij x ^ 2) / 2 ≤ W_ji := by
    unfold W_ji polyExpect
    rw [div_div, mul_comm (volume (orderPolytope Q)).toReal 2, ← div_div, ← integral_div]
    refine div_le_div_of_nonneg_right ?_ volume_orderPolytope_toReal_pos.le
    have h1 : IntegrableOn (fun x => H_ij x ^ 2 / 2) (orderPolytope Q) volume :=
      (((continuous_gap m₀ (E_i ∪ E_j)).pow 2).div_const 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have h2 : IntegrableOn (fun x => G_j x * H_ij x - H_ij x ^ 2 / 2) (orderPolytope Q) volume :=
      (((continuous_gap m₀ E_j).mul (continuous_gap m₀ (E_i ∪ E_j))).sub
        (((continuous_gap m₀ (E_i ∪ E_j)).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    refine setIntegral_mono_on h1 h2 measurableSet_orderPolytope fun x hx => ?_
    have hle : H_ij x ≤ G_j x := gap_antitone Finset.subset_union_right hx
    have h0 : 0 ≤ H_ij x := gap_nonneg (fun d hd => by
      rcases Finset.mem_union.1 hd with h | h; exact (hEi d h).le; exact (hEj d h).le) hx
    nlinarith
  have hcauchy := polyExpect_cauchy_sq (continuous_gap m₀ E_i) (continuous_gap m₀ (E_i ∪ E_j))
  have henv := marked_gap_quad_envelope m₀ E_i B_E hEi hB
  have hC_nn : 0 ≤ C := by
    unfold C polyExpect
    exact div_nonneg
      (div_nonneg (setIntegral_nonneg measurableSet_orderPolytope fun _ _ => sq_nonneg _)
        volume_orderPolytope_toReal_pos.le) (by norm_num)
  have hG2_nn : 0 ≤ polyExpect (fun x => G_i x ^ 2) := by
    unfold polyExpect
    exact div_nonneg (setIntegral_nonneg measurableSet_orderPolytope fun x _ => sq_nonneg _)
      volume_orderPolytope_toReal_pos.le
  have hW_sq : W_ij ^ 2 ≤ polyExpect (fun x => G_i x ^ 2) * (2 * W_ji) := by
    calc W_ij ^ 2 ≤ polyExpect (fun x => G_i x * H_ij x) ^ 2 :=
          pow_le_pow_left₀ hW_nn hW_le 2
      _ ≤ polyExpect (fun x => G_i x ^ 2) * polyExpect (fun x => H_ij x ^ 2) := hcauchy
      _ ≤ polyExpect (fun x => G_i x ^ 2) * (2 * W_ji) :=
          mul_le_mul_of_nonneg_left (by linarith) hG2_nn
  have hWji_nn : 0 ≤ W_ji := by
    have : 0 ≤ polyExpect (fun x => H_ij x ^ 2) / 2 := by
      unfold polyExpect
      exact div_nonneg (div_nonneg (setIntegral_nonneg measurableSet_orderPolytope
        fun x _ => sq_nonneg _) volume_orderPolytope_toReal_pos.le) (by norm_num)
    linarith
  calc W_ij ^ 2 * C
      ≤ (polyExpect (fun x => G_i x ^ 2) * (2 * W_ji)) * C :=
        mul_le_mul_of_nonneg_right hW_sq hC_nn
    _ = 4 * ((polyExpect (fun x => G_i x ^ 2) / 2) * C) * W_ji := by ring
    _ ≤ 4 * polyExpect (fun x => G_i x * B x) ^ 2 * W_ji := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv (by norm_num)) hWji_nn

/-- Two-set `r = 2` rank-2 harmonic product cut:
`(√Q₁ - √Q₁₂) * (√Q₂ - √Q₁₂) ≤ Q₁₂`, where `Q₁ = E[G₁^2]/2`, `Q₂ = E[G₂^2]/2`,
`Q₁₂ = E[G_{E₁ ∪ E₂}^2]/2`. -/
theorem marked_gap_rank2_two [DecidableEq Q] (m₀ : Q) (E₁ E₂ : Finset Q)
    (hE₁ : ∀ d ∈ E₁, d < m₀) (hE₂ : ∀ d ∈ E₂, d < m₀) :
    let Q₁ := polyExpect (fun x => gap m₀ E₁ x ^ 2) / 2
    let Q₂ := polyExpect (fun x => gap m₀ E₂ x ^ 2) / 2
    let Q₁₂ := polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2) / 2
    (Real.sqrt Q₁ - Real.sqrt Q₁₂) * (Real.sqrt Q₂ - Real.sqrt Q₁₂) ≤ Q₁₂ := by
  intro Q₁ Q₂ Q₁₂
  have h := marked_gap_rank2_harmonic (k := 2) (by norm_num) m₀
    (fun i : Fin 2 => if i = 0 then E₁ else E₂)
    (fun i => by fin_cases i; exact hE₁; exact hE₂)
  have hbi : (Finset.univ.biUnion fun i : Fin 2 => if i = 0 then E₁ else E₂) = E₁ ∪ E₂ := by
    ext d; simp [Fin.exists_fin_two]
  rw [hbi, Fin.sum_univ_two] at h
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h
  have hq1_pos : 0 < polyExpect (fun x => gap m₀ E₁ x ^ 2) := by
    have := polyExpect_gap_rpow_pos (r := 2) (by norm_num) m₀ E₁ hE₁
    simpa only [Real.rpow_two] using this
  have hq2_pos : 0 < polyExpect (fun x => gap m₀ E₂ x ^ 2) := by
    have := polyExpect_gap_rpow_pos (r := 2) (by norm_num) m₀ E₂ hE₂
    simpa only [Real.rpow_two] using this
  have hq12_pos : 0 < polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2) := by
    have := polyExpect_gap_rpow_pos (r := 2) (by norm_num) m₀ (E₁ ∪ E₂) (fun d hd => by
      rcases Finset.mem_union.1 hd with h | h; exact hE₁ d h; exact hE₂ d h)
    simpa only [Real.rpow_two] using this
  have hs1 : 0 < Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) := Real.sqrt_pos.2 hq1_pos
  have hs2 : 0 < Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)) := Real.sqrt_pos.2 hq2_pos
  have hsum_pos : 0 < (Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)))⁻¹ +
      (Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)))⁻¹ := by positivity
  have h1 : 1 ≤ Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) *
      ((Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)))⁻¹ +
        (Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)))⁻¹) := by
    have := mul_le_mul_of_nonneg_right h hsum_pos.le
    rwa [inv_mul_cancel₀ hsum_pos.ne'] at this
  have h2 : Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) *
      Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)) ≤
      Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) *
        (Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) +
          Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2))) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos hs1 hs2).le
    have hsimp : Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) *
        ((Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)))⁻¹ +
          (Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)))⁻¹) *
        (Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) *
          Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2))) =
        Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) *
          (Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) +
            Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2))) := by
      field_simp [hs1.ne', hs2.ne']; ring
    linarith
  have hsq1 : Real.sqrt Q₁ = Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) / Real.sqrt 2 :=
    Real.sqrt_div hq1_pos.le 2
  have hsq2 : Real.sqrt Q₂ = Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)) / Real.sqrt 2 :=
    Real.sqrt_div hq2_pos.le 2
  have hsq12 : Real.sqrt Q₁₂ =
      Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) / Real.sqrt 2 :=
    Real.sqrt_div hq12_pos.le 2
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hQ12_sq : Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) ^ 2 = 2 * Q₁₂ := by
    rw [Real.sq_sqrt hq12_pos.le]; dsimp only [Q₁₂]; ring
  rw [hsq1, hsq2, hsq12]
  have hmul : (Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) / Real.sqrt 2 -
        Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) / Real.sqrt 2) *
      (Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)) / Real.sqrt 2 -
        Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)) / Real.sqrt 2) =
      ((Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) -
          Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2))) *
        (Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)) -
          Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)))) / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    calc _ = ((Real.sqrt (polyExpect (fun x => gap m₀ E₁ x ^ 2)) -
                Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2))) *
              (Real.sqrt (polyExpect (fun x => gap m₀ E₂ x ^ 2)) -
                Real.sqrt (polyExpect (fun x => gap m₀ (E₁ ∪ E₂) x ^ 2)))) / Real.sqrt 2 ^ 2 := by
            field_simp [hne]
      _ = _ := by rw [hs2_sq]
  rw [hmul]; linarith

end MarkedGapMainTheorems

end DesignatedAntichainBalance
