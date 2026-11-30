
namespace AgrawalPoissonClip
open Set

noncomputable def clipped (l u : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := if x ∈ Icc l u then f x else 0

theorem clipped_unimodal {l u c : ℝ} {f : ℝ → ℝ}
    (hc : c ∈ Icc l u) (hf : ∀ x ∈ Icc l u, 0 ≤ f x)
    (hl : MonotoneOn f (Icc l c)) (hr : AntitoneOn f (Icc c u)) :
    MonotoneOn (clipped l u f) (Iic c) ∧ AntitoneOn (clipped l u f) (Ici c) := by
  constructor
  · intro x hx y hy hxy
    have hxc : x ≤ c := hx
    have hyc : y ≤ c := hy
    by_cases hly : l ≤ y
    · have hy' : y ∈ Icc l u := ⟨hly,hyc.trans hc.2⟩
      by_cases hlx : l ≤ x
      · have hx' : x ∈ Icc l u := ⟨hlx,hxc.trans hc.2⟩
        simp only [clipped, if_pos hx', if_pos hy']
        exact hl ⟨hlx,hxc⟩ ⟨hly,hyc⟩ hxy
      · have hnx : x ∉ Icc l u := fun H => hlx H.1
        simp only [clipped, if_neg hnx, if_pos hy']
        exact hf y hy'
    · have hnx : x ∉ Icc l u := fun H => hly (H.1.trans hxy)
      have hny : y ∉ Icc l u := fun H => hly H.1
      simp only [clipped, if_neg hnx, if_neg hny, le_refl]
  · intro x hx y hy hxy
    have hcx : c ≤ x := hx
    have hcy : c ≤ y := hy
    by_cases hxu : x ≤ u
    · have hx' : x ∈ Icc l u := ⟨hc.1.trans hcx,hxu⟩
      by_cases hyu : y ≤ u
      · have hy' : y ∈ Icc l u := ⟨hc.1.trans hcy,hyu⟩
        simp only [clipped, if_pos hx', if_pos hy']
        exact hr ⟨hcx,hxu⟩ ⟨hcy,hyu⟩ hxy
      · have hny : y ∉ Icc l u := fun H => hyu H.2
        simp only [clipped, if_pos hx', if_neg hny]
        exact hf x hx'
    · have hnx : x ∉ Icc l u := fun H => hxu H.2
      have hny : y ∉ Icc l u := fun H => hxu (hxy.trans H.2)
      simp only [clipped, if_neg hnx, if_neg hny, le_refl]

theorem comp_unimodal_of_mono {l u c p : ℝ} {f g : ℝ → ℝ}
    (hc : c ∈ Icc l u) (hmax : ∀ x ∈ Icc l u, g (f x) ≤ g (f c))
    (hf : MonotoneOn f (Icc l u)) (ha : MonotoneOn g (Iic p)) (hb : AntitoneOn g (Ici p)) :
    MonotoneOn (fun x => g (f x)) (Icc l c) ∧ AntitoneOn (fun x => g (f x)) (Icc c u) := by
  constructor
  · intro x hx y hy hxy
    have hx' : x ∈ Icc l u := ⟨hx.1,hx.2.trans hc.2⟩
    have hy' : y ∈ Icc l u := ⟨hy.1,hy.2.trans hc.2⟩
    have hxy' := hf hx' hy' hxy
    have hyc := hf hy' hc hy.2
    by_cases H : f y ≤ p
    · exact ha (mem_Iic.mpr (hxy'.trans H)) (mem_Iic.mpr H) hxy'
    · have H' : p ≤ f y := le_of_not_ge H
      exact (hmax x hx').trans (hb (mem_Ici.mpr H') (mem_Ici.mpr (H'.trans hyc)) hyc)
  · intro x hx y hy hxy
    have hx' : x ∈ Icc l u := ⟨hc.1.trans hx.1,hx.2⟩
    have hy' : y ∈ Icc l u := ⟨hc.1.trans hy.1,hy.2⟩
    have hxy' := hf hx' hy' hxy
    have hcx := hf hc hx' hx.1
    by_cases H : p ≤ f x
    · exact hb (mem_Ici.mpr H) (mem_Ici.mpr (H.trans hxy')) hxy'
    · have H' : f x ≤ p := le_of_not_ge H
      exact (hmax y hy').trans (ha (mem_Iic.mpr (hcx.trans H')) (mem_Iic.mpr H') hcx)

theorem comp_unimodal_of_anti {l u c p : ℝ} {f g : ℝ → ℝ}
    (hc : c ∈ Icc l u) (hmax : ∀ x ∈ Icc l u, g (f x) ≤ g (f c))
    (hf : AntitoneOn f (Icc l u)) (ha : MonotoneOn g (Iic p)) (hb : AntitoneOn g (Ici p)) :
    MonotoneOn (fun x => g (f x)) (Icc l c) ∧ AntitoneOn (fun x => g (f x)) (Icc c u) := by
  constructor
  · intro x hx y hy hxy
    have hx' : x ∈ Icc l u := ⟨hx.1,hx.2.trans hc.2⟩
    have hy' : y ∈ Icc l u := ⟨hy.1,hy.2.trans hc.2⟩
    have hxy' := hf hx' hy' hxy
    have hyc := hf hy' hc hy.2
    by_cases H : p ≤ f y
    · exact hb (mem_Ici.mpr H) (mem_Ici.mpr (H.trans hxy')) hxy'
    · have H' : f y ≤ p := le_of_not_ge H
      exact (hmax x hx').trans (ha (mem_Iic.mpr (hyc.trans H')) (mem_Iic.mpr H') hyc)
  · intro x hx y hy hxy
    have hx' : x ∈ Icc l u := ⟨hc.1.trans hx.1,hx.2⟩
    have hy' : y ∈ Icc l u := ⟨hc.1.trans hy.1,hy.2⟩
    have hxy' := hf hx' hy' hxy
    have hcx := hf hc hx' hx.1
    by_cases H : f x ≤ p
    · exact ha (mem_Iic.mpr (hxy'.trans H)) (mem_Iic.mpr H) hxy'
    · have H' : p ≤ f x := le_of_not_ge H
      exact (hmax y hy').trans (hb (mem_Ici.mpr H') (mem_Ici.mpr (H'.trans hcx)) hcx)

#print axioms clipped_unimodal
#print axioms comp_unimodal_of_mono
#print axioms comp_unimodal_of_anti
end AgrawalPoissonClip

namespace AgrawalPoissonClip
open Set MeasureTheory

theorem clipped_weighted_bound {l u c B W : ℝ} {w h : ℝ → ℝ} (hc : c ∈ Icc l u)
    (hw : Antitone w) (hw₀ : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W)
    (hwc : ContinuousOn w (Icc l u)) (hhc : ContinuousOn h (Icc l u))
    (hh₀ : ∀ x ∈ Icc l u, 0 ≤ h x) (hhB : ∀ x ∈ Icc l u, h x ≤ B)
    (hinc : MonotoneOn h (Icc l c)) (hdec : AntitoneOn h (Icc c u)) (N : ℕ) :
    (∑ k ∈ Finset.range N, w ((k:ℝ)+1)*clipped l u h ((k:ℝ)+1)) ≤
      (∫ x in l..u, w x*h x) + W*B := by
  let H := clipped l u h
  have hB : 0 ≤ B := (hh₀ c hc).trans (hhB c hc)
  have hH₀ (x : ℝ) : 0 ≤ H x := by
    by_cases hx : x ∈ Icc l u
    · simpa [H,clipped,hx] using hh₀ x hx
    · simp [H,clipped,hx]
  have hHB (x : ℝ) : H x ≤ B := by
    by_cases hx : x ∈ Icc l u
    · simpa [H,clipped,hx] using hhB x hx
    · simpa [H,clipped,hx] using hB
  have hE : (fun x => w x*H x) = (Icc l u).indicator (fun x => w x*h x) := by
    funext x
    by_cases hx : x ∈ Icc l u
    · simp [H,clipped,Set.indicator_of_mem hx,hx]
    · simp [H,clipped,Set.indicator_of_notMem hx,hx]
  have hI : Integrable (fun x => w x*H x) := by
    rw [hE,integrable_indicator_iff measurableSet_Icc]
    exact (hwc.mul hhc).integrableOn_Icc
  obtain ⟨Hinc,Hdec⟩ := clipped_unimodal hc hh₀ hinc hdec
  have hL := AgrawalPoissonLattice.weighted_unimodal_lattice hw hw₀ hwB hH₀ hHB
    Hinc Hdec (fun a b => hI.intervalIntegrable) N
  have hInt : (∫ x in (0:ℝ)..(N:ℝ), w x*H x) ≤ ∫ x in l..u, w x*h x := by
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ N),
      intervalIntegral.integral_of_le (hc.1.trans hc.2)]
    calc
      _ ≤ ∫ x : ℝ, w x*H x :=
        setIntegral_le_integral hI (Filter.Eventually.of_forall (fun x => mul_nonneg (hw₀ x) (hH₀ x)))
      _ = _ := by rw [hE,MeasureTheory.integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc]
  dsimp [H] at hL hInt
  linarith only [hL,hInt]
#print axioms clipped_weighted_bound
end AgrawalPoissonClip

namespace AgrawalPoissonCore
open Set Real MeasureTheory
open AgrawalPoissonDensity AgrawalPoissonShape AgrawalPoissonClip AgrawalPoissonTail

noncomputable def weight (l x : ℝ) := 1/sqrt (2*π*max l x)
noncomputable def integrand (a q x : ℝ) := excess a (poissonDev q x)

theorem weight_pos {l : ℝ} (hl : 0 < l) (x : ℝ) : 0 < weight l x := by
  unfold weight
  have hh := hl.trans_le (le_max_left l x)
  positivity

theorem weight_antitone (l : ℝ) (hl : 0 < l) : Antitone (weight l) := by
  intro x y hxy
  unfold weight
  have hx := hl.trans_le (le_max_left l x)
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (max_le_max_left _ hxy) (by positivity)

theorem weight_continuous {l : ℝ} (hl : 0 < l) : Continuous (weight l) := by
  unfold weight
  apply continuous_const.div (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.max continuous_id)))
  intro x
  have hh := hl.trans_le (le_max_left l x)
  change sqrt (2*π*max l x) ≠ 0
  exact (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) hh)).ne'

theorem weight_mul_integrand {a q l x : ℝ} (hq : 0 < q) (hx : 0 < x) (hlx : l ≤ x) :
    weight l x * integrand a q x = physicalExcess a q x := by
  unfold weight integrand excess physicalExcess gaussianExcess
  rw [rootDev_sq hq hx,max_eq_right hlx,Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
  rw [show -(a/2)*(2*poissonDev q x) = -a*poissonDev q x by ring,
    show -(1/2:ℝ)*(2*poissonDev q x)=-poissonDev q x by ring]
  ring

theorem integrand_continuousOn {a q : ℝ} (hq : 0 < q) :
    ContinuousOn (integrand a q) (Ioi 0) := by
  have h : ContinuousOn (poissonDev q) (Ioi 0) :=
    fun x hx => (poissonDev_hasDerivAt hq hx).continuousAt.continuousWithinAt
  have H : Continuous (excess a) := by unfold excess; fun_prop
  exact H.comp_continuousOn h

theorem dev_mono {q b : ℝ} (hq : 0 < q) : MonotoneOn (poissonDev q) (Icc q b) := by
  have hd (x : ℝ) (hx : x ∈ Icc q b) := poissonDev_hasDerivAt hq (hq.trans_le hx.1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact Real.log_nonneg ((one_le_div hq).2 hx'.1)

theorem dev_anti {q l : ℝ} (hq : 0 < q) (hl : 0 < l) :
    AntitoneOn (poissonDev q) (Icc l q) := by
  have hd (x : ℝ) (hx : x ∈ Icc l q) := poissonDev_hasDerivAt hq (hl.trans_le hx.1)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact Real.log_nonpos (div_nonneg (hl.trans_le hx'.1).le hq.le)
      ((div_le_one hq).2 hx'.2)

theorem poisson_clipped_core {a q l u B : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hq : 0 < q) (hl : 0 < l) (hlu : l ≤ u)
    (hD : MonotoneOn (poissonDev q) (Icc l u) ∨ AntitoneOn (poissonDev q) (Icc l u))
    (hB : ∀ x ∈ Icc l u, integrand a q x ≤ B) (N : ℕ) :
    (∑ k ∈ Finset.range N, mode (k+1)*clipped l u (integrand a q) ((k:ℝ)+1)) ≤
      (∫ x in l..u, physicalExcess a q x) + weight l l*B := by
  have hh := (integrand_continuousOn (a:=a) hq).mono
    (show Icc l u ⊆ Ioi 0 from fun x hx => hl.trans_le hx.1)
  obtain ⟨c,hc,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨l,le_rfl,hlu⟩ hh
  have hm : ∀ x ∈ Icc l u, integrand a q x ≤ integrand a q c := hmax
  obtain ⟨inc,dec⟩ := excess_mono_antitone ha ha₁
  have ht : MonotoneOn (integrand a q) (Icc l c) ∧ AntitoneOn (integrand a q) (Icc c u) := by
    rcases hD with hD|hD
    · exact comp_unimodal_of_mono (f:=poissonDev q) (g:=excess a) hc hm hD inc dec
    · exact comp_unimodal_of_anti (f:=poissonDev q) (g:=excess a) hc hm hD inc dec
  have hf0 (x : ℝ) (hx : x ∈ Icc l u) : 0 ≤ integrand a q x :=
    excess_nonneg ha₁.le (poissonDev_nonneg_pos hq (hl.trans_le hx.1))
  have hW (x : ℝ) : weight l x ≤ weight l l := by
    unfold weight
    rw [max_self]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (le_max_left l x) (by positivity)
  have hw := clipped_weighted_bound hc (weight_antitone l hl)
    (fun x => (weight_pos hl x).le) hW
    (weight_continuous hl).continuousOn hh hf0 hB ht.1 ht.2 N
  have he : (∫ x in l..u, weight l x*integrand a q x) = ∫ x in l..u, physicalExcess a q x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hlu]
    exact fun x hx => weight_mul_integrand hq (hl.trans_le hx.1) hx.1
  rw [he] at hw
  apply le_trans _ hw
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : (k:ℝ)+1 ∈ Icc l u
  · simp only [clipped,if_pos hk]
    apply mul_le_mul_of_nonneg_right _ (hf0 _ hk)
    have H := mode_one_over_sqrt (k+1) (by omega)
    simpa only [weight,max_eq_right hk.1,Nat.cast_succ] using H
  · simp [clipped,hk]

#print axioms poisson_clipped_core
end AgrawalPoissonCore

namespace AgrawalPoissonCore
open Set Real MeasureTheory
open AgrawalPoissonDensity AgrawalPoissonShape AgrawalPoissonClip AgrawalPoissonTail

noncomputable def upperTerm (a q : ℝ) (k : ℕ) : ℝ :=
  if q < (k:ℝ) then mode k * integrand a q k else 0

noncomputable def lowerCentralTerm (a q : ℝ) (k : ℕ) : ℝ :=
  if q/6 ≤ (k:ℝ) ∧ (k:ℝ) < q then mode k * integrand a q k else 0

theorem upper_weight_scalar {q : ℝ} (hq : 1 ≤ q) : weight q q ≤ 2/5 := by
  have hp : 0 < π := Real.pi_pos
  have hq0 : 0 < q := by linarith
  have hS : (5/2:ℝ)^2 ≤ 2*π*q := by
    nlinarith [Real.pi_gt_d2,mul_nonneg hp.le (sub_nonneg.mpr hq)]
  have hR : (5/2:ℝ) ≤ sqrt (2*π*q) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 hS
  unfold weight
  rw [max_self]
  simpa using one_div_le_one_div_of_le (show (0:ℝ) < 5/2 by norm_num) hR

theorem lower_weight_scalar {q : ℝ} (hq : 900 ≤ q) : weight (q/6) (q/6) ≤ 1/30 := by
  have hq0 : 0 < q := by linarith
  have hS : (30:ℝ)^2 ≤ 2*π*(q/6) := by
    nlinarith [Real.pi_gt_three,mul_nonneg hq0.le (sub_nonneg.mpr Real.pi_gt_three.le)]
  have hR : (30:ℝ) ≤ sqrt (2*π*(q/6)) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 hS
  unfold weight
  rw [max_self]
  exact one_div_le_one_div_of_le (by norm_num) hR

theorem poisson_upper_analytic {a q : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hq : 1 ≤ q) (N : ℕ) :
    (∑ k ∈ Finset.range N, upperTerm a q (k+1)) ≤
      (1/sqrt a-1)/2+(2/5)*(1-a)*min (1/(1+a+a^2/2)) (10/(27*a)) := by
  let u := max q (N:ℝ)
  let B := (1-a)*min (1/(1+a+a^2/2)) (10/(27*a))
  have hq0 : 0 < q := by linarith
  have hqu : q ≤ u := le_max_left _ _
  have hB (x : ℝ) (hx : x ∈ Icc q u) : integrand a q x ≤ B :=
    excess_le_scalar ha ha₁ (poissonDev_nonneg_pos hq0 (hq0.trans_le hx.1))
  have H := poisson_clipped_core ha ha₁ hq0 hq0 hqu (Or.inl (dev_mono hq0)) hB N
  have hsum :
      (∑ k ∈ Finset.range N, upperTerm a q (k+1)) ≤
        ∑ k ∈ Finset.range N, mode (k+1)*clipped q u (integrand a q) ((k:ℝ)+1) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkU : (k:ℝ)+1 ≤ u :=
      (by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.1 hk)) : (k:ℝ)+1 ≤ N)
        |>.trans (le_max_right _ _)
    by_cases hkq : q < (k:ℝ)+1
    · have hmem : (k:ℝ)+1 ∈ Icc q u := ⟨hkq.le,hkU⟩
      simp [upperTerm,clipped,Nat.cast_succ,hkq,hmem]
    · have hp : 0 ≤ clipped q u (integrand a q) ((k:ℝ)+1) := by
        by_cases h : (k:ℝ)+1 ∈ Icc q u
        · simpa [clipped,h,integrand] using (excess_nonneg ha₁.le
            (poissonDev_nonneg_pos hq0 (hq0.trans_le h.1)))
        · simp [clipped,h]
      simpa [upperTerm,Nat.cast_succ,hkq] using
        mul_nonneg (show 0 ≤ mode (k+1) by unfold mode; positivity) hp
  have hI := poissonExcess_right_integral ha ha₁.le hq0 hqu
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hW := mul_le_mul_of_nonneg_right (upper_weight_scalar hq) hB0
  have M := hsum.trans H
  dsimp [B] at hW M
  linarith

theorem poisson_lower_central_analytic {a q : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hq : 900 ≤ q) (N : ℕ) :
    (∑ k ∈ Finset.range N, lowerCentralTerm a q (k+1)) ≤
      (3/4:ℝ)*(1/sqrt a-1)+(1-a)/30 := by
  have hq0 : 0 < q := by linarith
  have hl0 : 0 < q/6 := by positivity
  have hlq : q/6 ≤ q := by linarith
  have hB (x : ℝ) (hx : x ∈ Icc (q/6) q) : integrand a q x ≤ 1-a :=
    excess_le_one_sub ha ha₁ _
  have H := poisson_clipped_core ha ha₁ hq0 hl0 hlq (Or.inr (dev_anti hq0 hl0)) hB N
  have hsum :
      (∑ k ∈ Finset.range N, lowerCentralTerm a q (k+1)) ≤
        ∑ k ∈ Finset.range N, mode (k+1)*clipped (q/6) q (integrand a q) ((k:ℝ)+1) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hkq : q/6 ≤ (k:ℝ)+1 ∧ (k:ℝ)+1 < q
    · have hmem : (k:ℝ)+1 ∈ Icc (q/6) q := ⟨hkq.1,hkq.2.le⟩
      simp [lowerCentralTerm,clipped,Nat.cast_succ,hkq,hmem]
    · have hp : 0 ≤ clipped (q/6) q (integrand a q) ((k:ℝ)+1) := by
        by_cases h : (k:ℝ)+1 ∈ Icc (q/6) q
        · simpa [clipped,h,integrand] using (excess_nonneg ha₁.le
            (poissonDev_nonneg_pos hq0 (hl0.trans_le h.1)))
        · simp [clipped,h]
      simpa [lowerCentralTerm,Nat.cast_succ,hkq] using
        mul_nonneg (show 0 ≤ mode (k+1) by unfold mode; positivity) hp
  have hI := poissonExcess_left_integral ha ha₁.le hq0 (le_refl _) hlq
  have hW := mul_le_mul_of_nonneg_right (lower_weight_scalar hq) (sub_pos.mpr ha₁).le
  linarith only [hsum.trans H,hI,hW]

#print axioms poisson_upper_analytic
#print axioms poisson_lower_central_analytic
end AgrawalPoissonCore

namespace AgrawalPoissonCore
open Set Real MeasureTheory
open AgrawalPoissonDensity AgrawalPoissonShape AgrawalPoissonClip AgrawalPoissonTail

noncomputable def lowerTailTerm (a q : ℝ) (k : ℕ) : ℝ :=
  if (k:ℝ) < q/6 then mode k * integrand a q k else 0

noncomputable def lowerTerm (a q : ℝ) (k : ℕ) : ℝ :=
  if (k:ℝ) < q then mode k * integrand a q k else 0

theorem mode_nonneg (k : ℕ) : 0 ≤ mode k := by unfold mode; positivity

theorem mode_count_sum_le (N : ℕ) : (∑ k ∈ Finset.range N, mode (k+1)) ≤ 2*sqrt (N:ℝ) := by
  apply le_trans _ (inv_sqrt_lattice_le N)
  apply Finset.sum_le_sum
  intro k hk
  have hk0 : 0 < (k:ℝ)+1 := by positivity
  have H := mode_one_over_sqrt (k+1) (by omega)
  rw [Nat.cast_succ] at H
  exact H.trans (one_div_le_one_div_of_le (Real.sqrt_pos.2 hk0)
    (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hk0.le])))

theorem lowerTail_excess_le {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {k : ℕ} (hk : (k:ℝ) < q/6) :
    integrand a q k ≤ Real.exp (-(8/15:ℝ)*a*q) := by
  have hd : (8/15:ℝ)*q ≤ poissonDev q k := by
    rcases eq_or_ne k 0 with rfl|hk0
    · simp [poissonDev]
      linarith
    · have hkpos : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hh : q/6 ≤ q := by linarith
      exact (poissonDev_one_sixth hq).trans ((dev_anti (l:=(k:ℝ)) hq hkpos)
        (show (k:ℝ) ∈ Icc (k:ℝ) q from ⟨le_rfl,hk.le.trans hh⟩)
        (show q/6 ∈ Icc (k:ℝ) q from ⟨hk.le,hh⟩) hk.le)
  have hh : -a*poissonDev q k ≤ -(8/15:ℝ)*a*q := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hd)]
  unfold integrand excess
  exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.2 hh)

theorem poisson_lower_tail_analytic {a q : ℝ} (ha : 0 < a) (hA : 1/169 ≤ a)
    (hq : 900 ≤ q) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), lowerTailTerm a q k) ≤ 26*exp (-480*a) := by
  let M := ⌊q/6⌋₊
  let E := exp (-(8/15:ℝ)*a*q)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hq0 : 0 < q := by linarith
  have hL : 0 < q/6 := by positivity
  have hM : (M:ℝ) ≤ q/6 := Nat.floor_le hL.le
  have hzero : lowerTailTerm a q 0 ≤ E := by
    have H := lowerTail_excess_le ha hq0 (k:=0) (by simpa using hL)
    simpa [lowerTailTerm,hL,mode,E] using H
  have hs :
      (∑ k ∈ Finset.range N, lowerTailTerm a q (k+1)) ≤
        (∑ k ∈ Finset.range M, mode (k+1))*E := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, if k < M then mode (k+1)*E else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hh : (((k+1:ℕ):ℝ)) < q/6
        · have hKM : k+1 ≤ M := Nat.le_floor hh.le
          have hkm : k < M := by omega
          simp only [lowerTailTerm,if_pos hh,if_pos hkm]
          apply mul_le_mul_of_nonneg_left (lowerTail_excess_le ha hq0 hh) (mode_nonneg _)
        · by_cases hKM : k < M
          · simp only [lowerTailTerm,if_neg hh,if_pos hKM]
            exact mul_nonneg (mode_nonneg _) (Real.exp_pos _).le
          · simp only [lowerTailTerm, if_neg hh, if_neg hKM, le_refl]
      _ ≤ _ := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
        · intro k _ _
          exact mul_nonneg (mode_nonneg _) (Real.exp_pos _).le
  have hsum : (∑ k ∈ Finset.range (N+1), lowerTailTerm a q k) ≤
      (1+2*sqrt (M:ℝ))*E := by
    rw [Finset.sum_range_succ']
    have H := mul_le_mul_of_nonneg_right (mode_count_sum_le M) hE0
    nlinarith only [hs,hzero,H]
  have hqM : 2*sqrt (M:ℝ) ≤ (5/6:ℝ)*sqrt q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (M:ℝ)),Real.sq_sqrt hq0.le]
    nlinarith
  apply hsum.trans
  apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 1+2*sqrt (M:ℝ) ≤ 1+(5/6:ℝ)*sqrt q)
    hE0)
  exact tail_scalar hq hA

theorem poisson_lower_analytic {a q : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hA : 1/169 ≤ a) (hq : 900 ≤ q) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), lowerTerm a q k) ≤
      (3/4:ℝ)*(1/sqrt a-1)+(1-a)/30+26*exp (-480*a) := by
  have hq0 : 0 < q := by linarith
  have he (k : ℕ) : lowerTerm a q k = lowerCentralTerm a q k + lowerTailTerm a q k := by
    by_cases hk : (k:ℝ)<q/6
    · have hkq : (k:ℝ)<q := hk.trans (by linarith)
      simp [lowerTerm,lowerCentralTerm,lowerTailTerm,hk,hkq,not_le.mpr hk]
    · have hk' : q/6 ≤ (k:ℝ) := le_of_not_gt hk
      by_cases hkq : (k:ℝ)<q
      · simp [lowerTerm,lowerCentralTerm,lowerTailTerm,hk,hk',hkq]
      · simp [lowerTerm,lowerCentralTerm,lowerTailTerm,hk,hkq]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have hzero : lowerCentralTerm a q 0=0 := by
    have H : ¬ q/6 ≤ 0 := by linarith
    simp [lowerCentralTerm,H]
  have H := poisson_lower_central_analytic ha ha₁ hq N
  have T := poisson_lower_tail_analytic ha hA hq N
  have J : (∑ k ∈ Finset.range (N+1), lowerCentralTerm a q k) ≤
      (3/4:ℝ)*(1/sqrt a-1)+(1-a)/30 := by
    rw [Finset.sum_range_succ',hzero,add_zero]
    exact H
  linarith only [J,T]

#print axioms poisson_lower_tail_analytic
#print axioms poisson_lower_analytic
end AgrawalPoissonCore
