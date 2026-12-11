import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Brunn–Minkowski and Prékopa–Leindler inequalities on the line

The one-dimensional step of the proof of the Prékopa–Leindler inequality in [Ball, Lecture 5],
which `BrunnMinkowski.lean` uses to prove the Brunn–Minkowski inequality in `ℝⁿ`.

* `brunnMinkowski_line`: if `S, T ⊂ ℝ` are nonempty and measurable, `0 ≤ θ ≤ 1`, and `U`
  contains every `(1 - θ) x + θ y` with `x ∈ S`, `y ∈ T`, then
  `|U| ≥ (1 - θ) |S| + θ |T|` (Lebesgue outer measure). It is proved first for compact `S, T`
  (`brunnMinkowski_line_of_isCompact`) and then by inner regularity.
* `prekopaLeindler_line`: if `f, g, h : ℝ → [0, ∞]` are measurable, `f` and `g` are bounded,
  `0 < θ < 1`, and `h((1 - θ) x + θ y) ≥ f(x)^{1-θ} g(y)^θ` for all `x, y`, then
  `∫ h ≥ (∫ f)^{1-θ} (∫ g)^θ`. It is proved first for `f, g` normalised to have supremum `1`,
  in the stronger form `∫ h ≥ (1 - θ) ∫ f + θ ∫ g` (`prekopaLeindler_line_normalized`).

## Source

[Ball] K. Ball, *An elementary introduction to modern convex geometry*, in *Flavors of
Geometry*, MSRI Publications 31 (1997), Lecture 5, pp. 30–31:

* "**Theorem 5.4** (The Prékopa–Leindler inequality). If `f`, `g` and `m` are nonnegative
  measurable functions on `ℝⁿ`, `λ ∈ (0, 1)` and for all `x` and `y` in `ℝⁿ`,
  `m((1 − λ)x + λy) ≥ f(x)^{1−λ} g(y)^λ` (5.2) then `∫ m ≥ (∫ f)^{1−λ} (∫ g)^λ`."
* From its proof: "We start by checking the one-dimensional Brunn–Minkowski inequality.
  Suppose `A` and `B` are nonempty measurable subsets of the line. Using `| · |` to denote
  length, we want to show that `|(1 − λ)A + λB| ≥ (1 − λ)|A| + λ|B|`. We may assume that `A`
  and `B` are compact and we may shift them so that the right-hand end of `A` and the left-hand
  end of `B` are both at `0`. The set `(1 − λ)A + λB` now includes the essentially disjoint
  sets `(1 − λ)A` and `λB`, so its length is at least the sum of the lengths of these sets."
* "Now suppose we have nonnegative integrable functions `f`, `g`, and `m` on the line,
  satisfying condition (5.2). We may assume that `f` and `g` are bounded. Since the inequality
  to be proved has the same homogeneity as the hypothesis (5.2), we may also assume that `f`
  and `g` are normalised so that `sup f = sup g = 1`. By Fubini's Theorem, we can write the
  integrals of `f` and `g` as integrals of the lengths of their level sets:
  `∫ f(x) dx = ∫₀¹ |(f ≥ t)| dt`, and similarly for `g`. If `f(x) ≥ t` and `g(y) ≥ t` then
  `m((1 − λ)x + λy) ≥ t`. So we have the inclusion `(m ≥ t) ⊃ (1 − λ)(f ≥ t) + λ(g ≥ t)`.
  For `0 ≤ t < 1` the sets on the right are nonempty so the one-dimensional Brunn–Minkowski
  inequality shows that `|(m ≥ t)| ≥ (1 − λ)|(f ≥ t)| + λ|(g ≥ t)|`. Integrating this
  inequality from `0` to `1` we get `∫ m ≥ (1 − λ) ∫ f + λ ∫ g`, and the latter expression is
  at least `(∫ f)^{1−λ} (∫ g)^λ` by the AM/GM inequality. This does the one-dimensional case."

## From the source to Lean

`brunnMinkowski_line` is the one-dimensional Brunn–Minkowski inequality with `λ = θ`; it allows
`θ ∈ {0, 1}`, and any `U ⊇ (1 - θ)S + θT` in place of `(1 - θ)S + θT`, whose length is its
Lebesgue outer measure. The compact case shifts nothing: it places the dilates of `S` and `T`
at the right-hand end `max S` and the left-hand end `min T` of the other set, which meet in a
single point. `prekopaLeindler_line` is Theorem 5.4 for `n = 1` for bounded `f` and `g`, the
case the proof reduces to (the reduction "We may assume that `f` and `g` are bounded" is not
formalized, and nothing here needs it); the functions take values in `[0, ∞]` and the integrals
are lower Lebesgue integrals, so integrability is not assumed. The level sets are the strict ones
`(f > t)`, and the layer-cake formula is Mathlib's `lintegral_eq_lintegral_meas_lt`.
-/

namespace PosetSharedMiddle

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- The one-dimensional Brunn–Minkowski inequality for nonempty compact sets: if `U` contains
`(1 - θ) S + θ T` then `|U| ≥ (1 - θ) |S| + θ |T|`. The sets `(1 - θ) S + θ min T` and
`(1 - θ) max S + θ T` lie in `U`, have lengths `(1 - θ) |S|` and `θ |T|`, and meet in at most
the point `(1 - θ) max S + θ min T`. -/
theorem brunnMinkowski_line_of_isCompact {S T U : Set ℝ} (hS : IsCompact S) (hT : IsCompact T)
    (hSne : S.Nonempty) (hTne : T.Nonempty) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hU : ∀ x ∈ S, ∀ y ∈ T, (1 - θ) * x + θ * y ∈ U) :
    ENNReal.ofReal (1 - θ) * volume S + ENNReal.ofReal θ * volume T ≤ volume U := by
  set m := sSup S
  set m' := sInf T
  have hm : m ∈ S := hS.sSup_mem hSne
  have hm' : m' ∈ T := hT.sInf_mem hTne
  set X := (fun x => x + θ * m') '' ((1 - θ) • S) with hXdef
  set Y := (fun y => y + (1 - θ) * m) '' (θ • T) with hYdef
  have hXU : X ⊆ U := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa [smul_eq_mul] using hU x hx m' hm'
  have hYU : Y ⊆ U := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa [smul_eq_mul, add_comm] using hU m hm y hy
  have hvolX : volume X = ENNReal.ofReal (1 - θ) * volume S := by
    rw [hXdef, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_smul]
    simp [abs_of_nonneg (sub_nonneg.2 hθ1)]
  have hvolY : volume Y = ENNReal.ofReal θ * volume T := by
    rw [hYdef, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_smul]
    simp [abs_of_nonneg hθ0]
  have hXY : X ∩ Y ⊆ {(1 - θ) * m + θ * m'} := by
    rintro z ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, ⟨y, hy, rfl⟩, hzy⟩⟩
    have hxm : x ≤ m := le_csSup hS.bddAbove hx
    have hym : m' ≤ y := csInf_le hT.bddBelow hy
    simp only [smul_eq_mul] at hzy ⊢
    rw [mem_singleton_iff]
    apply le_antisymm
    · nlinarith
    · nlinarith
  have hYm : MeasurableSet Y :=
    ((hT.smul θ).image (continuous_id.add continuous_const)).measurableSet
  have hinter : volume (X ∩ Y) = 0 := measure_mono_null hXY (measure_singleton _)
  calc ENNReal.ofReal (1 - θ) * volume S + ENNReal.ofReal θ * volume T
      = volume X + volume Y := by rw [hvolX, hvolY]
    _ = volume (X ∪ Y) := by rw [← measure_union_add_inter X hYm, hinter, add_zero]
    _ ≤ volume U := measure_mono (union_subset hXU hYU)

/-- **The one-dimensional Brunn–Minkowski inequality** ([Ball, proof of Thm 5.4]): if `S, T ⊂ ℝ`
are nonempty and measurable, `0 ≤ θ ≤ 1`, and `U` contains `(1 - θ) S + θ T`, then
`|U| ≥ (1 - θ) |S| + θ |T|`. From the compact case by inner regularity. -/
theorem brunnMinkowski_line {S T U : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hSne : S.Nonempty) (hTne : T.Nonempty) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hU : ∀ x ∈ S, ∀ y ∈ T, (1 - θ) * x + θ * y ∈ U) :
    ENNReal.ofReal (1 - θ) * volume S + ENNReal.ofReal θ * volume T ≤ volume U := by
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨t₀, ht₀⟩ := hTne
  rw [hS.measure_eq_iSup_isCompact, hT.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup, iSup_and']
  refine ENNReal.biSup_add_biSup_le' ⟨∅, ⟨empty_subset _, isCompact_empty⟩⟩
    ⟨∅, ⟨empty_subset _, isCompact_empty⟩⟩ fun K hK K' hK' => ?_
  have h1 := brunnMinkowski_line_of_isCompact (hK.2.insert s₀) (hK'.2.insert t₀)
    (insert_nonempty _ _) (insert_nonempty _ _) hθ0 hθ1
    (fun x hx y hy => hU x (insert_subset hs₀ hK.1 hx) y (insert_subset ht₀ hK'.1 hy))
  refine le_trans ?_ h1
  gcongr <;> exact subset_insert _ _

/-- The layer-cake formula for a measurable function on the line with finite values. -/
theorem lintegral_eq_lintegral_volume_lt {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ x, f x ≠ ∞) :
    ∫⁻ x, f x = ∫⁻ t in Ioi 0, volume {x | ENNReal.ofReal t < f x} := by
  calc ∫⁻ x, f x = ∫⁻ x, ENNReal.ofReal (f x).toReal :=
        lintegral_congr fun x => (ENNReal.ofReal_toReal (hfin x)).symm
    _ = ∫⁻ t in Ioi 0, volume {x | t < (f x).toReal} :=
        lintegral_eq_lintegral_meas_lt volume
          (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
          hf.ennreal_toReal.aemeasurable
    _ = ∫⁻ t in Ioi 0, volume {x | ENNReal.ofReal t < f x} := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        congr 1
        ext x
        exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) (hfin x)).symm

/-- The measure of the level set `{x | ofReal t < f x}` is antitone in `t`, hence measurable. -/
theorem measurable_volume_levelSet (f : ℝ → ℝ≥0∞) :
    Measurable fun t : ℝ => volume {x | ENNReal.ofReal t < f x} := by
  refine Antitone.measurable fun t t' htt' => measure_mono fun x hx => ?_
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htt') hx

/-- The one-dimensional Prékopa–Leindler inequality for `f, g ≤ 1` with supremum `1`, in the
arithmetic-mean form `∫ h ≥ (1 - θ) ∫ f + θ ∫ g` ([Ball, proof of Thm 5.4]): the level sets
`(h > t)` contain `(1 - θ) (f > t) + θ (g > t)`, which are nonempty for `t < 1`; apply
`brunnMinkowski_line` and integrate over `t` (layer-cake formula). `h` is replaced by
`min h 1` so that the layer-cake formula applies to it. -/
theorem prekopaLeindler_line_normalized {f g h : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ y, g y ≤ 1)
    (hfsup : ∀ t < 1, ∃ x, t < f x) (hgsup : ∀ t < 1, ∃ y, t < g y) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hfgh : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    ENNReal.ofReal (1 - θ) * (∫⁻ x, f x) + ENNReal.ofReal θ * (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  set h' : ℝ → ℝ≥0∞ := fun z => min (h z) 1 with hh'def
  have hh' : Measurable h' := hh.min measurable_const
  have hfin : ∀ (k : ℝ → ℝ≥0∞), (∀ x, k x ≤ 1) → ∀ x, k x ≠ ∞ :=
    fun k hk x => ne_top_of_le_ne_top ENNReal.one_ne_top (hk x)
  have key : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (1 - θ) * volume {x | ENNReal.ofReal t < f x} +
        ENNReal.ofReal θ * volume {y | ENNReal.ofReal t < g y} ≤
        volume {z | ENNReal.ofReal t < h' z} := by
    intro t ht
    by_cases ht1 : t < 1
    · have hlt1 : ENNReal.ofReal t < 1 := by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ht1
      refine brunnMinkowski_line (measurableSet_lt measurable_const hf)
        (measurableSet_lt measurable_const hg) (hfsup _ hlt1) (hgsup _ hlt1) hθ0.le hθ1.le ?_
      intro x hx y hy
      simp only [mem_ofPred_eq] at hx hy ⊢
      have ht0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
      have htt : ENNReal.ofReal t = ENNReal.ofReal t ^ (1 - θ) * ENNReal.ofReal t ^ θ := by
        rw [← ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top]; simp
      refine lt_min ?_ hlt1
      calc ENNReal.ofReal t = ENNReal.ofReal t ^ (1 - θ) * ENNReal.ofReal t ^ θ := htt
        _ < f x ^ (1 - θ) * g y ^ θ :=
            ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow hx (sub_pos.2 hθ1))
              (ENNReal.rpow_lt_rpow hy hθ0)
        _ ≤ h ((1 - θ) * x + θ * y) := hfgh x y
    · have hempty : ∀ (k : ℝ → ℝ≥0∞), (∀ x, k x ≤ 1) → {x | ENNReal.ofReal t < k x} = ∅ := by
        intro k hk
        refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
        have h1t : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (not_lt.1 ht1)
        exact absurd (lt_of_lt_of_le hx (hk x)) (not_lt.2 h1t)
      rw [hempty f hf1, hempty g hg1]
      simp
  calc ENNReal.ofReal (1 - θ) * (∫⁻ x, f x) + ENNReal.ofReal θ * (∫⁻ y, g y)
      = ENNReal.ofReal (1 - θ) * (∫⁻ t in Ioi 0, volume {x | ENNReal.ofReal t < f x}) +
          ENNReal.ofReal θ * (∫⁻ t in Ioi 0, volume {y | ENNReal.ofReal t < g y}) := by
        rw [lintegral_eq_lintegral_volume_lt hf (hfin f hf1),
          lintegral_eq_lintegral_volume_lt hg (hfin g hg1)]
    _ = ∫⁻ t in Ioi 0, (ENNReal.ofReal (1 - θ) * volume {x | ENNReal.ofReal t < f x} +
          ENNReal.ofReal θ * volume {y | ENNReal.ofReal t < g y}) := by
        rw [lintegral_add_left ((measurable_volume_levelSet f).const_mul _),
          lintegral_const_mul _ (measurable_volume_levelSet f),
          lintegral_const_mul _ (measurable_volume_levelSet g)]
    _ ≤ ∫⁻ t in Ioi 0, volume {z | ENNReal.ofReal t < h' z} :=
        setLIntegral_mono (measurable_volume_levelSet h') key
    _ = ∫⁻ z, h' z :=
        (lintegral_eq_lintegral_volume_lt hh' (hfin h' fun _ => min_le_right _ _)).symm
    _ ≤ ∫⁻ z, h z := lintegral_mono fun _ => min_le_left _ _

/-- **The one-dimensional Prékopa–Leindler inequality** ([Ball, Thm 5.4] for `n = 1`) for
bounded `f` and `g`: if `f, g, h : ℝ → [0, ∞]` are measurable, `sup f, sup g < ∞`,
`0 < θ < 1`, and `h((1 - θ) x + θ y) ≥ f(x)^{1-θ} g(y)^θ` for all `x, y`, then
`∫ h ≥ (∫ f)^{1-θ} (∫ g)^θ`. If `sup f` or `sup g` is `0`, the right side vanishes. Otherwise
divide `f`, `g`, `h` by `sup f`, `sup g`, `(sup f)^{1-θ} (sup g)^θ`, apply
`prekopaLeindler_line_normalized`, and finish with the weighted AM–GM inequality. -/
theorem prekopaLeindler_line {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hfb : ⨆ x, f x ≠ ∞) (hgb : ⨆ y, g y ≠ ∞) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hfgh : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ y, g y) ^ θ ≤ ∫⁻ z, h z := by
  set a := ⨆ x, f x with ha_def
  set b := ⨆ y, g y with hb_def
  have hθ1' : 0 < 1 - θ := sub_pos.2 hθ1
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hf0 : ∀ x, f x = 0 := fun x => le_antisymm (ha0 ▸ le_iSup f x) zero_le
    simp [hf0, ENNReal.zero_rpow_of_pos hθ1']
  rcases eq_or_ne b 0 with hb0 | hb0
  · have hg0 : ∀ y, g y = 0 := fun y => le_antisymm (hb0 ▸ le_iSup g y) zero_le
    simp [hg0, ENNReal.zero_rpow_of_pos hθ0]
  set c := a ^ (1 - θ) * b ^ θ with hc_def
  have hac0 : a ^ (1 - θ) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) hfb).ne'
  have hact : a ^ (1 - θ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hθ1'.le hfb
  have hbc0 : b ^ θ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hgb).ne'
  have hbct : b ^ θ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hθ0.le hgb
  have hc0 : c ≠ 0 := mul_ne_zero hac0 hbc0
  have hct : c ≠ ∞ := ENNReal.mul_ne_top hact hbct
  have hfle : ∀ x, a⁻¹ * f x ≤ 1 := fun x => by
    calc a⁻¹ * f x ≤ a⁻¹ * a := by gcongr; exact le_iSup f x
      _ = 1 := ENNReal.inv_mul_cancel ha0 hfb
  have hgle : ∀ y, b⁻¹ * g y ≤ 1 := fun y => by
    calc b⁻¹ * g y ≤ b⁻¹ * b := by gcongr; exact le_iSup g y
      _ = 1 := ENNReal.inv_mul_cancel hb0 hgb
  have key := prekopaLeindler_line_normalized (f := fun x => a⁻¹ * f x)
    (g := fun y => b⁻¹ * g y) (h := fun z => c⁻¹ * h z) (hf.const_mul _) (hg.const_mul _)
    (hh.const_mul _)
    hfle hgle
    (fun t ht => lt_iSup_iff.1 (by rwa [← ENNReal.mul_iSup, ENNReal.inv_mul_cancel ha0 hfb]))
    (fun t ht => lt_iSup_iff.1 (by rwa [← ENNReal.mul_iSup, ENNReal.inv_mul_cancel hb0 hgb]))
    hθ0 hθ1 (fun x y => by
      calc (a⁻¹ * f x) ^ (1 - θ) * (b⁻¹ * g y) ^ θ = c⁻¹ * (f x ^ (1 - θ) * g y ^ θ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ1'.le, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
              ENNReal.inv_rpow, ENNReal.inv_rpow, hc_def,
              ENNReal.mul_inv (Or.inl hac0) (Or.inl hact)]
            ring
        _ ≤ c⁻¹ * h ((1 - θ) * x + θ * y) := by gcongr; exact hfgh x y)
  have amgm : (∫⁻ x, a⁻¹ * f x) ^ (1 - θ) * (∫⁻ y, b⁻¹ * g y) ^ θ ≤
      ENNReal.ofReal (1 - θ) * (∫⁻ x, a⁻¹ * f x) + ENNReal.ofReal θ * (∫⁻ y, b⁻¹ * g y) := by
    have := ENNReal.geom_mean_le_arith_mean2_weighted (Real.toNNReal (1 - θ)) (Real.toNNReal θ)
      (∫⁻ x, a⁻¹ * f x) (∫⁻ y, b⁻¹ * g y)
      (by rw [← Real.toNNReal_add hθ1'.le hθ0.le]; simp)
    rwa [Real.coe_toNNReal _ hθ1'.le, Real.coe_toNNReal _ hθ0.le] at this
  have hscale : ∀ (r : ℝ≥0∞) (k : ℝ → ℝ≥0∞), r ≠ 0 → r ≠ ∞ → Measurable k →
      ∫⁻ x, k x = r * ∫⁻ x, r⁻¹ * k x := by
    intro r k hr0 hrt hk
    rw [← lintegral_const_mul _ (hk.const_mul _)]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hrt, one_mul]
  calc (∫⁻ x, f x) ^ (1 - θ) * (∫⁻ y, g y) ^ θ
      = c * ((∫⁻ x, a⁻¹ * f x) ^ (1 - θ) * (∫⁻ y, b⁻¹ * g y) ^ θ) := by
        rw [hscale a f ha0 hfb hf, hscale b g hb0 hgb hg, ENNReal.mul_rpow_of_nonneg _ _ hθ1'.le,
          ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, hc_def]
        ring
    _ ≤ c * ∫⁻ z, c⁻¹ * h z := by gcongr; exact amgm.trans key
    _ = ∫⁻ z, h z := (hscale c h hc0 hct hh).symm

end PosetSharedMiddle
