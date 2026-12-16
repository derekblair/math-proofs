import MathProofs.FranklHeightSixRestrictions.AmbientThirdIntersection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Three-Term Asymptotics of Cubic Moments for Fixed-Rank Stars

Complete combinatorial and analytic Lean formalization of the upper-bound half of
`research/reports/2026-11-29-frankl-height-six/frankl-rank-star-moment.md`
(PR #147 HEAD commit `86d09bd54`, paired with `ProjectivePlaneSharpness.lean`).

For any finite nonempty set family `F` of size `M` and any collection `B ⊆ F` of
pairwise-incomparable members whose containing stars `S_X = {A ∈ F | X ⊆ A}` satisfy
`|S_X ∩ S_Y| ≤ 1` (`X ≠ Y`) and `|S_X| ≤ α M`:

* `cubic_star_moment_two`: for `0 ≤ α ≤ 1/8`,
  `∑_{X ∈ B} (|S_X| / M)^3 ≤ α/4 + 2 α^2`.
* `cubic_star_moment_sharp_second`: for `0 ≤ α ≤ 1/16`,
  `∑_{X ∈ B} (|S_X| / M)^3 ≤ α/4 + (3/2) α^2 + 28 α^3`.
* `cubic_star_moment_third_order_upper`: for literal finite nonempty intersection-closed
  families `F`, for every `ε > 0` there exists `α₀ > 0` such that for all `0 < α ≤ α₀`
  and all admissible `(F, B)`,
  `(∑_{X ∈ B} (|S_X| / M)^3 - α/4 - (3/2) α^2) / α^3 ≤ -4 + ε`.

Exact sharpness of the third-order envelope `-4` along prime-order projective planes
`PG(2, q)` is proved in `ProjectivePlaneSharpness.lean`.
-/

namespace FranklHeightSixRestrictions

namespace StarMoment

open Finset

variable {ι : Type*} [DecidableEq ι]

/-! ## Elementary Cauchy–Schwarz and square-completion helpers -/

private theorem sq_sum_le_card_mul_sum_sq {β : Type*} (s : Finset β) (f : β → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      calc ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ j ∈ s, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) :=
              sum_congr rfl fun j _ => by ring
        _ = (∑ _ ∈ s, (f i) ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, (f j) ^ 2 := by
              rw [sum_add_distrib, sum_sub_distrib]
        _ = (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
              rw [sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← sum_mul, ← mul_sum]; ring
    rw [hmid]; ring
  linarith

private theorem square_complete {a k z : ℝ} (ha : 0 ≤ a) :
    -(a / 2) * z ^ 2 + k * a ^ 2 * z ≤ (k ^ 2 / 2) * a ^ 3 := by
  have hq := mul_nonneg (by linarith : 0 ≤ a / 2) (sq_nonneg (z - k * a))
  nlinarith only [hq]

private theorem small_remainder {a c z v : ℝ} (ha : 0 ≤ a)
    (hq : v ≤ -(a / 2)) (hc₁ : -(7 * a ^ 2) ≤ c) (hc₂ : c ≤ 0) :
    v * z ^ 2 + c * z ≤ (49 / 2 : ℝ) * a ^ 3 := by
  have hv := mul_le_mul_of_nonneg_right hq (sq_nonneg z)
  by_cases hz : 0 ≤ z
  · have hcz := mul_nonpos_of_nonpos_of_nonneg hc₂ hz
    have hqz := mul_nonpos_of_nonpos_of_nonneg (by linarith : v ≤ 0) (sq_nonneg z)
    have ha3 : 0 ≤ (49 / 2 : ℝ) * a ^ 3 := by positivity
    linarith
  · have hcz := mul_le_mul_of_nonpos_right hc₁ (le_of_not_ge hz)
    have hs := square_complete (a := a) (k := -7) (z := z) ha
    nlinarith only [hv, hcz, hs]

private theorem large_remainder {a c z v k : ℝ} (ha : 0 ≤ a)
    (hq : v ≤ -(a / 2)) (hc₁ : 0 ≤ c) (hc₂ : c ≤ k * a ^ 2) :
    v * z ^ 2 + c * z ≤ (k ^ 2 / 2) * a ^ 3 := by
  have hv := mul_le_mul_of_nonneg_right hq (sq_nonneg z)
  by_cases hz : 0 ≤ z
  · have hcz := mul_le_mul_of_nonneg_right hc₂ hz
    have hs := square_complete (a := a) (k := k) (z := z) ha
    nlinarith only [hv, hcz, hs]
  · have hcz := mul_nonpos_of_nonneg_of_nonpos hc₁ (le_of_not_ge hz)
    have hqz := mul_nonpos_of_nonpos_of_nonneg (by linarith : v ≤ 0) (sq_nonneg z)
    have ha3 : 0 ≤ (k ^ 2 / 2) * a ^ 3 := by positivity
    linarith

/-! ## Definitions, private-point reduction, and bottom removal -/

/-- The cubic star moment `P = ∑_{X ∈ B} (occurs F X / |F|)^3`. -/
noncomputable def starCubicMoment (F B : Finset (Finset ι)) : ℝ :=
  ∑ X ∈ B, ((occurs F X : ℝ) / (F.card : ℝ)) ^ 3

/-- The reduced star `S'_X = {A ∈ F | X ⊆ A} \ {X}` after removing the private base `X`. -/
def reducedStar (F : Finset (Finset ι)) (X : Finset ι) : Finset (Finset ι) :=
  (F.filter (X ⊆ ·)).erase X

private noncomputable def redSize (F : Finset (Finset ι)) (X : Finset ι) : ℝ :=
  ((reducedStar F X).card : ℝ) / (F.card : ℝ)

private noncomputable def redMoment (F B : Finset (Finset ι)) (k : ℕ) : ℝ :=
  ∑ X ∈ B, (redSize F X) ^ k

theorem card_reducedStar {F : Finset (Finset ι)} {X : Finset ι} (hXF : X ∈ F) :
    (reducedStar F X).card + 1 = occurs F X :=
  card_erase_add_one (mem_filter.2 ⟨hXF, Subset.rfl⟩)

theorem reducedStar_subset_sdiff
    {F B : Finset (Finset ι)}
    (hincomp : ∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y)
    {X : Finset ι} (hX : X ∈ B) :
    reducedStar F X ⊆ F \ B := by
  intro A hA
  have hne : A ≠ X := (mem_erase.1 hA).1
  have hflt := mem_filter.1 (mem_erase.1 hA).2
  exact mem_sdiff.2 ⟨hflt.1, fun hAB => hne (hincomp X hX A hAB hflt.2).symm⟩

theorem reducedStar_inter_le_one
    {F B : Finset (Finset ι)}
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {X Y : Finset ι} (hX : X ∈ B) (hY : Y ∈ B) (hne : X ≠ Y) :
    (reducedStar F X ∩ reducedStar F Y).card ≤ 1 := by
  have hsub : reducedStar F X ∩ reducedStar F Y ⊆ F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·) :=
    inter_subset_inter (erase_subset _ _) (erase_subset _ _)
  exact (card_le_card hsub).trans (hlin X hX Y hY hne)

/-- A finite nonempty intersection-closed family contains a unique minimum member `bot`,
which lies below every member of `F`. -/
theorem exists_bottom_of_interClosed
    {F : Finset (Finset ι)} (hFne : F.Nonempty) (hcl : InterClosed F) :
    ∃ bot ∈ F, ∀ A ∈ F, bot ⊆ A := by
  obtain ⟨bot, hbotF, hmin⟩ := exists_min_image F Finset.card hFne
  refine ⟨bot, hbotF, fun A hAF => ?_⟩
  have hiF : bot ∩ A ∈ F := hcl hbotF hAF
  have hEq : bot ∩ A = bot :=
    eq_of_subset_of_card_le inter_subset_left (hmin (bot ∩ A) hiF)
  exact hEq ▸ inter_subset_right

/-- When `F` is intersection-closed and `α < 1`, the bottom element `bot` lies in `F \ B`
and in none of the reduced stars `reducedStar F X` (`X ∈ B`), so `R = (F \ B).erase bot`
contains every reduced star and has size `|F| - |B| - 1`. -/
theorem exists_residual_without_bottom
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hcl : InterClosed F)
    (hBF : B ⊆ F) (hincomp : ∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y)
    {α : ℝ} (hα1 : α < 1)
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    ∃ R ⊆ F, R.card + B.card + 1 = F.card ∧ ∀ X ∈ B, reducedStar F X ⊆ R := by
  obtain ⟨bot, hbotF, hbot_le⟩ := exists_bottom_of_interClosed hFne hcl
  have hbot_notB : bot ∉ B := by
    intro hbotB
    have hfull : occurs F bot = F.card := by
      unfold occurs; rw [filter_true_of_mem hbot_le]
    have hc := hcap bot hbotB
    rw [hfull] at hc
    have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
    nlinarith only [hc, hα1, hM_pos]
  have hbot_in : bot ∈ F \ B := mem_sdiff.2 ⟨hbotF, hbot_notB⟩
  refine ⟨(F \ B).erase bot, (erase_subset _ _).trans sdiff_subset, ?_, ?_⟩
  · have h1 := card_erase_add_one hbot_in
    have h2 := card_sdiff_add_card_eq_card hBF
    omega
  · intro X hX A hA
    refine mem_erase.2 ⟨?_, reducedStar_subset_sdiff hincomp hX hA⟩
    intro hAbot
    have hXA : X ⊆ A := (mem_filter.1 (mem_erase.1 hA).2).2
    have hEq : X = bot := Finset.Subset.antisymm (hAbot ▸ hXA) (hbot_le X (hBF hX))
    exact hbot_notB (hEq ▸ hX)

/-! ## Exact reconstruction and parametric reduced-moment inequalities -/

/-- Exact private-point reconstruction identity:
`P = P_3 + 3 b P_2 + 3 b^2 P_1 + x b^2`. -/
private theorem star_moment_exact_decomp
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) :
    let b : ℝ := 1 / (F.card : ℝ)
    let x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    starCubicMoment F B =
      redMoment F B 3 + 3 * b * redMoment F B 2 + 3 * b ^ 2 * redMoment F B 1 + x * b ^ 2 := by
  dsimp only
  have hM_ne : (F.card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast card_pos.2 hFne)
  have hterm : ∀ X ∈ B,
      ((occurs F X : ℝ) / (F.card : ℝ)) ^ 3 =
        (redSize F X) ^ 3 + 3 * (1 / (F.card : ℝ)) * (redSize F X) ^ 2 +
          3 * (1 / (F.card : ℝ)) ^ 2 * (redSize F X) + (1 / (F.card : ℝ)) ^ 3 := by
    intro X hX
    have hsplit : (occurs F X : ℝ) / (F.card : ℝ) = redSize F X + 1 / (F.card : ℝ) := by
      unfold redSize
      have hc : (occurs F X : ℝ) = ((reducedStar F X).card : ℝ) + 1 := by
        exact_mod_cast (card_reducedStar (hBF hX)).symm
      rw [hc]; ring
    rw [hsplit]; ring
  unfold starCubicMoment redMoment
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
  have hx : (B.card : ℝ) * (1 / (F.card : ℝ)) ^ 3 =
      ((B.card : ℝ) / (F.card : ℝ)) * (1 / (F.card : ℝ)) ^ 2 := by ring
  rw [hx]
  simp only [pow_one]

private theorem redSize_bounds
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) {α : ℝ}
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ))
    {X : Finset ι} (hX : X ∈ B) :
    0 ≤ redSize F X ∧ redSize F X ≤ α - 1 / (F.card : ℝ) := by
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hM_ne : (F.card : ℝ) ≠ 0 := ne_of_gt hM_pos
  refine ⟨by unfold redSize; positivity, ?_⟩
  unfold redSize
  have hc : ((reducedStar F X).card : ℝ) = (occurs F X : ℝ) - 1 := by
    have := card_reducedStar (hBF hX)
    have hcast : ((reducedStar F X).card : ℝ) + 1 = (occurs F X : ℝ) := by exact_mod_cast this
    linarith
  have hdiv : ((occurs F X : ℝ) - 1) / (F.card : ℝ) ≤ α - 1 / (F.card : ℝ) := by
    rw [sub_div]
    have hle : (occurs F X : ℝ) / (F.card : ℝ) ≤ α := (div_le_iff₀ hM_pos).2 (hcap X hX)
    linarith
  rwa [hc]

private theorem redMoment_basic_bounds
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) {α : ℝ}
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    let b : ℝ := 1 / (F.card : ℝ)
    let x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    let A : ℝ := α - b
    0 ≤ redMoment F B 1 ∧ 0 ≤ redMoment F B 2 ∧ 0 ≤ redMoment F B 3 ∧
    redMoment F B 1 ≤ (B.card : ℝ) * A ∧
    b * redMoment F B 1 ≤ x * A ∧
    redMoment F B 2 ≤ A * redMoment F B 1 ∧
    b * redMoment F B 2 ≤ x * A ^ 2 ∧
    redMoment F B 3 ≤ A * redMoment F B 2 ∧
    redMoment F B 3 ≤ (B.card : ℝ) * A ^ 3 := by
  dsimp only
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hb_nn : 0 ≤ 1 / (F.card : ℝ) := by positivity
  have hP1_nn : 0 ≤ redMoment F B 1 :=
    sum_nonneg fun X hX => by simp only [pow_one]; exact (redSize_bounds hFne hBF hcap hX).1
  have hP2_nn : 0 ≤ redMoment F B 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hP3_nn : 0 ≤ redMoment F B 3 :=
    sum_nonneg fun X hX => pow_nonneg (redSize_bounds hFne hBF hcap hX).1 3
  have hP1_le : redMoment F B 1 ≤ (B.card : ℝ) * (α - 1 / (F.card : ℝ)) := by
    calc redMoment F B 1
        = ∑ X ∈ B, redSize F X := sum_congr rfl fun _ _ => pow_one _
      _ ≤ ∑ _ ∈ B, (α - 1 / (F.card : ℝ)) :=
            sum_le_sum fun X hX => (redSize_bounds hFne hBF hcap hX).2
      _ = (B.card : ℝ) * (α - 1 / (F.card : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hbP1_le : (1 / (F.card : ℝ)) * redMoment F B 1 ≤
      ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hP1_le hb_nn
    linarith [show (1 / (F.card : ℝ)) * ((B.card : ℝ) * (α - 1 / (F.card : ℝ))) =
      ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) by ring]
  have hP2_le_AP1 : redMoment F B 2 ≤ (α - 1 / (F.card : ℝ)) * redMoment F B 1 := by
    unfold redMoment
    rw [mul_sum]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨h0, hA⟩ := redSize_bounds hFne hBF hcap hX
    have : (redSize F X) ^ 2 = redSize F X * redSize F X := sq _
    rw [this, pow_one]
    exact mul_le_mul_of_nonneg_right hA h0
  have hP2_le_mA2 : redMoment F B 2 ≤ (B.card : ℝ) * (α - 1 / (F.card : ℝ)) ^ 2 := by
    calc redMoment F B 2
        ≤ ∑ _ ∈ B, (α - 1 / (F.card : ℝ)) ^ 2 := by
            refine sum_le_sum fun X hX => ?_
            obtain ⟨h0, hA⟩ := redSize_bounds hFne hBF hcap hX
            nlinarith only [h0, hA]
      _ = (B.card : ℝ) * (α - 1 / (F.card : ℝ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hbP2_le : (1 / (F.card : ℝ)) * redMoment F B 2 ≤
      ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hP2_le_mA2 hb_nn
    linarith [show (1 / (F.card : ℝ)) * ((B.card : ℝ) * (α - 1 / (F.card : ℝ)) ^ 2) =
      ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) ^ 2 by ring]
  have hP3_le_AP2 : redMoment F B 3 ≤ (α - 1 / (F.card : ℝ)) * redMoment F B 2 := by
    unfold redMoment
    rw [mul_sum]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨h0, hA⟩ := redSize_bounds hFne hBF hcap hX
    have : (redSize F X) ^ 3 = redSize F X * (redSize F X) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have hP3_le_mA3 : redMoment F B 3 ≤ (B.card : ℝ) * (α - 1 / (F.card : ℝ)) ^ 3 := by
    calc redMoment F B 3
        ≤ ∑ _ ∈ B, (α - 1 / (F.card : ℝ)) ^ 3 := by
            refine sum_le_sum fun X hX => ?_
            obtain ⟨h0, hA⟩ := redSize_bounds hFne hBF hcap hX
            have hsq : (redSize F X) ^ 2 ≤ (α - 1 / (F.card : ℝ)) ^ 2 := by nlinarith only [h0, hA]
            have h3 : (redSize F X) ^ 3 = redSize F X * (redSize F X) ^ 2 := by ring
            have hA3 : (α - 1 / (F.card : ℝ)) ^ 3 = (α - 1 / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) ^ 2 := by ring
            rw [h3, hA3]
            exact mul_le_mul hA hsq (sq_nonneg _) (le_trans h0 hA)
      _ = (B.card : ℝ) * (α - 1 / (F.card : ℝ)) ^ 3 := by rw [sum_const, nsmul_eq_mul]
  exact ⟨hP1_nn, hP2_nn, hP3_nn, hP1_le, hbP1_le, hP2_le_AP1, hbP2_le, hP3_le_AP2, hP3_le_mA3⟩

/-- Pair-count inequality on any residual set `R` containing all reduced stars:
`P_2 - b * P_1 ≤ ρ * (ρ - b)`, where `ρ = |R| / |F|` and `b = 1 / |F|`. -/
private theorem reduced_pair_bound
    {F B R : Finset (Finset ι)} (hFne : F.Nonempty)
    (hR : ∀ X ∈ B, reducedStar F X ⊆ R)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1) :
    let b : ℝ := 1 / (F.card : ℝ)
    let ρ : ℝ := (R.card : ℝ) / (F.card : ℝ)
    redMoment F B 2 - b * redMoment F B 1 ≤ ρ * (ρ - b) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hpair_nat := AmbientThirdIntersection.star_pair_sum_le hR
    (fun X hX Y hY hne => reducedStar_inter_le_one hlin hX hY hne)
  have hpair_r : (∑ X ∈ B, (((reducedStar F X).card * ((reducedStar F X).card - 1) : ℕ) : ℝ)) ≤
      ((R.card * (R.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast hpair_nat
  have hlhs : ∑ X ∈ B, (((reducedStar F X).card * ((reducedStar F X).card - 1) : ℕ) : ℝ) / (F.card : ℝ) ^ 2 =
      redMoment F B 2 - (1 / (F.card : ℝ)) * redMoment F B 1 := by
    unfold redMoment redSize
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    cases hcard : (reducedStar F X).card with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel]
      push_cast; ring
  have hrhs : ((R.card * (R.card - 1) : ℕ) : ℝ) / (F.card : ℝ) ^ 2 =
      ((R.card : ℝ) / (F.card : ℝ)) * ((R.card : ℝ) / (F.card : ℝ) - 1 / (F.card : ℝ)) := by
    cases hrc : R.card with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel]
      push_cast; ring
  have hdiv := div_le_div_of_nonneg_right hpair_r (sq_nonneg (F.card : ℝ))
  rw [Finset.sum_div] at hdiv
  rwa [hlhs, hrhs] at hdiv

/-- Weighted Cauchy–Schwarz bound on any residual set `R` containing all reduced stars:
`P_3^2 ≤ ρ * ((A^2 - A b) * P_3 + b * P_2^2)`. -/
private theorem reduced_weighted_cs
    {F B R : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F)
    (hR : ∀ X ∈ B, reducedStar F X ⊆ R)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    let b : ℝ := 1 / (F.card : ℝ)
    let ρ : ℝ := (R.card : ℝ) / (F.card : ℝ)
    let A : ℝ := α - b
    (redMoment F B 3) ^ 2 ≤ ρ * ((A ^ 2 - A * b) * redMoment F B 3 + b * (redMoment F B 2) ^ 2) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hM_ne : (F.card : ℝ) ≠ 0 := ne_of_gt hM_pos
  let f : Finset ι → ℝ := fun T => ∑ X ∈ B, if T ∈ reducedStar F X then (redSize F X) ^ 2 else 0
  have hsum_f : ∑ T ∈ R, f T = (F.card : ℝ) * redMoment F B 3 := by
    calc ∑ T ∈ R, f T
        = ∑ X ∈ B, ∑ T ∈ R, (if T ∈ reducedStar F X then (redSize F X) ^ 2 else 0) := sum_comm
      _ = ∑ X ∈ B, ((reducedStar F X).card : ℝ) * (redSize F X) ^ 2 := by
            refine sum_congr rfl fun X hX => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_eq_right.2 (hR X hX)]
      _ = (F.card : ℝ) * redMoment F B 3 := by
            unfold redMoment redSize
            rw [mul_sum]
            refine sum_congr rfl fun X _ => ?_
            field_simp
  have hcs := sq_sum_le_card_mul_sum_sq R f
  rw [hsum_f] at hcs
  have hsq_expand : ∑ T ∈ R, (f T) ^ 2 =
      ∑ X ∈ B, ∑ Y ∈ B, ((reducedStar F X ∩ reducedStar F Y).card : ℝ) *
        ((redSize F X) ^ 2 * (redSize F Y) ^ 2) := by
    calc ∑ T ∈ R, (f T) ^ 2
        = ∑ T ∈ R, ∑ X ∈ B, ∑ Y ∈ B,
            (if T ∈ reducedStar F X ∧ T ∈ reducedStar F Y then (redSize F X) ^ 2 * (redSize F Y) ^ 2 else 0) := by
            refine sum_congr rfl fun T _ => ?_
            dsimp only [f]
            rw [sq, sum_mul]
            refine sum_congr rfl fun X _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun Y _ => ?_
            by_cases hX : T ∈ reducedStar F X <;> by_cases hY : T ∈ reducedStar F Y <;> simp [hX, hY]
      _ = ∑ X ∈ B, ∑ T ∈ R, ∑ Y ∈ B,
            (if T ∈ reducedStar F X ∧ T ∈ reducedStar F Y then (redSize F X) ^ 2 * (redSize F Y) ^ 2 else 0) := sum_comm
      _ = ∑ X ∈ B, ∑ Y ∈ B, ∑ T ∈ R,
            (if T ∈ reducedStar F X ∧ T ∈ reducedStar F Y then (redSize F X) ^ 2 * (redSize F Y) ^ 2 else 0) :=
            sum_congr rfl fun X _ => sum_comm
      _ = ∑ X ∈ B, ∑ Y ∈ B, ((reducedStar F X ∩ reducedStar F Y).card : ℝ) *
            ((redSize F X) ^ 2 * (redSize F Y) ^ 2) := by
            refine sum_congr rfl fun X hX => sum_congr rfl fun Y _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            have hsub : reducedStar F X ∩ reducedStar F Y ⊆ R := inter_subset_left.trans (hR X hX)
            have hfeq : R.filter (fun T => T ∈ reducedStar F X ∧ T ∈ reducedStar F Y) =
                reducedStar F X ∩ reducedStar F Y := by
              ext T; simp only [mem_filter, mem_inter]
              exact ⟨fun h => h.2, fun h => ⟨hsub (mem_inter.2 h), h⟩⟩
            rw [hfeq]
  have hsq_le : ∑ T ∈ R, (f T) ^ 2 ≤
      (F.card : ℝ) * (∑ X ∈ B, (redSize F X) ^ 5) + (redMoment F B 2) ^ 2 - ∑ X ∈ B, (redSize F X) ^ 4 := by
    rw [hsq_expand]
    have hsplit : ∑ X ∈ B, ∑ Y ∈ B, ((reducedStar F X ∩ reducedStar F Y).card : ℝ) *
          ((redSize F X) ^ 2 * (redSize F Y) ^ 2) =
        (∑ X ∈ B, ((reducedStar F X).card : ℝ) * (redSize F X) ^ 4) +
        ∑ X ∈ B, ∑ Y ∈ B.erase X, ((reducedStar F X ∩ reducedStar F Y).card : ℝ) *
          ((redSize F X) ^ 2 * (redSize F Y) ^ 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun X hX => ?_
      rw [← add_sum_erase B _ hX, inter_self]
      congr 1; ring
    have hdiag : ∑ X ∈ B, ((reducedStar F X).card : ℝ) * (redSize F X) ^ 4 =
        (F.card : ℝ) * ∑ X ∈ B, (redSize F X) ^ 5 := by
      rw [mul_sum]
      refine sum_congr rfl fun X _ => ?_
      unfold redSize; field_simp
    have hoff : ∑ X ∈ B, ∑ Y ∈ B.erase X, ((reducedStar F X ∩ reducedStar F Y).card : ℝ) *
          ((redSize F X) ^ 2 * (redSize F Y) ^ 2) ≤
        (redMoment F B 2) ^ 2 - ∑ X ∈ B, (redSize F X) ^ 4 := by
      have h1 : ∑ X ∈ B, ∑ Y ∈ B.erase X, ((reducedStar F X ∩ reducedStar F Y).card : ℝ) *
            ((redSize F X) ^ 2 * (redSize F Y) ^ 2) ≤
          ∑ X ∈ B, ∑ Y ∈ B.erase X, (redSize F X) ^ 2 * (redSize F Y) ^ 2 := by
        refine sum_le_sum fun X hX => sum_le_sum fun Y hY => ?_
        have hc1 : ((reducedStar F X ∩ reducedStar F Y).card : ℝ) ≤ 1 := by
          exact_mod_cast reducedStar_inter_le_one hlin hX (mem_of_mem_erase hY)
            (Ne.symm (mem_erase.1 hY).1)
        have hnn : 0 ≤ (redSize F X) ^ 2 * (redSize F Y) ^ 2 := by positivity
        nlinarith only [hc1, hnn]
      have h2 : (∑ X ∈ B, ∑ Y ∈ B.erase X, (redSize F X) ^ 2 * (redSize F Y) ^ 2) +
            ∑ X ∈ B, (redSize F X) ^ 4 = (redMoment F B 2) ^ 2 := by
        have hsq2 : (redMoment F B 2) ^ 2 = ∑ X ∈ B, ∑ Y ∈ B, (redSize F X) ^ 2 * (redSize F Y) ^ 2 := by
          unfold redMoment; rw [sq, sum_mul]
          exact sum_congr rfl fun X _ => mul_sum ..
        rw [hsq2, add_comm, ← sum_add_distrib]
        refine sum_congr rfl fun X hX => ?_
        rw [← add_sum_erase B _ hX]
        congr 1; ring
      linarith
    linarith
  -- Bound `∑ (a_X^5 - b a_X^4) ≤ (A^2 - A b) P_3`.
  have h54 : (∑ X ∈ B, (redSize F X) ^ 5) - (1 / (F.card : ℝ)) * (∑ X ∈ B, (redSize F X) ^ 4) ≤
      ((α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ))) * redMoment F B 3 := by
    unfold redMoment
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨h0, hA⟩ := redSize_bounds hFne hBF hcap hX
    by_cases hzero : (reducedStar F X).card = 0
    · have ha0 : redSize F X = 0 := by unfold redSize; simp [hzero]
      simp [ha0]
    · have hge1 : 1 ≤ (reducedStar F X).card := Nat.one_le_iff_ne_zero.2 hzero
      have hge_b : 1 / (F.card : ℝ) ≤ redSize F X := by
        unfold redSize
        exact div_le_div_of_nonneg_right (by exact_mod_cast hge1) (le_of_lt hM_pos)
      have hquad : (redSize F X) ^ 2 - (1 / (F.card : ℝ)) * redSize F X ≤
          (α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ)) := by
        have hdiff : ((α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ))) -
            ((redSize F X) ^ 2 - (1 / (F.card : ℝ)) * redSize F X) =
            ((α - 1 / (F.card : ℝ)) - redSize F X) * ((α - 1 / (F.card : ℝ)) + redSize F X - 1 / (F.card : ℝ)) := by ring
        have h1 : 0 ≤ (α - 1 / (F.card : ℝ)) - redSize F X := by linarith
        have h2 : 0 ≤ (α - 1 / (F.card : ℝ)) + redSize F X - 1 / (F.card : ℝ) := by linarith
        nlinarith only [hdiff, h1, h2]
      have h3_nn : 0 ≤ (redSize F X) ^ 3 := pow_nonneg h0 3
      have hmul := mul_le_mul_of_nonneg_left hquad h3_nn
      linarith [show (redSize F X) ^ 5 - 1 / (F.card : ℝ) * (redSize F X) ^ 4 =
          (redSize F X) ^ 3 * ((redSize F X) ^ 2 - 1 / (F.card : ℝ) * redSize F X) by ring,
        show ((α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ))) * (redSize F X) ^ 3 =
          (redSize F X) ^ 3 * ((α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ))) by ring]
  have hdiv := div_le_div_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)))
    (sq_nonneg (F.card : ℝ))
  have hlhs : ((F.card : ℝ) * redMoment F B 3) ^ 2 / (F.card : ℝ) ^ 2 = (redMoment F B 3) ^ 2 := by
    field_simp
  have hrhs : (R.card : ℝ) *
      ((F.card : ℝ) * (∑ X ∈ B, (redSize F X) ^ 5) + (redMoment F B 2) ^ 2 - ∑ X ∈ B, (redSize F X) ^ 4) /
      (F.card : ℝ) ^ 2 =
      ((R.card : ℝ) / (F.card : ℝ)) *
        (((∑ X ∈ B, (redSize F X) ^ 5) - (1 / (F.card : ℝ)) * (∑ X ∈ B, (redSize F X) ^ 4)) +
          (1 / (F.card : ℝ)) * (redMoment F B 2) ^ 2) := by
    field_simp; ring
  rw [hlhs, hrhs] at hdiv
  have hρ_nn : 0 ≤ (R.card : ℝ) / (F.card : ℝ) := by positivity
  exact hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add h54 le_rfl) hρ_nn)

/-- Cauchy–Schwarz bound `P_2^2 ≤ m * A * P_3`. -/
private theorem reduced_P2_sq_le
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) {α : ℝ}
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    (redMoment F B 2) ^ 2 ≤ (B.card : ℝ) * (α - 1 / (F.card : ℝ)) * redMoment F B 3 := by
  have hcs := sq_sum_le_card_mul_sum_sq B (fun X => (redSize F X) ^ 2)
  have h4 : ∑ X ∈ B, ((redSize F X) ^ 2) ^ 2 ≤ (α - 1 / (F.card : ℝ)) * redMoment F B 3 := by
    unfold redMoment
    rw [mul_sum]
    refine sum_le_sum fun X hX => ?_
    obtain ⟨h0, hA⟩ := redSize_bounds hFne hBF hcap hX
    have hpow : ((redSize F X) ^ 2) ^ 2 = redSize F X * (redSize F X) ^ 3 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hA (pow_nonneg h0 3)
  calc (redMoment F B 2) ^ 2
      ≤ (B.card : ℝ) * ∑ X ∈ B, ((redSize F X) ^ 2) ^ 2 := hcs
    _ ≤ (B.card : ℝ) * ((α - 1 / (F.card : ℝ)) * redMoment F B 3) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = (B.card : ℝ) * (α - 1 / (F.card : ℝ)) * redMoment F B 3 := by ring

/-- Weighted `P_3` upper bound: `P_3 ≤ ρ * (x * A + A^2 - A * b)`. -/
private theorem reduced_P3_le
    {F B R : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) (hBne : B.Nonempty)
    (hR : ∀ X ∈ B, reducedStar F X ⊆ R)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    let b : ℝ := 1 / (F.card : ℝ)
    let x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    let ρ : ℝ := (R.card : ℝ) / (F.card : ℝ)
    let A : ℝ := α - b
    redMoment F B 3 ≤ ρ * (x * A + A ^ 2 - A * b) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hP3_nn := (redMoment_basic_bounds hFne hBF hcap).2.2.1
  obtain ⟨X0, hX0⟩ := hBne
  have hA_nn : 0 ≤ α - 1 / (F.card : ℝ) :=
    le_trans (redSize_bounds hFne hBF hcap hX0).1 (redSize_bounds hFne hBF hcap hX0).2
  by_cases hP3_zero : redMoment F B 3 = 0
  · rw [hP3_zero]
    have hm1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast card_pos.2 ⟨X0, hX0⟩
    have hxb : 1 / (F.card : ℝ) ≤ (B.card : ℝ) / (F.card : ℝ) :=
      div_le_div_of_nonneg_right hm1 (le_of_lt hM_pos)
    have hfac : 0 ≤ ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) +
        (α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ)) := by
      have : ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) +
          (α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ)) =
          (α - 1 / (F.card : ℝ)) * (((B.card : ℝ) / (F.card : ℝ) - 1 / (F.card : ℝ)) + (α - 1 / (F.card : ℝ))) := by ring
      rw [this]
      exact mul_nonneg hA_nn (by linarith)
    exact mul_nonneg (by positivity) hfac
  · have hP3_pos : 0 < redMoment F B 3 := lt_of_le_of_ne hP3_nn (Ne.symm hP3_zero)
    have hwcs := reduced_weighted_cs hFne hBF hR hlin hcap
    have hP2 := reduced_P2_sq_le hFne hBF hcap
    have hbP2 : (1 / (F.card : ℝ)) * (redMoment F B 2) ^ 2 ≤
        ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) * redMoment F B 3 := by
      have := mul_le_mul_of_nonneg_left hP2 (by positivity : 0 ≤ 1 / (F.card : ℝ))
      linarith [show (1 / (F.card : ℝ)) * ((B.card : ℝ) * (α - 1 / (F.card : ℝ)) * redMoment F B 3) =
        ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) * redMoment F B 3 by ring]
    have hcomb : (redMoment F B 3) ^ 2 ≤
        ((R.card : ℝ) / (F.card : ℝ)) *
          (((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) +
            (α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ))) *
          redMoment F B 3 := by
      have hρ_nn : 0 ≤ (R.card : ℝ) / (F.card : ℝ) := by positivity
      have h1 := hwcs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbP2) hρ_nn)
      linarith [show ((R.card : ℝ) / (F.card : ℝ)) *
          (((α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ))) * redMoment F B 3 +
            ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) * redMoment F B 3) =
          ((R.card : ℝ) / (F.card : ℝ)) *
            (((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) +
              (α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ))) *
            redMoment F B 3 by ring]
    nlinarith only [hcomb, hP3_pos]

/-- Elementary Hölder inequality `P_2^3 ≤ m * P_3^2` via `c = √(P_2 / m)`. -/
private theorem reduced_holder
    {F B : Finset (Finset ι)} :
    (redMoment F B 2) ^ 3 ≤ (B.card : ℝ) * (redMoment F B 3) ^ 2 := by
  by_cases hBne : B.Nonempty
  · have hm_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast card_pos.2 hBne
    have hP2_nn : 0 ≤ redMoment F B 2 := sum_nonneg fun _ _ => sq_nonneg _
    let c : ℝ := Real.sqrt (redMoment F B 2 / (B.card : ℝ))
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = redMoment F B 2 / (B.card : ℝ) := Real.sq_sqrt (by positivity)
    have hamgm : ∀ X ∈ B, 3 * c * (redSize F X) ^ 2 ≤ 2 * (redSize F X) ^ 3 + c ^ 3 := by
      intro X _
      have hy : 0 ≤ redSize F X := by unfold redSize; positivity
      have hdiff : 2 * (redSize F X) ^ 3 + c ^ 3 - 3 * c * (redSize F X) ^ 2 =
          (redSize F X - c) ^ 2 * (2 * redSize F X + c) := by ring
      have hnn : 0 ≤ (redSize F X - c) ^ 2 * (2 * redSize F X + c) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hsum : 3 * c * redMoment F B 2 ≤ 2 * redMoment F B 3 + (B.card : ℝ) * c ^ 3 := by
      unfold redMoment
      calc 3 * c * ∑ X ∈ B, (redSize F X) ^ 2
          = ∑ X ∈ B, 3 * c * (redSize F X) ^ 2 := by rw [mul_sum]
        _ ≤ ∑ X ∈ B, (2 * (redSize F X) ^ 3 + c ^ 3) := sum_le_sum hamgm
        _ = 2 * (∑ X ∈ B, (redSize F X) ^ 3) + (B.card : ℝ) * c ^ 3 := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hmc3 : (B.card : ℝ) * c ^ 3 = c * redMoment F B 2 := by
      have hm_ne : (B.card : ℝ) ≠ 0 := ne_of_gt hm_pos
      calc (B.card : ℝ) * c ^ 3 = (B.card : ℝ) * c ^ 2 * c := by ring
        _ = (B.card : ℝ) * (redMoment F B 2 / (B.card : ℝ)) * c := by rw [hc_sq]
        _ = c * redMoment F B 2 := by field_simp
    have hcP2 : c * redMoment F B 2 ≤ redMoment F B 3 := by linarith
    have hP3_nn : 0 ≤ redMoment F B 3 :=
      sum_nonneg fun _ _ => pow_nonneg (by unfold redSize; positivity) 3
    have hsq : (c * redMoment F B 2) ^ 2 ≤ (redMoment F B 3) ^ 2 := by
      have hnn : 0 ≤ c * redMoment F B 2 := mul_nonneg hc_nn hP2_nn
      nlinarith only [hcP2, hnn, hP3_nn]
    have hlhs : (c * redMoment F B 2) ^ 2 = (redMoment F B 2) ^ 3 / (B.card : ℝ) := by
      rw [mul_pow, hc_sq]; ring
    rw [hlhs, div_le_iff₀ hm_pos] at hsq
    linarith
  · have hBe : B = ∅ := not_nonempty_iff_eq_empty.1 hBne
    simp [hBe, redMoment]

/-- Cube-root-free utilization bound: if `0 < P_3` and `D = P_3 - ρ (A^2 - A b) ≥ 0`,
then `D^3 ≤ (ρ * x)^3 * (P_3 / m)`. -/
private theorem reduced_P3_util_cube
    {F B R : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) (hBne : B.Nonempty)
    (hR : ∀ X ∈ B, reducedStar F X ⊆ R)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ))
    (hP3_pos : 0 < redMoment F B 3)
    (hD_nn : 0 ≤ redMoment F B 3 - ((R.card : ℝ) / (F.card : ℝ)) *
      ((α - 1 / (F.card : ℝ)) ^ 2 - (α - 1 / (F.card : ℝ)) * (1 / (F.card : ℝ)))) :
    let b : ℝ := 1 / (F.card : ℝ)
    let x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    let ρ : ℝ := (R.card : ℝ) / (F.card : ℝ)
    let A : ℝ := α - b
    (redMoment F B 3 - ρ * (A ^ 2 - A * b)) ^ 3 ≤
      (ρ * x) ^ 3 * (redMoment F B 3 / (B.card : ℝ)) := by
  dsimp only
  set b : ℝ := 1 / (F.card : ℝ)
  set x : ℝ := (B.card : ℝ) / (F.card : ℝ)
  set ρ : ℝ := (R.card : ℝ) / (F.card : ℝ)
  set A : ℝ := α - b
  set D : ℝ := redMoment F B 3 - ρ * (A ^ 2 - A * b)
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hm_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast card_pos.2 hBne
  have hwcs := reduced_weighted_cs hFne hBF hR hlin hcap
  have hstep1 : redMoment F B 3 * D ≤ ρ * b * (redMoment F B 2) ^ 2 := by
    dsimp only [D]; linarith
  have hcube1 : (redMoment F B 3 * D) ^ 3 ≤ (ρ * b * (redMoment F B 2) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg (le_of_lt hP3_pos) hD_nn) hstep1 3
  have hhold := reduced_holder (F := F) (B := B)
  have hP2_6 : ((redMoment F B 2) ^ 2) ^ 3 ≤ (B.card : ℝ) ^ 2 * (redMoment F B 3) ^ 4 := by
    have hsq := pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) 3) hhold 2
    linarith [show ((redMoment F B 2) ^ 2) ^ 3 = ((redMoment F B 2) ^ 3) ^ 2 by ring,
      show ((B.card : ℝ) * (redMoment F B 3) ^ 2) ^ 2 = (B.card : ℝ) ^ 2 * (redMoment F B 3) ^ 4 by ring]
  have hρb_nn : 0 ≤ (ρ * b) ^ 3 := by dsimp only [ρ, b]; positivity
  have hcube2 : (redMoment F B 3) ^ 3 * D ^ 3 ≤
      (ρ * b) ^ 3 * ((B.card : ℝ) ^ 2 * (redMoment F B 3) ^ 4) := by
    calc (redMoment F B 3) ^ 3 * D ^ 3
        = (redMoment F B 3 * D) ^ 3 := by ring
      _ ≤ (ρ * b * (redMoment F B 2) ^ 2) ^ 3 := hcube1
      _ = (ρ * b) ^ 3 * ((redMoment F B 2) ^ 2) ^ 3 := by ring
      _ ≤ (ρ * b) ^ 3 * ((B.card : ℝ) ^ 2 * (redMoment F B 3) ^ 4) :=
            mul_le_mul_of_nonneg_left hP2_6 hρb_nn
  have hident : (ρ * b) ^ 3 * ((B.card : ℝ) ^ 2 * (redMoment F B 3) ^ 4) =
      (redMoment F B 3) ^ 3 * ((ρ * x) ^ 3 * (redMoment F B 3 / (B.card : ℝ))) := by
    dsimp only [b, x]
    have hm_ne : (B.card : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hM_ne : (F.card : ℝ) ≠ 0 := ne_of_gt hM_pos
    field_simp
  rw [hident] at hcube2
  exact le_of_mul_le_mul_left hcube2 (pow_pos hP3_pos 3)

/-- Deficit comparison: `A^2 * (m α^3 - P) ≤ 3 α^2 * (m A^3 - P_3)` (and `0 ≤ m α^3 - P`). -/
private theorem cubic_deficit_bound
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) {α : ℝ}
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    let A : ℝ := α - 1 / (F.card : ℝ)
    0 ≤ (B.card : ℝ) * α ^ 3 - starCubicMoment F B ∧
    A ^ 2 * ((B.card : ℝ) * α ^ 3 - starCubicMoment F B) ≤
      3 * α ^ 2 * ((B.card : ℝ) * A ^ 3 - redMoment F B 3) := by
  dsimp only
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hnonneg : 0 ≤ (B.card : ℝ) * α ^ 3 - starCubicMoment F B := by
    have hle : starCubicMoment F B ≤ (B.card : ℝ) * α ^ 3 := by
      unfold starCubicMoment
      calc ∑ X ∈ B, ((occurs F X : ℝ) / (F.card : ℝ)) ^ 3
          ≤ ∑ _ ∈ B, α ^ 3 := by
              refine sum_le_sum fun X hX => ?_
              have h1 : (occurs F X : ℝ) / (F.card : ℝ) ≤ α := (div_le_iff₀ hM_pos).2 (hcap X hX)
              exact pow_le_pow_left₀ (by positivity) h1 3
        _ = (B.card : ℝ) * α ^ 3 := by rw [sum_const, nsmul_eq_mul]
    linarith
  refine ⟨hnonneg, ?_⟩
  let A : ℝ := α - 1 / (F.card : ℝ)
  let b : ℝ := 1 / (F.card : ℝ)
  have hsum_lhs : (B.card : ℝ) * α ^ 3 - starCubicMoment F B =
      ∑ X ∈ B, (α ^ 3 - (redSize F X + b) ^ 3) := by
    unfold starCubicMoment
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    congr 1
    refine sum_congr rfl fun X hX => ?_
    have hsplit : (occurs F X : ℝ) / (F.card : ℝ) = redSize F X + b := by
      unfold redSize; dsimp only [b]
      have hc : (occurs F X : ℝ) = ((reducedStar F X).card : ℝ) + 1 := by
        exact_mod_cast (card_reducedStar (hBF hX)).symm
      rw [hc]; ring
    rw [hsplit]
  have hsum_rhs : (B.card : ℝ) * A ^ 3 - redMoment F B 3 =
      ∑ X ∈ B, (A ^ 3 - (redSize F X) ^ 3) := by
    unfold redMoment
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hsum_lhs, hsum_rhs, mul_sum, mul_sum]
  refine sum_le_sum fun X hX => ?_
  obtain ⟨ha0, haA⟩ := redSize_bounds hFne hBF hcap hX
  have hα_eq : α = A + b := by dsimp only [A, b]; ring
  have hb0 : 0 ≤ b := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hA0 : 0 ≤ A := le_trans ha0 haA
  have hfac1 : α ^ 3 - (redSize F X + b) ^ 3 =
      (A - redSize F X) * (α ^ 2 + α * (redSize F X + b) + (redSize F X + b) ^ 2) := by
    rw [hα_eq]; ring
  have hfac2 : A ^ 3 - (redSize F X) ^ 3 =
      (A - redSize F X) * (A ^ 2 + A * redSize F X + (redSize F X) ^ 2) := by ring
  have hcmp1 : α ^ 2 + α * (redSize F X + b) + (redSize F X + b) ^ 2 ≤ 3 * α ^ 2 := by
    have hab : redSize F X + b ≤ α := by linarith
    have hab0 : 0 ≤ redSize F X + b := by linarith
    have hα0 : 0 ≤ α := by linarith
    nlinarith only [hab, hab0, hα0]
  have hcmp2 : A ^ 2 ≤ A ^ 2 + A * redSize F X + (redSize F X) ^ 2 := by
    nlinarith only [ha0, hA0]
  have hmid : A ^ 2 * (α ^ 2 + α * (redSize F X + b) + (redSize F X + b) ^ 2) ≤
      3 * α ^ 2 * (A ^ 2 + A * redSize F X + (redSize F X) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hcmp1 (sq_nonneg A)
    have h2 := mul_le_mul_of_nonneg_left hcmp2 (by positivity : 0 ≤ 3 * α ^ 2)
    linarith
  rw [hfac1, hfac2]
  have hgap : 0 ≤ A - redSize F X := by linarith
  have := mul_le_mul_of_nonneg_left hmid hgap
  linarith

/-! ## Parametric upper envelopes `U_A`, `U_B`, and coarse bounds -/

/-- Envelope `U_A` on any residual `R` containing all reduced stars. -/
private theorem envelope_A_bound
    {F B R : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) (hBne : B.Nonempty)
    (hR : ∀ X ∈ B, reducedStar F X ⊆ R)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    let b : ℝ := 1 / (F.card : ℝ)
    let x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    let ρ : ℝ := (R.card : ℝ) / (F.card : ℝ)
    let A : ℝ := α - b
    starCubicMoment F B ≤
      ρ * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 := by
  dsimp only
  have hdecomp := star_moment_exact_decomp hFne hBF
  have hbasic := redMoment_basic_bounds hFne hBF hcap
  have hP3 := reduced_P3_le hFne hBF hBne hR hlin hcap
  have hb0 : 0 ≤ 1 / (F.card : ℝ) := by positivity
  have h3P2 : 3 * (1 / (F.card : ℝ)) * redMoment F B 2 ≤
      3 * ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) ^ 2 := by
    have := hbasic.2.2.2.2.2.2.1; linarith
  have h3P1 : 3 * (1 / (F.card : ℝ)) ^ 2 * redMoment F B 1 ≤
      3 * ((B.card : ℝ) / (F.card : ℝ)) * (1 / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hbasic.2.2.2.2.1 hb0
    linarith [show (1 / (F.card : ℝ)) * ((1 / (F.card : ℝ)) * redMoment F B 1) =
        (1 / (F.card : ℝ)) ^ 2 * redMoment F B 1 by ring,
      show (1 / (F.card : ℝ)) * (((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ))) =
        ((B.card : ℝ) / (F.card : ℝ)) * (1 / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) by ring]
  linarith

/-- Envelope `U_B` on any residual `R` containing all reduced stars. -/
private theorem envelope_B_bound
    {F B R : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) (hBne : B.Nonempty)
    (hR : ∀ X ∈ B, reducedStar F X ⊆ R)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    let b : ℝ := 1 / (F.card : ℝ)
    let x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    let ρ : ℝ := (R.card : ℝ) / (F.card : ℝ)
    let A : ℝ := α - b
    starCubicMoment F B ≤
      ρ * (x * A + A ^ 2 - A * b) +
        3 * b * (ρ * (ρ - b) + x * A) + 3 * x * b * A + x * b ^ 2 := by
  dsimp only
  have hdecomp := star_moment_exact_decomp hFne hBF
  have hbasic := redMoment_basic_bounds hFne hBF hcap
  have hP3 := reduced_P3_le hFne hBF hBne hR hlin hcap
  have hpair := reduced_pair_bound hFne hR hlin
  have hb0 : 0 ≤ 1 / (F.card : ℝ) := by positivity
  have hP2_le : redMoment F B 2 ≤
      ((R.card : ℝ) / (F.card : ℝ)) * ((R.card : ℝ) / (F.card : ℝ) - 1 / (F.card : ℝ)) +
        ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) := by
    have := hbasic.2.2.2.2.1; linarith
  have h3P2 : 3 * (1 / (F.card : ℝ)) * redMoment F B 2 ≤
      3 * (1 / (F.card : ℝ)) *
        (((R.card : ℝ) / (F.card : ℝ)) * ((R.card : ℝ) / (F.card : ℝ) - 1 / (F.card : ℝ)) +
          ((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ))) :=
    mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have h3P1 : 3 * (1 / (F.card : ℝ)) ^ 2 * redMoment F B 1 ≤
      3 * ((B.card : ℝ) / (F.card : ℝ)) * (1 / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hbasic.2.2.2.2.1 hb0
    linarith [show (1 / (F.card : ℝ)) * ((1 / (F.card : ℝ)) * redMoment F B 1) =
        (1 / (F.card : ℝ)) ^ 2 * redMoment F B 1 by ring,
      show (1 / (F.card : ℝ)) * (((B.card : ℝ) / (F.card : ℝ)) * (α - 1 / (F.card : ℝ))) =
        ((B.card : ℝ) / (F.card : ℝ)) * (1 / (F.card : ℝ)) * (α - 1 / (F.card : ℝ)) by ring]
  linarith

/-- Helper: `((F \ B).card : ℝ) / (F.card : ℝ) = 1 - (B.card : ℝ) / (F.card : ℝ)`. -/
private theorem sdiff_ratio {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) :
    ((F \ B).card : ℝ) / (F.card : ℝ) = 1 - (B.card : ℝ) / (F.card : ℝ) := by
  have hM_ne : (F.card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast card_pos.2 hFne)
  have hc : ((F \ B).card : ℝ) = (F.card : ℝ) - (B.card : ℝ) := by
    have h := card_sdiff_add_card_eq_card hBF
    have hcast : ((F \ B).card : ℝ) + (B.card : ℝ) = (F.card : ℝ) := by exact_mod_cast h
    linarith
  rw [hc]; field_simp

/-- Coarse bound retaining `A = α - b`: `starCubicMoment F B ≤ A / 4 + 3 α^2`. -/
private theorem coarse_bound_A
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) (hBne : B.Nonempty)
    (hincomp : ∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    starCubicMoment F B ≤ (α - 1 / (F.card : ℝ)) / 4 + 3 * α ^ 2 := by
  have hEA := envelope_A_bound hFne hBF hBne (fun _ hX => reducedStar_subset_sdiff hincomp hX) hlin hcap
  rw [sdiff_ratio hFne hBF] at hEA
  set b : ℝ := 1 / (F.card : ℝ)
  set x : ℝ := (B.card : ℝ) / (F.card : ℝ)
  set A : ℝ := α - b
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    exact (div_le_one hM_pos).2 (by exact_mod_cast card_le_card hBF)
  obtain ⟨X0, hX0⟩ := hBne
  have hA0 : 0 ≤ A :=
    le_trans (redSize_bounds hFne hBF hcap hX0).1 (redSize_bounds hFne hBF hcap hX0).2
  have hident :
      (1 - x) * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 =
      A * (x * (1 - x)) + (1 + 2 * x) * α ^ 2 - b * (3 * α - (2 - x) * b) := by
    dsimp only [A]; ring
  have hx_quad : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hAx : A * (x * (1 - x)) ≤ A / 4 := by nlinarith only [hA0, hx_quad]
  have hα2 : (1 + 2 * x) * α ^ 2 ≤ 3 * α ^ 2 := by nlinarith only [hx1, sq_nonneg α]
  have hrem : 0 ≤ b * (3 * α - (2 - x) * b) := by
    have h1 : b ≤ α := by linarith
    have h2 : (2 - x) * b ≤ 2 * α := by nlinarith only [hx0, hb_pos, h1]
    have h3 : 0 ≤ 3 * α - (2 - x) * b := by linarith
    exact mul_nonneg (le_of_lt hb_pos) h3
  linarith

/-! ## Theorem 1: Explicit `α/4 + 2 α^2` bound for `0 ≤ α ≤ 1/8` -/

/-- First explicit cubic star moment bound (`frankl-rank-star-moment.md`):
for any finite nonempty family `F` and pairwise-incomparable `B ⊆ F` with pairwise star
intersections at most `1` and star sizes at most `α * |F|` (`0 ≤ α ≤ 1/8`),
`∑_{X ∈ B} (|S_X| / |F|)^3 ≤ α / 4 + 2 α^2`. -/
theorem cubic_star_moment_two
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F)
    (hincomp : ∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα8 : α ≤ 1 / 8)
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    starCubicMoment F B ≤ α / 4 + 2 * α ^ 2 := by
  by_cases hBne : B.Nonempty
  · set b : ℝ := 1 / (F.card : ℝ)
    set x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    set A : ℝ := α - b
    have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
    have hb0 : 0 ≤ b := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hx1 : x ≤ 1 := by
      dsimp only [x]
      exact (div_le_one hM_pos).2 (by exact_mod_cast card_le_card hBF)
    obtain ⟨X0, hX0⟩ := hBne
    have hA0 : 0 ≤ A :=
      le_trans (redSize_bounds hFne hBF hcap hX0).1 (redSize_bounds hFne hBF hcap hX0).2
    have hb_le_α : b ≤ α := by linarith
    by_cases hxhalf : x ≤ 1 / 2
    · have hEA := envelope_A_bound hFne hBF ⟨X0, hX0⟩ (fun _ hX => reducedStar_subset_sdiff hincomp hX) hlin hcap
      rw [sdiff_ratio hFne hBF] at hEA
      have hident :
          (1 - x) * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 =
          (α * x * (1 - x) + (1 + 2 * x) * α ^ 2) - b * x * (1 - x) - b * (3 * α - (2 - x) * b) := by
        dsimp only [A]; ring
      have hrem1 : 0 ≤ b * x * (1 - x) := mul_nonneg (mul_nonneg hb0 hx0) (by linarith)
      have hrem2 : 0 ≤ b * (3 * α - (2 - x) * b) := by
        have h1 : (2 - x) * b ≤ 2 * α := by nlinarith only [hx0, hb0, hb_le_α]
        exact mul_nonneg hb0 (by linarith)
      have hgap : (α / 4 + 2 * α ^ 2) - (α * x * (1 - x) + (1 + 2 * x) * α ^ 2) =
          α * (1 / 2 - x) ^ 2 + 2 * α ^ 2 * (1 / 2 - x) := by ring
      have hgap_nn : 0 ≤ α * (1 / 2 - x) ^ 2 + 2 * α ^ 2 * (1 / 2 - x) := by
        have h1 : 0 ≤ α * (1 / 2 - x) ^ 2 := mul_nonneg hα0 (sq_nonneg _)
        have h2 : 0 ≤ 2 * α ^ 2 * (1 / 2 - x) := mul_nonneg (by positivity) (by linarith)
        linarith
      linarith
    · push Not at hxhalf
      have hdecomp := star_moment_exact_decomp hFne hBF
      have hbasic := redMoment_basic_bounds hFne hBF hcap
      have hpair := reduced_pair_bound hFne (fun _ hX => reducedStar_subset_sdiff hincomp hX) hlin
      rw [sdiff_ratio hFne hBF] at hpair
      have hP2_le : redMoment F B 2 ≤ (1 - x) * (1 - x - b) + x * A := by
        have := hbasic.2.2.2.2.1; linarith
      have hP3_le : redMoment F B 3 ≤ A * ((1 - x) * (1 - x - b) + x * A) :=
        hbasic.2.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hP2_le hA0)
      have h3P2 : 3 * b * redMoment F B 2 ≤ 3 * x * A ^ 2 := by
        have := hbasic.2.2.2.2.2.2.1; linarith
      have h3P1 : 3 * b ^ 2 * redMoment F B 1 ≤ 3 * x * b * A := by
        have h1 := mul_le_mul_of_nonneg_left hbasic.2.2.2.2.1 hb0
        linarith [show b * (b * redMoment F B 1) = b ^ 2 * redMoment F B 1 by ring,
          show b * (x * A) = x * b * A by ring]
      have hP_le : starCubicMoment F B ≤
          A * ((1 - x) * (1 - x - b) + x * A) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 := by
        linarith
      have hident :
          A * ((1 - x) * (1 - x - b) + x * A) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 =
          (α * (1 - x) ^ 2 + 4 * x * α ^ 2) - b * (1 - x) ^ 2 - A * b * (1 - x) - x * b * (5 * α - 2 * b) := by
        dsimp only [A]; ring
      have h1 : 0 ≤ b * (1 - x) ^ 2 := mul_nonneg hb0 (sq_nonneg _)
      have h2 : 0 ≤ A * b * (1 - x) := mul_nonneg (mul_nonneg hA0 hb0) (by linarith)
      have h3 : 0 ≤ x * b * (5 * α - 2 * b) := by
        have hxb0 : 0 ≤ x * b := mul_nonneg hx0 hb0
        nlinarith only [hxb0, hb_le_α, hα0]
      have hgap : (α / 4 + 2 * α ^ 2) - (α * (1 - x) ^ 2 + 4 * x * α ^ 2) =
          α * (x - 1 / 2) * (3 / 2 - x - 4 * α) := by ring
      have hgap_nn : 0 ≤ α * (x - 1 / 2) * (3 / 2 - x - 4 * α) := by
        have hxa : 0 ≤ α * (x - 1 / 2) := mul_nonneg hα0 (by linarith)
        have h32 : 0 ≤ 3 / 2 - x - 4 * α := by linarith
        exact mul_nonneg hxa h32
      linarith
  · have hBe : B = ∅ := not_nonempty_iff_eq_empty.1 hBne
    simp only [starCubicMoment, hBe, sum_empty]
    positivity

/-! ## Theorem 2: Explicit sharp second-order bound `α/4 + (3/2) α^2 + 28 α^3` (`0 ≤ α ≤ 1/16`) -/

/-- Sharpened quadratic-completion lemma retaining the localization penalties when `α ≤ 1/32`
and giving the `28 α^3` bound for all `α ≤ 1/16`. -/
private theorem sharp_second_core
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F) (hBne : B.Nonempty)
    (hincomp : ∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα16 : α ≤ 1 / 16)
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    let b : ℝ := 1 / (F.card : ℝ)
    let z : ℝ := (B.card : ℝ) / (F.card : ℝ) - 1 / 2
    (b ≤ 2 * α ^ 2 →
      starCubicMoment F B ≤ α / 4 + (3 / 2 : ℝ) * α ^ 2 - (2 * α ^ 2 - b) / 2 +
        (4 * b - α / 2) * z ^ 2 + (55 / 2 : ℝ) * α ^ 3) ∧
    (2 * α ^ 2 ≤ b → b ≤ 7 * α ^ 2 → α ≤ 1 / 28 →
      starCubicMoment F B ≤ α / 4 + (3 / 2 : ℝ) * α ^ 2 - (b - 2 * α ^ 2) / 4 +
        (b - α / 2) * z ^ 2 + (289 / 32 : ℝ) * α ^ 3) ∧
    (2 * α ^ 2 ≤ b → b ≤ 6 * α ^ 2 →
      starCubicMoment F B ≤ α / 4 + (3 / 2 : ℝ) * α ^ 2 - (b - 2 * α ^ 2) / 4 +
        (289 / 32 : ℝ) * α ^ 3) := by
  dsimp only
  set b : ℝ := 1 / (F.card : ℝ)
  set x : ℝ := (B.card : ℝ) / (F.card : ℝ)
  set z : ℝ := x - 1 / 2
  set A : ℝ := α - b
  have hx_eq : x = 1 / 2 + z := by dsimp only [z]; ring
  have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
  have hb0 : 0 ≤ b := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨X0, hX0⟩ := hBne
  have hA0 : 0 ≤ A :=
    le_trans (redSize_bounds hFne hBF hcap hX0).1 (redSize_bounds hFne hBF hcap hX0).2
  have hEA := envelope_A_bound hFne hBF ⟨X0, hX0⟩ (fun _ hX => reducedStar_subset_sdiff hincomp hX) hlin hcap
  have hEB := envelope_B_bound hFne hBF ⟨X0, hX0⟩ (fun _ hX => reducedStar_subset_sdiff hincomp hX) hlin hcap
  rw [sdiff_ratio hFne hBF] at hEA hEB
  refine ⟨?_, ?_, ?_⟩
  · -- Subcase `b ≤ 2 α^2`: use `hEB` with `ρ * (ρ - b) ≤ (1 - x)^2`.
    intro hb2
    have hρ_le : (1 - x) * (1 - x - b) ≤ (1 - x) ^ 2 := by
      have hx1 : x ≤ 1 := (div_le_one hM_pos).2 (by exact_mod_cast card_le_card hBF)
      nlinarith only [hb0, hx1]
    have hEB' : starCubicMoment F B ≤
        (1 - x) * (x * A + A ^ 2 - A * b) + 3 * b * ((1 - x) ^ 2 + x * A) + 3 * x * b * A + x * b ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add hρ_le (le_refl (x * A))) (by linarith : 0 ≤ 3 * b)
      linarith
    have hident :
        (1 - x) * (x * A + A ^ 2 - A * b) + 3 * b * ((1 - x) ^ 2 + x * A) + 3 * x * b * A + x * b ^ 2 =
        α / 4 + (3 / 2 : ℝ) * α ^ 2 - (2 * α ^ 2 - b) / 2 + (3 / 2 : ℝ) * b * A +
          (4 * b - α / 2) * z ^ 2 +
          (-(α / 2) * z ^ 2 + (-(α ^ 2) + 9 * α * b - 7 * b ^ 2 - 3 * b) * z) := by
      rw [hx_eq]; dsimp only [A]; ring
    have h32bA : (3 / 2 : ℝ) * b * A ≤ 3 * α ^ 3 := by
      have hA_le : A ≤ α := by dsimp only [A]; linarith
      have hbA : b * A ≤ (2 * α ^ 2) * α := mul_le_mul hb2 hA_le hA0 (by positivity)
      linarith
    have hc1 : -(7 * α ^ 2) ≤ -(α ^ 2) + 9 * α * b - 7 * b ^ 2 - 3 * b := by
      have h1 : 0 ≤ b * (9 * α - 7 * b) := by
        have h9 : 7 * b ≤ 9 * α := by nlinarith only [hb2, hα0, hα16]
        exact mul_nonneg hb0 (by linarith)
      linarith
    have hc2 : -(α ^ 2) + 9 * α * b - 7 * b ^ 2 - 3 * b ≤ 0 := by
      have h1 : 0 ≤ b * (3 - 9 * α + 7 * b) := by
        have : 0 ≤ 3 - 9 * α + 7 * b := by linarith
        exact mul_nonneg hb0 this
      nlinarith only [h1, sq_nonneg α]
    have hrem := small_remainder (z := z) hα0 (le_refl (-(α / 2))) hc1 hc2
    linarith
  · -- Subcase `2 α^2 ≤ b ≤ 7 α^2`, `α ≤ 1/28` (retaining `(b - α/2) z^2`).
    intro h2b hb7 hα28
    have hA_le : A ≤ α := by dsimp only [A]; linarith
    have h3xA2 : 3 * x * A ^ 2 ≤ 3 * x * α ^ 2 := by
      have hsq : A ^ 2 ≤ α ^ 2 := by nlinarith only [hA0, hA_le]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    have hEA' : starCubicMoment F B ≤
        (1 - x) * (x * A + A ^ 2 - A * b) + 3 * x * α ^ 2 + 3 * x * b * A + x * b ^ 2 := by
      linarith
    have hident :
        (1 - x) * (x * A + A ^ 2 - A * b) + 3 * x * α ^ 2 + 3 * x * b * A + x * b ^ 2 =
        α / 4 + (3 / 2 : ℝ) * α ^ 2 - (b - 2 * α ^ 2) / 4 +
          (b - α / 2) * z ^ 2 +
          (-(α / 2) * z ^ 2 + (2 * α ^ 2 + 6 * α * b - 4 * b ^ 2) * z) := by
      rw [hx_eq]; dsimp only [A]; ring
    have hc1 : 0 ≤ 2 * α ^ 2 + 6 * α * b - 4 * b ^ 2 := by
      have h1 : 2 * b ≤ 3 * α := by nlinarith only [hb7, hα0, hα28]
      have h2 : 0 ≤ 2 * b * (3 * α - 2 * b) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [h2, sq_nonneg α]
    have hc2 : 2 * α ^ 2 + 6 * α * b - 4 * b ^ 2 ≤ (17 / 4 : ℝ) * α ^ 2 := by
      have h1 : 6 * α * b ≤ 42 * α ^ 3 := by nlinarith only [hb7, hα0]
      have h2 : 42 * α ^ 3 ≤ (9 / 4 : ℝ) * α ^ 2 := by
        have h42 : 42 * α ≤ 9 / 4 := by linarith
        nlinarith only [h42, sq_nonneg α]
      have h3 : 0 ≤ 4 * b ^ 2 := mul_nonneg (by norm_num) (sq_nonneg b)
      linarith
    have hrem := large_remainder (z := z) hα0 (k := 17 / 4) (le_refl (-(α / 2))) hc1 hc2
    have hconst : ((17 / 4 : ℝ) ^ 2 / 2) * α ^ 3 = (289 / 32 : ℝ) * α ^ 3 := by ring
    linarith
  · -- Subcase `2 α^2 ≤ b ≤ 6 α^2`, `α ≤ 1/16`.
    intro h2b hb6
    have hA_le : A ≤ α := by dsimp only [A]; linarith
    have h3xA2 : 3 * x * A ^ 2 ≤ 3 * x * α ^ 2 := by
      have hsq : A ^ 2 ≤ α ^ 2 := by nlinarith only [hA0, hA_le]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    have hEA' : starCubicMoment F B ≤
        (1 - x) * (x * A + A ^ 2 - A * b) + 3 * x * α ^ 2 + 3 * x * b * A + x * b ^ 2 := by
      linarith
    have hident :
        (1 - x) * (x * A + A ^ 2 - A * b) + 3 * x * α ^ 2 + 3 * x * b * A + x * b ^ 2 =
        α / 4 + (3 / 2 : ℝ) * α ^ 2 - (b - 2 * α ^ 2) / 4 +
          ((-A) * z ^ 2 + (2 * α ^ 2 + 6 * α * b - 4 * b ^ 2) * z) := by
      rw [hx_eq]; dsimp only [A]; ring
    have hq : -A ≤ -(α / 2) := by
      dsimp only [A]
      have : b ≤ α / 2 := by nlinarith only [hb6, hα0, hα16]
      linarith
    have hc1 : 0 ≤ 2 * α ^ 2 + 6 * α * b - 4 * b ^ 2 := by
      have h1 : 2 * b ≤ 3 * α := by nlinarith only [hb6, hα0, hα16]
      have h2 : 0 ≤ 2 * b * (3 * α - 2 * b) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [h2, sq_nonneg α]
    have hc2 : 2 * α ^ 2 + 6 * α * b - 4 * b ^ 2 ≤ (17 / 4 : ℝ) * α ^ 2 := by
      have h1 : 6 * α * b ≤ 36 * α ^ 3 := by nlinarith only [hb6, hα0]
      have h2 : 36 * α ^ 3 ≤ (9 / 4 : ℝ) * α ^ 2 := by
        have h36 : 36 * α ≤ 9 / 4 := by linarith
        nlinarith only [h36, sq_nonneg α]
      have h3 : 0 ≤ 4 * b ^ 2 := mul_nonneg (by norm_num) (sq_nonneg b)
      linarith
    have hrem := large_remainder (z := z) hα0 (k := 17 / 4) hq hc1 hc2
    have hconst : ((17 / 4 : ℝ) ^ 2 / 2) * α ^ 3 = (289 / 32 : ℝ) * α ^ 3 := by ring
    linarith

/-- Second explicit cubic star moment bound (`frankl-rank-star-moment.md`):
for `0 ≤ α ≤ 1/16`, `∑_{X ∈ B} (|S_X| / |F|)^3 ≤ α / 4 + (3 / 2) α^2 + 28 α^3`. -/
theorem cubic_star_moment_sharp_second
    {F B : Finset (Finset ι)} (hFne : F.Nonempty) (hBF : B ⊆ F)
    (hincomp : ∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y)
    (hlin : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα16 : α ≤ 1 / 16)
    (hcap : ∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) :
    starCubicMoment F B ≤ α / 4 + (3 / 2 : ℝ) * α ^ 2 + 28 * α ^ 3 := by
  by_cases hBne : B.Nonempty
  · set b : ℝ := 1 / (F.card : ℝ)
    by_cases hb6 : 6 * α ^ 2 ≤ b
    · have hc := coarse_bound_A hFne hBF hBne hincomp hlin hcap
      have ha3 : 0 ≤ 28 * α ^ 3 := by positivity
      linarith
    · push Not at hb6
      have hcore := sharp_second_core hFne hBF hBne hincomp hlin hα0 hα16 hcap
      by_cases hb2 : b ≤ 2 * α ^ 2
      · have h1 := hcore.1 hb2
        have h4b : 4 * b - α / 2 ≤ 0 := by nlinarith only [hb2, hα0, hα16]
        have hq : (4 * b - α / 2) * ((B.card : ℝ) / (F.card : ℝ) - 1 / 2) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h4b (sq_nonneg _)
        have hα3 : 0 ≤ α ^ 3 := by positivity
        linarith
      · push Not at hb2
        have h3 := hcore.2.2 (le_of_lt hb2) (le_of_lt hb6)
        have hα3 : 0 ≤ α ^ 3 := by positivity
        linarith
  · have hBe : B = ∅ := not_nonempty_iff_eq_empty.1 hBne
    simp only [starCubicMoment, hBe, sum_empty]
    positivity

/-! ## Theorem 3: Sharp third-order upper envelope (`≤ -4 + ε` as `α → 0`) -/

/-- Exact polynomial expansion error for `U_A` after bottom removal (`|Z| ≤ 12`, `|C| ≤ 64`, `α ≤ 1/10000`). -/
private theorem env_A_bot_expansion {α Z C : ℝ}
    (hα_pos : 0 < α) (hα_sm : α ≤ 1 / 10000)
    (hZ : |Z| ≤ 12) (hC : |C| ≤ 64) :
    let x : ℝ := 1 / 2 + Z * α
    let b : ℝ := 2 * α ^ 2 + C * α ^ 3
    let A : ℝ := α - b
    let ρ : ℝ := 1 - x - b
    ρ * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 ≤
      α / 4 + (3 / 2 : ℝ) * α ^ 2 + (-Z ^ 2 + 2 * Z - C / 4 - 7) * α ^ 3 + 600 * α ^ 4 := by
  dsimp only
  set x : ℝ := 1 / 2 + Z * α
  set b : ℝ := 2 * α ^ 2 + C * α ^ 3
  set A : ℝ := α - b
  set ρ : ℝ := 1 - x - b
  have hZ1 : -12 ≤ Z ∧ Z ≤ 12 := abs_le.1 hZ
  have hC1 : -64 ≤ C ∧ C ≤ 64 := abs_le.1 hC
  have hCa_lo : -(1 / 100 : ℝ) ≤ C * α := by nlinarith only [hC1.1, hα_pos, hα_sm]
  have hCa_hi : C * α ≤ 1 / 100 := by nlinarith only [hC1.2, hα_pos, hα_sm]
  have hb_lo : (199 / 100 : ℝ) * α ^ 2 ≤ b := by
    have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
    dsimp only [b]; rw [this]; nlinarith only [hCa_lo, sq_nonneg α]
  have hb_hi : b ≤ (201 / 100 : ℝ) * α ^ 2 := by
    have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
    dsimp only [b]; rw [this]; nlinarith only [hCa_hi, sq_nonneg α]
  have hb0 : 0 ≤ b := by nlinarith only [hb_lo, sq_nonneg α]
  have hx_lo : (49 / 100 : ℝ) ≤ x := by dsimp only [x]; nlinarith only [hZ1.1, hα_pos, hα_sm]
  have hx_hi : x ≤ (51 / 100 : ℝ) := by dsimp only [x]; nlinarith only [hZ1.2, hα_pos, hα_sm]
  have hA_nn : 0 ≤ A := by dsimp only [A]; nlinarith only [hb_hi, hα_pos, hα_sm]
  have hA_sub_b : 0 ≤ A - b := by dsimp only [A]; nlinarith only [hb_hi, hα_pos, hα_sm]
  have hα4 : 0 ≤ α ^ 4 := by positivity
  have hident :
      ρ * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 -
        (α / 4 + (3 / 2 : ℝ) * α ^ 2 + (-Z ^ 2 + 2 * Z - C / 4 - 7) * α ^ 3) =
      b * (Z ^ 2 * α ^ 2) + (-3 * C * α ^ 4) + (2 - x) * b ^ 2 +
        ((-C / 2) * α ^ 4) + b * (x * b - Z * α ^ 2) - b * (A * (A - b)) := by
    dsimp only [ρ, A, b, x]; ring
  have ht1 : b * (Z ^ 2 * α ^ 2) ≤ 300 * α ^ 4 := by
    have hZ2 : Z ^ 2 ≤ 144 := by nlinarith only [hZ1.1, hZ1.2]
    have hZa : Z ^ 2 * α ^ 2 ≤ 144 * α ^ 2 := mul_le_mul_of_nonneg_right hZ2 (sq_nonneg α)
    have h1 := mul_le_mul hb_hi hZa (by positivity) (by positivity)
    have h2 : (201 / 100 : ℝ) * α ^ 2 * (144 * α ^ 2) = (28944 / 100 : ℝ) * α ^ 4 := by ring
    linarith only [h1, h2, hα4]
  have ht2 : -3 * C * α ^ 4 ≤ 192 * α ^ 4 := by nlinarith only [hC1.1, hα4]
  have ht3 : (2 - x) * b ^ 2 ≤ 9 * α ^ 4 := by
    have hb2 : b ^ 2 ≤ (201 / 100 : ℝ) ^ 2 * α ^ 4 := by
      have h1 := mul_le_mul hb_hi hb_hi hb0 (by positivity)
      have h2 : (201 / 100 : ℝ) * α ^ 2 * ((201 / 100 : ℝ) * α ^ 2) = (201 / 100 : ℝ) ^ 2 * α ^ 4 := by ring
      linarith only [h1, h2, show b * b = b ^ 2 by ring]
    have h2x : 2 - x ≤ 2 := by linarith
    have h1 := mul_le_mul h2x hb2 (sq_nonneg b) (by norm_num)
    linarith only [h1, hα4]
  have ht4 : (-C / 2) * α ^ 4 ≤ 32 * α ^ 4 := by nlinarith only [hC1.1, hα4]
  have ht5 : b * (x * b - Z * α ^ 2) ≤ 31 * α ^ 4 := by
    have hxb : x * b ≤ (201 / 100 : ℝ) * α ^ 2 := by
      have h1 := mul_le_mul hx_hi hb_hi hb0 (by norm_num)
      linarith only [h1, sq_nonneg α]
    have hZa : -Z * α ^ 2 ≤ 12 * α ^ 2 := by nlinarith only [hZ1.1, sq_nonneg α]
    have hsum : x * b - Z * α ^ 2 ≤ 15 * α ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hsum hb0
    have h2 := mul_le_mul_of_nonneg_right hb_hi (by positivity : 0 ≤ 15 * α ^ 2)
    have h3 : (201 / 100 : ℝ) * α ^ 2 * (15 * α ^ 2) = (3015 / 100 : ℝ) * α ^ 4 := by ring
    linarith only [h1, h2, h3, hα4]
  have ht6 : 0 ≤ b * (A * (A - b)) := mul_nonneg hb0 (mul_nonneg hA_nn hA_sub_b)
  linarith only [hident, ht1, ht2, ht3, ht4, ht5, ht6, hα4]

/-- Exact polynomial expansion error for `U_B` after bottom removal (`|Z| ≤ 12`, `|C| ≤ 64`, `α ≤ 1/10000`). -/
private theorem env_B_bot_expansion {α Z C : ℝ}
    (hα_pos : 0 < α) (hα_sm : α ≤ 1 / 10000)
    (hZ : |Z| ≤ 12) (hC : |C| ≤ 64) :
    let x : ℝ := 1 / 2 + Z * α
    let b : ℝ := 2 * α ^ 2 + C * α ^ 3
    let A : ℝ := α - b
    let ρ : ℝ := 1 - x - b
    ρ * (x * A + A ^ 2 - A * b) + 3 * b * (ρ * (ρ - b) + x * A) + 3 * x * b * A + x * b ^ 2 ≤
      α / 4 + (3 / 2 : ℝ) * α ^ 2 + (-Z ^ 2 - 7 * Z + C / 2 + 2) * α ^ 3 + 4200 * α ^ 4 := by
  dsimp only
  set x : ℝ := 1 / 2 + Z * α
  set b : ℝ := 2 * α ^ 2 + C * α ^ 3
  set A : ℝ := α - b
  set ρ : ℝ := 1 - x - b
  have hZ1 : -12 ≤ Z ∧ Z ≤ 12 := abs_le.1 hZ
  have hC1 : -64 ≤ C ∧ C ≤ 64 := abs_le.1 hC
  have hCa_lo : -(1 / 100 : ℝ) ≤ C * α := by nlinarith only [hC1.1, hα_pos, hα_sm]
  have hCa_hi : C * α ≤ 1 / 100 := by nlinarith only [hC1.2, hα_pos, hα_sm]
  have hb_lo : (199 / 100 : ℝ) * α ^ 2 ≤ b := by
    have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
    dsimp only [b]; rw [this]; nlinarith only [hCa_lo, sq_nonneg α]
  have hb_hi : b ≤ (201 / 100 : ℝ) * α ^ 2 := by
    have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
    dsimp only [b]; rw [this]; nlinarith only [hCa_hi, sq_nonneg α]
  have hb0 : 0 ≤ b := by nlinarith only [hb_lo, sq_nonneg α]
  have hx_lo : (49 / 100 : ℝ) ≤ x := by dsimp only [x]; nlinarith only [hZ1.1, hα_pos, hα_sm]
  have hx_hi : x ≤ (51 / 100 : ℝ) := by dsimp only [x]; nlinarith only [hZ1.2, hα_pos, hα_sm]
  have hA_nn : 0 ≤ A := by dsimp only [A]; nlinarith only [hb_hi, hα_pos, hα_sm]
  have hA_sub_b : 0 ≤ A - b := by dsimp only [A]; nlinarith only [hb_hi, hα_pos, hα_sm]
  have hρ_pair : ρ * (ρ - b) + x * A ≤ (1 - x) ^ 2 + x * α - b := by
    have hdiff : ((1 - x) ^ 2 + x * α - b) - (ρ * (ρ - b) + x * A) = 2 * b * (1 - x - b) := by
      dsimp only [ρ, A]; ring
    have hpos : 0 ≤ 1 - x - b := by nlinarith only [hx_hi, hb_hi, hα_pos, hα_sm]
    have := mul_nonneg (by linarith : 0 ≤ 2 * b) hpos
    linarith
  have hstep1 :
      ρ * (x * A + A ^ 2 - A * b) + 3 * b * (ρ * (ρ - b) + x * A) + 3 * x * b * A + x * b ^ 2 ≤
      ρ * (x * A + A ^ 2 - A * b) + 3 * b * ((1 - x) ^ 2 + x * α - b) + 3 * x * b * A + x * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left hρ_pair (by linarith : 0 ≤ 3 * b)
    linarith
  have hident :
      ρ * (x * A + A ^ 2 - A * b) + 3 * b * ((1 - x) ^ 2 + x * α - b) + 3 * x * b * A + x * b ^ 2 -
        (α / 4 + (3 / 2 : ℝ) * α ^ 2 + (-Z ^ 2 - 7 * Z + C / 2 + 2) * α ^ 3) =
      (-3 * C * Z) * α ^ 4 + b * (4 * Z ^ 2 * α ^ 2) +
        ((3 / 2 : ℝ) * C + 18 * Z + 9 * C * Z * α) * α ^ 4 -
        (1 + 4 * x) * b ^ 2 +
        ((-C / 2) * α ^ 4) + b * (x * b - Z * α ^ 2) - b * (A * (A - b)) := by
    dsimp only [ρ, A, b, x]; ring
  have hCZ : |C * Z| ≤ 768 := by
    rw [abs_mul]; nlinarith only [hC, hZ, abs_nonneg C, abs_nonneg Z]
  have hCZ1 : -768 ≤ C * Z ∧ C * Z ≤ 768 := abs_le.1 hCZ
  have hα4 : 0 ≤ α ^ 4 := by positivity
  have ht1 : (-3 * C * Z) * α ^ 4 ≤ 2304 * α ^ 4 := by nlinarith only [hCZ1.1, hα4]
  have ht2 : b * (4 * Z ^ 2 * α ^ 2) ≤ 1200 * α ^ 4 := by
    have hZ2 : Z ^ 2 ≤ 144 := by nlinarith only [hZ1.1, hZ1.2]
    have h4Za : 4 * Z ^ 2 * α ^ 2 ≤ 576 * α ^ 2 := by nlinarith only [hZ2, sq_nonneg α]
    have h1 := mul_le_mul hb_hi h4Za (by positivity) (by positivity)
    have h2 : (201 / 100 : ℝ) * α ^ 2 * (576 * α ^ 2) = (115776 / 100 : ℝ) * α ^ 4 := by ring
    linarith only [h1, h2, hα4]
  have ht3 : ((3 / 2 : ℝ) * C + 18 * Z + 9 * C * Z * α) * α ^ 4 ≤ 400 * α ^ 4 := by
    have hlin : (3 / 2 : ℝ) * C + 18 * Z + 9 * C * Z * α ≤ 400 := by
      have h9 : 9 * (C * Z) * α ≤ 9 * 768 * (1 / 10000 : ℝ) := by
        have h1 : 9 * (C * Z) * α ≤ 9 * 768 * α := by nlinarith only [hCZ1.2, hα_pos]
        linarith
      linarith
    nlinarith only [hlin, hα4]
  have ht4 : 0 ≤ (1 + 4 * x) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
  have ht5 : (-C / 2) * α ^ 4 ≤ 32 * α ^ 4 := by nlinarith only [hC1.1, hα4]
  have ht6 : b * (x * b - Z * α ^ 2) ≤ 31 * α ^ 4 := by
    have hxb : x * b ≤ (201 / 100 : ℝ) * α ^ 2 := by
      have h1 := mul_le_mul hx_hi hb_hi hb0 (by norm_num)
      linarith only [h1, sq_nonneg α]
    have hZa : -Z * α ^ 2 ≤ 12 * α ^ 2 := by nlinarith only [hZ1.1, sq_nonneg α]
    have hsum : x * b - Z * α ^ 2 ≤ 15 * α ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hsum hb0
    have h2 := mul_le_mul_of_nonneg_right hb_hi (by positivity : 0 ≤ 15 * α ^ 2)
    have h3 : (201 / 100 : ℝ) * α ^ 2 * (15 * α ^ 2) = (3015 / 100 : ℝ) * α ^ 4 := by ring
    linarith only [h1, h2, h3, hα4]
  have ht7 : 0 ≤ b * (A * (A - b)) := mul_nonneg hb0 (mul_nonneg hA_nn hA_sub_b)
  linarith only [hstep1, hident, ht1, ht2, ht3, ht4, ht5, ht6, ht7, hα4]

/-- Pure scalar Step 4 of Theorem 3: from the utilization cube inequality, the deficit
comparison, and localized `(Z, C)`, deduce `|Z - 3 - C / 4| ≤ 8200 α`. -/
private theorem third_order_util_to_C
    {P P3 m α x b Z C A ρ : ℝ}
    (hα_pos : 0 < α) (hα_sm : α ≤ 1 / 10000) (hm_pos : 0 < m)
    (hx_eq : x = 1 / 2 + Z * α) (hb_eq : b = 2 * α ^ 2 + C * α ^ 3)
    (hA_eq : A = α - b) (hρ_eq : ρ = 1 - x - b) (hbm : b * m = x)
    (hZ : |Z| ≤ 12) (hC : |C| ≤ 64)
    (hP_lo : -4 * α ^ 3 ≤ P - α / 4 - (3 / 2 : ℝ) * α ^ 2)
    (hP_hi : P - α / 4 - (3 / 2 : ℝ) * α ^ 2 ≤ 28 * α ^ 3)
    (hP3_le_mA3 : P3 ≤ m * A ^ 3)
    (hXD_nn : 0 ≤ ρ * x * A - (P3 - ρ * (A ^ 2 - A * b)))
    (hXD_le : ρ * x * A - (P3 - ρ * (A ^ 2 - A * b)) ≤ 100 * α ^ 3)
    (hutil : (P3 - ρ * (A ^ 2 - A * b)) ^ 3 ≤ (ρ * x) ^ 3 * (P3 / m))
    (hmα_nn : 0 ≤ m * α ^ 3 - P)
    (hdef : A ^ 2 * (m * α ^ 3 - P) ≤ 3 * α ^ 2 * (m * A ^ 3 - P3)) :
    -(8200 * α) ≤ Z - 3 - C / 4 ∧ Z - 3 - C / 4 ≤ 8200 * α := by
  have hZ1 : -12 ≤ Z ∧ Z ≤ 12 := abs_le.1 hZ
  have hC1 : -64 ≤ C ∧ C ≤ 64 := abs_le.1 hC
  have hCa_lo : -(1 / 100 : ℝ) ≤ C * α := by nlinarith only [hC1.1, hα_pos, hα_sm]
  have hCa_hi : C * α ≤ 1 / 100 := by nlinarith only [hC1.2, hα_pos, hα_sm]
  have hb_lo : (199 / 100 : ℝ) * α ^ 2 ≤ b := by
    have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
    rw [hb_eq, this]; nlinarith only [hCa_lo, sq_nonneg α]
  have hb_hi : b ≤ (201 / 100 : ℝ) * α ^ 2 := by
    have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
    rw [hb_eq, this]; nlinarith only [hCa_hi, sq_nonneg α]
  have hb_pos : 0 < b := by nlinarith only [hb_lo, sq_pos_of_pos hα_pos]
  have hx_lo : (49 / 100 : ℝ) ≤ x := by rw [hx_eq]; nlinarith only [hZ1.1, hα_pos, hα_sm]
  have hx_hi : x ≤ (51 / 100 : ℝ) := by rw [hx_eq]; nlinarith only [hZ1.2, hα_pos, hα_sm]
  have hA_lo : (99 / 100 : ℝ) * α ≤ A := by rw [hA_eq]; nlinarith only [hb_hi, hα_pos, hα_sm]
  have hA_hi : A ≤ α := by rw [hA_eq]; linarith
  have hA_nn : 0 ≤ A := by nlinarith only [hA_lo, hα_pos]
  have hρ_lo : (48 / 100 : ℝ) ≤ ρ := by rw [hρ_eq]; nlinarith only [hx_hi, hb_hi, hα_pos, hα_sm]
  set X_u : ℝ := ρ * x * A
  set D_u : ℝ := P3 - ρ * (A ^ 2 - A * b)
  have hX_lo : (2 / 10 : ℝ) * α ≤ X_u := by
    have h1 : (48 / 100 : ℝ) * (49 / 100 : ℝ) ≤ ρ * x :=
      mul_le_mul hρ_lo hx_lo (by norm_num) (by linarith)
    have h2 : (48 / 100 : ℝ) * (49 / 100 : ℝ) * ((99 / 100 : ℝ) * α) ≤ (ρ * x) * A :=
      mul_le_mul h1 hA_lo (by positivity) (by linarith)
    dsimp only [X_u]; linarith
  have hX_pos : 0 < X_u := by linarith
  have hD_pos : 0 < D_u := by
    have h100 : 100 * α ^ 3 ≤ (1 / 10 : ℝ) * α := by
      have : 100 * α ^ 2 ≤ 1 / 10 := by nlinarith only [hα_pos, hα_sm]
      nlinarith only [this, hα_pos]
    linarith only [hX_lo, hXD_le, h100, hα_pos]
  have hmA3_nn : 0 ≤ m * A ^ 3 := mul_nonneg (le_of_lt hm_pos) (pow_nonneg hA_nn 3)
  have hcube_diff : X_u ^ 3 - D_u ^ 3 ≤ 3 * X_u ^ 2 * (X_u - D_u) := by
    have hident : 3 * X_u ^ 2 * (X_u - D_u) - (X_u ^ 3 - D_u ^ 3) =
        (X_u - D_u) ^ 2 * (2 * X_u + D_u) := by ring
    have hnn : 0 ≤ (X_u - D_u) ^ 2 * (2 * X_u + D_u) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith only [hident, hnn]
  have hutil_scaled : m * A ^ 3 * D_u ^ 3 ≤ X_u ^ 3 * P3 := by
    have h1 := mul_le_mul_of_nonneg_left hutil hmA3_nn
    have h2 : m * A ^ 3 * ((ρ * x) ^ 3 * (P3 / m)) = X_u ^ 3 * P3 := by
      dsimp only [X_u]; have hm_ne : m ≠ 0 := ne_of_gt hm_pos; field_simp
    linarith only [h1, h2]
  have hmul_gap : X_u ^ 3 * (m * A ^ 3 - P3) ≤ m * A ^ 3 * (3 * X_u ^ 2 * (X_u - D_u)) := by
    have h1 : X_u ^ 3 * (m * A ^ 3 - P3) ≤ m * A ^ 3 * (X_u ^ 3 - D_u ^ 3) := by
      linarith only [hutil_scaled]
    exact h1.trans (mul_le_mul_of_nonneg_left hcube_diff hmA3_nn)
  have hcancel : X_u * (m * A ^ 3 - P3) ≤ 3 * (m * A ^ 3) * (X_u - D_u) := by
    have h1 : X_u ^ 2 * (X_u * (m * A ^ 3 - P3)) ≤ X_u ^ 2 * (3 * (m * A ^ 3) * (X_u - D_u)) := by
      linarith only [hmul_gap]
    exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hX_pos)
  have hmA3_le : m * A ^ 3 ≤ (3 / 10 : ℝ) * α := by
    have hbm_a : b * (m * A ^ 3) = x * A ^ 3 := by
      calc b * (m * A ^ 3) = (b * m) * A ^ 3 := by ring
        _ = x * A ^ 3 := by rw [hbm]
    have hA3 : A ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ hA_nn hA_hi 3
    have h1 : x * A ^ 3 ≤ (51 / 100 : ℝ) * α ^ 3 := by
      have := mul_le_mul hx_hi hA3 (pow_nonneg hA_nn 3) (by norm_num); linarith
    have h2 : (51 / 100 : ℝ) * α ^ 3 ≤ b * ((3 / 10 : ℝ) * α) := by
      have h2a := mul_le_mul_of_nonneg_right hb_lo (by positivity : 0 ≤ (3 / 10 : ℝ) * α)
      have h2b : (199 / 100 : ℝ) * α ^ 2 * ((3 / 10 : ℝ) * α) = (597 / 1000 : ℝ) * α ^ 3 := by ring
      linarith only [h2a, h2b, pow_pos hα_pos 3]
    exact le_of_mul_le_mul_left (by linarith only [hbm_a, h1, h2]) hb_pos
  have hmA3_sub : m * A ^ 3 - P3 ≤ 600 * α ^ 3 := by
    have hrhs : 3 * (m * A ^ 3) * (X_u - D_u) ≤ (9 / 10 : ℝ) * α * (100 * α ^ 3) :=
      mul_le_mul (by linarith) hXD_le hXD_nn (by positivity)
    have hlow_X : (2 / 10 : ℝ) * α * (m * A ^ 3 - P3) ≤ X_u * (m * A ^ 3 - P3) :=
      mul_le_mul_of_nonneg_right hX_lo (by linarith)
    have h4 : α * ((2 / 10 : ℝ) * (m * A ^ 3 - P3)) ≤ α * ((9 / 10 : ℝ) * (100 * α ^ 3)) := by
      linarith only [hlow_X, hcancel, hrhs,
        show (2 / 10 : ℝ) * α * (m * A ^ 3 - P3) = α * ((2 / 10 : ℝ) * (m * A ^ 3 - P3)) by ring,
        show (9 / 10 : ℝ) * α * (100 * α ^ 3) = α * ((9 / 10 : ℝ) * (100 * α ^ 3)) by ring]
    have h5 := le_of_mul_le_mul_left h4 hα_pos
    linarith only [h5, pow_pos hα_pos 3]
  have hmα_le : m * α ^ 3 - P ≤ 3600 * α ^ 3 := by
    have hA2_lo : (9 / 10 : ℝ) * α ^ 2 ≤ A ^ 2 := by nlinarith only [hA_lo, hα_pos]
    have h1 : (9 / 10 : ℝ) * α ^ 2 * (m * α ^ 3 - P) ≤ A ^ 2 * (m * α ^ 3 - P) :=
      mul_le_mul_of_nonneg_right hA2_lo hmα_nn
    have h2 : 3 * α ^ 2 * (m * A ^ 3 - P3) ≤ 3 * α ^ 2 * (600 * α ^ 3) :=
      mul_le_mul_of_nonneg_left hmA3_sub (by positivity)
    have h3 : (9 / 10 : ℝ) * α ^ 2 * (m * α ^ 3 - P) ≤ 1800 * α ^ 2 * α ^ 3 := by
      linarith only [h1, hdef, h2]
    have h4 : α ^ 2 * ((9 / 10 : ℝ) * (m * α ^ 3 - P)) ≤ α ^ 2 * (1800 * α ^ 3) := by
      linarith only [h3,
        show (9 / 10 : ℝ) * α ^ 2 * (m * α ^ 3 - P) = α ^ 2 * ((9 / 10 : ℝ) * (m * α ^ 3 - P)) by ring,
        show 1800 * α ^ 2 * α ^ 3 = α ^ 2 * (1800 * α ^ 3) by ring]
    have h5 := le_of_mul_le_mul_left h4 (sq_pos_of_pos hα_pos)
    linarith only [h5, pow_pos hα_pos 3]
  have hC_ident :
      b * (m * α ^ 3 - P) + b * (P - α / 4 - (3 / 2 : ℝ) * α ^ 2) =
      (Z - 3 - C / 4) * α ^ 4 - (3 * C / 2) * α ^ 5 := by
    have h1 : b * (m * α ^ 3 - P) + b * (P - α / 4 - (3 / 2 : ℝ) * α ^ 2) =
        x * α ^ 3 - b * (α / 4 + (3 / 2 : ℝ) * α ^ 2) := by
      calc b * (m * α ^ 3 - P) + b * (P - α / 4 - (3 / 2 : ℝ) * α ^ 2)
          = (b * m) * α ^ 3 - b * (α / 4 + (3 / 2 : ℝ) * α ^ 2) := by ring
        _ = x * α ^ 3 - b * (α / 4 + (3 / 2 : ℝ) * α ^ 2) := by rw [hbm]
    rw [h1, hx_eq, hb_eq]; ring
  have hα5 : 0 ≤ α ^ 5 := by positivity
  have hbm_hi : b * (m * α ^ 3 - P) ≤ 8000 * α ^ 5 := by
    have h1 := mul_le_mul hb_hi hmα_le hmα_nn (by positivity)
    have h2 : (201 / 100 : ℝ) * α ^ 2 * (3600 * α ^ 3) = 7236 * α ^ 5 := by ring
    linarith only [h1, h2, hα5]
  have hbm_lo : 0 ≤ b * (m * α ^ 3 - P) := mul_nonneg (le_of_lt hb_pos) hmα_nn
  have hbP_hi : b * (P - α / 4 - (3 / 2 : ℝ) * α ^ 2) ≤ 60 * α ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left hP_hi (le_of_lt hb_pos)
    have h2 := mul_le_mul_of_nonneg_right hb_hi (by positivity : 0 ≤ 28 * α ^ 3)
    have h3 : (201 / 100 : ℝ) * α ^ 2 * (28 * α ^ 3) = (5628 / 100 : ℝ) * α ^ 5 := by ring
    linarith only [h1, h2, h3, hα5]
  have hbP_lo : -10 * α ^ 5 ≤ b * (P - α / 4 - (3 / 2 : ℝ) * α ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hP_lo (le_of_lt hb_pos)
    have h2 := mul_le_mul_of_nonneg_right hb_hi (by positivity : 0 ≤ 4 * α ^ 3)
    have h3 : (201 / 100 : ℝ) * α ^ 2 * (4 * α ^ 3) = (804 / 100 : ℝ) * α ^ 5 := by ring
    linarith only [h1, h2, h3, hα5]
  have h3C_hi : (3 * C / 2) * α ^ 5 ≤ 96 * α ^ 5 := by nlinarith only [hC1.2, hα5]
  have h3C_lo : -96 * α ^ 5 ≤ (3 * C / 2) * α ^ 5 := by nlinarith only [hC1.1, hα5]
  have hα4_pos : 0 < α ^ 4 := pow_pos hα_pos 4
  have hα5_eq : α * α ^ 4 = α ^ 5 := by ring
  refine ⟨?_, ?_⟩
  · have : (-(8200 * α)) * α ^ 4 ≤ (Z - 3 - C / 4) * α ^ 4 := by
      linarith only [hC_ident, hbm_lo, hbP_lo, h3C_lo, hα5, hα5_eq]
    exact le_of_mul_le_mul_right this hα4_pos
  · have : (Z - 3 - C / 4) * α ^ 4 ≤ (8200 * α) * α ^ 4 := by
      linarith only [hC_ident, hbm_hi, hbP_hi, h3C_hi, hα5, hα5_eq]
    exact le_of_mul_le_mul_right this hα4_pos

/-- Sharp third-order upper envelope (`frankl-rank-star-moment.md`):
for literal finite nonempty intersection-closed families `F` and pairwise-incomparable
`B ⊆ F` with pairwise star intersection at most `1` and star sizes at most `α |F|`,
`limsup_{α → 0} (P - α/4 - (3/2) α^2) / α^3 ≤ -4`. -/
theorem cubic_star_moment_third_order_upper :
    ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ (F B : Finset (Finset ι)) (α : ℝ),
        F.Nonempty → InterClosed F → B ⊆ F →
        (∀ X ∈ B, ∀ Y ∈ B, X ⊆ Y → X = Y) →
        (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (F.filter (X ⊆ ·) ∩ F.filter (Y ⊆ ·)).card ≤ 1) →
        0 < α → α ≤ α₀ →
        (∀ X ∈ B, (occurs F X : ℝ) ≤ α * (F.card : ℝ)) →
        (starCubicMoment F B - α / 4 - (3 / 2 : ℝ) * α ^ 2) / α ^ 3 ≤ -4 + ε := by
  intro ε hε
  refine ⟨min (1 / 10000 : ℝ) (ε / 25000), lt_min (by norm_num) (by positivity), ?_⟩
  intro F B α hFne hcl hBF hincomp hlin hα_pos hα_le hcap
  have hα_sm : α ≤ 1 / 10000 := le_trans hα_le (min_le_left _ _)
  have hα_eps : α ≤ ε / 25000 := le_trans hα_le (min_le_right _ _)
  have hα3_pos : 0 < α ^ 3 := pow_pos hα_pos 3
  -- If `P ≤ α/4 + (3/2) α^2 - 4 α^3`, the bound `-4 + ε` is immediate.
  by_cases hlow : starCubicMoment F B ≤ α / 4 + (3 / 2 : ℝ) * α ^ 2 - 4 * α ^ 3
  · rw [div_le_iff₀ hα3_pos]; nlinarith only [hlow, hε, hα3_pos]
  · push Not at hlow
    -- Step 1: `B` must be nonempty.
    have hBne : B.Nonempty := by
      by_contra hBe
      have hBe' : B = ∅ := not_nonempty_iff_eq_empty.1 hBe
      have hP0 : starCubicMoment F B = 0 := by simp [starCubicMoment, hBe']
      have : 0 < α / 4 + (3 / 2 : ℝ) * α ^ 2 - 4 * α ^ 3 := by
        nlinarith only [hα_pos, hα_sm, sq_nonneg α]
      linarith
    set b : ℝ := 1 / (F.card : ℝ)
    set x : ℝ := (B.card : ℝ) / (F.card : ℝ)
    set z : ℝ := x - 1 / 2
    set Z : ℝ := z / α
    set C : ℝ := (b - 2 * α ^ 2) / α ^ 3
    set A : ℝ := α - b
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hz_eq : z = Z * α := by dsimp only [Z]; field_simp
    have hx_eq : x = 1 / 2 + Z * α := by dsimp only [z] at hz_eq; linarith
    have hb_eq : b = 2 * α ^ 2 + C * α ^ 3 := by
      dsimp only [C]; have : α ^ 3 ≠ 0 := ne_of_gt hα3_pos; field_simp; ring
    -- Step 2: Uniform localization `|Z| ≤ 12` and `|C| ≤ 64`.
    have hb_lt_7 : b ≤ 7 * α ^ 2 := by
      have hc := coarse_bound_A hFne hBF hBne hincomp hlin hcap
      have h1 : b ≤ 6 * α ^ 2 + 16 * α ^ 3 := by linarith
      nlinarith only [h1, hα_pos, hα_sm, sq_nonneg α]
    have hcore := sharp_second_core hFne hBF hBne hincomp hlin (le_of_lt hα_pos) (by linarith) hcap
    have hloc : |Z| ≤ 12 ∧ |C| ≤ 64 := by
      by_cases hb2 : b ≤ 2 * α ^ 2
      · have h1 : starCubicMoment F B ≤ α / 4 + (3 / 2 : ℝ) * α ^ 2 - (2 * α ^ 2 - b) / 2 +
            (4 * b - α / 2) * z ^ 2 + (55 / 2 : ℝ) * α ^ 3 := hcore.1 hb2
        have h4b : 4 * b - α / 2 ≤ -(α / 4) := by nlinarith only [hb2, hα_pos, hα_sm]
        have hq : (4 * b - α / 2) * z ^ 2 ≤ -(α / 4) * z ^ 2 :=
          mul_le_mul_of_nonneg_right h4b (sq_nonneg z)
        have hpen : (2 * α ^ 2 - b) / 2 + (α / 4) * z ^ 2 ≤ (63 / 2 : ℝ) * α ^ 3 := by
          linarith only [hlow, h1, hq]
        have hC_lo : -64 ≤ C := by
          have : 2 * α ^ 2 - b ≤ 64 * α ^ 3 := by nlinarith only [hpen, hα_pos, sq_nonneg z]
          dsimp only [C]; exact (le_div_iff₀ hα3_pos).2 (by linarith)
        have hC_hi : C ≤ 64 := by
          have : b - 2 * α ^ 2 ≤ 64 * α ^ 3 := by nlinarith only [hb2, hα3_pos]
          dsimp only [C]; exact (div_le_iff₀ hα3_pos).2 this
        have hZ_sq : Z ^ 2 ≤ 144 := by
          have hz2 : (α / 4) * z ^ 2 ≤ 32 * α ^ 3 := by linarith only [hpen, hb2, hα3_pos]
          have hz2' : z ^ 2 ≤ 128 * α ^ 2 := by nlinarith only [hz2, hα_pos]
          rw [hz_eq, mul_pow] at hz2'
          nlinarith only [hz2', sq_pos_of_pos hα_pos]
        exact ⟨abs_le.2 ⟨by nlinarith only [hZ_sq], by nlinarith only [hZ_sq]⟩, abs_le.2 ⟨hC_lo, hC_hi⟩⟩
      · push Not at hb2
        have h2 : starCubicMoment F B ≤ α / 4 + (3 / 2 : ℝ) * α ^ 2 - (b - 2 * α ^ 2) / 4 +
            (b - α / 2) * z ^ 2 + (289 / 32 : ℝ) * α ^ 3 := hcore.2.1 (le_of_lt hb2) hb_lt_7 (by linarith)
        have h4b : b - α / 2 ≤ -(α / 4) := by nlinarith only [hb_lt_7, hα_pos, hα_sm]
        have hq : (b - α / 2) * z ^ 2 ≤ -(α / 4) * z ^ 2 :=
          mul_le_mul_of_nonneg_right h4b (sq_nonneg z)
        have hpen : (b - 2 * α ^ 2) / 4 + (α / 4) * z ^ 2 ≤ 14 * α ^ 3 := by
          linarith only [hlow, h2, hq, hα3_pos]
        have hC_hi : C ≤ 64 := by
          have : b - 2 * α ^ 2 ≤ 64 * α ^ 3 := by nlinarith only [hpen, hα_pos, sq_nonneg z]
          dsimp only [C]; exact (div_le_iff₀ hα3_pos).2 this
        have hC_lo : -64 ≤ C := by
          have : -64 * α ^ 3 ≤ b - 2 * α ^ 2 := by nlinarith only [hb2, hα3_pos]
          dsimp only [C]; exact (le_div_iff₀ hα3_pos).2 this
        have hZ_sq : Z ^ 2 ≤ 144 := by
          have hz2 : (α / 4) * z ^ 2 ≤ 14 * α ^ 3 := by linarith only [hpen, hb2]
          have hz2' : z ^ 2 ≤ 56 * α ^ 2 := by nlinarith only [hz2, hα_pos]
          rw [hz_eq, mul_pow] at hz2'
          nlinarith only [hz2', sq_pos_of_pos hα_pos]
        exact ⟨abs_le.2 ⟨by nlinarith only [hZ_sq], by nlinarith only [hZ_sq]⟩, abs_le.2 ⟨hC_lo, hC_hi⟩⟩
    obtain ⟨hZ, hC⟩ := hloc
    -- Step 3: Remove the bottom element `bot ∈ F \ B` to get residual `R` of ratio `ρ = 1 - x - b`.
    obtain ⟨R, _, hRcard, hRsub⟩ := exists_residual_without_bottom hFne hcl hBF hincomp (by linarith) hcap
    have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast card_pos.2 hFne
    have hM_ne : (F.card : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hρ_eq : (R.card : ℝ) / (F.card : ℝ) = 1 - x - b := by
      have hcast : (R.card : ℝ) + (B.card : ℝ) + 1 = (F.card : ℝ) := by exact_mod_cast hRcard
      dsimp only [x, b]; field_simp; linarith
    set ρ : ℝ := 1 - x - b
    have hEA_bot : starCubicMoment F B ≤
        ρ * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2 := by
      have := envelope_A_bound hFne hBF hBne hRsub hlin hcap
      rwa [hρ_eq] at this
    have hEB_bot : starCubicMoment F B ≤
        ρ * (x * A + A ^ 2 - A * b) + 3 * b * (ρ * (ρ - b) + x * A) + 3 * x * b * A + x * b ^ 2 := by
      have := envelope_B_bound hFne hBF hBne hRsub hlin hcap
      rwa [hρ_eq] at this
    have hUA_exp : starCubicMoment F B ≤
        α / 4 + (3 / 2 : ℝ) * α ^ 2 + (-Z ^ 2 + 2 * Z - C / 4 - 7) * α ^ 3 + 600 * α ^ 4 := by
      have h1 := env_A_bot_expansion hα_pos hα_sm hZ hC
      rw [← hx_eq, ← hb_eq] at h1
      exact hEA_bot.trans h1
    have hUB_exp : starCubicMoment F B ≤
        α / 4 + (3 / 2 : ℝ) * α ^ 2 + (-Z ^ 2 - 7 * Z + C / 2 + 2) * α ^ 3 + 4200 * α ^ 4 := by
      have h1 := env_B_bot_expansion hα_pos hα_sm hZ hC
      rw [← hx_eq, ← hb_eq] at h1
      exact hEB_bot.trans h1
    -- Step 4: Call `third_order_util_to_C`.
    have hb0 : 0 ≤ b := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hXD_nn : 0 ≤ ρ * x * A - (redMoment F B 3 - ρ * (A ^ 2 - A * b)) := by
      have hP3 := reduced_P3_le hFne hBF hBne hRsub hlin hcap
      rw [hρ_eq] at hP3
      linarith only [hP3]
    have hXD_le : ρ * x * A - (redMoment F B 3 - ρ * (A ^ 2 - A * b)) ≤ 100 * α ^ 3 := by
      have hdecomp := star_moment_exact_decomp hFne hBF
      have hbasic := redMoment_basic_bounds hFne hBF hcap
      have h3P2 : 3 * b * redMoment F B 2 ≤ 3 * x * A ^ 2 := by
        have := hbasic.2.2.2.2.2.2.1; linarith
      have h3P1 : 3 * b ^ 2 * redMoment F B 1 ≤ 3 * x * b * A := by
        have h1 := mul_le_mul_of_nonneg_left hbasic.2.2.2.2.1 hb0
        linarith [show b * (b * redMoment F B 1) = b ^ 2 * redMoment F B 1 by ring,
          show b * (x * A) = x * b * A by ring]
      have hslack : ρ * x * A - (redMoment F B 3 - ρ * (A ^ 2 - A * b)) ≤
          (ρ * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2) -
            starCubicMoment F B := by
        linarith only [hdecomp, h3P2, h3P1]
      have hUA_slack :
          (ρ * (x * A + A ^ 2 - A * b) + 3 * x * A ^ 2 + 3 * x * b * A + x * b ^ 2) -
            starCubicMoment F B ≤
          (-Z ^ 2 + 2 * Z - C / 4 - 3) * α ^ 3 + 600 * α ^ 4 := by
        have h1 := env_A_bot_expansion hα_pos hα_sm hZ hC
        rw [← hx_eq, ← hb_eq] at h1
        linarith only [h1, hlow]
      have hZ1 := abs_le.1 hZ
      have hC1 := abs_le.1 hC
      have hcoef : -Z ^ 2 + 2 * Z - C / 4 - 3 ≤ 40 := by linarith only [hZ1.2, hC1.1, sq_nonneg Z]
      have h600 : 600 * α ^ 4 ≤ α ^ 3 := by
        have : 600 * α ≤ 1 := by linarith
        nlinarith only [this, hα3_pos]
      nlinarith only [hslack, hUA_slack, hcoef, h600, hα3_pos]
    have hD_pos : 0 < redMoment F B 3 - ρ * (A ^ 2 - A * b) := by
      have hZ1 := abs_le.1 hZ
      have hC1 := abs_le.1 hC
      have hCa_hi : C * α ≤ 1 / 100 := by nlinarith only [hC1.2, hα_pos, hα_sm]
      have hb_hi : b ≤ (201 / 100 : ℝ) * α ^ 2 := by
        have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
        rw [hb_eq, this]; nlinarith only [hCa_hi, sq_nonneg α]
      have hx_lo : (49 / 100 : ℝ) ≤ x := by rw [hx_eq]; nlinarith only [hZ1.1, hα_pos, hα_sm]
      have hx_hi : x ≤ (51 / 100 : ℝ) := by rw [hx_eq]; nlinarith only [hZ1.2, hα_pos, hα_sm]
      have hA_lo : (99 / 100 : ℝ) * α ≤ A := by dsimp only [A]; nlinarith only [hb_hi, hα_pos, hα_sm]
      have hρ_lo : (48 / 100 : ℝ) ≤ ρ := by dsimp only [ρ]; nlinarith only [hx_hi, hb_hi, hα_pos, hα_sm]
      have h1 : (48 / 100 : ℝ) * (49 / 100 : ℝ) ≤ ρ * x :=
        mul_le_mul hρ_lo hx_lo (by norm_num) (by linarith)
      have hX_lo : (2 / 10 : ℝ) * α ≤ ρ * x * A := by
        have h2 := mul_le_mul h1 hA_lo (by positivity) (by linarith)
        linarith
      have h100 : 100 * α ^ 3 ≤ (1 / 10 : ℝ) * α := by
        have : 100 * α ^ 2 ≤ 1 / 10 := by nlinarith only [hα_pos, hα_sm]
        nlinarith only [this, hα_pos]
      linarith only [hX_lo, hXD_le, h100, hα_pos]
    have hP3_pos : 0 < redMoment F B 3 := by
      have hC1 := abs_le.1 hC
      have hZ1 := abs_le.1 hZ
      have hCa_hi : C * α ≤ 1 / 100 := by nlinarith only [hC1.2, hα_pos, hα_sm]
      have hb_hi : b ≤ (201 / 100 : ℝ) * α ^ 2 := by
        have : 2 * α ^ 2 + C * α ^ 3 = (2 + C * α) * α ^ 2 := by ring
        rw [hb_eq, this]; nlinarith only [hCa_hi, sq_nonneg α]
      have hx_hi : x ≤ (51 / 100 : ℝ) := by rw [hx_eq]; nlinarith only [hZ1.2, hα_pos, hα_sm]
      have hA_sub_b : 0 ≤ A - b := by dsimp only [A]; nlinarith only [hb_hi, hα_pos, hα_sm]
      have hA_nn : 0 ≤ A := by dsimp only [A]; nlinarith only [hb_hi, hα_pos, hα_sm]
      have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; nlinarith only [hx_hi, hb_hi, hα_pos, hα_sm]
      have hAb : 0 ≤ ρ * (A ^ 2 - A * b) := by
        have : A ^ 2 - A * b = A * (A - b) := by ring
        rw [this]; exact mul_nonneg hρ_nn (mul_nonneg hA_nn hA_sub_b)
      linarith only [hD_pos, hAb]
    have hutil := reduced_P3_util_cube hFne hBF hBne hRsub hlin hcap hP3_pos (by
      rw [hρ_eq]; exact le_of_lt hD_pos)
    rw [hρ_eq] at hutil
    obtain ⟨hmα_nn, hdef⟩ := cubic_deficit_bound hFne hBF hcap
    have hP_hi : starCubicMoment F B - α / 4 - (3 / 2 : ℝ) * α ^ 2 ≤ 28 * α ^ 3 := by
      have := cubic_star_moment_sharp_second hFne hBF hincomp hlin (le_of_lt hα_pos) (by linarith) hcap
      linarith
    have hb_m : b * (B.card : ℝ) = x := by dsimp only [b, x]; ring
    have hP3_le_mA3 : redMoment F B 3 ≤ (B.card : ℝ) * A ^ 3 :=
      (redMoment_basic_bounds hFne hBF hcap).2.2.2.2.2.2.2.2
    obtain ⟨hδ_lo, hδ_hi⟩ := third_order_util_to_C hα_pos hα_sm
      (by exact_mod_cast card_pos.2 hBne) hx_eq hb_eq rfl rfl hb_m hZ hC
      (by linarith only [hlow]) hP_hi hP3_le_mA3 hXD_nn hXD_le hutil hmα_nn hdef
    -- Step 5: Combine `hUA_exp` (for `Z ≤ 0`) and `hUB_exp` (for `Z ≥ 0`).
    rw [div_le_iff₀ hα3_pos]
    by_cases hZ0 : Z ≤ 0
    · have hcoef : -Z ^ 2 + 2 * Z - C / 4 - 7 ≤ -4 + 8200 * α := by
        have h1 : -Z ^ 2 + Z - 4 ≤ -4 := by nlinarith only [hZ0, sq_nonneg Z]
        linarith only [h1, hδ_hi]
      have hstep : starCubicMoment F B - α / 4 - (3 / 2 : ℝ) * α ^ 2 ≤
          (-4 + 8800 * α) * α ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hα3_pos)
        have h4 : α ^ 4 = α * α ^ 3 := by ring
        linarith only [hUA_exp, hmul, h4]
      have hbound : 8800 * α ≤ ε := by linarith only [hα_eps, hα_pos]
      nlinarith only [hstep, hbound, hα3_pos]
    · push Not at hZ0
      have hcoef : -Z ^ 2 - 7 * Z + C / 2 + 2 ≤ -4 + 16400 * α := by
        have h1 : -Z ^ 2 - 5 * Z - 4 ≤ -4 := by nlinarith only [hZ0, sq_nonneg Z]
        linarith only [h1, hδ_lo]
      have hstep : starCubicMoment F B - α / 4 - (3 / 2 : ℝ) * α ^ 2 ≤
          (-4 + 20600 * α) * α ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hα3_pos)
        have h4 : α ^ 4 = α * α ^ 3 := by ring
        linarith only [hUB_exp, hmul, h4]
      have hbound : 20600 * α ≤ ε := by linarith only [hα_eps, hα_pos]
      nlinarith only [hstep, hbound, hα3_pos]

end StarMoment

end FranklHeightSixRestrictions
