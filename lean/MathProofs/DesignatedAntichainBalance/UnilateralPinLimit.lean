import MathProofs.DesignatedAntichainBalance.SplitSix

/-!
# Sharp Limiting Unilateral Pin Bound `1 / 9`

Formalizes the upper half of `balance-unilateral-pin-asymptotic.md` ("Sharp limiting one-sided
triple pin bound: 1/9") for unilateral cap-two triples `T` (`IsUnilateralTriple T`) in arbitrary
finite posets with arbitrary neutral outsiders, as an explicit quantitative rate:

- `uniNorm_pin_le_ninth_rate`: on the normalized marked-gap moment bundle `UniNorm`, for every
  parameter `t ≥ 36` with `3 (2 + 4 t²)² < M`,
  `PIN ≤ (1 / 9 + 3 / t) M + 3 (2 + 4 t²)²`,
- `unilateral_pin_le_ninth_add_rate`: for every `t ≥ 36` with `(2 + 4 t²)² β < 2`
  (`β = prob (IsBaseline T)`), `pinProb T (σ 2) ≤ 1 / 9 + 3 / t + (2 + 4 t²)² β / 2`,
- `unilateral_pin_limsup_le_one_ninth`: for every `ε > 0` there is a uniform `β₀ > 0` (independent
  of the poset) such that every unilateral cap-two triple with canonical `≥ 2 / 3` ordering and
  `β ≤ β₀` satisfies `pinProb T (σ 2) ≤ 1 / 9 + ε`,
- `prob_le_two_mul_prob_before_of_unbiased`, `twoStar_baseline_prob_le`,
  `twoStar_baseline_tendsto_zero`, `twoStar_canonical_majorities`: the two-star family has
  baseline probability `β ≤ 2 / (b + 2) → 0` and canonical `≥ 2 / 3` ordering,
- `unilateral_pin_sharp_limit_one_ninth`: the uniform `limsup ≤ 1 / 9` bound bundled with the
  `TwoStar` family (`twoStar_pin_tendsto_one_ninth`, `twoStar_not_strictBalance`), whose
  baseline probabilities tend to `0` while canonical-last pin probabilities converge to `1 / 9`.

The explicit rate here, `O(M^{-1/5})` after optimizing `t`, is weaker than the dossier's
`max {2 / M + 24 η, 1 / 9 + 32 η²}` with `η = M^{-1/8}` at `M ≥ 2^64`; that specific rate is not
formalized.

The proof is a parametric version of the dossier's `2^24` cutoff argument
(`unilateral_pin_high_M_2pow24`): split at pure-pair moment `Q_ij ≥ t⁴`; in that branch the
rank-two harmonic cuts force the complementary label and all off-pair double excursions to be
`O(1 / t)`, and otherwise exactly one label carries a large first-slot mass and the row
competition `x y ≤ s²` caps the pin at `1 / 9` up to an `O(1 / M)` error.
-/

namespace DesignatedAntichainBalance

open Finset MeasureTheory PosetSharedMiddle UnilateralPinCert

section UnilateralPinLimit

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Linear double-excursion bound from a cap on the pure-pair moment `K i j`. -/
private lemma uniNorm_D_lin (N : UniNorm) {i j : Fin 3} {kcap c : ℝ} (hK : N.K i j ≤ kcap)
    (hc : 0 ≤ c) (hsq : 4 * kcap ≤ c ^ 2) : N.D i j ≤ c * (2 + N.L i) := by
  obtain ⟨_, _, hA, hD, _, _⟩ := uniNorm_basic N
  have h1 := hD i j
  have h2 : N.A i * N.K i j ≤ (2 + N.L i) ^ 2 * kcap :=
    mul_le_mul (hA i) hK (N.K_nn i j) (sq_nonneg _)
  have h3 : 2 * Real.sqrt (N.A i * N.K i j) ≤ c * (2 + N.L i) := by
    have hs : (2 * Real.sqrt (N.A i * N.K i j)) ^ 2 ≤ (c * (2 + N.L i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (N.A_nn i) (N.K_nn i j))]
      have hpos : 0 ≤ (2 + N.L i) ^ 2 := sq_nonneg _
      nlinarith
    exact (sq_le_sq₀ (by positivity) (mul_nonneg hc (by linarith [N.L_nn i]))).1 hs
  exact h1.trans h3

/-- `(u / (u - 1))² ≤ 1 + 8 / u` for `u ≥ 3`. -/
private lemma sq_div_pred_le {u : ℝ} (hu : 3 ≤ u) : (u / (u - 1)) ^ 2 ≤ 1 + 8 / u := by
  have hu1 : 0 < u - 1 := by linarith
  have hu0 : 0 < u := by linarith
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h : u ^ 2 * u ≤ (u + 8) * (u - 1) ^ 2 := by nlinarith
  have h' : (1 + 8 / u) * (u - 1) ^ 2 = (u + 8) * (u - 1) ^ 2 / u := by
    field_simp
  rw [h', le_div_iff₀ hu0]
  linarith

/-- Pair-symmetric form of the pure-pair moment `1 + P i j + K i j`. -/
private lemma uniNorm_Q2_comm (N : UniNorm) (i j : Fin 3) :
    1 + N.P i j + N.K i j = 1 + N.P j i + N.K j i := by
  rw [N.P_comm, N.K_comm]

/-- Majority consequence `M ≤ 3 F₀`: the canonical-first label `σ 0` carries at least a third of
the first-slot mass. -/
private lemma uniNorm_M_le_three_F0 (N : UniNorm) :
    N.M ≤ 3 * ((1 + N.L 0 + N.D 0 1) + (1 + N.L 0 + N.D 0 2)) := by
  linarith [N.maj01, N.maj02, N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 1 2, N.D_nn 2 1]

/-- Off-pair caps in the high pure-pair branch: if `u² ≤ Q_ij` with `u ≥ 3`, then the
complementary label `k` has `L k ≤ 8 / u` and both `K i k, K j k ≤ 8 / u`. -/
private lemma uniNorm_high_pair_kappa (N : UniNorm) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u : ℝ} (hu : 3 ≤ u)
    (hQ : u ^ 2 ≤ 1 + N.P i j + N.K i j) :
    N.L k ≤ 8 / u ∧ N.K i k ≤ 8 / u ∧ N.K j k ≤ 8 / u := by
  have hu0 : 0 ≤ u := by linarith
  have hsq : u ≤ Real.sqrt (1 + N.P i j + N.K i j) := by
    have h1 : Real.sqrt (u ^ 2) = u := Real.sqrt_sq hu0
    calc u = Real.sqrt (u ^ 2) := h1.symm
      _ ≤ Real.sqrt (1 + N.P i j + N.K i j) := Real.sqrt_le_sqrt hQ
  have hb := uniNorm_high_pair_bounds N hij hik hjk (by linarith) hsq
  have hX := sq_div_pred_le hu
  exact ⟨by linarith [hb.1, N.A_nn k], by linarith [hb.2.1], by linarith [hb.2.2]⟩

/-- High branch with pair `{σ 0, σ 1}` heavy: `PIN ≤ c M / 2 + 4`. -/
private lemma uniNorm_pin_high01 (N : UniNorm) {c κ : ℝ} (hc0 : 0 ≤ c) (hc6 : c ≤ 1 / 6)
    (hκ1 : κ ≤ 1 / 100) (hκc : 4 * κ ≤ c ^ 2)
    (hL2 : N.L 2 ≤ κ) (hK02 : N.K 0 2 ≤ κ) (hK12 : N.K 1 2 ≤ κ) :
    N.PIN ≤ c * (N.M / 2) + 4 := by
  have hK20 : N.K 2 0 ≤ κ := by rw [N.K_comm]; exact hK02
  have hK21 : N.K 2 1 ≤ κ := by rw [N.K_comm]; exact hK12
  have hD02 := uniNorm_D_lin N hK02 hc0 hκc
  have hD12 := uniNorm_D_lin N hK12 hc0 hκc
  have hD20 := uniNorm_D_lin N hK20 hc0 hκc
  have hD21 := uniNorm_D_lin N hK21 hc0 hκc
  have hLsum : N.L 0 + N.L 1 ≤ N.M / 2 := by
    linarith [N.M_eq, N.L_nn 2, N.D_nn 0 1, N.D_nn 0 2, N.D_nn 1 0, N.D_nn 1 2,
      N.D_nn 2 0, N.D_nn 2 1]
  have hcL : c * (N.L 0 + N.L 1) ≤ c * (N.M / 2) := mul_le_mul_of_nonneg_left hLsum hc0
  have hcL2 : c * N.L 2 ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) hc0
  rw [N.PIN_eq]
  linarith

/-- High branch with pair `{σ 0, σ 2}` heavy is impossible once `M > 100`
(it contradicts the majority `σ 1 ≺ σ 2`). -/
private lemma uniNorm_high02_false (N : UniNorm) {c κ : ℝ} (hc0 : 0 ≤ c) (hc6 : c ≤ 1 / 6)
    (hκ1 : κ ≤ 1 / 100) (hκc : 4 * κ ≤ c ^ 2) (hM : 100 < N.M)
    (hL1 : N.L 1 ≤ κ) (hK01 : N.K 0 1 ≤ κ) (hK21 : N.K 2 1 ≤ κ) : False := by
  have hK10 : N.K 1 0 ≤ κ := by rw [N.K_comm]; exact hK01
  have hK12 : N.K 1 2 ≤ κ := by rw [N.K_comm]; exact hK21
  have hD01 := uniNorm_D_lin N hK01 hc0 hκc
  have hD10 := uniNorm_D_lin N hK10 hc0 hκc
  have hD12 := uniNorm_D_lin N hK12 hc0 hκc
  have hcL1 : c * N.L 1 ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) hc0
  have hS0 : 2 * (1 + N.L 0) ≤ N.M := by
    linarith [N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 0 1, N.D_nn 0 2, N.D_nn 1 0, N.D_nn 1 2,
      N.D_nn 2 0, N.D_nn 2 1]
  have hcS : c * (1 + N.L 0) ≤ c * (N.M / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  have hcM : c * N.M ≤ 1 / 6 * N.M := mul_le_mul_of_nonneg_right hc6 (by linarith)
  linarith [N.maj12]

/-- High branch with pair `{σ 1, σ 2}` heavy is impossible once `M > 100`
(label `σ 0` becomes negligible, contradicting `M ≤ 3 F₀`). -/
private lemma uniNorm_high12_false (N : UniNorm) {c κ : ℝ} (hc0 : 0 ≤ c) (hc6 : c ≤ 1 / 6)
    (hκ1 : κ ≤ 1 / 100) (hκc : 4 * κ ≤ c ^ 2) (hM : 100 < N.M)
    (hL0 : N.L 0 ≤ κ) (hK10 : N.K 1 0 ≤ κ) (hK20 : N.K 2 0 ≤ κ) : False := by
  have hK01 : N.K 0 1 ≤ κ := by rw [N.K_comm]; exact hK10
  have hK02 : N.K 0 2 ≤ κ := by rw [N.K_comm]; exact hK20
  have hD01 := uniNorm_D_lin N hK01 hc0 hκc
  have hD02 := uniNorm_D_lin N hK02 hc0 hκc
  have hcL0 : c * N.L 0 ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) hc0
  linarith [uniNorm_M_le_three_F0 N]

/-- Low branch: a label with first-slot mass `L i ≤ 4 u` and pure-pair caps `K ≤ u²` has total
first-slot mass at most `(2 + 4 u)²`. -/
private lemma uniNorm_small_F (N : UniNorm) {i j k : Fin 3} {u : ℝ} (hu0 : 0 ≤ u)
    (hKj : N.K i j ≤ u ^ 2) (hKk : N.K i k ≤ u ^ 2) (hLi : N.L i ≤ 4 * u) :
    (1 + N.L i + N.D i j) + (1 + N.L i + N.D i k) ≤ (2 + 4 * u) ^ 2 := by
  have hc : (0 : ℝ) ≤ 2 * u := by linarith
  have hsq : 4 * u ^ 2 ≤ (2 * u) ^ 2 := le_of_eq (by ring)
  have hDj := uniNorm_D_lin N hKj hc hsq
  have hDk := uniNorm_D_lin N hKk hc hsq
  have huL : u * N.L i ≤ u * (4 * u) := mul_le_mul_of_nonneg_left hLi hu0
  have hexp : (2 + 4 * u) ^ 2 = 4 + 16 * u + 16 * u ^ 2 := by ring
  rw [hexp]
  linarith [N.L_nn i]

/-- Low branch: two labels cannot both have first-slot mass `> 4 u` when their pure-pair
moment is `< u²` (rank-two harmonic star cut). -/
private lemma uniNorm_not_two_big (N : UniNorm) {i j : Fin 3} (hij : i ≠ j) {u : ℝ}
    (hu0 : 0 < u) (hQ : 1 + N.P i j + N.K i j < u ^ 2) (hi : 4 * u < N.L i)
    (hj : 4 * u < N.L j) : False := by
  obtain ⟨_, _, _, _, _, hL2⟩ := uniNorm_basic N
  have hsqi := mul_lt_mul'' hi hi (by positivity) (by positivity)
  have hsqj := mul_lt_mul'' hj hj (by positivity) (by positivity)
  have hQi : (2 * u) ^ 2 < 1 + N.L i + N.A i := by nlinarith only [hsqi, hL2 i]
  have hQj : (2 * u) ^ 2 < 1 + N.L j + N.A j := by nlinarith only [hsqj, hL2 j]
  have hqi : 2 * u < Real.sqrt (1 + N.L i + N.A i) := by
    calc 2 * u = Real.sqrt ((2 * u) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (1 + N.L i + N.A i) := Real.sqrt_lt_sqrt (by positivity) hQi
  have hqj : 2 * u < Real.sqrt (1 + N.L j + N.A j) := by
    calc 2 * u = Real.sqrt ((2 * u) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (1 + N.L j + N.A j) := Real.sqrt_lt_sqrt (by positivity) hQj
  have hq2 : Real.sqrt (1 + N.P i j + N.K i j) < u := by
    calc Real.sqrt (1 + N.P i j + N.K i j) < Real.sqrt (u ^ 2) :=
          Real.sqrt_lt_sqrt (by linarith [N.P_nn i j, N.K_nn i j]) hQ
      _ = u := Real.sqrt_sq hu0.le
  have hhs := N.harm_star i j hij
  have h1 : u < Real.sqrt (1 + N.L i + N.A i) - Real.sqrt (1 + N.P i j + N.K i j) := by
    linarith
  have h2 : u < Real.sqrt (1 + N.L j + N.A j) - Real.sqrt (1 + N.P i j + N.K i j) := by
    linarith
  have h3 := mul_lt_mul'' h1 h2 hu0.le hu0.le
  nlinarith only [h3, hhs, hQ]

/-- Low pure-pair branch (`Q_ij < u²` for all pairs, `u ≥ 1296`, `3 (2 + 4u)² < M`):
exactly one heavy first label, then the row competition `x y ≤ s²` gives
`PIN ≤ M / 9 + (8 / 3) (2 + 4 u)²`. -/
private lemma uniNorm_pin_low (N : UniNorm) {u : ℝ} (hu : 1296 ≤ u)
    (hM : 3 * (2 + 4 * u) ^ 2 < N.M)
    (h01 : 1 + N.P 0 1 + N.K 0 1 < u ^ 2) (h02 : 1 + N.P 0 2 + N.K 0 2 < u ^ 2)
    (h12 : 1 + N.P 1 2 + N.K 1 2 < u ^ 2) :
    N.PIN ≤ N.M / 9 + 8 / 3 * (2 + 4 * u) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hQ2_lt : ∀ i j : Fin 3, i ≠ j → 1 + N.P i j + N.K i j < u ^ 2 := by
    intro i j hij
    match i, j with
    | 0, 1 => exact h01
    | 0, 2 => exact h02
    | 1, 2 => exact h12
    | 1, 0 => rw [uniNorm_Q2_comm]; exact h01
    | 2, 0 => rw [uniNorm_Q2_comm]; exact h02
    | 2, 1 => rw [uniNorm_Q2_comm]; exact h12
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
  have hK_lt : ∀ i j : Fin 3, i ≠ j → N.K i j ≤ u ^ 2 := fun i j hij => by
    linarith [hQ2_lt i j hij, N.P_nn i j]
  have hL0_big : 4 * u < N.L 0 := by
    by_contra hle
    push Not at hle
    have hF0 := uniNorm_small_F N (j := 1) (k := 2) hu0.le (hK_lt 0 1 (by decide))
      (hK_lt 0 2 (by decide)) hle
    linarith [uniNorm_M_le_three_F0 N]
  have hL1_sm : N.L 1 ≤ 4 * u := by
    by_contra hgt
    push Not at hgt
    exact uniNorm_not_two_big N (by decide) hu0 (hQ2_lt 0 1 (by decide)) hL0_big hgt
  have hL2_sm : N.L 2 ≤ 4 * u := by
    by_contra hgt
    push Not at hgt
    exact uniNorm_not_two_big N (by decide) hu0 (hQ2_lt 0 2 (by decide)) hL0_big hgt
  have hF1 := uniNorm_small_F N (j := 0) (k := 2) hu0.le (hK_lt 1 0 (by decide))
    (hK_lt 1 2 (by decide)) hL1_sm
  have hF2 := uniNorm_small_F N (j := 0) (k := 1) hu0.le (hK_lt 2 0 (by decide))
    (hK_lt 2 1 (by decide)) hL2_sm
  -- Unnormalized row argument: `S = 1 + L 0`, `X = D 0 1`, `Y = D 0 2`, `Δ = F 1 + F 2`.
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + N.L 0 := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = (1 + N.L 1 + N.D 1 0) + (1 + N.L 1 + N.D 1 2) +
      ((1 + N.L 2 + N.D 2 0) + (1 + N.L 2 + N.D 2 1)) := ⟨_, rfl⟩
  have hS_pos : 0 < S := by rw [hS]; linarith [N.L_nn 0]
  have hY_nn := N.D_nn 0 2
  have htot : N.M = 2 * S + N.D 0 1 + N.D 0 2 + Δ := by
    rw [hS, hΔ, N.M_eq]; ring
  have hmaj_x : S + 2 * N.D 0 2 - Δ ≤ N.D 0 1 := by
    rw [hS, hΔ]
    linarith [N.maj12, N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 1 0, N.D_nn 1 2,
      N.D_nn 2 0, N.D_nn 2 1]
  have hrow : N.D 0 1 * N.D 0 2 ≤ S ^ 2 := by
    rw [hS]; exact N.D_comp 0 1 2 (by decide) (by decide) (by decide)
  have h2y : 2 * N.D 0 2 ≤ S + Δ := by
    by_contra! hn
    have hxs : 2 * S < N.D 0 1 := by linarith
    have hy2 : S < 2 * N.D 0 2 := by linarith [hY_nn, hΔ ▸ (show (0 : ℝ) ≤
      (1 + N.L 1 + N.D 1 0) + (1 + N.L 1 + N.D 1 2) +
        ((1 + N.L 2 + N.D 2 0) + (1 + N.L 2 + N.D 2 1)) by
      linarith [N.L_nn 1, N.L_nn 2, N.D_nn 1 0, N.D_nn 1 2, N.D_nn 2 0, N.D_nn 2 1])]
    have h1 : 2 * S * N.D 0 2 ≤ N.D 0 1 * N.D 0 2 :=
      mul_le_mul_of_nonneg_right hxs.le hY_nn
    have h2 : S * S < S * (2 * N.D 0 2) := mul_lt_mul_of_pos_left hy2 hS_pos
    nlinarith only [h1, h2, hrow]
  have hpin_le : N.PIN ≤ N.D 0 2 + Δ := by
    rw [N.PIN_eq, hΔ]; linarith [N.L_nn 1, N.D_nn 1 0]
  have hΔ_le : Δ ≤ 2 * (2 + 4 * u) ^ 2 := by rw [hΔ]; linarith
  linarith

/-- **Parametric normalized pin bound.** On the normalized moment bundle, for every `t ≥ 36`
with `3 (2 + 4 t²)² < M`, the canonical-last pin mass satisfies
`PIN ≤ (1 / 9 + 3 / t) M + 3 (2 + 4 t²)²`. -/
lemma uniNorm_pin_le_ninth_rate (N : UniNorm) {t : ℝ} (ht : 36 ≤ t)
    (hM : 3 * (2 + 4 * t ^ 2) ^ 2 < N.M) :
    N.PIN ≤ (1 / 9 + 3 / t) * N.M + 3 * (2 + 4 * t ^ 2) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hu : 1296 ≤ t ^ 2 := by nlinarith
  have hFs : 1000 ≤ (2 + 4 * t ^ 2) ^ 2 := by nlinarith
  have hM0 : 0 < N.M := by linarith
  have h3t : 0 ≤ 3 / t * N.M := by positivity
  have hM100 : 100 < N.M := by linarith
  have hc0 : 0 ≤ 6 / t := by positivity
  have hc6 : 6 / t ≤ 1 / 6 := by rw [div_le_iff₀ ht0]; linarith
  have hκ1 : 8 / t ^ 2 ≤ 1 / 100 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hκc : 4 * (8 / t ^ 2) ≤ (6 / t) ^ 2 := by
    rw [div_pow, show 4 * (8 / t ^ 2) = 32 / t ^ 2 by ring]
    gcongr
    norm_num
  have hu3 : 3 ≤ t ^ 2 := by linarith
  by_cases h01 : (t ^ 2) ^ 2 ≤ 1 + N.P 0 1 + N.K 0 1
  · obtain ⟨hL2, hK02, hK12⟩ := uniNorm_high_pair_kappa N (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) hu3 h01
    have hP := uniNorm_pin_high01 N hc0 hc6 hκ1 hκc hL2 hK02 hK12
    have hcM : 6 / t * (N.M / 2) = 3 / t * N.M := by ring
    linarith
  by_cases h02 : (t ^ 2) ^ 2 ≤ 1 + N.P 0 2 + N.K 0 2
  · obtain ⟨hL1, hK01, hK21⟩ := uniNorm_high_pair_kappa N (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide) hu3 h02
    exact (uniNorm_high02_false N hc0 hc6 hκ1 hκc hM100 hL1 hK01 hK21).elim
  by_cases h12 : (t ^ 2) ^ 2 ≤ 1 + N.P 1 2 + N.K 1 2
  · obtain ⟨hL0, hK10, hK20⟩ := uniNorm_high_pair_kappa N (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) hu3 h12
    exact (uniNorm_high12_false N hc0 hc6 hκ1 hκc hM100 hL0 hK10 hK20).elim
  push Not at h01 h02 h12
  have hlow := uniNorm_pin_low N hu hM h01 h02 h12
  linarith

/-- **Quantitative unilateral pin rate toward `1 / 9`.** For any unilateral cap-two triple `T`
with canonical `≥ 2 / 3` ordering `σ` and any `t ≥ 36` with `(2 + 4 t²)² β < 2`
(`β = prob (IsBaseline T)`), `pinProb T (σ 2) ≤ 1 / 9 + 3 / t + (2 + 4 t²)² β / 2`. -/
theorem unilateral_pin_le_ninth_add_rate {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1))
    {t : ℝ} (ht : 36 ≤ t)
    (hβ : (2 + 4 * t ^ 2) ^ 2 * prob (IsBaseline T) < 2) :
    pinProb T (σ 2).1 ≤
      1 / 9 + 3 / t + (2 + 4 * t ^ 2) ^ 2 * prob (IsBaseline T) / 2 := by
  let N := mkUniNorm hU σ hmaj
  have hC : 0 < uniC hU := uniC_pos hU
  have hZ_pos : 0 < vDot vZ (uniVec hU σ) := uniZ_pos hU σ
  have hMdef : N.M = vDot vZ (uniVec hU σ) / uniC hU := rfl
  have hPdef : N.PIN = vDot vPIN (uniVec hU σ) / uniC hU := rfl
  have hM0 : 0 < N.M := by rw [hMdef]; positivity
  have hβeq : prob (IsBaseline T) = 6 / N.M := by
    rw [uni_baseline_prob_eq hU σ, hMdef]; field_simp
  have hpin_eq : pinProb T (σ 2).1 = N.PIN / N.M := by
    rw [uni_pinProb_eq hU σ, hMdef, hPdef]; field_simp
  set Fs : ℝ := (2 + 4 * t ^ 2) ^ 2 with hFs_def
  have hFs0 : 0 ≤ Fs := by positivity
  rw [hβeq] at hβ ⊢
  have hM : 3 * Fs < N.M := by
    rw [mul_div_assoc', div_lt_iff₀ hM0] at hβ; linarith
  have hcore := uniNorm_pin_le_ninth_rate N ht hM
  rw [hpin_eq, div_le_iff₀ hM0]
  have hexp : (1 / 9 + 3 / t + Fs * (6 / N.M) / 2) * N.M =
      (1 / 9 + 3 / t) * N.M + 3 * Fs := by
    field_simp; ring
  rw [hexp]; exact hcore

end UnilateralPinLimit

section TwoStarBaseline

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- If `E` is unbiased on `T` and `x ≠ y` lie in `T`, then `prob E ≤ 2 · P[y ≺ x]`: inside `E`
both orientations of `{x, y}` are equally frequent. -/
lemma prob_le_two_mul_prob_before_of_unbiased {T : Finset α} {E : LinExt α → Prop}
    (hunb : UnbiasedOn T E) {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    prob E ≤ 2 * prob (fun L : LinExt α => L.Before y x) := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite _
  have hcard := hunb x hx y hy hne
  have hsplit : Nat.card {L : LinExt α // E L} ≤
      Nat.card {L : LinExt α // E L ∧ L.Before x y} +
        Nat.card {L : LinExt α // E L ∧ L.Before y x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc (univ.filter E).card ≤ (univ.filter (fun L : LinExt α => E L ∧ L.Before x y) ∪
          univ.filter (fun L : LinExt α => E L ∧ L.Before y x)).card := by
          apply card_le_card
          intro L hL
          simp only [mem_filter, mem_univ, true_and, mem_union] at hL ⊢
          rcases L.before_or_before hne with h | h
          · exact Or.inl ⟨hL, h⟩
          · exact Or.inr ⟨hL, h⟩
      _ ≤ _ := card_union_le _ _
  have hsub : Nat.card {L : LinExt α // E L ∧ L.Before y x} ≤
      Nat.card {L : LinExt α // L.Before y x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_le_card fun L hL => by
      simp only [mem_filter, mem_univ, true_and] at hL ⊢; exact hL.2
  have hall : (0 : ℝ) < Nat.card (LinExt α) := by exact_mod_cast card_linExt_pos
  have hnat : Nat.card {L : LinExt α // E L} ≤ 2 * Nat.card {L : LinExt α // L.Before y x} := by
    omega
  have hreal : (Nat.card {L : LinExt α // E L} : ℝ) ≤
      2 * (Nat.card {L : LinExt α // L.Before y x} : ℝ) := by exact_mod_cast hnat
  unfold prob
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hreal hall.le

/-- Baseline probability of the two-star family: `prob (IsBaseline (twoStarT b)) ≤ 2 / (b + 2)`. -/
theorem twoStar_baseline_prob_le (b : ℕ) :
    prob (IsBaseline (twoStarT b)) ≤ 2 / ((b : ℝ) + 2) := by
  have hT := (twoStar_isUnilateralTriple b).1
  have hne : twoStar0 b ≠ twoStar1 b := by
    intro h; cases congrArg SumDisjoint.val h
  have h := prob_le_two_mul_prob_before_of_unbiased (unbiasedOn_baseline hT)
    (x := twoStar0 b) (y := twoStar1 b) (by simp [twoStarT]) (by simp [twoStarT]) hne
  have hsum := prob_before_add (α := TwoStar b) hne
  rw [twoStar_prob_01] at hsum
  have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have h10 : prob (fun L : LinExt (TwoStar b) => L.Before (twoStar1 b) (twoStar0 b)) =
      1 / ((b : ℝ) + 2) := by
    have h' : ((b : ℝ) + 1) / ((b : ℝ) + 2) = 1 - 1 / ((b : ℝ) + 2) := by
      field_simp; ring
    linarith
  rw [h10] at h
  calc prob (IsBaseline (twoStarT b)) ≤ 2 * (1 / ((b : ℝ) + 2)) := h
    _ = 2 / ((b : ℝ) + 2) := by ring

/-- The two-star baseline probabilities tend to `0`. -/
theorem twoStar_baseline_tendsto_zero :
    Filter.Tendsto (fun b : ℕ => prob (IsBaseline (twoStarT b))) Filter.atTop (nhds 0) := by
  have hzero : Filter.Tendsto (fun b : ℕ => (2 : ℝ) / ((b : ℝ) + 2)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN hnR
    have h2 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).1 h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun b => prob_nonneg _) (fun b => twoStar_baseline_prob_le b)

end TwoStarBaseline

universe u

/-- **Uniform limiting unilateral pin bound `limsup ≤ 1 / 9`** (`balance-unilateral-pin-asymptotic.md`,
upper half). For every `ε > 0` there is a uniform `β₀ > 0`, independent of the ambient finite poset,
such that every unilateral cap-two triple `T` with canonical `≥ 2 / 3` ordering `σ` and
`prob (IsBaseline T) ≤ β₀` satisfies `pinProb T (σ 2) ≤ 1 / 9 + ε`. -/
theorem unilateral_pin_limsup_le_one_ninth {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ {α : Type u} [PartialOrder α] [Fintype α] [DecidableEq α] {T : Finset α},
        IsUnilateralTriple T → ∀ σ : Fin 3 ≃ T,
        (∀ i j : Fin 3, i < j →
          (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) →
        prob (IsBaseline T) ≤ β₀ → pinProb T (σ 2).1 ≤ 1 / 9 + ε := by
  set t : ℝ := max 36 (6 / ε) with ht_def
  have ht36 : 36 ≤ t := le_max_left _ _
  have ht0 : 0 < t := by linarith
  have h3t : 3 / t ≤ ε / 2 := by
    rw [div_le_iff₀ ht0]
    have h := le_max_right 36 (6 / ε)
    rw [← ht_def, div_le_iff₀ hε] at h
    linarith
  set Fs : ℝ := (2 + 4 * t ^ 2) ^ 2 with hFs_def
  have hFs : 1 ≤ Fs := by rw [hFs_def]; nlinarith [sq_nonneg t]
  have hFs0 : 0 < Fs := by linarith
  refine ⟨min (1 / Fs) (ε / Fs), lt_min (by positivity) (by positivity), ?_⟩
  intro α _ _ _ T hU σ hmaj hβ
  have hβ0 : 0 ≤ prob (IsBaseline T) := prob_nonneg _
  have hβ1 : Fs * prob (IsBaseline T) ≤ 1 := by
    have h := hβ.trans (min_le_left _ _)
    rw [le_div_iff₀ hFs0] at h; linarith
  have hβε : Fs * prob (IsBaseline T) ≤ ε := by
    have h := hβ.trans (min_le_right _ _)
    rw [le_div_iff₀ hFs0] at h; linarith
  have hrate := unilateral_pin_le_ninth_add_rate hU σ hmaj ht36 (by linarith)
  rw [← hFs_def] at hrate
  linarith

/-- Canonical `≥ 2 / 3` ordering `twoStar0 ≺ twoStar1 ≺ twoStar2` of the two-star triple
(`1 ≤ b`), so `twoStar2 b` is its canonical-last label. -/
theorem twoStar_canonical_majorities {b : ℕ} (hb : 1 ≤ b) :
    (2 : ℝ) / 3 ≤ prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar1 b)) ∧
    (2 : ℝ) / 3 ≤ prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar2 b)) ∧
    (2 : ℝ) / 3 ≤ prob (fun L : LinExt (TwoStar b) => L.Before (twoStar1 b) (twoStar2 b)) := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  refine ⟨?_, ?_, ?_⟩
  · rw [twoStar_prob_01, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [twoStar_prob_02, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [twoStar_prob_12, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

/-- **Sharp limiting unilateral pin value `1 / 9` as `β → 0`.** The uniform `limsup ≤ 1 / 9`
bound of `unilateral_pin_limsup_le_one_ninth`, together with the `TwoStar b` family: each
`twoStarT b` (`1 ≤ b`) is a unilateral cap-two triple without strict balance, with canonical
`≥ 2 / 3` ordering `twoStar0 ≺ twoStar1 ≺ twoStar2`, baseline probability `β → 0`, and
canonical-last pin probability `→ 1 / 9`. -/
theorem unilateral_pin_sharp_limit_one_ninth :
    (∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ {α : Type u} [PartialOrder α] [Fintype α] [DecidableEq α] {T : Finset α},
        IsUnilateralTriple T → ∀ σ : Fin 3 ≃ T,
        (∀ i j : Fin 3, i < j →
          (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) →
        prob (IsBaseline T) ≤ β₀ → pinProb T (σ 2).1 ≤ 1 / 9 + ε) ∧
    (∀ b : ℕ, 1 ≤ b → IsUnilateralTriple (twoStarT b) ∧ ¬ HasStrictBalance (twoStarT b) ∧
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar1 b)) ∧
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar2 b)) ∧
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt (TwoStar b) => L.Before (twoStar1 b) (twoStar2 b))) ∧
    Filter.Tendsto (fun b : ℕ => prob (IsBaseline (twoStarT b))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun b : ℕ => pinProb (twoStarT b) (twoStar2 b))
      Filter.atTop (nhds ((1 : ℝ) / 9)) :=
  ⟨fun _ hε => unilateral_pin_limsup_le_one_ninth hε,
    fun b hb => ⟨twoStar_isUnilateralTriple b, twoStar_not_strictBalance hb,
      twoStar_canonical_majorities hb⟩,
    twoStar_baseline_tendsto_zero, twoStar_pin_tendsto_one_ninth⟩

end DesignatedAntichainBalance
