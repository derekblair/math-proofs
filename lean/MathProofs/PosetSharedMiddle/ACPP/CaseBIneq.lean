import MathProofs.PosetSharedMiddle.ACPP.LogConcave
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The inequality behind Case B

[BFT95, Thm. 4.2] (Case B) asserts `P[x > y] ≥ 1/3`; the printed proof is a sketch ("the
packed sequences … also satisfy all these conditions … the worst case occurs in Case 2 with
`k = 3`"). This file proves the real-number half of a complete proof: for two log-concave
sequences without internal zeros (`IsLCSeq`) that satisfy the further pair conditions of
[BFT95, Lemma 2.1] used here, and the Case B height bound, the total mass `B = ∑ b_i` of the
second sequence is at least `1/3` (`one_third_le_of_isLCSeq`). The poset half (that the
sequences `a_i = P[f(y) - f(x) = i]`, `b_i = P[f(x) - f(y) = i]` of a Case B triple satisfy the
hypotheses) is `CaseB.lean`.

With `β = b₁ = a₁`, `s = b₂`, `T = ∑_{i ≥ 2} b_i`, `ε = β/B`:

* log-concavity of `b` gives `s ≥ εT` (`IsLCSeq.mul_tail_le`) and
  `∑ i b_i ≤ β + T + T²/s` (`IsLCSeq.sum_mul_le`);
* `a₂ + b₂ ≤ a₁ + b₁` and `s ≥ εT` give `a₂ ≤ (1+ε)a₁`, so log-concavity of `a` gives
  `a_i ≤ β(1+ε)^{i-1}` and `∑ i a_i ≥ J(1 - B) - β((1+ε)^J - 1 - Jε)/ε²` for every `J`;
* against the height bound `∑ i a_i - ∑ i b_i ≤ 1 - 3β + 2s` this leaves, for `ε ≤ 1/2`,
  `ε(J - 1) ≤ B((1+ε)^J - ε² - 2ε³)` for every `J`, and for `ε ≥ 1/2` (with `J = 3`)
  `2 ≤ B(7 - 3ε + ε²) ≤ 6B`;
* the one-variable fact `exists_one_add_pow_lt` — some `J` has `(1+ε)^J < 3(J-1)ε + ε² + 2ε³`
  whenever `0 < ε ≤ 1/2` — then forces `B ≥ 1/3`. It is proved by an exponential estimate on
  `(0, 1/25]` and by eight secant/tangent certificates on `[1/25, 1/2]`.
-/

namespace PosetSharedMiddle

open Finset

/-! ### The one-variable certificate -/

/-- The secant bound for `t ↦ t^J` on `[u, w] ⊆ [0, ∞)`:
`(x^J - u^J)(w - u) ≤ (x - u)(w^J - u^J)` for `u ≤ x ≤ w`. -/
theorem pow_sub_mul_le_mul_pow_sub (J : ℕ) {u x w : ℝ} (hu : 0 ≤ u) (hux : u ≤ x)
    (hxw : x ≤ w) : (x ^ J - u ^ J) * (w - u) ≤ (x - u) * (w ^ J - u ^ J) := by
  rw [← geom_sum₂_mul x u J, ← geom_sum₂_mul w u J]
  have hmono : ∑ i ∈ range J, x ^ i * u ^ (J - 1 - i) ≤ ∑ i ∈ range J, w ^ i * u ^ (J - 1 - i) :=
    sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu.trans hux) hxw i) (pow_nonneg hu _)
  have hprod : 0 ≤ (x - u) * (w - u) :=
    mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr (hux.trans hxw))
  calc (∑ i ∈ range J, x ^ i * u ^ (J - 1 - i)) * (x - u) * (w - u)
      = (∑ i ∈ range J, x ^ i * u ^ (J - 1 - i)) * ((x - u) * (w - u)) := by ring
    _ ≤ (∑ i ∈ range J, w ^ i * u ^ (J - 1 - i)) * ((x - u) * (w - u)) :=
        mul_le_mul_of_nonneg_right hmono hprod
    _ = (x - u) * ((∑ i ∈ range J, w ^ i * u ^ (J - 1 - i)) * (w - u)) := by ring

/-- **An interval certificate.** If `f(ε) = 3(J-1)ε + ε² + 2ε³ - (1+ε)^J` is positive at `hi`
and exceeds `(hi - lo)²(1 + 2lo + 4hi)` at `lo`, then `f > 0` on `[lo, hi]`: `(1+ε)^J` lies
below its secant and `ε² + 2ε³` above its tangent at `hi`, whose gap at `lo` is
`(hi - lo)²(1 + 2lo + 4hi)`. -/
theorem pow_lt_of_mem_Icc (J : ℕ) {lo hi : ℝ} (hlo : 0 ≤ lo) (hlh : lo < hi)
    (hhi : (1 + hi) ^ J < 3 * ((J : ℝ) - 1) * hi + hi ^ 2 + 2 * hi ^ 3)
    (hlo' : (1 + lo) ^ J + (hi - lo) ^ 2 * (1 + 2 * lo + 4 * hi) <
      3 * ((J : ℝ) - 1) * lo + lo ^ 2 + 2 * lo ^ 3)
    {ε : ℝ} (h1 : lo ≤ ε) (h2 : ε ≤ hi) :
    (1 + ε) ^ J < 3 * ((J : ℝ) - 1) * ε + ε ^ 2 + 2 * ε ^ 3 := by
  have hsec := pow_sub_mul_le_mul_pow_sub J (u := 1 + lo) (x := 1 + ε) (w := 1 + hi)
    (by linarith) (by linarith) (by linarith)
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at hsec
  have htan : hi ^ 2 + 2 * hi ^ 3 + (2 * hi + 6 * hi ^ 2) * (ε - hi) ≤ ε ^ 2 + 2 * ε ^ 3 := by
    have h0 : 0 ≤ (ε - hi) ^ 2 * (1 + 2 * ε + 4 * hi) := mul_nonneg (sq_nonneg _) (by linarith)
    have hid : ε ^ 2 + 2 * ε ^ 3 - (hi ^ 2 + 2 * hi ^ 3 + (2 * hi + 6 * hi ^ 2) * (ε - hi)) =
        (ε - hi) ^ 2 * (1 + 2 * ε + 4 * hi) := by ring
    linarith
  have hD : 0 < hi - lo := by linarith
  have htan' := mul_le_mul_of_nonneg_left htan hD.le
  generalize (1 + ε) ^ J = p at hsec ⊢
  generalize (1 + lo) ^ J = pl at hsec hlo'
  generalize (1 + hi) ^ J = ph at hsec hhi
  generalize 3 * ((J : ℝ) - 1) = c at hhi hlo' ⊢
  -- the margins at the two ends
  generalize hmlo : c * lo + lo ^ 2 + 2 * lo ^ 3 - pl - (hi - lo) ^ 2 * (1 + 2 * lo + 4 * hi) =
    mlo
  generalize hmhi : c * hi + hi ^ 2 + 2 * hi ^ 3 - ph = mhi
  have hmlo0 : 0 < mlo := by linarith
  have hmhi0 : 0 < mhi := by linarith
  -- `(hi - lo) f(ε) ≥ (hi - ε) mlo + (ε - lo) mhi`: the secant and tangent slacks
  have key : (hi - ε) * mlo + (ε - lo) * mhi ≤
      (hi - lo) * (c * ε + ε ^ 2 + 2 * ε ^ 3 - p) := by
    rw [← hmlo, ← hmhi]
    linarith [hsec, htan']
  have hpos : 0 < (hi - ε) * mlo + (ε - lo) * mhi := by
    rcases (sub_nonneg.mpr h2).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hmlo0) (mul_nonneg (by linarith) hmhi0.le)
    · rw [← h, zero_mul, zero_add]
      exact mul_pos (by linarith) hmhi0
  have hf : 0 < c * ε + ε ^ 2 + 2 * ε ^ 3 - p := pos_of_mul_pos_right (hpos.trans_le key) hD.le
  linarith

/-- `exp (27/25) < 3`, from `e < 2.7182818286` and `exp (2/25) < 25/23`. -/
theorem exp_27_div_25_lt_three : Real.exp (27 / 25) < 3 := by
  have e1 := Real.exp_one_lt_d9
  have e2 : Real.exp (2 / 25) < 25 / 23 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 2 / 25) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hsplit : Real.exp (27 / 25) = Real.exp 1 * Real.exp (2 / 25) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsplit]
  have h := mul_lt_mul_of_pos_right e1 (Real.exp_pos (2 / 25))
  linarith

/-- The certificate for small `ε`: on `(0, 1/25]`, the least `J` with `(1+ε)^J > 3` works,
since `(1+ε)^J ≤ 3(1+ε)` and `Jε ≥ 1 + 2ε` (else `(1+ε)^J ≤ e^{Jε} < e^{27/25} < 3`). -/
theorem exists_one_add_pow_lt_of_le_one_div_25 {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 25) :
    ∃ J : ℕ, (1 + ε) ^ J < 3 * ((J : ℝ) - 1) * ε + ε ^ 2 + 2 * ε ^ 3 := by
  classical
  have hex : ∃ n : ℕ, 3 < (1 + ε) ^ n := pow_unbounded_of_one_lt 3 (by linarith)
  refine ⟨Nat.find hex, ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, Nat.find hex = J := ⟨_, rfl⟩
  have hJspec : 3 < (1 + ε) ^ J := hJ ▸ Nat.find_spec hex
  have hJ0 : J ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hJspec
    norm_num at hJspec
  have hprev : (1 + ε) ^ (J - 1) ≤ 3 := not_lt.mp (Nat.find_min hex (by omega))
  have hpowJ : (1 + ε) ^ J ≤ 3 * (1 + ε) := by
    rw [show J = J - 1 + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right hprev (by linarith)
  have hJε : 1 + 2 * ε ≤ J * ε := by
    by_contra h
    have hlt : (J : ℝ) * ε < 27 / 25 := by linarith [not_le.mp h]
    have hexp : (1 + ε) ^ J ≤ Real.exp (J * ε) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) J
    linarith [Real.exp_lt_exp.mpr hlt, exp_27_div_25_lt_three]
  rw [hJ]
  linarith [pow_pos h0 2, pow_pos h0 3]

/-- **The one-variable inequality.** For `0 < ε ≤ 1/2` some `J` has
`(1+ε)^J < 3(J-1)ε + ε² + 2ε³`. -/
theorem exists_one_add_pow_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∃ J : ℕ, (1 + ε) ^ J < 3 * ((J : ℝ) - 1) * ε + ε ^ 2 + 2 * ε ^ 3 := by
  rcases le_or_gt ε (1 / 25) with h | h
  · exact exists_one_add_pow_lt_of_le_one_div_25 h0 h
  rcases le_or_gt ε (17 / 200) with h' | h'
  · exact ⟨18, pow_lt_of_mem_Icc 18 (lo := 1 / 25) (hi := 17 / 200) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.le h'⟩
  rcases le_or_gt ε (3 / 20) with h | h
  · exact ⟨10, pow_lt_of_mem_Icc 10 (lo := 17 / 200) (hi := 3 / 20) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h'.le h⟩
  rcases le_or_gt ε (11 / 50) with h' | h'
  · exact ⟨7, pow_lt_of_mem_Icc 7 (lo := 3 / 20) (hi := 11 / 50) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.le h'⟩
  rcases le_or_gt ε (27 / 100) with h | h
  · exact ⟨5, pow_lt_of_mem_Icc 5 (lo := 11 / 50) (hi := 27 / 100) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h'.le h⟩
  rcases le_or_gt ε (8 / 25) with h' | h'
  · exact ⟨5, pow_lt_of_mem_Icc 5 (lo := 27 / 100) (hi := 8 / 25) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.le h'⟩
  rcases le_or_gt ε (19 / 50) with h | h
  · exact ⟨4, pow_lt_of_mem_Icc 4 (lo := 8 / 25) (hi := 19 / 50) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h'.le h⟩
  rcases le_or_gt ε (23 / 50) with h' | h'
  · exact ⟨4, pow_lt_of_mem_Icc 4 (lo := 19 / 50) (hi := 23 / 50) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) h.le h'⟩
  exact ⟨3, pow_lt_of_mem_Icc 3 (lo := 23 / 50) (hi := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h'.le h1⟩

/-! ### The sequence inequality -/

/-- **Case B for sequences.** Let `a, b` be log-concave sequences without internal zeros
(`IsLCSeq`), `b` vanishing from `N` on, with `a₁ = b₁ > 0`, `∑ (a_i + b_i) = 1`,
`a₂ + b₂ ≤ a₁ + b₁` ([BFT95, (2.4)]) and `∑ i (a_i - b_i) ≤ 1 - 3b₁ + 2b₂` (the Case B height
bound). Then `∑ b_i ≥ 1/3`. -/
theorem one_third_le_of_isLCSeq {a b : ℕ → ℝ} (ha : IsLCSeq a) (hb : IsLCSeq b) {N : ℕ}
    (hbN : ∀ i, N ≤ i → b i = 0)
    (h11 : a 1 = b 1) (hb1 : 0 < b 1)
    (hsum : ∑ i ∈ Ico 1 N, a i + ∑ i ∈ Ico 1 N, b i = 1)
    (h24 : a 2 + b 2 ≤ a 1 + b 1)
    (hH : ∑ i ∈ Ico 1 N, (i : ℝ) * a i - ∑ i ∈ Ico 1 N, (i : ℝ) * b i ≤
      1 - 3 * b 1 + 2 * b 2) :
    1 / 3 ≤ ∑ i ∈ Ico 1 N, b i := by
  have hN : 2 ≤ N := by
    by_contra h
    linarith [hbN 1 (by omega)]
  obtain ⟨B, hB⟩ : ∃ B, ∑ i ∈ Ico 1 N, b i = B := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, tailSum b N 2 = T := ⟨_, rfl⟩
  obtain ⟨Sa, hSa⟩ : ∃ S, ∑ i ∈ Ico 1 N, (i : ℝ) * a i = S := ⟨_, rfl⟩
  obtain ⟨Sb, hSb⟩ : ∃ S, ∑ i ∈ Ico 1 N, (i : ℝ) * b i = S := ⟨_, rfl⟩
  rw [hSa, hSb] at hH
  rw [hB] at hsum ⊢
  have hBT : B = b 1 + T := by
    rw [← hB, ← hT]
    exact tailSum_eq_add b (show 1 < N by omega)
  have hT0 : 0 ≤ T := hT ▸ hb.tailSum_nonneg N 2
  have hB0 : 0 < B := by linarith
  have hsT : b 2 ≤ T := by
    rcases Nat.lt_or_ge 2 N with h | h
    · rw [← hT, tailSum_eq_add b h]
      linarith [hb.tailSum_nonneg N (2 + 1)]
    · rw [hbN 2 h]
      exact hT0
  have hβT : b 1 * T ≤ b 2 * B := by
    have h := hb.mul_tail_le N (k := 1) (l := 2) le_rfl (by norm_num) 0
    rw [Nat.add_zero, Nat.add_zero, hT, show tailSum b N 1 = B from hB] at h
    exact h
  -- `ε = b₁ / B`
  obtain ⟨ε, hε⟩ : ∃ ε, b 1 / B = ε := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ div_pos hb1 hB0
  have hβε : b 1 = ε * B := by rw [← hε, div_mul_cancel₀ _ hB0.ne']
  have hTε : T = (1 - ε) * B := by linarith
  have hεT : ε * T ≤ b 2 := by
    have h : ε * T * B ≤ b 2 * B := by rw [mul_right_comm, ← hβε]; exact hβT
    exact le_of_mul_le_mul_right h hB0
  have hεTβ : ε * T = (1 - ε) * b 1 := by rw [hTε, hβε]; ring
  -- the `a` side
  have ha1 : 0 < a 1 := h11 ▸ hb1
  have ha2 : a 2 ≤ (1 + ε) * a 1 := by
    rw [h11]
    linarith
  have hgeom : ∀ i, 1 ≤ i → a i ≤ b 1 * (1 + ε) ^ (i - 1) := fun i hi =>
    h11 ▸ ha.le_geom ha1 ha2 i hi
  have hA : ∑ i ∈ Ico 1 N, a i = 1 - B := by linarith
  have hlow : ∀ J : ℕ, ε ^ 2 * ((J : ℝ) * (1 - B) - Sa) ≤ b 1 * ((1 + ε) ^ J - 1 - J * ε) :=
    fun J => by
      have h := sum_mul_ge_of_le_geom ha.nonneg ε hgeom N J
      rwa [hA, hSa] at h
  by_contra hlt
  rw [not_le] at hlt
  rcases le_or_gt ε (1 / 2) with hεh | hεh
  · -- `ε ≤ 1/2`: the certificate `exists_one_add_pow_lt`
    obtain ⟨J, hJ⟩ := exists_one_add_pow_lt hε0 hεh
    have hT1 : 0 < T := by
      rw [hTε]
      exact mul_pos (by linarith) hB0
    have hs0 : 0 < b 2 := lt_of_lt_of_le (mul_pos hε0 hT1) hεT
    have hbs : Sb ≤ b 1 + T + T ^ 2 / b 2 := by
      have h := hb.sum_mul_le hs0 hbN
      rwa [hSb, hT] at h
    have h2εs : 2 * ε * b 2 ≤ T := by
      have h := mul_le_mul_of_nonneg_right (show 2 * ε ≤ 1 by linarith) (hb.nonneg 2)
      linarith
    have hq : ε * (T ^ 2 / b 2) ≤ 2 * ε ^ 2 * T + T - 2 * ε * b 2 := by
      rw [mul_div_assoc', div_le_iff₀ hs0]
      linarith [mul_nonneg (sub_nonneg.mpr hεT) (sub_nonneg.mpr h2εs)]
    have hlowJ := hlow J
    have hP1 : 1 ≤ (1 + ε) ^ J := one_le_pow₀ (by linarith)
    generalize (1 + ε) ^ J = P at hJ hlowJ hP1
    -- `ε Sa ≤ ε + B(1 - ε² - 2ε³)`
    have hupper : ε * Sa ≤ ε + B * (1 - ε ^ 2 - 2 * ε ^ 3) := by
      have h1 : ε * Sa ≤ ε * (1 - 2 * b 1 + 2 * b 2 + T + T ^ 2 / b 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have e1 : ε * b 1 = ε ^ 2 * B := by rw [hβε]; ring
      have e2 : ε * T = ε * B - ε ^ 2 * B := by rw [hTε]; ring
      have e3 : ε ^ 2 * T = ε ^ 2 * B - ε ^ 3 * B := by rw [hTε]; ring
      linarith
    -- `εJ - ε Sa ≤ BP - B`
    have hlower : ε * J - ε * Sa ≤ B * P - B := by
      have e1 : b 1 * (P - 1 - J * ε) = ε * B * P - ε * B - ε ^ 2 * B * J := by rw [hβε]; ring
      have h : ε * (ε * J - ε * Sa) ≤ ε * (B * P - B) := by linarith
      exact le_of_mul_le_mul_left h hε0
    have hmain : ε * ((J : ℝ) - 1) ≤ B * (P - ε ^ 2 - 2 * ε ^ 3) := by linarith
    have hQ : ε ^ 2 + 2 * ε ^ 3 ≤ 1 / 2 := by
      have e2 := pow_le_pow_left₀ hε0.le hεh 2
      have e3 := pow_le_pow_left₀ hε0.le hεh 3
      norm_num at e2 e3
      linarith
    have hPQ : 0 < P - ε ^ 2 - 2 * ε ^ 3 := by linarith
    linarith [mul_pos (sub_pos.mpr hlt) hPQ]
  · -- `ε > 1/2`: the bound with `J = 3`
    have hε1 : ε ≤ 1 := by
      have h : ε * B ≤ 1 * B := by linarith
      exact le_of_mul_le_mul_right h hB0
    have hbs : Sb + 2 * b 2 ≤ b 1 + 4 * T := by
      rcases (hb.nonneg 2).lt_or_eq with hs0 | hs0
      · have h := hb.sum_mul_le hs0 hbN
        rw [hSb, hT] at h
        have h2s : T ≤ 2 * b 2 := by
          have h' := mul_le_mul_of_nonneg_right hεh.le hT0
          linarith
        have hq : T ^ 2 / b 2 ≤ 3 * T - 2 * b 2 := by
          rw [div_le_iff₀ hs0]
          linarith [mul_nonneg (sub_nonneg.mpr hsT) (sub_nonneg.mpr h2s)]
        linarith
      · have hT00 : T = 0 := by
          by_contra hne
          have hTpos : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hne)
          linarith [mul_pos hε0 hTpos]
        have h := hb.sum_mul_of_two_eq_zero hs0.symm hbN
        rw [hSb] at h
        rw [← hs0, hT00]
        linarith
    have hlow3 := hlow 3
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3, hβε] at hlow3
    have hlow3' : 3 * (1 - B) - Sa ≤ ε * B * (3 + ε) := by
      have hid : ε * B * ((1 + ε) ^ 3 - 1 - 3 * ε) = ε ^ 2 * (ε * B * (3 + ε)) := by ring
      have h : ε ^ 2 * (3 * (1 - B) - Sa) ≤ ε ^ 2 * (ε * B * (3 + ε)) := by linarith
      exact le_of_mul_le_mul_left h (pow_pos hε0 2)
    have hquad : 7 - 3 * ε + ε ^ 2 ≤ 6 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hεh.le) (sub_nonpos.mpr hε1)]
    have hquadB := mul_le_mul_of_nonneg_left hquad hB0.le
    rw [hTε] at hbs
    linarith

end PosetSharedMiddle
