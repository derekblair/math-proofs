import MathProofs.PosetSharedMiddle.ACPP.Packed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The monotonicity lemma [BFT95, Lemma 2.3] and the bounds of ACPP v2, Appendix A

* `packPhi_anti`: [BFT95, Lemma 2.3] for `q ≤ 67/242`, the range ACPP v2 uses ("we invoke
  `67/242 < 1 - 1/√2 ≈ 0.293` to use this lemma"): for fixed `q`, the packed height is
  nonincreasing in `u`. BFT prove that the derivative in `u` is negative within each case
  ((2.11)–(2.14)) and use continuity across cases. We prove the same within each level by
  Bernoulli's inequality (`pow_succ_div_le`, `pow_mul_quad_div_le`), with the sign
  conditions of (2.11) and (2.13) (`one_le_mul_of_level_odd`,
  `evenSign_nonneg_of_level`), and cross levels by the intermediate value theorem and the
  agreement of adjacent levels at their common boundary (`packPhi_succ_of_eq`).
* `five_sub_le_packPhi_one`: ACPP v2, Claim A.1, second inequality, `H(q, 1) ≥ (5 - 11q)/2`.
* `packPhi_one_ge_of_eq`: ACPP v2, (A.7).
* `claimA2`: ACPP v2, Claim A.2.
* `two_lt_packPhi_one`: `H(B, 1) > 2` for `B < 3/22`, the computation in the proof of
  [BFT95, Lemma 6.1].
-/

namespace PosetSharedMiddle

/-! ### Small levels -/

theorem packLam_zero (u : ℝ) : packLam 0 u = 1 + 2 * u := by
  simpa using packLam_even 0 u

theorem packLam_one (u : ℝ) : packLam 1 u = 1 + 2 * u + 2 * u ^ 2 := by
  simpa using packLam_odd 0 u

theorem packLam_two (u : ℝ) : packLam 2 u = (1 + u) * (1 + 2 * u) := by
  simpa using packLam_even 1 u

theorem packPhi_zero (q u : ℝ) :
    packPhi 0 q u = 5 / 2 - q * (4 * u ^ 2 + 5 * u + 2) / (2 * u) := by
  simpa using packPhi_even 0 q u

theorem packPhi_one (q u : ℝ) : packPhi 1 q u = 3 - q * (1 + u) ^ 3 / u := by
  simpa using packPhi_odd 0 q u

/-! ### Numerical bounds -/

/-- `(1 + 1/n)^n ≤ e`. -/
theorem one_add_inv_pow_le_exp_one (n : ℕ) (hn : 0 < n) :
    (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / n) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn'.ne']

/-- If `q λ_l(u) ≥ 1`, `q ≤ 67/242` and `λ_l(τ) < 242/67`, then `u ≥ τ`. -/
theorem le_of_packLam_lt {l : ℕ} {q u τ : ℝ} (hq0 : 0 < q) (hq : q ≤ 67 / 242) (hu : 0 < u)
    (h : 1 ≤ q * packLam l u) (hτ : packLam l τ < 242 / 67) : τ ≤ u := by
  by_contra hlt
  have h1 := packLam_lt_of_lt l hu.le (not_le.mp hlt)
  have h2 : q * packLam l u < q * (242 / 67) := mul_lt_mul_of_pos_left (h1.trans hτ) hq0
  have h3 : q * (242 / 67) ≤ 67 / 242 * (242 / 67) := mul_le_mul_of_nonneg_right hq (by norm_num)
  norm_num at h3
  linarith

/-- [BFT95, (2.12)]: on level `2m + 1` (case (i), `k = m + 2`) with `q ≤ 67/242`, `k u ≥ 1`,
because `(1 + 1/k)^{k-1}(1 + 2/k) < 242/67`. -/
theorem one_le_mul_of_level_odd {m : ℕ} {q u : ℝ} (hq0 : 0 < q) (hq : q ≤ 67 / 242)
    (hu : 0 < u) (h : 1 ≤ q * packLam (2 * m + 1 + 1) u) : 1 ≤ ((m : ℝ) + 2) * u := by
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  suffices hτ : packLam (2 * m + 1 + 1) (1 / ((m : ℝ) + 2)) < 242 / 67 by
    have := le_of_packLam_lt hq0 hq hu h hτ
    rw [div_le_iff₀ hm2] at this
    linarith
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packLam_even]
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
  · norm_num
  · norm_num
  · set τ : ℝ := 1 / ((m : ℝ) + 2) with hτdef
    have hτ0 : 0 < τ := by positivity
    have hτ4 : τ ≤ 1 / 4 := by
      rw [hτdef, div_le_div_iff₀ hm2 (by norm_num)]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have he : (1 + τ) ^ (m + 2) ≤ Real.exp 1 := by
      have := one_add_inv_pow_le_exp_one (m + 2) (by omega)
      push_cast at this
      exact this
    have hA0 : 0 < (1 + τ) ^ (m + 1) := pow_pos (by linarith) _
    have hA : (1 + τ) ^ (m + 1) * (1 + τ) ≤ 2.7182818286 := by
      rw [← pow_succ]
      exact he.trans Real.exp_one_lt_d9.le
    nlinarith [mul_le_mul_of_nonneg_right hA hτ0.le, mul_nonneg hA0.le (sq_nonneg τ)]

/-- [BFT95, (2.13)–(2.14)]: on level `2m` (case (ii), `k = m + 1`) with `q ≤ 67/242`, the
polynomial `c(m, u) = 4(m+1)u³ + (5m+4)u² + 2(m-1)u - 2`, which has the sign of the
derivative in `u` of `(1+u)^m (4u² + 5u + 2)/u`, is nonnegative. -/
theorem evenSign_nonneg_of_level {m : ℕ} {q u : ℝ} (hq0 : 0 < q) (hq : q ≤ 67 / 242)
    (hu : 0 < u) (h : 1 ≤ q * packLam (2 * m + 1) u) :
    0 ≤ 4 * ((m : ℝ) + 1) * u ^ 3 + (5 * m + 4) * u ^ 2 + 2 * ((m : ℝ) - 1) * u - 2 := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | rfl | hm
  · have := le_of_packLam_lt hq0 hq hu h (τ := 71 / 100) (by rw [packLam_odd]; norm_num)
    push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u + 1) (by nlinarith : (0 : ℝ) ≤ 2 * u ^ 2 - 1)]
  · have := le_of_packLam_lt hq0 hq hu h (τ := 9 / 20) (by rw [packLam_odd]; norm_num)
    push_cast
    nlinarith [pow_le_pow_left₀ (by norm_num) this 2, pow_le_pow_left₀ (by norm_num) this 3]
  · have := le_of_packLam_lt hq0 hq hu h (τ := 1 / 3) (by rw [packLam_odd]; norm_num)
    push_cast
    nlinarith [pow_le_pow_left₀ (by norm_num) this 2, pow_le_pow_left₀ (by norm_num) this 3]
  · have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set w : ℝ := 1 / ((m : ℝ) + 1) with hwdef
    have hw0 : 0 < w := by positivity
    have hw4 : w ≤ 1 / 4 := by
      rw [hwdef, div_le_div_iff₀ hn (by norm_num)]
      linarith
    have hnw : ((m : ℝ) + 1) * w = 1 := by rw [hwdef]; field_simp
    have hτ : packLam (2 * m + 1) w < 242 / 67 := by
      rw [packLam_odd]
      have he : (1 + w) ^ (m + 1) ≤ Real.exp 1 := by
        have := one_add_inv_pow_le_exp_one (m + 1) (by omega)
        push_cast at this
        exact this
      have hA0 : 0 ≤ (1 + w) ^ m := pow_nonneg (by linarith) _
      have hA : (1 + w) ^ m * (1 + w) ≤ 2.7182818286 := by
        rw [← pow_succ]
        exact he.trans Real.exp_one_lt_d9.le
      have hq13 : 1 + 2 * w + 2 * w ^ 2 ≤ 13 / 10 * (1 + w) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 4 - w)
          (by linarith : (0 : ℝ) ≤ w + 3 / 5)]
      nlinarith [mul_le_mul_of_nonneg_left hq13 hA0]
    have huw := le_of_packLam_lt hq0 hq hu h hτ
    have hc : 4 * ((m : ℝ) + 1) * w ^ 3 + (5 * m + 4) * w ^ 2 + 2 * ((m : ℝ) - 1) * w - 2 =
        ((m : ℝ) + 4) * w ^ 2 := by
      linear_combination (4 * w ^ 2 + 4 * w + 2) * hnw
    have h2 : w ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hw0.le huw 2
    have h3 : w ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hw0.le huw 3
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 4 * ((m : ℝ) + 1)),
      mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 5 * (m : ℝ) + 4),
      mul_le_mul_of_nonneg_left huw (by linarith : (0 : ℝ) ≤ 2 * ((m : ℝ) - 1)),
      mul_pos (by linarith : (0 : ℝ) < (m : ℝ) + 4) (pow_pos hw0 2)]

/-! ### Monotonicity within a level -/

/-- Case (i) of [BFT95, Lemma 2.3], by Bernoulli's inequality instead of the derivative
(2.11): `u ↦ (1+u)^{k+1}/u` is nondecreasing from any `u` with `k u ≥ 1`. -/
theorem pow_succ_div_le {k : ℕ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hk : 1 ≤ (k : ℝ) * u) : (1 + u) ^ (k + 1) / u ≤ (1 + v) ^ (k + 1) / v := by
  have hv : 0 < v := hu.trans_le huv
  have h1u : 0 < 1 + u := by linarith
  set a := (v - u) / (1 + u) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) h1u.le
  have hB : 1 + ((k + 1 : ℕ) : ℝ) * a ≤ (1 + a) ^ (k + 1) := one_add_mul_le_pow (by linarith) _
  have h1a : (1 + u) * (1 + a) = 1 + v := by
    rw [ha]
    field_simp
    ring
  have hpow : (1 + v) ^ (k + 1) = (1 + u) ^ (k + 1) * (1 + a) ^ (k + 1) := by
    rw [← h1a, mul_pow]
  have hY : 0 < (1 + u) ^ (k + 1) := pow_pos h1u _
  have key : v ≤ (1 + a) ^ (k + 1) * u := by
    have h1 : v ≤ (1 + ((k + 1 : ℕ) : ℝ) * a) * u := by
      rw [← sub_nonneg]
      have e : (1 + ((k + 1 : ℕ) : ℝ) * a) * u - v = (v - u) * ((k : ℝ) * u - 1) / (1 + u) := by
        rw [ha]
        push_cast
        field_simp
        ring
      rw [e]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h1u.le
    exact h1.trans (mul_le_mul_of_nonneg_right hB hu.le)
  rw [hpow, div_le_div_iff₀ hu hv]
  calc (1 + u) ^ (k + 1) * v ≤ (1 + u) ^ (k + 1) * ((1 + a) ^ (k + 1) * u) :=
        mul_le_mul_of_nonneg_left key hY.le
    _ = (1 + u) ^ (k + 1) * (1 + a) ^ (k + 1) * u := by ring

/-- Case (ii) of [BFT95, Lemma 2.3], by Bernoulli's inequality instead of the derivative
(2.13): `u ↦ (1+u)^m (4u² + 5u + 2)/u` is nondecreasing from any `u` with `c(m, u) ≥ 0`. -/
theorem pow_mul_quad_div_le {m : ℕ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hc : 0 ≤ 4 * ((m : ℝ) + 1) * u ^ 3 + (5 * m + 4) * u ^ 2 + 2 * ((m : ℝ) - 1) * u - 2) :
    (1 + u) ^ m * (4 * u ^ 2 + 5 * u + 2) / u ≤ (1 + v) ^ m * (4 * v ^ 2 + 5 * v + 2) / v := by
  have hv : 0 < v := hu.trans_le huv
  have h1u : 0 < 1 + u := by linarith
  set a := (v - u) / (1 + u) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith) h1u.le
  have hB : 1 + (m : ℝ) * a ≤ (1 + a) ^ m := one_add_mul_le_pow (by linarith) _
  have h1a : (1 + u) * (1 + a) = 1 + v := by
    rw [ha]
    field_simp
    ring
  have hpow : (1 + v) ^ m = (1 + u) ^ m * (1 + a) ^ m := by rw [← h1a, mul_pow]
  have hY : 0 < (1 + u) ^ m := pow_pos h1u _
  have hGv : 0 < 4 * v ^ 2 + 5 * v + 2 := by positivity
  have key : (4 * u ^ 2 + 5 * u + 2) * v ≤ (1 + (m : ℝ) * a) * (4 * v ^ 2 + 5 * v + 2) * u := by
    rw [← sub_nonneg]
    have e : (1 + (m : ℝ) * a) * (4 * v ^ 2 + 5 * v + 2) * u - (4 * u ^ 2 + 5 * u + 2) * v =
        (v - u) * (4 * u * v * (1 + u) - 2 * (1 + u) + m * u * (4 * v ^ 2 + 5 * v + 2)) /
          (1 + u) := by
      rw [ha]
      field_simp
      ring
    rw [e]
    have hvu : 0 ≤ v - u := by linarith
    have h1 : 0 ≤ u * (1 + u) * (v - u) := mul_nonneg (mul_nonneg hu.le h1u.le) hvu
    have h2 : 0 ≤ (m : ℝ) * u * (4 * (v + u) + 5) * (v - u) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hu.le) (by linarith)) hvu
    apply div_nonneg (mul_nonneg hvu (by nlinarith)) h1u.le
  rw [hpow, div_le_div_iff₀ hu hv]
  calc (1 + u) ^ m * (4 * u ^ 2 + 5 * u + 2) * v =
        (1 + u) ^ m * ((4 * u ^ 2 + 5 * u + 2) * v) := by ring
    _ ≤ (1 + u) ^ m * ((1 + (m : ℝ) * a) * (4 * v ^ 2 + 5 * v + 2) * u) :=
        mul_le_mul_of_nonneg_left key hY.le
    _ ≤ (1 + u) ^ m * ((1 + a) ^ m * (4 * v ^ 2 + 5 * v + 2) * u) := by
        apply mul_le_mul_of_nonneg_left _ hY.le
        apply mul_le_mul_of_nonneg_right _ hu.le
        exact mul_le_mul_of_nonneg_right hB hGv.le
    _ = (1 + u) ^ m * (1 + a) ^ m * (4 * v ^ 2 + 5 * v + 2) * u := by ring

/-- Within a level, the packed height is nonincreasing in `u` (`q ≤ 67/242`). Only the upper
level condition at the smaller point is needed. -/
theorem packPhi_le_of_level {l : ℕ} {q u v : ℝ} (hq0 : 0 < q) (hq : q ≤ 67 / 242)
    (hu : 0 < u) (huv : u ≤ v) (h : 1 ≤ q * packLam (l + 1) u) :
    packPhi l q v ≤ packPhi l q u := by
  have hv : 0 < v := hu.trans_le huv
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' l
  · rw [packPhi_even, packPhi_even]
    have h1 := pow_mul_quad_div_le hu huv (evenSign_nonneg_of_level hq0 hq hu h)
    have e : ∀ s : ℝ, q * ((1 + s) ^ m * (4 * s ^ 2 + 5 * s + 2)) / (2 * s) =
        q / 2 * ((1 + s) ^ m * (4 * s ^ 2 + 5 * s + 2) / s) := fun s => by ring
    rw [e u, e v]
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ q / 2)
    linarith
  · rw [packPhi_odd, packPhi_odd]
    have hk := one_le_mul_of_level_odd hq0 hq hu h
    have h1 := pow_succ_div_le (k := m + 2) hu huv (by push_cast; linarith)
    rw [show m + 2 + 1 = m + 3 by ring] at h1
    rw [mul_div_assoc, mul_div_assoc]
    have := mul_le_mul_of_nonneg_left h1 hq0.le
    linarith

/-! ### Monotonicity across levels: [BFT95, Lemma 2.3] -/

/-- Moving from level `l` at `u` to a level `l' ≥ l` at `v ≥ u` can only happen on a common
boundary (`u = v`, `l' ∈ {l, l + 1}`). -/
theorem packPhi_anti_of_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 67 / 242) {l l' : ℕ} {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hl : PackLevel l q u) (hl' : PackLevel l' q v)
    (hll : l ≤ l') : packPhi l' q v ≤ packPhi l q u := by
  rcases hll.lt_or_eq with hlt | rfl
  · have hv : 0 < v := hu.trans_le huv
    have h1 : q * packLam (l + 1) v ≤ q * packLam l' v :=
      mul_le_mul_of_nonneg_left (packLam_le_of_le hv hlt) hq0.le
    have huv' : u = v := by
      by_contra hne
      have := mul_lt_mul_of_pos_left
        (packLam_lt_of_lt (l + 1) hu.le (lt_of_le_of_ne huv hne)) hq0
      linarith [hl.2, hl'.1]
    subst huv'
    have hl'' : l' = l + 1 := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (packLam_strictMono hu (show l + 1 < l' by omega)) hq0
      linarith [hl.2, hl'.1]
    subst hl''
    exact (packPhi_succ_of_eq hu (le_antisymm hl'.1 hl.2)).le
  · exact packPhi_le_of_level hq0 hq hu huv hl.2

/-- **[BFT95, Lemma 2.3]**, for `0 < q ≤ 67/242`: for fixed `q`, the packed height is
nonincreasing in `u`. ACPP v2 applies it in this range (Claim A.1 and (A.7)). -/
theorem packPhi_anti {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 67 / 242) :
    ∀ (l : ℕ) {l' : ℕ} {u v : ℝ}, 0 < u → u ≤ v → PackLevel l q u → PackLevel l' q v →
      packPhi l' q v ≤ packPhi l q u := by
  intro l
  induction l with
  | zero =>
    intro l' u v hu huv hl hl'
    exact packPhi_anti_of_le hq0 hq hu huv hl hl' (Nat.zero_le _)
  | succ l ih =>
    intro l' u v hu huv hl hl'
    rcases le_or_gt (l + 1) l' with hle | hlt
    · exact packPhi_anti_of_le hq0 hq hu huv hl hl' hle
    · have hv : 0 < v := hu.trans_le huv
      have hfv : 1 ≤ q * packLam (l + 1) v :=
        hl'.2.trans (mul_le_mul_of_nonneg_left (packLam_le_of_le hv (by omega)) hq0.le)
      obtain ⟨w, ⟨huw, hwv⟩, hw⟩ := exists_packLam_eq_one huv hl.1 hfv
      have hw0 : 0 < w := hu.trans_le huw
      have hlw : PackLevel l q w := by
        refine ⟨?_, hw.ge⟩
        have := mul_le_mul_of_nonneg_left (packLam_lt_succ hw0 l).le hq0.le
        linarith
      calc packPhi l' q v ≤ packPhi l q w := ih hw0 hwv hlw hl'
        _ = packPhi (l + 1) q w := (packPhi_succ_of_eq hw0 hw).symm
        _ ≤ packPhi (l + 1) q u := packPhi_le_of_level hq0 hq hu huw hl.2

/-! ### The packed height at `u = 1` -/

theorem packLam_even_one (m : ℕ) : packLam (2 * m) 1 = 3 * 2 ^ m := by
  rw [packLam_even]
  ring

theorem packLam_odd_one (m : ℕ) : packLam (2 * m + 1) 1 = 5 * 2 ^ m := by
  rw [packLam_odd]
  ring

theorem packLam_odd_succ_one (m : ℕ) : packLam (2 * m + 1 + 1) 1 = 6 * 2 ^ m := by
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, packLam_even]
  ring

theorem packPhi_even_one (m : ℕ) (q : ℝ) :
    packPhi (2 * m) q 1 = m + 5 / 2 - 11 / 2 * (q * 2 ^ m) := by
  rw [packPhi_even]
  ring

theorem packPhi_odd_one (m : ℕ) (q : ℝ) :
    packPhi (2 * m + 1) q 1 = m + 3 - 8 * (q * 2 ^ m) := by
  rw [packPhi_odd]
  ring

/-- **ACPP v2, Claim A.1**, second inequality: `H(q, 1) ≥ (5 - 11q)/2`, with equality on
level `0` (ACPP (A.4)). -/
theorem five_sub_le_packPhi_one {l : ℕ} {q : ℝ} (hq0 : 0 < q) (hl : PackLevel l q 1) :
    (5 - 11 * q) / 2 ≤ packPhi l q 1 := by
  obtain ⟨h1, h2⟩ := hl
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' l
  · rw [packLam_even_one] at h1
    rw [packLam_odd_one] at h2
    rw [packPhi_even_one]
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
    · norm_num
      linarith
    · norm_num at h1 ⊢
      linarith
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  · rw [packLam_odd_one] at h1
    rw [packLam_odd_succ_one] at h2
    rw [packPhi_odd_one]
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
    · norm_num at h1 ⊢
      linarith
    · norm_num at h1 ⊢
      linarith
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith

/-- The computation in the proof of [BFT95, Lemma 6.1]: `H(B, 1) > 2` for `B < 3/22`. -/
theorem two_lt_packPhi_one {l : ℕ} {q : ℝ} (hq0 : 0 < q) (hq : q < 3 / 22)
    (hl : PackLevel l q 1) : 2 < packPhi l q 1 := by
  obtain ⟨h1, h2⟩ := hl
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' l
  · rw [packLam_even_one] at h1
    rw [packLam_odd_one] at h2
    rw [packPhi_even_one]
    rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
    · norm_num at h2
      linarith
    · norm_num
      linarith
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  · rw [packLam_odd_one] at h1
    rw [packLam_odd_succ_one] at h2
    rw [packPhi_odd_one]
    rcases (show m = 0 ∨ 1 ≤ m by omega) with rfl | hm
    · norm_num at h2
      linarith
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith

/-- **ACPP v2, Claim A.1**: `H(q, u) ≥ H(q, 1) ≥ (5 - 11q)/2` for `q ∈ (0, 67/242]` and
`u ∈ (0, 1]`. The first inequality is the monotonicity lemma (`packPhi_anti`). -/
theorem claimA1 {l : ℕ} {q u : ℝ} (hq0 : 0 < q) (hq : q ≤ 67 / 242) (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hl : PackLevel l q u) : (5 - 11 * q) / 2 ≤ packPhi l q u := by
  obtain ⟨l₁, hl₁⟩ := exists_packLevel hq0 one_pos (by rw [packLam_zero]; linarith)
  exact (five_sub_le_packPhi_one hq0 hl₁).trans (packPhi_anti hq0 hq l hu0 hu1 hl hl₁)

/-! ### ACPP v2, (A.7) and Claim A.2 -/

/-- **ACPP v2, (A.7)**: if `p (1+v)(1+2v) = 1` with `1/2 ≤ v ≤ 1`, then
`H(p, v) - (5 - 11p)/2 = (-3v² + 6v - 2)/(2v(1+v)(1+2v)) ≥ 1/12`, where `H(p, v)` is given by
case (i) with `k = 2` (level `1`). -/
theorem packPhi_one_ge_of_eq {p v : ℝ} (hp : 0 < p) (hv1 : 1 / 2 ≤ v) (hv2 : v ≤ 1)
    (h : p * packLam 2 v = 1) : (5 - 11 * p) / 2 + 1 / 12 ≤ packPhi 1 p v := by
  rw [packLam_two] at h
  rw [packPhi_one]
  have hv : 0 < v := by linarith
  have key : p * (1 + v) ^ 3 ≤ (5 / 12 + 11 * p / 2) * v := by
    have e : p * (1 + v) ^ 3 - (5 / 12 + 11 * p / 2) * v =
        p / 12 * ((2 * v - 1) * (v - 1) * (v + 12)) +
          5 * v / 12 * (p * ((1 + v) * (1 + 2 * v)) - 1) := by ring
    have h1 : p / 12 * ((2 * v - 1) * (v - 1) * (v + 12)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have : (2 * v - 1) * (v + 12) * (v - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    rw [h, sub_self, mul_zero, add_zero] at e
    linarith
  have : p * (1 + v) ^ 3 / v ≤ 5 / 12 + 11 * p / 2 := by
    rw [div_le_iff₀ hv]
    exact key
  linarith

/-- The level-`0` part of ACPP v2, Claim A.2: if `1/p ≤ 1 + 2t + 2t²` (case (ii), `k = 1`)
and `p ≤ 67/242`, then `t > 2/3` and `H(p, t) - (5 - 11p)/2 = p(1-t)(2 - 1/t)`, so
`H(p, t) - (5 - 11p)/2 ≥ p(1-t)/2`, strictly if `t < 1`. -/
theorem claimA2_level0 {p t : ℝ} (hp0 : 0 < p) (hp : p ≤ 67 / 242) (ht0 : 0 < t)
    (ht1 : t ≤ 1) (h : 1 ≤ p * packLam 1 t) :
    (5 - 11 * p) / 2 + p * (1 - t) / 2 ≤ packPhi 0 p t ∧
      (t < 1 → (5 - 11 * p) / 2 + p * (1 - t) / 2 < packPhi 0 p t) := by
  have ht23 : 7 / 10 ≤ t :=
    le_of_packLam_lt hp0 hp ht0 h (by rw [packLam_one]; norm_num)
  rw [packPhi_zero]
  have e : (5 - 11 * p) / 2 + p * (1 - t) / 2 - (5 / 2 - p * (4 * t ^ 2 + 5 * t + 2) / (2 * t)) =
      -(p * ((3 * t - 2) * (1 - t)) / (2 * t)) := by
    field_simp
    ring
  constructor
  · have : 0 ≤ p * ((3 * t - 2) * (1 - t)) / (2 * t) :=
      div_nonneg (mul_nonneg hp0.le (mul_nonneg (by linarith) (by linarith))) (by linarith)
    linarith
  · intro ht
    have : 0 < p * ((3 * t - 2) * (1 - t)) / (2 * t) :=
      div_pos (mul_pos hp0 (mul_pos (by linarith) (by linarith))) (by linarith)
    linarith

/-- **ACPP v2, Claim A.2**: if `t > v_p`, i.e. `p (1+t)(1+2t) > 1`, and `p ≤ 67/242`, then
`H(p, t) - H(p, 1) ≥ p(1-t)/2`, strictly if `t < 1`. Here `H(p, 1) = (5 - 11p)/2` is
written out (ACPP (A.6)). -/
theorem claimA2 {l : ℕ} {p t : ℝ} (hp0 : 0 < p) (hp : p ≤ 67 / 242) (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hgt : 1 < p * packLam 2 t) (hl : PackLevel l p t) :
    (5 - 11 * p) / 2 + p * (1 - t) / 2 ≤ packPhi l p t ∧
      (t < 1 → (5 - 11 * p) / 2 + p * (1 - t) / 2 < packPhi l p t) := by
  have hl1 : l ≤ 1 := by
    by_contra hl2
    have := mul_le_mul_of_nonneg_left (packLam_le_of_le ht0 (show 2 ≤ l by omega)) hp0.le
    linarith [hl.1]
  have ht35 : 3 / 5 ≤ t :=
    le_of_packLam_lt hp0 hp ht0 hgt.le (by rw [packLam_two]; norm_num)
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
  · exact claimA2_level0 hp0 hp ht0 ht1 hl.2
  · by_cases hb : 1 ≤ p * packLam 1 t
    · rw [packPhi_succ_of_eq ht0 (le_antisymm hl.1 hb)]
      exact claimA2_level0 hp0 hp ht0 ht1 hb
    · have hb' : p * (1 + 2 * t + 2 * t ^ 2) < 1 := by
        rw [packLam_one] at hb
        linarith
      -- `p g(t) < 1`, with `t g(t) = 2 - 4t + 5t² + 2t³`.
      have key : p * (2 - 4 * t + 5 * t ^ 2 + 2 * t ^ 3) < t := by
        rcases le_or_gt (2 / 3) t with ht23 | ht23
        · have hg : 2 - 4 * t + 5 * t ^ 2 + 2 * t ^ 3 ≤ t * (1 + 2 * t + 2 * t ^ 2) := by
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * t - 2)
              (by linarith : (0 : ℝ) ≤ 1 - t)]
          calc p * (2 - 4 * t + 5 * t ^ 2 + 2 * t ^ 3) ≤ p * (t * (1 + 2 * t + 2 * t ^ 2)) :=
                mul_le_mul_of_nonneg_left hg hp0.le
            _ = t * (p * (1 + 2 * t + 2 * t ^ 2)) := by ring
            _ < t * 1 := mul_lt_mul_of_pos_left hb' ht0
            _ = t := mul_one t
        · have hg : 2 - 4 * t + 5 * t ^ 2 + 2 * t ^ 3 < 32 / 9 * t := by
            have h1 : t * t < 2 / 3 * t := mul_lt_mul_of_pos_right ht23 ht0
            have h2 : t * t * t < 4 / 9 * t := by nlinarith
            nlinarith
          have hg0 : 0 < 2 - 4 * t + 5 * t ^ 2 + 2 * t ^ 3 := by nlinarith
          calc p * (2 - 4 * t + 5 * t ^ 2 + 2 * t ^ 3)
                ≤ 67 / 242 * (2 - 4 * t + 5 * t ^ 2 + 2 * t ^ 3) :=
                mul_le_mul_of_nonneg_right hp hg0.le
            _ < 67 / 242 * (32 / 9 * t) := mul_lt_mul_of_pos_left hg (by norm_num)
            _ ≤ t := by nlinarith
      have hlt : (5 - 11 * p) / 2 + p * (1 - t) / 2 < packPhi 1 p t := by
        rw [packPhi_one]
        have : p * (1 + t) ^ 3 / t < 3 - ((5 - 11 * p) / 2 + p * (1 - t) / 2) := by
          rw [div_lt_iff₀ ht0]
          nlinarith [key]
        linarith
      exact ⟨hlt.le, fun _ => hlt⟩

/-- ACPP v2, proof of Lemma 2.3, the case `t ≤ v_q`, i.e. `q (1+t)(1+2t) ≤ 1`: with `v = v_q`,
`H(q, t) ≥ H(q, v) ≥ (5 - 11q)/2 + 1/12`, by the monotonicity lemma and (A.7). Here
`q ≥ 1/6` gives `t ≤ v_q ≤ 1`, and `q ≤ 67/242` gives `v_q ≥ 1/2`. -/
theorem packPhi_ge_of_le_vq {l : ℕ} {q t : ℝ} (hq1 : 1 / 6 ≤ q) (hq : q ≤ 67 / 242)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hl : PackLevel l q t) (hle : q * packLam 2 t ≤ 1) :
    (5 - 11 * q) / 2 + 1 / 12 ≤ packPhi l q t := by
  have hq0 : 0 < q := by linarith
  obtain ⟨v, ⟨htv, hv1⟩, hv⟩ :=
    exists_packLam_eq_one ht1 hle (by rw [packLam_two]; linarith)
  have hv0 : 0 < v := ht0.trans_le htv
  have hv12 : 1 / 2 ≤ v :=
    le_of_packLam_lt hq0 hq hv0 hv.ge (by rw [packLam_two]; norm_num)
  have hl1 : PackLevel 1 q v := by
    refine ⟨?_, hv.ge⟩
    have := mul_le_mul_of_nonneg_left (packLam_lt_succ hv0 1).le hq0.le
    rw [show (1 : ℕ) + 1 = 2 from rfl] at this
    linarith
  exact (packPhi_one_ge_of_eq hq0 hv12 hv1 hv).trans (packPhi_anti hq0 hq l ht0 htv hl hl1)

end PosetSharedMiddle
