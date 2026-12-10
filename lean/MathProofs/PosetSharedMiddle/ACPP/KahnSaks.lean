import MathProofs.PosetSharedMiddle.ACPP.AlexandrovFenchel
import MathProofs.PosetSharedMiddle.ACPP.SliceVolume
import MathProofs.PosetSharedMiddle.ACPP.Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# The Kahn–Saks inequality from the Alexandrov–Fenchel inequality

`ksLogConcave_of_alexandrovFenchel`: `AlexandrovFenchelTwoBodies → KSLogConcave`. This is the
proof of Kahn and Saks [KS84, Thm 2.5], as [vHYZ, §3.1] recalls it: for incomparable `x`, `y`
of a poset `P` with `n` elements, `K = {t ∈ O_P : t_y - t_x = 0}`, `L = {t ∈ O_P :
t_y - t_x = 1}`,
"`V_{n−1}((1 − λ)K + λL) = ∑_{k=1}^n C(n−1, k−1) (1 − λ)^{n−k} λ^{k−1} V(K[n − k], L[k − 1])`",
"**Lemma 3.2** (Kahn-Saks). `N_k = (n − 1)! V(K[n − k], L[k − 1])`", and the Kahn–Saks
inequality "follows immediately from the Alexandrov-Fenchel inequality". Here:

* `K` and `L` are convex bodies in `ℝ^{P ∖ {y}}` (`OrderSlice.lean`), and
  `(1 - c) K + c L` is the slice `t_y - t_x = c` (`orderSlice_minkowski`);
* its volume is `e(P) ∑_{k ≥ 1} c^{k-1}/(k-1)! · (1-c)^{n-k}/(n-k)! · a_k`
  (`volume_orderSlice`, `SliceVolume.lean`), with `a_k = N_k / e(P)` (`pairSeq`);
* Bernstein coefficients are unique (`bernstein_coeff_eq`), so the mixed volumes of
  `AlexandrovFenchelTwoBodies` are `V_{k-1} = e(P) a_k / (n - 1)!`, and
  `V_{k-1} V_{k+1} ≤ V_k²` is `a_k a_{k+2} ≤ a_{k+1}²` (`pairSeq_mul_le_sq`).

[KS84] J. Kahn, M. Saks, *Balancing poset extensions*, Order 1 (1984), 113–126; Theorem 2.5
is the Kahn–Saks inequality, as [vHYZ, §1.1] cites it. [KS84] itself was not consulted.
[vHYZ] R. van Handel, A. Yan, X. Zeng, *The extremals of the Kahn–Saks inequality*,
arXiv:2309.13434v2, §3.1.
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset

/-- **Bernstein coefficients are unique**: if
`∑_{j ≤ m} C(m, j) (1 - c)^{m-j} c^j V_j = ∑_{j ≤ m} C(m, j) (1 - c)^{m-j} c^j W_j` for all
`0 < c < 1`, then `V_j = W_j` for `j ≤ m`. (Divide by `(1 - c)^m`: the polynomial
`∑ C(m, j) (V_j - W_j) μ^j` vanishes at every `μ = c / (1 - c) > 0`.) -/
theorem bernstein_coeff_eq {m : ℕ} {V W : ℕ → ℝ}
    (h : ∀ c ∈ Ioo (0 : ℝ) 1,
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j * V j =
        ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j * W j) :
    ∀ j ≤ m, V j = W j := by
  let p : Polynomial ℝ :=
    ∑ j ∈ range (m + 1), Polynomial.C ((m.choose j : ℝ) * (V j - W j)) * Polynomial.X ^ j
  have hroot : ∀ μ : ℝ, 0 < μ → p.IsRoot μ := by
    intro μ hμ
    have h1μ : 0 < 1 + μ := by linarith
    have hc : μ / (1 + μ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hμ h1μ, (div_lt_one h1μ).mpr (by linarith)⟩
    have hsub : 1 - μ / (1 + μ) = 1 / (1 + μ) := by
      field_simp
      ring
    have key : ∀ j ∈ range (m + 1), (m.choose j : ℝ) * (V j - W j) * μ ^ j =
        (1 + μ) ^ m * ((m.choose j : ℝ) * (1 - μ / (1 + μ)) ^ (m - j) * (μ / (1 + μ)) ^ j * V j -
          (m.choose j : ℝ) * (1 - μ / (1 + μ)) ^ (m - j) * (μ / (1 + μ)) ^ j * W j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (1 + μ) ^ m = (1 + μ) ^ (m - j) * (1 + μ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjm]
      rw [hsub, hpow, div_pow, div_pow, one_pow]
      field_simp
    simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_sub_distrib, h _ hc, sub_self,
      mul_zero]
  have hp : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioi_infinite (0 : ℝ)).mono fun μ hμ => hroot μ hμ)
  intro j hj
  have hcoeff : p.coeff j = (m.choose j : ℝ) * (V j - W j) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_of_le hj]
  rw [hp, Polynomial.coeff_zero] at hcoeff
  have hch : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have := (mul_eq_zero.mp hcoeff.symm).resolve_left hch
  linarith

variable {β : Type*} [PartialOrder β] [Fintype β]

/-- The coefficients of the slice volume in the Bernstein basis: for `n = m + 1`,
`e(P) ∑_{1 ≤ k < n} c^{k-1}/(k-1)! · (1-c)^{n-k}/(n-k)! · a_k =
∑_{j ≤ m} C(m, j) (1 - c)^{m-j} c^j · e(P) a_{j+1} / m!`. -/
theorem slice_sum_eq_bernstein (x y : β) {m : ℕ} (hm : Fintype.card β = m + 1) (c : ℝ) :
    (Nat.card (LinExt β) : ℝ) *
        ∑ k ∈ Ico 1 (Fintype.card β), sliceCoeff (Fintype.card β) k c * pairSeq x y k =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j *
        ((Nat.card (LinExt β) : ℝ) * pairSeq x y (j + 1) / m.factorial) := by
  rw [Finset.sum_range_succ, pairSeq_eq_zero x y (by omega : Fintype.card β ≤ m + 1), mul_zero,
    zero_div, mul_zero, add_zero, Finset.sum_Ico_eq_sum_range, hm, Nat.add_sub_cancel,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := (Finset.mem_range.mp hj).le
  rw [add_comm 1 j, Nat.cast_choose ℝ hjm]
  unfold sliceCoeff
  rw [Nat.add_sub_cancel, show m + 1 - (j + 1) = m - j by omega]
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h2 : ((m - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (m - j)).ne'
  have h3 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  field_simp

/-- **The Kahn–Saks inequality from the Alexandrov–Fenchel inequality**: for incomparable
`x`, `y` and `i ≥ 1`, `a_i a_{i+2} ≤ a_{i+1}²` with `a_i = P[f(y) - f(x) = i]`. -/
theorem pairSeq_mul_le_sq (hAF : AlexandrovFenchelTwoBodies) {x y : β} (hxy : Incomp x y)
    {i : ℕ} (hi : 1 ≤ i) : pairSeq x y i * pairSeq x y (i + 2) ≤ pairSeq x y (i + 1) ^ 2 := by
  classical
  by_cases hin : Fintype.card β ≤ i + 2
  · rw [pairSeq_eq_zero x y hin, mul_zero]
    exact sq_nonneg _
  have hin' : i + 2 < Fintype.card β := not_le.mp hin
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card β = m + 1 := ⟨Fintype.card β - 1, by omega⟩
  have hne := hxy.ne
  have hK : IsConvexBody (orderSlice hne 0) :=
    ⟨⟨0, zero_mem_orderSlice_zero hne⟩, isCompact_orderSlice hne 0, convex_orderSlice hne 0⟩
  have hL : IsConvexBody (orderSlice hne 1) :=
    ⟨⟨upperIndicator y, upperIndicator_mem_orderSlice_one hne hxy.2⟩,
      isCompact_orderSlice hne 1, convex_orderSlice hne 1⟩
  have hcard : Fintype.card {z // z ≠ y} = m := by rw [card_ne, hm, Nat.add_sub_cancel]
  obtain ⟨V, hV, hLC⟩ := hAF.of_fintype (by omega) hK hL
  rw [hcard] at hV hLC
  set e : ℝ := (Nat.card (LinExt β) : ℝ) with he_def
  have he : 0 < e := card_linExt_pos_real
  have hVW : ∀ j ≤ m, V j = e * pairSeq x y (j + 1) / m.factorial := by
    apply bernstein_coeff_eq
    intro c hc
    have h1 := hV (1 - c) c (by linarith [hc.2]) hc.1
    rw [orderSlice_minkowski hne hc.1 hc.2, volume_orderSlice hne hc.1 hc.2,
      slice_sum_eq_bernstein x y hm c] at h1
    have hpos : 0 < ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j *
        (e * pairSeq x y (j + 1) / m.factorial) := by
      have h1c : 0 < 1 - c := by linarith [hc.2]
      have hterm : ∀ j ∈ range (m + 1), 0 ≤ (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j *
          (e * pairSeq x y (j + 1) / m.factorial) := fun j _ => by
        have := pairSeq_nonneg x y (j + 1)
        have := hc.1
        positivity
      calc (0 : ℝ) < (m.choose 0 : ℝ) * (1 - c) ^ (m - 0) * c ^ 0 *
            (e * pairSeq x y (0 + 1) / m.factorial) := by
            have := pairSeq_one_pos hxy
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
              Nat.sub_zero, zero_add]
            positivity
        _ ≤ _ := Finset.single_le_sum hterm (Finset.mem_range.mpr (Nat.succ_pos m))
    have hqpos : 0 < ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (1 - c) ^ (m - j) * c ^ j * V j :=
      ENNReal.ofReal_pos.mp (h1 ▸ ENNReal.ofReal_pos.mpr hpos)
    exact ((ENNReal.ofReal_eq_ofReal_iff hpos.le hqpos.le).mp h1).symm
  have him : i + 1 ≤ m := by omega
  have hLCi := hLC i hi him
  rw [hVW (i - 1) (by omega), hVW (i + 1) him, hVW i (by omega), Nat.sub_add_cancel hi] at hLCi
  have hk : 0 < e / m.factorial := div_pos he (by exact_mod_cast Nat.factorial_pos m)
  have hsq : (e / m.factorial) ^ 2 * (pairSeq x y i * pairSeq x y (i + 2)) ≤
      (e / m.factorial) ^ 2 * pairSeq x y (i + 1) ^ 2 := by
    calc (e / m.factorial) ^ 2 * (pairSeq x y i * pairSeq x y (i + 2))
        = e * pairSeq x y i / m.factorial * (e * pairSeq x y (i + 1 + 1) / m.factorial) := by
          ring
      _ ≤ (e * pairSeq x y (i + 1) / m.factorial) ^ 2 := hLCi
      _ = (e / m.factorial) ^ 2 * pairSeq x y (i + 1) ^ 2 := by ring
  exact le_of_mul_le_mul_left hsq (by positivity)

/-- **The Kahn–Saks inequality** ([KS84, Thm 2.5]; `KSLogConcave`, [FT93, Thm 2.4]) from the
Alexandrov–Fenchel inequality for two convex bodies. -/
theorem ksLogConcave_of_alexandrovFenchel (hAF : AlexandrovFenchelTwoBodies) : KSLogConcave :=
  fun _ _ _ _ _ hxy _ hi => ⟨pairSeq_mul_le_sq hAF hxy hi, pairSeq_mul_le_sq hAF hxy.symm hi⟩

end PosetSharedMiddle
