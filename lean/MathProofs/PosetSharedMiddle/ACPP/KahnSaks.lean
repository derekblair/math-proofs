import MathProofs.PosetSharedMiddle.ACPP.SlicePolytope
import MathProofs.PosetSharedMiddle.ACPP.Defs

/-!
# The Kahn–Saks inequality from the Alexandrov–Fenchel inequality

`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`:
`AlexandrovFenchelStronglyIsomorphic → KSLogConcave`, and so
`ksLogConcave_of_alexandrovFenchel`: `AlexandrovFenchelTwoBodies → KSLogConcave`. This is the
proof of Kahn and Saks [KS84, Thm 2.5], as [vHYZ, §3.1] recalls it: for incomparable `x`, `y`
of a poset `P` with `n` elements, `K = {t ∈ O_P : t_y - t_x = 0}`, `L = {t ∈ O_P :
t_y - t_x = 1}`,
"`V_{n−1}((1 − λ)K + λL) = ∑_{k=1}^n C(n−1, k−1) (1 − λ)^{n−k} λ^{k−1} V(K[n − k], L[k − 1])`",
"**Lemma 3.2** (Kahn-Saks). `N_k = (n − 1)! V(K[n − k], L[k − 1])`", and the Kahn–Saks
inequality "follows immediately from the Alexandrov-Fenchel inequality". Here, with
`m = n - 1`:

* `K` and `L` are convex bodies in `ℝ^{P ∖ {y}}` (`OrderSlice.lean`), and
  `S_c = (1 - c) K + c L` is the slice `t_y - t_x = c` for `0 < c < 1` (`orderSlice_minkowski`);
* its volume is `e(P) ∑_{k ≥ 1} c^{k-1}/(k-1)! · (1-c)^{n-k}/(n-k)! · a_k`
  (`volume_orderSlice`, `SliceVolume.lean`), with `a_k = N_k / e(P)` (`pairSeq`), that is
  `∑_{j ≤ m} C(m, j) (1 - c)^{m-j} c^j W_j` with `W_j = e(P) a_{j+1} / m!`
  (`slice_sum_eq_bernstein`);
* `L` lies in the hyperplane `t_x = 0`, so it has empty interior, and the inequality is applied
  to `S_ε` and `S_{1-ε}` for `0 < ε < 1` instead: they are strongly isomorphic polytopes with
  nonempty interior (`SlicePolytope.lean`), and `a S_ε + b S_{1-ε}` is `(a + b) S_c` for some
  `c`, so their volume polynomial has the coefficients `subdivCoeff m W ε`
  (`volume_smul_orderSlice_add_smul`, `Subdivision.lean`);
* these tend to `W` as `ε → 0`, so `W_{k-1} W_{k+1} ≤ W_k²` (`mul_le_sq_of_subdivCoeff`),
  which is `a_k a_{k+2} ≤ a_{k+1}²` (`pairSeq_mul_le_sq`).

[KS84] J. Kahn, M. Saks, *Balancing poset extensions*, Order 1 (1984), 113–126; Theorem 2.5
is the Kahn–Saks inequality, as [vHYZ, §1.1] cites it. [KS84] itself was not consulted.
[vHYZ] R. van Handel, A. Yan, X. Zeng, *The extremals of the Kahn–Saks inequality*,
arXiv:2309.13434v2, §3.1.
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset
open scoped Pointwise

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

/-- **The volume polynomial of `S_ε` and `S_{1-ε}`**: for `0 < ε < 1` and `a, b > 0`,
`vol(a S_ε + b S_{1-ε}) = ∑_{i ≤ m} C(m, i) a^{m-i} b^i V_i` with `V = subdivCoeff m W ε` and
`W_j = e(P) a_{j+1} / m!`. -/
theorem volume_smul_orderSlice_add_smul [DecidableEq β] {x y : β} (hxy : x ≠ y) {m : ℕ}
    (hm : Fintype.card β = m + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    volume (a • orderSlice hxy ε + b • orderSlice hxy (1 - ε)) =
      ENNReal.ofReal (∑ i ∈ range (m + 1), (m.choose i : ℝ) * a ^ (m - i) * b ^ i *
        subdivCoeff m (fun j => (Nat.card (LinExt β) : ℝ) * pairSeq x y (j + 1) / m.factorial)
          ε i) := by
  have h1ε0 : 0 < 1 - ε := by linarith
  have h1ε1 : 1 - ε < 1 := by linarith
  obtain ⟨hc0, hc1⟩ := weightedMean_mem_Ioo hε0 hε1 h1ε0 h1ε1 ha hb
  have hab : 0 < a + b := add_pos ha hb
  have hab' : a + b ≠ 0 := hab.ne'
  have hdim : Module.finrank ℝ ({z // z ≠ y} → ℝ) = m := by
    rw [Module.finrank_fintype_fun_eq_card, card_ne, hm, Nat.add_sub_cancel]
  rw [smul_orderSlice_add_smul hxy hε0 hε1 h1ε0 h1ε1 ha hb,
    Measure.addHaar_smul_of_nonneg volume hab.le, hdim, volume_orderSlice hxy hc0 hc1,
    slice_sum_eq_bernstein x y hm, ← ENNReal.ofReal_mul (pow_nonneg hab.le m),
    sum_subdivCoeff m _ ε ha.ne' b]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  set c := (a * ε + b * (1 - ε)) / (a + b) with hc
  have hA : (1 - ε) * a + ε * b = (a + b) * (1 - c) := by
    rw [hc]
    field_simp
    ring
  have hB : ε * a + (1 - ε) * b = (a + b) * c := by
    rw [hc]
    field_simp
  have hpow : (a + b) ^ m = (a + b) ^ (m - j) * (a + b) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  rw [hA, hB, mul_pow, mul_pow, hpow]
  ring

/-- **The Kahn–Saks inequality from the Alexandrov–Fenchel inequality**: for incomparable
`x`, `y` and `i ≥ 1`, `a_i a_{i+2} ≤ a_{i+1}²` with `a_i = P[f(y) - f(x) = i]`. -/
theorem pairSeq_mul_le_sq (hAF : AlexandrovFenchelStronglyIsomorphic) {x y : β}
    (hxy : Incomp x y) {i : ℕ} (hi : 1 ≤ i) :
    pairSeq x y i * pairSeq x y (i + 2) ≤ pairSeq x y (i + 1) ^ 2 := by
  classical
  by_cases hin : Fintype.card β ≤ i + 2
  · rw [pairSeq_eq_zero x y hin, mul_zero]
    exact sq_nonneg _
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card β = m + 1 := ⟨Fintype.card β - 1, by omega⟩
  have him : i + 1 ≤ m := by omega
  have hcard : Fintype.card {z // z ≠ y} = m := by rw [card_ne, hm, Nat.add_sub_cancel]
  set W : ℕ → ℝ := fun j => (Nat.card (LinExt β) : ℝ) * pairSeq x y (j + 1) / m.factorial
    with hW
  have hWi : W (i - 1) * W (i + 1) ≤ W i ^ 2 := by
    refine mul_le_sq_of_subdivCoeff m W hi him fun ε hε => ?_
    have h1ε0 : 0 < 1 - ε := by linarith [hε.2]
    have h1ε1 : 1 - ε < 1 := by linarith [hε.1]
    refine hAF.of_fintype (by omega) (isPolytope_orderSlice hxy.ne hxy.2 hε.1 hε.2)
      (isPolytope_orderSlice hxy.ne hxy.2 h1ε0 h1ε1) (interior_orderSlice_nonempty hxy hε.1 hε.2)
      (interior_orderSlice_nonempty hxy h1ε0 h1ε1)
      (stronglyIsomorphic_orderSlice hxy.ne hε.1 hε.2 h1ε0 h1ε1) (subdivCoeff m W ε)
      (fun a b ha hb => ?_) i hi (by omega)
    rw [hcard]
    exact volume_smul_orderSlice_add_smul hxy.ne hm hε.1 hε.2 ha hb
  simp only [hW, Nat.sub_add_cancel hi] at hWi
  have he : (0 : ℝ) < Nat.card (LinExt β) := card_linExt_pos_real
  have hk : 0 < (Nat.card (LinExt β) : ℝ) / m.factorial :=
    div_pos he (by exact_mod_cast Nat.factorial_pos m)
  have hsq : ((Nat.card (LinExt β) : ℝ) / m.factorial) ^ 2 *
        (pairSeq x y i * pairSeq x y (i + 2)) ≤
      ((Nat.card (LinExt β) : ℝ) / m.factorial) ^ 2 * pairSeq x y (i + 1) ^ 2 := by
    calc ((Nat.card (LinExt β) : ℝ) / m.factorial) ^ 2 * (pairSeq x y i * pairSeq x y (i + 2))
        = (Nat.card (LinExt β) : ℝ) * pairSeq x y i / m.factorial *
            ((Nat.card (LinExt β) : ℝ) * pairSeq x y (i + 1 + 1) / m.factorial) := by ring
      _ ≤ ((Nat.card (LinExt β) : ℝ) * pairSeq x y (i + 1) / m.factorial) ^ 2 := hWi
      _ = ((Nat.card (LinExt β) : ℝ) / m.factorial) ^ 2 * pairSeq x y (i + 1) ^ 2 := by ring
  exact le_of_mul_le_mul_left hsq (by positivity)

/-- **The Kahn–Saks inequality** ([KS84, Thm 2.5]; `KSLogConcave`, [FT93, Thm 2.4]) from the
Alexandrov–Fenchel inequality for two strongly isomorphic polytopes. -/
theorem ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
    (hAF : AlexandrovFenchelStronglyIsomorphic) : KSLogConcave :=
  fun _ _ _ _ _ hxy _ hi => ⟨pairSeq_mul_le_sq hAF hxy hi, pairSeq_mul_le_sq hAF hxy.symm hi⟩

/-- **The Kahn–Saks inequality** from the Alexandrov–Fenchel inequality for two convex bodies,
through `alexandrovFenchelStronglyIsomorphic_of_twoBodies`. -/
theorem ksLogConcave_of_alexandrovFenchel (hAF : AlexandrovFenchelTwoBodies) : KSLogConcave :=
  ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
    (alexandrovFenchelStronglyIsomorphic_of_twoBodies hAF)

end PosetSharedMiddle
