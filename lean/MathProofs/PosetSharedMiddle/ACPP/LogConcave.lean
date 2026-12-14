import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-concave sequences without internal zeros

The sequences `a_i = P[f(y) - f(x) = i]` and `b_i = P[f(x) - f(y) = i]` of an incomparable pair
satisfy [BFT95, (2.2)] (no internal zeros) and, by the inequality of Kahn and Saks
([FT93, Thm. 2.4]), [BFT95, (2.6)] from `i = 1` on (log-concavity). This file proves, for any
such sequence of nonnegative reals indexed from `1` (`IsLCSeq`), the comparisons used in the
proof of Case B ([BFT95, Thm. 4.2]):

* `IsLCSeq.mul_add_le`: `f_k f_{l+m} ≤ f_l f_{k+m}` for `1 ≤ k ≤ l` (the ratio of terms `m`
  apart does not increase);
* `IsLCSeq.mul_tail_le`: the same for tail sums, `f_k T_{l+d} ≤ f_l T_{k+d}`, where
  `T_j = ∑_{j ≤ i < N} f_i`; for `(k, l, d) = (1, 2, 0)` it says `b₂ ≥ (1 - b₁/B) b₁`;
* `IsLCSeq.sum_mul_le`: `∑ i f_i ≤ f_1 + T_2 + T_2²/f_2`, the largest value of `∑ i f_i`
  given `f_1`, `f_2` and `T_2`, attained by a geometric tail;
* `IsLCSeq.le_geom`: `f_i ≤ f_1 q^{i-1}` when `f_2 ≤ q f_1`;
* `IsLCSeq.sum_mul_of_two_eq_zero`: `∑ i f_i = f_1` when `f_2 = 0`;
* `sum_mul_ge_of_le_geom`: `∑ i g_i ≥ J ∑ g_i - c((1+ε)^J - 1 - Jε)/ε²` for every `J`, when
  `0 ≤ g_i ≤ c(1+ε)^{i-1}` (stated multiplied by `ε²`).
-/

namespace PosetSharedMiddle

open Finset

/-- A sequence `f₁, f₂, …` of nonnegative reals, indexed from `1`, that is log-concave,
`f_i f_{i+2} ≤ f_{i+1}²` for `i ≥ 1` ([BFT95, (2.6)]; [FT93, Thm. 2.4]), and has no internal
zeros, `f_i = 0 → f_{i+1} = 0` for `i ≥ 1` ([BFT95, (2.2)]). The value at `0` plays no role. -/
structure IsLCSeq (f : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ f i
  logConcave : ∀ i, 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2
  noGap : ∀ i, 1 ≤ i → f i = 0 → f (i + 1) = 0

/-- `T_j = ∑_{j ≤ i < N} f_i`, the tail sums of a sequence vanishing from `N` on. -/
def tailSum (f : ℕ → ℝ) (N j : ℕ) : ℝ :=
  ∑ i ∈ Ico j N, f i

theorem tailSum_eq_add (f : ℕ → ℝ) {N j : ℕ} (h : j < N) :
    tailSum f N j = f j + tailSum f N (j + 1) :=
  sum_eq_sum_Ico_succ_bot h f

theorem tailSum_of_le (f : ℕ → ℝ) {N j : ℕ} (h : N ≤ j) : tailSum f N j = 0 := by
  rw [tailSum, Ico_eq_empty_of_le h, sum_empty]

/-- `∑_{1 ≤ i < N} i f_i = ∑_{1 ≤ j < N} T_j`. -/
theorem sum_mul_eq_sum_tailSum (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Ico 1 N, (i : ℝ) * f i = ∑ j ∈ Ico 1 N, tailSum f N j := by
  unfold tailSum
  rw [sum_Ico_Ico_comm 1 N fun _ i => f i]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel]

namespace IsLCSeq

variable {f : ℕ → ℝ} (hf : IsLCSeq f)
include hf

theorem eq_zero_of_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (h : f k = 0) : f l = 0 := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l hkl ih => exact hf.noGap l (hk.trans hkl) ih

theorem pos_of_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (h : 0 < f l) : 0 < f k :=
  (hf.nonneg k).lt_of_ne fun h' => h.ne' (hf.eq_zero_of_le hk hkl h'.symm)

/-- One step: `f_k f_{l+1} ≤ f_l f_{k+1}` for `1 ≤ k ≤ l`. -/
theorem mul_succ_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    f k * f (l + 1) ≤ f l * f (k + 1) := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hkl ih =>
    rcases (hf.nonneg (l + 1)).lt_or_eq with hl1 | hl1
    · have hl : 0 < f l := hf.pos_of_le (hk.trans hkl) (Nat.le_succ l) hl1
      have hlc : f l * f (l + 1 + 1) ≤ f (l + 1) ^ 2 := hf.logConcave l (hk.trans hkl)
      have h1 := mul_le_mul_of_nonneg_left hlc (hf.nonneg k)
      have h2 := mul_le_mul_of_nonneg_left ih hl1.le
      have : f l * (f k * f (l + 1 + 1)) ≤ f l * (f (l + 1) * f (k + 1)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hl
    · have h0 : f (l + 1 + 1) = 0 := hf.noGap (l + 1) (by omega) hl1.symm
      rw [h0, ← hl1]
      simp

/-- `m` steps: `f_k f_{l+m} ≤ f_l f_{k+m}` for `1 ≤ k ≤ l`. -/
theorem mul_add_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (m : ℕ) :
    f k * f (l + m) ≤ f l * f (k + m) := by
  induction m with
  | zero => exact le_of_eq (mul_comm _ _)
  | succ m ih =>
    rw [← add_assoc, ← add_assoc]
    rcases (hf.nonneg (l + m)).lt_or_eq with hlm | hlm
    · have hkm : 0 < f (k + m) := hf.pos_of_le (by omega) (by omega) hlm
      have hstep := hf.mul_succ_le (k := k + m) (l := l + m) (by omega) (by omega)
      have h1 := mul_le_mul_of_nonneg_left hstep (hf.nonneg k)
      have h2 := mul_le_mul_of_nonneg_right ih (hf.nonneg (k + m + 1))
      have : f (k + m) * (f k * f (l + m + 1)) ≤ f (k + m) * (f l * f (k + m + 1)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hkm
    · have h0 : f (l + m + 1) = 0 := hf.noGap (l + m) (by omega) hlm.symm
      rw [h0, mul_zero]
      exact mul_nonneg (hf.nonneg l) (hf.nonneg _)

/-- Tail sums: `f_k T_{l+d} ≤ f_l T_{k+d}` for `1 ≤ k ≤ l`. -/
theorem mul_tail_le (N : ℕ) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (d : ℕ) :
    f k * tailSum f N (l + d) ≤ f l * tailSum f N (k + d) := by
  unfold tailSum
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, mul_sum, mul_sum]
  calc ∑ m ∈ range (N - (l + d)), f k * f (l + d + m)
      ≤ ∑ m ∈ range (N - (l + d)), f l * f (k + d + m) :=
        sum_le_sum fun m _ => by
          rw [add_assoc, add_assoc]
          exact hf.mul_add_le hk hkl (d + m)
    _ ≤ ∑ m ∈ range (N - (k + d)), f l * f (k + d + m) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun m _ _ =>
          mul_nonneg (hf.nonneg l) (hf.nonneg _)

theorem tailSum_nonneg (N j : ℕ) : 0 ≤ tailSum f N j :=
  sum_nonneg fun i _ => hf.nonneg i

/-- **The upper bound for `∑ i f_i`.** If `f₂ > 0` and `f` vanishes from `N` on, then
`∑ i f_i ≤ f₁ + T₂ + T₂²/f₂`, where `T₂ = ∑_{i ≥ 2} f_i`: the sum is largest when the tail
from `f₂` on is geometric. -/
theorem sum_mul_le {N : ℕ} (h2 : 0 < f 2) (hN : ∀ i, N ≤ i → f i = 0) :
    ∑ i ∈ Ico 1 N, (i : ℝ) * f i ≤ f 1 + tailSum f N 2 + tailSum f N 2 ^ 2 / f 2 := by
  have hN3 : 3 ≤ N := by
    by_contra h
    exact h2.ne' (hN 2 (by omega))
  set T2 := tailSum f N 2
  set T3 := tailSum f N 3
  set U := ∑ j ∈ Ico 3 N, tailSum f N j with hU
  have hT2 : T2 = f 2 + T3 := tailSum_eq_add f (by omega)
  have hT1 : tailSum f N 1 = f 1 + T2 := tailSum_eq_add f (by omega)
  -- `T₂ T_{j+1} ≤ T₃ T_j` for `j ≥ 2`
  have hstep : ∀ j ∈ Ico 2 N, T2 * tailSum f N (j + 1) ≤ T3 * tailSum f N j := by
    intro j hj
    rw [mem_Ico] at hj
    have h := hf.mul_tail_le N (k := 2) (l := j) (by omega) hj.1 1
    rw [tailSum_eq_add f hj.2, hT2]
    nlinarith [hf.tailSum_nonneg N (j + 1)]
  have hsum := sum_le_sum hstep
  rw [← mul_sum, ← mul_sum] at hsum
  -- `∑_{2 ≤ j < N} T_{j+1} = U` and `∑_{2 ≤ j < N} T_j = T₂ + U`
  have hshift : ∑ j ∈ Ico 2 N, tailSum f N (j + 1) = U := by
    rw [sum_Ico_add' (fun j => tailSum f N j) 2 N 1, sum_Ico_succ_top (by omega),
      tailSum_of_le f le_rfl, add_zero]
  have hsplit : ∑ j ∈ Ico 2 N, tailSum f N j = T2 + U := by
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hshift, hsplit] at hsum
  -- hence `f₂ U ≤ T₃ T₂`
  have hU' : f 2 * U ≤ T3 * T2 := by
    have e1 : T2 * U = f 2 * U + T3 * U := by rw [hT2]; ring
    have e2 : T3 * (T2 + U) = T3 * T2 + T3 * U := by ring
    linarith
  have hsplit1 : ∑ j ∈ Ico 1 N, tailSum f N j = tailSum f N 1 + T2 + U := by
    rw [sum_eq_sum_Ico_succ_bot (show 1 < N by omega),
      sum_eq_sum_Ico_succ_bot (show 1 + 1 < N by omega)]
    show tailSum f N 1 + (tailSum f N 2 + ∑ k ∈ Ico 3 N, tailSum f N k) = _
    rw [hU]
    ring
  rw [sum_mul_eq_sum_tailSum, hsplit1, hT1]
  have hUle : U ≤ T3 * T2 / f 2 := by
    rw [le_div_iff₀ h2]
    linarith
  have hfin : T3 * T2 / f 2 = T2 ^ 2 / f 2 - T2 := by
    rw [hT2]
    field_simp
    ring
  linarith

/-- If `f₂ ≤ q f₁` with `f₁ > 0`, then `f_i ≤ f₁ q^{i-1}` for all `i ≥ 1`. -/
theorem le_geom (h1 : 0 < f 1) {q : ℝ} (hq : f 2 ≤ q * f 1) :
    ∀ i, 1 ≤ i → f i ≤ f 1 * q ^ (i - 1) := by
  have hq0 : 0 ≤ q := by
    by_contra h
    nlinarith [hf.nonneg 2, not_le.mp h]
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hstep := hf.mul_succ_le (k := 1) (l := i) le_rfl hi
    have h' : f (i + 1) ≤ q * f i := by
      have : f 1 * f (i + 1) ≤ f 1 * (q * f i) := by
        nlinarith [hf.nonneg i]
      exact le_of_mul_le_mul_left this h1
    calc f (i + 1) ≤ q * f i := h'
      _ ≤ q * (f 1 * q ^ (i - 1)) := mul_le_mul_of_nonneg_left ih hq0
      _ = f 1 * q ^ (i + 1 - 1) := by
        rw [Nat.add_sub_cancel, show i = i - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
        ring

/-- If `f₂ = 0`, then `∑ i f_i = f₁`. -/
theorem sum_mul_of_two_eq_zero {N : ℕ} (h2 : f 2 = 0) (hN : ∀ i, N ≤ i → f i = 0) :
    ∑ i ∈ Ico 1 N, (i : ℝ) * f i = f 1 := by
  rcases Nat.lt_or_ge 1 N with h | h
  · rw [sum_eq_sum_Ico_succ_bot h, Nat.cast_one, one_mul, add_eq_left]
    exact sum_eq_zero fun i hi => by
      rw [hf.eq_zero_of_le (k := 2) (by norm_num) (mem_Ico.mp hi).1 h2, mul_zero]
  · rw [Ico_eq_empty_of_le h, sum_empty, hN 1 h]

end IsLCSeq

/-- `ε² ∑_{0 ≤ k < J} (J - 1 - k)(1+ε)^k = (1+ε)^J - 1 - Jε`. -/
theorem sq_mul_sum_range_sub_mul_pow (ε : ℝ) (J : ℕ) :
    ε ^ 2 * ∑ k ∈ range J, ((J - 1 - k : ℕ) : ℝ) * (1 + ε) ^ k =
      (1 + ε) ^ J - 1 - J * ε := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : ∑ k ∈ range (J + 1), ((J + 1 - 1 - k : ℕ) : ℝ) * (1 + ε) ^ k =
        ∑ k ∈ range J, ((J - 1 - k : ℕ) : ℝ) * (1 + ε) ^ k + ∑ k ∈ range J, (1 + ε) ^ k := by
      rw [sum_range_succ, ← sum_add_distrib]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [show J - k = J - 1 - k + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    have hgeom : ε * ∑ k ∈ range J, (1 + ε) ^ k = (1 + ε) ^ J - 1 := by
      have := geom_sum_mul (1 + ε) J
      rw [add_sub_cancel_left] at this
      rw [mul_comm, this]
    rw [hsplit, mul_add, ih, sq, mul_assoc, hgeom]
    push_cast
    ring

/-- **The lower bound for `∑ i g_i`.** If `0 ≤ g_i ≤ c(1+ε)^{i-1}` for `i ≥ 1`, then for every
`J`, `ε² (J ∑ g_i - ∑ i g_i) ≤ c((1+ε)^J - 1 - Jε)`, that is,
`∑ i g_i ≥ J ∑ g_i - c((1+ε)^J - 1 - Jε)/ε²`: the bound `i ≥ J - (J - i)⁺` together with
`g_i ≤ c(1+ε)^{i-1}` for `i < J`. -/
theorem sum_mul_ge_of_le_geom {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {c : ℝ} (ε : ℝ)
    (hgeom : ∀ i, 1 ≤ i → g i ≤ c * (1 + ε) ^ (i - 1)) (N J : ℕ) :
    ε ^ 2 * ((J : ℝ) * ∑ i ∈ Ico 1 N, g i - ∑ i ∈ Ico 1 N, (i : ℝ) * g i) ≤
      c * ((1 + ε) ^ J - 1 - J * ε) := by
  have hpt : ∀ i ∈ Ico 1 N, (J : ℝ) * g i - ((J - i : ℕ) : ℝ) * g i ≤ (i : ℝ) * g i := by
    intro i _
    have : (J : ℝ) - ((J - i : ℕ) : ℝ) ≤ i := by
      rcases le_total i J with h | h
      · rw [Nat.cast_sub h]
        linarith
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_zero]
        exact_mod_cast h
    nlinarith [hg i]
  have hw : ∑ i ∈ Ico 1 N, ((J - i : ℕ) : ℝ) * g i ≤
      c * ∑ k ∈ range J, ((J - 1 - k : ℕ) : ℝ) * (1 + ε) ^ k := by
    rw [mul_sum]
    calc ∑ i ∈ Ico 1 N, ((J - i : ℕ) : ℝ) * g i
        = ∑ i ∈ (Ico 1 N).filter (· < J), ((J - i : ℕ) : ℝ) * g i := by
          rw [sum_filter_of_ne]
          intro i _ hne
          by_contra hlt
          rw [Nat.sub_eq_zero_of_le (not_lt.mp hlt), Nat.cast_zero, zero_mul] at hne
          exact hne rfl
      _ ≤ ∑ i ∈ (Ico 1 N).filter (· < J), ((J - i : ℕ) : ℝ) * (c * (1 + ε) ^ (i - 1)) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (hgeom i (mem_Ico.mp (mem_filter.mp hi).1).1) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Ico 1 (J + 1), ((J - i : ℕ) : ℝ) * (c * (1 + ε) ^ (i - 1)) := by
          refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_
          · rw [mem_filter, mem_Ico] at hi
            exact mem_Ico.mpr ⟨hi.1.1, by omega⟩
          · have := (hg i).trans (hgeom i (mem_Ico.mp hi).1)
            exact mul_nonneg (Nat.cast_nonneg _) this
      _ = ∑ k ∈ range J, c * (((J - 1 - k : ℕ) : ℝ) * (1 + ε) ^ k) := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          refine sum_congr rfl fun k _ => ?_
          rw [show J - (1 + k) = J - 1 - k by omega, show 1 + k - 1 = k by omega]
          ring
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, ← mul_sum] at hsum
  rw [← sq_mul_sum_range_sub_mul_pow ε J, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ε)

end PosetSharedMiddle
