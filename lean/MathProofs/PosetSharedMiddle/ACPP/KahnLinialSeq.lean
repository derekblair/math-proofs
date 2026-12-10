import MathProofs.PosetSharedMiddle.ACPP.PackingSeq
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-!
# The bound `1 - e⁻¹` for sequences

Let `a`, `b ≥ 0` be sequences that are log-concave from `i = 1` on, without internal zeros
(`IsLCSeq`), with `a` vanishing from `N` on, `a₁ = b₁ > 0` and `a₂ + b₂ ≤ a₁ + b₁`
([BFT95, (2.1), (2.4), (2.6)]; (2.6) from `i = 1`, as [FT93, Thm 2.4] states it). Sums run over
`1 ≤ i < N`. If `∑ i b_i ≤ ∑ i a_i`, then `B ≤ (1 - e⁻¹)(A + B)`, where `A = ∑ a_i` and
`B = ∑ b_i` (`sum_le_one_sub_exp_mul`).

For the sequences of an incomparable pair `x`, `y` of a poset, `A + B = 1`, `B = P[f(y) < f(x)]`
and `∑ i a_i - ∑ i b_i = h(y) - h(x)`, so this is Lemma 2.1 of ACPP v2 (`KahnLinial`), proved
in `KahnLinial.lean`. The proof, with `d = a₁/A`:

* `A(a₁ - a₂) ≤ a₁²` (`IsLCSeq.mul_sub_le_sq`): log-concavity of `a` gives `a₁ (A - a₁) ≤ a₂ A`.
  So `b₂ ≤ 2a₁ - a₂ ≤ (1 + d) b₁` by (2.4) and (2.1), and log-concavity of `b` gives
  `b_i ≤ b₁ (1 + d)^{i-1}` for `i ≥ 1` (`IsLCSeq.le_geom`).
* Then `∑ i b_i ≥ J B - b₁((1 + d)^J - 1 - J d)/d²` for every `J` (`sum_mul_ge_of_le_geom`),
  and `∑ i a_i ≤ A²/a₁ = A/d` (`IsLCSeq.sum_mul_le_sq_div`). With `∑ i b_i ≤ ∑ i a_i` and
  `b₁ = dA`, this gives `J d (A + B) ≤ A (1 + d)^J`.
* For `J = ⌈1/d⌉`, `(1 + d)^J ≤ e J d` (`exists_one_add_pow_le_exp_mul`), so `A + B ≤ e A`.
-/

namespace PosetSharedMiddle

open Finset

/-- `(1 + d)^J ≤ e J d` when `(J - 1) d ≤ 1 ≤ J d`. With `u = J d - 1 ∈ [0, d]`,
`(1 + d)^J ≤ (1 + d) e^{(J-1) d} = e (1 + d) e^{u - d}` and `(1 + d) e^{u - d} ≤ 1 + u`, since
`e^{d - u} ≥ 1 + d - u` and `(1 + u)(1 + d - u) ≥ 1 + d`. -/
theorem one_add_pow_le_exp_mul {d : ℝ} (hd : 0 < d) {J : ℕ} (hJ : 1 ≤ J)
    (hlo : 1 ≤ (J : ℝ) * d) (hhi : ((J : ℝ) - 1) * d ≤ 1) :
    (1 + d) ^ J ≤ Real.exp 1 * (J * d) := by
  set u := (J : ℝ) * d - 1 with hu
  have hu0 : 0 ≤ u := by linarith
  have hud : u ≤ d := by linarith
  have hpow : (1 + d) ^ (J - 1) ≤ Real.exp (((J : ℝ) - 1) * d) := by
    calc (1 + d) ^ (J - 1) ≤ Real.exp d ^ (J - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp d]) _
      _ = Real.exp (((J - 1 : ℕ) : ℝ) * d) := (Real.exp_nat_mul d (J - 1)).symm
      _ = Real.exp (((J : ℝ) - 1) * d) := by rw [Nat.cast_sub hJ, Nat.cast_one]
  have hsplit : Real.exp (((J : ℝ) - 1) * d) = Real.exp 1 * Real.exp (u - d) := by
    rw [← Real.exp_add, hu]
    congr 1
    ring
  have hinv : Real.exp (d - u) * Real.exp (u - d) = 1 := by
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  have hE : 1 + (d - u) ≤ Real.exp (d - u) := by linarith [Real.add_one_le_exp (d - u)]
  have hpos : 0 < Real.exp (u - d) := Real.exp_pos _
  have key : (1 + d) * Real.exp (u - d) ≤ 1 + u := by
    have h1 : 1 + d ≤ (1 + u) * (1 + (d - u)) := by
      nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hud)]
    calc (1 + d) * Real.exp (u - d) ≤ (1 + u) * (1 + (d - u)) * Real.exp (u - d) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ ≤ (1 + u) * Real.exp (d - u) * Real.exp (u - d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by linarith)) hpos.le
      _ = 1 + u := by rw [mul_assoc, hinv, mul_one]
  calc (1 + d) ^ J = (1 + d) * (1 + d) ^ (J - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hJ]
    _ ≤ (1 + d) * Real.exp (((J : ℝ) - 1) * d) := mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = Real.exp 1 * ((1 + d) * Real.exp (u - d)) := by rw [hsplit]; ring
    _ ≤ Real.exp 1 * (1 + u) := mul_le_mul_of_nonneg_left key (Real.exp_pos 1).le
    _ = Real.exp 1 * (J * d) := by rw [hu]; ring

/-- For `d > 0`, some `J` has `J d > 0` and `(1 + d)^J ≤ e J d`: `J = ⌈1/d⌉`. -/
theorem exists_one_add_pow_le_exp_mul {d : ℝ} (hd : 0 < d) :
    ∃ J : ℕ, 0 < (J : ℝ) * d ∧ (1 + d) ^ J ≤ Real.exp 1 * (J * d) := by
  have hlo : 1 / d ≤ (⌈1 / d⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈1 / d⌉₊ : ℝ) < 1 / d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlo' : 1 ≤ (⌈1 / d⌉₊ : ℝ) * d := by rwa [div_le_iff₀ hd] at hlo
  have hhi' : ((⌈1 / d⌉₊ : ℝ) - 1) * d ≤ 1 := by
    have h : (⌈1 / d⌉₊ : ℝ) - 1 < 1 / d := by linarith
    rw [lt_div_iff₀ hd] at h
    exact h.le
  have hJ : 1 ≤ ⌈1 / d⌉₊ := by
    by_contra h
    have h0 : ⌈1 / d⌉₊ = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul] at hlo'
    linarith
  exact ⟨⌈1 / d⌉₊, by linarith, one_add_pow_le_exp_mul hd hJ hlo' hhi'⟩

/-- `A(a₁ - a₂) ≤ a₁²` for a log-concave `a` with `A = ∑ a_i`: log-concavity gives
`a₁ (A - a₁) ≤ a₂ A` (`IsLCSeq.mul_tail_le`). -/
theorem IsLCSeq.mul_sub_le_sq {a : ℕ → ℝ} (ha : IsLCSeq a) {N : ℕ} (hN : 1 < N) :
    (∑ i ∈ Ico 1 N, a i) * (a 1 - a 2) ≤ a 1 ^ 2 := by
  have hm := ha.mul_tail_le N (k := 1) (l := 2) le_rfl (by norm_num) 0
  have hT : tailSum a N 1 = a 1 + tailSum a N 2 := tailSum_eq_add a hN
  have hA : tailSum a N 1 = ∑ i ∈ Ico 1 N, a i := rfl
  simp only [add_zero] at hm
  rw [← hA]
  linear_combination hm + a 1 * hT

/-- **The bound `1 - e⁻¹` for sequences.** If `a`, `b` are log-concave from `i = 1` on without
internal zeros, `a` vanishes from `N` on, `a₁ = b₁ > 0`, `a₂ + b₂ ≤ a₁ + b₁` and
`∑ i b_i ≤ ∑ i a_i`, then `∑ b_i ≤ (1 - e⁻¹)(∑ a_i + ∑ b_i)`, with sums over `1 ≤ i < N`. -/
theorem sum_le_one_sub_exp_mul {a b : ℕ → ℝ} (ha : IsLCSeq a) (hb : IsLCSeq b) {N : ℕ}
    (haN : ∀ i, N ≤ i → a i = 0) (h1 : a 1 = b 1) (ha1 : 0 < a 1)
    (h2 : a 2 + b 2 ≤ a 1 + b 1)
    (hh : ∑ i ∈ Ico 1 N, (i : ℝ) * b i ≤ ∑ i ∈ Ico 1 N, (i : ℝ) * a i) :
    ∑ i ∈ Ico 1 N, b i ≤
      (1 - Real.exp (-1)) * (∑ i ∈ Ico 1 N, a i + ∑ i ∈ Ico 1 N, b i) := by
  set A := ∑ i ∈ Ico 1 N, a i with hA
  set B := ∑ i ∈ Ico 1 N, b i with hB
  have hN : 1 < N := by
    by_contra h
    exact ha1.ne' (haN 1 (by omega))
  have hA0 : 0 < A :=
    ha1.trans_le (single_le_sum (fun i _ => ha.nonneg i) (mem_Ico.mpr ⟨le_rfl, hN⟩))
  set d := a 1 / A with hd
  have hd0 : 0 < d := div_pos ha1 hA0
  have had : a 1 = d * A := by rw [hd, div_mul_cancel₀ _ hA0.ne']
  -- `b₂ ≤ (1 + d) b₁`, so `b_i ≤ b₁ (1 + d)^{i-1}`.
  have hb2 : b 2 ≤ (1 + d) * b 1 := by
    have hsub := ha.mul_sub_le_sq hN
    rw [← hA] at hsub
    have e : a 1 ^ 2 = A * (d * a 1) := by rw [had]; ring
    have h' : a 1 - a 2 ≤ d * a 1 := le_of_mul_le_mul_left (hsub.trans e.le) hA0
    rw [← h1]
    linarith
  have hgeom : ∀ i, 1 ≤ i → b i ≤ b 1 * (1 + d) ^ (i - 1) := hb.le_geom (h1 ▸ ha1) hb2
  -- `∑ i b_i ≤ ∑ i a_i ≤ A/d`.
  have hS : (∑ i ∈ Ico 1 N, (i : ℝ) * b i) * d ≤ A := by
    have hSa := ha.sum_mul_le_sq_div haN ha1
    rw [← hA, le_div_iff₀ ha1] at hSa
    have e : A * ((∑ i ∈ Ico 1 N, (i : ℝ) * b i) * d) = (∑ i ∈ Ico 1 N, (i : ℝ) * b i) * a 1 := by
      rw [had]; ring
    have : A * ((∑ i ∈ Ico 1 N, (i : ℝ) * b i) * d) ≤ A * A :=
      calc A * ((∑ i ∈ Ico 1 N, (i : ℝ) * b i) * d)
          = (∑ i ∈ Ico 1 N, (i : ℝ) * b i) * a 1 := e
        _ ≤ (∑ i ∈ Ico 1 N, (i : ℝ) * a i) * a 1 := mul_le_mul_of_nonneg_right hh ha1.le
        _ ≤ A ^ 2 := hSa
        _ = A * A := sq A
    exact le_of_mul_le_mul_left this hA0
  obtain ⟨J, hJ0, hJ⟩ := exists_one_add_pow_le_exp_mul hd0
  -- `J d (A + B) ≤ A (1 + d)^J`.
  have h4 := sum_mul_ge_of_le_geom hb.nonneg d hgeom N J
  rw [← hB] at h4
  have h5 : d * ((J : ℝ) * B - ∑ i ∈ Ico 1 N, (i : ℝ) * b i) ≤
      A * ((1 + d) ^ J - 1 - J * d) := by
    have e1 : b 1 = d * A := by rw [← h1, had]
    have : d * (d * ((J : ℝ) * B - ∑ i ∈ Ico 1 N, (i : ℝ) * b i)) ≤
        d * (A * ((1 + d) ^ J - 1 - J * d)) := by
      calc d * (d * ((J : ℝ) * B - ∑ i ∈ Ico 1 N, (i : ℝ) * b i))
          = d ^ 2 * ((J : ℝ) * B - ∑ i ∈ Ico 1 N, (i : ℝ) * b i) := by ring
        _ ≤ b 1 * ((1 + d) ^ J - 1 - J * d) := h4
        _ = d * (A * ((1 + d) ^ J - 1 - J * d)) := by rw [e1]; ring
    exact le_of_mul_le_mul_left this hd0
  have hkey : (J : ℝ) * d * (A + B) ≤ A * (1 + d) ^ J := by linear_combination h5 + hS
  -- `A + B ≤ e A`.
  have hM : A + B ≤ Real.exp 1 * A := by
    have : (J : ℝ) * d * (A + B) ≤ (J : ℝ) * d * (Real.exp 1 * A) :=
      calc (J : ℝ) * d * (A + B) ≤ A * (1 + d) ^ J := hkey
        _ ≤ A * (Real.exp 1 * (J * d)) := mul_le_mul_of_nonneg_left hJ hA0.le
        _ = (J : ℝ) * d * (Real.exp 1 * A) := by ring
    exact le_of_mul_le_mul_left this hJ0
  have hinv : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have : Real.exp (-1) * (A + B) ≤ A :=
    calc Real.exp (-1) * (A + B) ≤ Real.exp (-1) * (Real.exp 1 * A) :=
          mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
      _ = A := by rw [← mul_assoc, hinv, one_mul]
  linarith

end PosetSharedMiddle
