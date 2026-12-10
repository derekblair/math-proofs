import MathProofs.PosetSharedMiddle.ACPP.Defs
import MathProofs.PosetSharedMiddle.ACPP.Swap
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# ACPP v2, Corollary 2.2 and Lemma 2.4 (Case D of Brightwell–Felsner–Trotter)

* `acppCorollary22`: Corollary 2.2, from Lemma 2.1 (`KahnLinial`).
* `acppLemma24`: Lemma 2.4, from Lemma 2.1 and the inequalities (2.1)–(2.2) cited from
  [BFT95] (`BFTCaseDIneq`).

The proof of (2.6) and of the first inequality of (2.1), `2a₁ + a₂ ≤ S`, is ACPP's: adjacent
swaps give `p(-1, j) = p(1, j - 1)` and `p(j, -1) = p(j - 1, 1)`, so
`2a₁ + a₂ = p(-1, 2) + p(-1, 3) + p(2, -1) + p(3, -1)` (`two_a1_add_a2_eq`), and these four
events sit inside the two events defining `S` (`bftR_ge`).

The analytic step of (2.5) is proved differently from ACPP. ACPP bounds `7b₁ + 3b₂ + 3b₃` by a
convex function `F(s)` (Claim 2.5) and then by the chord of `F`. We prove the resulting
inequality `7a₁ + 3a₂ + 3a₃ ≤ (3/2) S + k (2a₁ + a₂)`, with `k = c - 3/2 = 7(√5 - 1)/4`,
directly (`caseD_claim`): when `a₂ ≥ φ (2a₁ + a₂)`, with `φ = (3 - √5)/2`, it follows from
`2a₂ + 2a₃ ≤ S`; otherwise from `4a₁a₃ ≤ a₂²` and `2a₁ + a₂ ≤ S`, because the quadratic
`4u² - ((17 - 7√5)/2) u - (7√5 - 15)/2` is `4(u - φ)(u - (5 - 3√5)/8)`, which is `≤ 0` for
`0 ≤ u ≤ φ`. The rest of the proof of (2.5) is ACPP's.
-/

namespace PosetSharedMiddle

universe u

/-! ### Numerical facts -/

theorem lt_sqrt5 : (2.236 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem sqrt5_lt : Real.sqrt 5 < (2.2361 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

theorem exp_neg_one_gt : (0.3678 : ℝ) < Real.exp (-1) := by
  have h1 : (1 : ℝ) / 2.7182818286 < 1 / Real.exp 1 :=
    one_div_lt_one_div_of_lt (Real.exp_pos 1) Real.exp_one_lt_d9
  rw [Real.exp_neg, ← one_div]
  calc (0.3678 : ℝ) < 1 / 2.7182818286 := by norm_num
    _ < 1 / Real.exp 1 := h1

theorem c0_lt : c0 < (0.2764 : ℝ) := by
  unfold c0
  have := lt_sqrt5
  linarith

theorem c0_gt : (0.27639 : ℝ) < c0 := by
  unfold c0
  have := sqrt5_lt
  linarith

theorem five_add_three_sqrt5_gt : (11.708 : ℝ) < 5 + 3 * Real.sqrt 5 := by
  have := lt_sqrt5
  linarith

/-- `C_BFT + 1/(5 + 3√5) < e⁻¹`, used at the end of the proof of Lemma 2.4. -/
theorem c0_add_inv_lt_exp : c0 + 1 / (5 + 3 * Real.sqrt 5) < Real.exp (-1) := by
  have h1 := c0_lt
  have h2 : 1 / (5 + 3 * Real.sqrt 5) < 1 / (11.708 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) five_add_three_sqrt5_gt
  have h3 := exp_neg_one_gt
  have h4 : (1 : ℝ) / 11.708 < 0.0855 := by norm_num
  linarith

theorem one_third_lt_exp : (1 / 3 : ℝ) < Real.exp (-1) := by
  have := exp_neg_one_gt
  linarith

/-! ### Corollary 2.2 -/

section Corollary

variable {α : Type} [PartialOrder α] [Fintype α]

/-- Lemma 2.1 in the form used below: `P[f(x) < f(y)] ≥ e⁻¹` when `h(x) ≤ h(y)`. -/
theorem exp_le_prob_before (hKL : KahnLinial) {x y : α} (hxy : x ≠ y)
    (hh : height x ≤ height y) :
    Real.exp (-1) ≤ prob fun L : LinExt α => L.Before x y := by
  have h1 := hKL α x y hxy hh
  have h2 := prob_before_add (α := α) hxy
  linarith

/-- **ACPP v2, Corollary 2.2**, from Lemma 2.1. -/
theorem acppCorollary22 (hKL : KahnLinial) : ACPPCorollary22 := by
  intro α _ _ hbal x y hxy hh
  have h1 := exp_le_prob_before hKL hxy hh
  have h2 : pairBalance x y < Real.exp (-1) :=
    (pairBalance_le_balance hxy).trans_lt hbal
  unfold pairBalance at h2 ⊢
  rcases le_total (prob fun L : LinExt α => L.Before x y)
      (prob fun L : LinExt α => L.Before y x) with h | h
  · rw [min_eq_left h] at h2
    linarith
  · exact min_eq_right h

end Corollary

/-! ### Swap identities and (2.6) -/

section Swaps

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- ACPP v2, proof of (2.6): `p(-1, j) = p(1, j - 1)`, by swapping `x` and `y`. -/
theorem bftP_neg_one_left {x y z : α} (hxy : Incomp x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (j : ℤ) : bftP x y z (-1) j = bftP x y z 1 (j - 1) := by
  unfold bftP
  refine prob_eq_of_swap hxy.symm (fun L hL => by omega) (fun L hadj hL => ?_)
    (fun L hL => by omega) (fun L hadj hL => ?_)
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hxy.symm hadj
    have h4 := h3 z hzy hzx
    omega
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hxy.symm.symm hadj
    have h4 := h3 z hzx hzy
    omega

/-- ACPP v2, proof of (2.6): `p(j, -1) = p(j - 1, 1)`, by swapping `y` and `z`. -/
theorem bftP_neg_one_right {x y z : α} (hyz : Incomp y z) (hxy : x ≠ y) (hxz : x ≠ z)
    (j : ℤ) : bftP x y z j (-1) = bftP x y z (j - 1) 1 := by
  unfold bftP
  refine prob_eq_of_swap hyz.symm (fun L hL => by omega) (fun L hadj hL => ?_)
    (fun L hL => by omega) (fun L hadj hL => ?_)
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hyz.symm hadj
    have h4 := h3 x hxz hxy
    omega
  · obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hyz.symm.symm hadj
    have h4 := h3 x hxy hxz
    omega

/-- ACPP v2, proof of (2.6): `2a₁ + a₂ = p(-1, 2) + p(-1, 3) + p(2, -1) + p(3, -1)`. -/
theorem two_a1_add_a2_eq {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    2 * bftA1 x y z + bftA2 x y z =
      bftP x y z (-1) 2 + bftP x y z (-1) 3 + bftP x y z 2 (-1) + bftP x y z 3 (-1) := by
  obtain ⟨hxy, hxz, hyz, -⟩ := hT
  rw [bftP_neg_one_left hD.2.1 hxz.symm hyz.symm, bftP_neg_one_left hD.2.1 hxz.symm hyz.symm,
    bftP_neg_one_right hD.2.2 hxy hxz, bftP_neg_one_right hD.2.2 hxy hxz]
  unfold bftA1 bftA2
  norm_num
  ring

/-- The event `f(y) < f(x)` contains the disjoint events `{f(y) - f(x) = -1, f(z) - f(y) = 2}`,
`{f(y) - f(x) = -1, f(z) - f(y) = 3}` and `{f(x) - f(y) ≥ 2}`. -/
theorem prob_before_ge_three {x y z : α} :
    bftP x y z (-1) 2 + bftP x y z (-1) 3 +
        (prob fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ (L.1 x : ℕ)) ≤
      prob fun L : LinExt α => L.Before y x := by
  unfold bftP
  rw [← prob_or_of_disjoint (fun L h => by omega), ← prob_or_of_disjoint (fun L h => by omega)]
  refine prob_mono fun L h => ?_
  show (L.1 y : ℕ) < L.1 x
  omega

/-- The event `f(z) < f(y)` contains the disjoint events `{f(y) - f(x) = 2, f(z) - f(y) = -1}`,
`{f(y) - f(x) = 3, f(z) - f(y) = -1}` and `{f(y) - f(z) ≥ 2}`. -/
theorem prob_before_ge_three' {x y z : α} :
    bftP x y z 2 (-1) + bftP x y z 3 (-1) +
        (prob fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ (L.1 y : ℕ)) ≤
      prob fun L : LinExt α => L.Before z y := by
  unfold bftP
  rw [← prob_or_of_disjoint (fun L h => by omega), ← prob_or_of_disjoint (fun L h => by omega)]
  refine prob_mono fun L h => ?_
  show (L.1 z : ℕ) < L.1 y
  omega

/-- **ACPP v2, (2.6)**: `R ≥ P[f(x) - f(y) ≥ 2] + P[f(y) - f(z) ≥ 2]`. -/
theorem bftR_ge {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    (prob fun L : LinExt α => (L.1 y : ℕ) + 2 ≤ (L.1 x : ℕ)) +
        (prob fun L : LinExt α => (L.1 z : ℕ) + 2 ≤ (L.1 y : ℕ)) ≤ bftR x y z := by
  have h1 := prob_before_ge_three (x := x) (y := y) (z := z)
  have h2 := prob_before_ge_three' (x := x) (y := y) (z := z)
  have h3 := two_a1_add_a2_eq hT hD
  unfold bftR bftS
  linarith

/-- The first inequality of (2.1), `2a₁ + a₂ ≤ S`, equivalently `R ≥ 0`. -/
theorem bftR_nonneg {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    0 ≤ bftR x y z :=
  (add_nonneg (prob_nonneg _) (prob_nonneg _)).trans (bftR_ge hT hD)

/-- (2.4): `S ≤ 1`, since `{f(y) < f(x)}` and `{f(z) < f(y)}` are disjoint when `x ≺ z`. -/
theorem bftS_le_one {x y z : α} (hxz : x < z) : bftS x y z ≤ 1 := by
  unfold bftS
  rw [← prob_or_of_disjoint fun L h =>
    LinExt.before_asymm (L.before_trans h.2 h.1) (L.before_of_lt hxz)]
  exact prob_le_one _

end Swaps

/-! ### The analytic step of (2.5) -/

/-- `7a₁ + 3a₂ + 3a₃ ≤ (3/2) S + (7(√5 - 1)/4)(2a₁ + a₂)` under (2.1)–(2.2): the combination of
Claim 2.5 with the chord bound for `F` in ACPP v2, proved directly. -/
theorem caseD_claim {a1 a2 a3 S : ℝ} (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hS1 : 2 * a1 + a2 ≤ S) (hS2 : 2 * a2 + 2 * a3 ≤ S) (hq : 4 * a1 * a3 ≤ a2 ^ 2) :
    7 * a1 + 3 * a2 + 3 * a3 ≤
      3 / 2 * S + 7 * (Real.sqrt 5 - 1) / 4 * (2 * a1 + a2) := by
  set s5 := Real.sqrt 5 with hs5def
  have hs5 : s5 ^ 2 = 5 := sqrt5_sq
  have hlo : (2.236 : ℝ) < s5 := lt_sqrt5
  have hhi : s5 < (2.2361 : ℝ) := sqrt5_lt
  set t := 2 * a1 + a2 with ht
  by_cases hcase : (3 - s5) / 2 * t ≤ a2
  · nlinarith
  · replace hcase := not_le.mp hcase
    have hφ : 0 < (3 - s5) / 2 := by linarith
    have htpos : 0 < t := by
      by_contra hneg
      replace hneg := not_lt.mp hneg
      have : (3 - s5) / 2 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hφ.le hneg
      linarith
    have hφt : (3 - s5) / 2 * t < t := by nlinarith
    have hta : 0 < t - a2 := by linarith
    have hq' : 2 * (t - a2) * a3 ≤ a2 ^ 2 := by
      have : 4 * a1 = 2 * (t - a2) := by rw [ht]; ring
      nlinarith
    have hr : (5 - 3 * s5) / 8 * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) htpos.le
    have hprod : (a2 - (3 - s5) / 2 * t) * (a2 - (5 - 3 * s5) / 8 * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have key : 2 * (t - a2) * ((7 * (s5 - 1) / 4 - 2) * t + a2 / 2) - 3 * a2 ^ 2 =
        -4 * ((a2 - (3 - s5) / 2 * t) * (a2 - (5 - 3 * s5) / 8 * t)) := by
      linear_combination (3 / 4 * t ^ 2) * hs5
    have h3a3 : 3 * a3 ≤ (7 * (s5 - 1) / 4 - 2) * t + a2 / 2 := by
      have hmul : 2 * (t - a2) * (3 * a3) ≤
          2 * (t - a2) * ((7 * (s5 - 1) / 4 - 2) * t + a2 / 2) := by nlinarith
      exact le_of_mul_le_mul_left hmul (by linarith)
    have : 7 * a1 = 7 * (t - a2) / 2 := by rw [ht]; ring
    nlinarith

/-- The analytic core of (2.5): from (2.1)–(2.2), `S/2 ≥ C_BFT + R/(5 + 3√5)`. -/
theorem caseD_analytic {a1 a2 a3 S : ℝ} (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hS1 : 2 * a1 + a2 ≤ S) (hS2 : 2 * a2 + 2 * a3 ≤ S) (hq : 4 * a1 * a3 ≤ a2 ^ 2)
    (h7 : 7 ≤ 9 * S + 7 * a1 + 3 * a2 + 3 * a3) :
    c0 + (S - 2 * a1 - a2) / (5 + 3 * Real.sqrt 5) ≤ S / 2 := by
  have hclaim := caseD_claim h2 h3 hS1 hS2 hq
  unfold c0
  set s5 := Real.sqrt 5 with hs5def
  have hs5 : s5 ^ 2 = 5 := sqrt5_sq
  have hlo : (2.236 : ℝ) < s5 := lt_sqrt5
  set R := S - 2 * a1 - a2 with hR
  -- `4 ≤ (5 + √5) S - (√5 - 1) R`
  have hmain : 4 ≤ (5 + s5) * S - (s5 - 1) * R := by
    have : 2 * a1 + a2 = S - R := by rw [hR]; ring
    rw [this] at hclaim
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmain (by linarith : (0 : ℝ) ≤ (1 + s5) / 4)
  have hS5 : s5 ^ 2 * S = 5 * S := by rw [hs5]
  have hR5 : s5 ^ 2 * R = 5 * R := by rw [hs5]
  have hden : 0 < 5 + 3 * s5 := by linarith
  have hgoal : R / (5 + 3 * s5) ≤ S / 2 - (5 - s5) / 10 := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-! ### Lemma 2.4 -/

section Lemma24

variable {α : Type} [PartialOrder α] [Fintype α]

/-- The last step of the proof of (2.5): a bound `B ≤ S/2` with `B < e⁻¹` bounds
`max{δ(P; x, y), δ(P; y, z)}`, by Lemma 2.1. -/
theorem le_max_pairBalance_of_le_half (hKL : KahnLinial) {x y z : α} (hT : IsBFTTriple x y z)
    {B : ℝ} (hB : B ≤ bftS x y z / 2) (hBe : B < Real.exp (-1)) :
    B ≤ max (pairBalance x y) (pairBalance y z) := by
  obtain ⟨hxy, -, hyz, -, hhxy, hhyz, -⟩ := hT
  have hp := exp_le_prob_before hKL hxy hhxy
  have hp' := exp_le_prob_before hKL hyz hhyz
  have hsxy := prob_before_add (α := α) hxy
  have hsyz := prob_before_add (α := α) hyz
  unfold bftS at hB
  unfold pairBalance
  rcases le_total (prob fun L : LinExt α => L.Before z y)
      (prob fun L : LinExt α => L.Before y x) with h | h
  · exact le_max_of_le_left (le_min (by linarith) (by linarith))
  · exact le_max_of_le_right (le_min (by linarith) (by linarith))

/-- **ACPP v2, Lemma 2.4** (Case D of BFT), from Lemma 2.1 and the inequalities (2.1)–(2.2)
of [BFT95]. -/
theorem acppLemma24 (hKL : KahnLinial) (hBFT : BFTCaseDIneq) : ACPPLemma24 := by
  intro α _ _ x y z hT hD
  refine ⟨?_, bftR_ge hT hD⟩
  obtain ⟨hS2, hq, h7⟩ := hBFT α x y z hT hD
  have hR0 := bftR_nonneg hT hD
  have hS1 : 2 * bftA1 x y z + bftA2 x y z ≤ bftS x y z := by
    unfold bftR at hR0
    linarith
  have hA2 : 0 ≤ bftA2 x y z := add_nonneg (prob_nonneg _) (prob_nonneg _)
  have hA3 : 0 ≤ bftA3 x y z := prob_nonneg _
  have hB := caseD_analytic hA2 hA3 hS1 hS2 hq h7
  have hR1 : bftR x y z ≤ 1 := by
    have := bftS_le_one (y := y) hD.1
    have hA1 : 0 ≤ bftA1 x y z := prob_nonneg _
    unfold bftR
    linarith
  have hden : (0 : ℝ) < 5 + 3 * Real.sqrt 5 := by
    have := lt_sqrt5
    linarith
  have hBe : c0 + bftR x y z / (5 + 3 * Real.sqrt 5) < Real.exp (-1) := by
    have : bftR x y z / (5 + 3 * Real.sqrt 5) ≤ 1 / (5 + 3 * Real.sqrt 5) :=
      div_le_div_of_nonneg_right hR1 hden.le
    linarith [c0_add_inv_lt_exp]
  unfold bftR at hB hBe ⊢
  exact le_max_pairBalance_of_le_half hKL hT hB hBe

end Lemma24

end PosetSharedMiddle
