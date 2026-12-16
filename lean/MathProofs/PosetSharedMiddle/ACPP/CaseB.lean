import MathProofs.PosetSharedMiddle.ACPP.CaseA
import MathProofs.PosetSharedMiddle.ACPP.CaseBIneq
import MathProofs.PosetSharedMiddle.ACPP.KSSeq

/-!
# Case B from the Kahn–Saks inequality

[BFT95, Thm. 4.2] (Case B: `y < z`, `x ∥ y`, `x ∥ z`, `h(x) ≤ h(y) ≤ h(z) ≤ h(x) + 2`)
asserts `P[f(y) < f(x)] ≥ 1/3`. The printed proof, also in [FT93, Thm. 6.2], is a sketch:
"the packed sequences … also satisfy all these conditions … the worst case occurs in Case 2
with `k = 3`". This file completes a proof from the log-concavity of the distance sequences
(`KSLogConcave`, [FT93, Thm. 2.4]); everything else is proved here.

* `caseB_height_bound`: `h(y) - h(x) ≤ 1 - 3b₁ + 2b₂`, where `a_i = P[f(y) - f(x) = i]`
  and `b_i = P[f(x) - f(y) = i]`. Since `y < z`, `W = f(z) - f(y) ≥ 1`, and `W ≥ 2` when `x`
  comes just after `y`; hence `E[W] ≥ 1 + 2b₁ + a₁ - p(-1, 2) - p(1, 1)` with
  `p(i, j) = P[f(y) - f(x) = i, f(z) - f(y) = j]`, and two adjacent swaps give
  `p(1, 1) ≤ p(-1, 2) ≤ p(-2, 1) ≤ b₂`. With `h(z) - h(x) ≤ 2` and `a₁ = b₁` this is the
  bound.
* `bftCaseB_of_logConcave`: the sequences `a`, `b` satisfy the hypotheses of
  `one_third_le_of_isLCSeq` (`CaseBIneq.lean`; log-concavity by `isLCSeq_pairSeq`,
  `KSSeq.lean`), whose conclusion `∑ b_i ≥ 1/3` is `P[f(y) < f(x)] ≥ 1/3`.
-/

namespace PosetSharedMiddle

open Finset

variable {α : Type} [PartialOrder α] [Fintype α]

/-- **The Case B height bound**: `h(y) - h(x) ≤ 1 - 3b₁ + 2b₂`. -/
theorem caseB_height_bound {x y z : α} (hT : IsBFTTriple x y z) (hB : CaseB x y z) :
    height y - height x ≤ 1 - 3 * pairSeq y x 1 + 2 * pairSeq y x 2 := by
  obtain ⟨hyz, hxy, hxz⟩ := hB
  obtain ⟨-, -, -, -, -, -, hzx⟩ := hT
  -- `p(1, 1) ≤ p(-1, 2)`: exchange `x` and `y` in `x y z`
  have hp1 : (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧ (L.1 z : ℕ) = L.1 y + 1) ≤
      prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧ (L.1 z : ℕ) = L.1 x + 1 :=
    prob_le_of_injective
      (fun L => ⟨L.1.swapAdj hxy L.2.1, by
        obtain ⟨h1, h2, h3⟩ := L.1.swapAdj_val hxy L.2.1
        have hz := h3 z hxz.ne.symm hyz.ne'
        have := L.2.2
        exact ⟨by omega, by omega⟩⟩)
      fun L L' h => Subtype.ext (LinExt.swapAdj_inj hxy L.2.1 L'.2.1 (congrArg Subtype.val h))
  -- `p(-1, 2) ≤ p(-2, 1)`: exchange `x` and `z` in `y x z`
  have hp2 : (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧ (L.1 z : ℕ) = L.1 x + 1) ≤
      prob fun L : LinExt α => (L.1 z : ℕ) = L.1 y + 1 ∧ (L.1 x : ℕ) = L.1 z + 1 :=
    prob_le_of_injective
      (fun L => ⟨L.1.swapAdj hxz L.2.2, by
        obtain ⟨h1, h2, h3⟩ := L.1.swapAdj_val hxz L.2.2
        have hy := h3 y hxy.ne.symm hyz.ne
        have := L.2.1
        exact ⟨by omega, by omega⟩⟩)
      fun L L' h => Subtype.ext (LinExt.swapAdj_inj hxz L.2.2 L'.2.2 (congrArg Subtype.val h))
  -- `p(-2, 1) ≤ b₂`
  have hp3 : (prob fun L : LinExt α => (L.1 z : ℕ) = L.1 y + 1 ∧ (L.1 x : ℕ) = L.1 z + 1) ≤
      pairSeq y x 2 :=
    prob_mono fun L hL => by
      show (L.1 x : ℕ) = L.1 y + 2
      omega
  -- `E[W] ≥ 1 + 2b₁ + a₁ - p(-1, 2) - p(1, 1)`
  have hW : 1 + 2 * pairSeq y x 1 + pairSeq x y 1 -
      (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧ (L.1 z : ℕ) = L.1 x + 1) -
      (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧ (L.1 z : ℕ) = L.1 y + 1) ≤
      height z - height y := by
    unfold pairSeq
    rw [height_sub, ← expect_ind, ← expect_ind, ← expect_ind, ← expect_ind,
      ← expect_const_mul, ← expect_const (α := α) (1 : ℝ), ← expect_add, ← expect_add,
      ← expect_sub, ← expect_sub]
    refine expect_mono fun L => ?_
    have hlt : (L.1 y : ℕ) < L.1 z := L.before_of_lt hyz
    have hxz' : (L.1 x : ℕ) ≠ L.1 z := pos_ne_of_ne L hxz.ne
    have hxy' : (L.1 x : ℕ) ≠ L.1 y := pos_ne_of_ne L hxy.ne
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (L.1 z : ℕ) = L.1 y + d := ⟨(L.1 z : ℕ) - L.1 y, by omega⟩
    have hWd : ((L.1 z : ℕ) : ℝ) - ((L.1 y : ℕ) : ℝ) = d := by
      rw [hd]
      push_cast
      ring
    rw [hWd]
    simp only [ind]
    split_ifs <;> norm_num <;> (norm_cast; omega)
  have h11 : pairSeq x y 1 = pairSeq y x 1 := prob_succ_eq_prob_succ hxy
  linarith

/-- **[BFT95, Theorem 4.2] from the Kahn–Saks inequality.** -/
theorem bftCaseB_of_logConcave (hKS : KSLogConcave) : BFTCaseB := by
  intro β _ _ x y z hT hB
  have hxy : Incomp x y := hB.2.1
  have h := one_third_le_of_isLCSeq (isLCSeq_pairSeq hKS hxy) (isLCSeq_pairSeq hKS hxy.symm)
    (N := Fintype.card β)
    (fun _ hi => pairSeq_eq_zero y x hi) (prob_succ_eq_prob_succ hxy)
    (pairSeq_one_pos hxy.symm)
    (by rw [sum_pairSeq, sum_pairSeq]; exact prob_before_add hxy.ne)
    (pairSeq_two_add_le hxy)
    (by rw [← height_sub_eq_sum hxy.ne]; exact caseB_height_bound hT hB)
  rwa [sum_pairSeq] at h

end PosetSharedMiddle
