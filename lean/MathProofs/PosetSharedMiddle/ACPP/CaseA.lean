import MathProofs.PosetSharedMiddle.ACPP.Defs
import MathProofs.PosetSharedMiddle.ACPP.Swap

/-!
# [BFT95, Theorem 4.1]: Case A

* `bftCaseA`: if `x < z`, `y < z`, `x ∥ y` and `h(x) ≤ h(y) ≤ h(z) ≤ h(x) + 2`, then
  `P[f(y) < f(x)] ≥ 1/3`.
* `bftCasesAB_of_caseB`: `BFTCasesAB` from Case B ([BFT95, Theorem 4.2], `BFTCaseB`).

The proof is BFT's: with `B = P[f(y) < f(x)]` and `b = P[f(y) = f(x) + 1]`, "note that
`f(z) - f(x) ≥ 1` for every linear extension, that `Prob(f(z) - f(x) = 1) ≤ B`, and that
`Prob(f(z) - f(x) ≤ 2) ≤ B + b`. Thus we have `2 ≥ h(z) - h(x) ≥ B + 2b + 3(1 - B - b)`.
This implies that `1 ≤ 2B + b ≤ 3B`." Here `b ≤ B` because `b = P[f(x) = f(y) + 1]`, by
swapping `x` and `y` ([BFT95, (2.1)]).
-/

namespace PosetSharedMiddle

variable {α : Type} [PartialOrder α] [Fintype α]

/-- [BFT95, (2.1)], `a₁ = b₁`: `P[f(y) = f(x) + 1] = P[f(x) = f(y) + 1]` for incomparable
`x, y`, by swapping them. -/
theorem prob_succ_eq_prob_succ {x y : α} (hxy : Incomp x y) :
    (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1) =
      prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 := by
  refine prob_eq_of_swap hxy (fun L hL => hL) (fun L hadj _ => ?_) (fun L hL => hL)
    (fun L hadj _ => ?_)
  · obtain ⟨h1, h2, -⟩ := L.swapAdj_val hxy hadj
    omega
  · obtain ⟨h1, h2, -⟩ := L.swapAdj_val hxy.symm hadj
    omega

/-- **[BFT95, Theorem 4.1]** (Case A): `P[f(y) < f(x)] ≥ 1/3`. -/
theorem bftCaseA {x y z : α} (hT : IsBFTTriple x y z) (hA : CaseA x y z) :
    1 / 3 ≤ prob fun L : LinExt α => L.Before y x := by
  obtain ⟨hxz, hyz, hxy⟩ := hA
  obtain ⟨-, -, -, -, -, -, hzx⟩ := hT
  -- `f(z) - f(x) = 1` forces `y` below `x`, since `y < z`.
  have h1 : (prob fun L : LinExt α => (L.1 z : ℕ) = L.1 x + 1) ≤
      prob fun L : LinExt α => L.Before y x := by
    refine prob_mono fun L hL => ?_
    have hyz' : (L.1 y : ℕ) < L.1 z := L.before_of_lt hyz
    have hne : (L.1 y : ℕ) ≠ L.1 x := pos_ne_of_ne L hxy.ne.symm
    show (L.1 y : ℕ) < L.1 x
    omega
  -- `f(z) - f(x) ∈ {1, 2}` forces `f(y) < f(x)` or `f(y) = f(x) + 1`.
  have h2 : (prob fun L : LinExt α => (L.1 z : ℕ) = L.1 x + 1) +
      (prob fun L : LinExt α => (L.1 z : ℕ) = L.1 x + 2) ≤
      (prob fun L : LinExt α => L.Before y x) +
        prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 := by
    rw [← prob_or_of_disjoint fun L h => by omega,
      ← prob_or_of_disjoint fun L (h : L.Before y x ∧ _) => by
        have : (L.1 y : ℕ) < L.1 x := h.1
        omega]
    refine prob_mono fun L hL => ?_
    have hyz' : (L.1 y : ℕ) < L.1 z := L.before_of_lt hyz
    have hne : (L.1 y : ℕ) ≠ L.1 x := pos_ne_of_ne L hxy.ne.symm
    by_cases hb : (L.1 y : ℕ) < L.1 x
    · exact Or.inl hb
    · right
      omega
  -- `b = P[f(x) = f(y) + 1] ≤ B`.
  have h3 : (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1) ≤
      prob fun L : LinExt α => L.Before y x := by
    rw [prob_succ_eq_prob_succ hxy]
    refine prob_mono fun L hL => ?_
    show (L.1 y : ℕ) < L.1 x
    omega
  -- `h(z) - h(x) ≥ 3 - 2 P[f(z) - f(x) = 1] - P[f(z) - f(x) = 2]`.
  have h4 : 3 - 2 * (prob fun L : LinExt α => (L.1 z : ℕ) = L.1 x + 1) -
      (prob fun L : LinExt α => (L.1 z : ℕ) = L.1 x + 2) ≤ height z - height x := by
    rw [height_sub, ← expect_ind, ← expect_ind, ← expect_const_mul, ← expect_const (α := α) (3 : ℝ),
      ← expect_sub, ← expect_sub]
    refine expect_mono fun L => ?_
    have hlt : (L.1 x : ℕ) < L.1 z := L.before_of_lt hxz
    by_cases hE1 : (L.1 z : ℕ) = L.1 x + 1
    · have hE2 : ¬ (L.1 z : ℕ) = L.1 x + 2 := by omega
      rw [ind_of hE1, ind_of_not hE2]
      have : ((L.1 z : ℕ) : ℝ) = (L.1 x : ℕ) + 1 := by exact_mod_cast hE1
      linarith
    · by_cases hE2 : (L.1 z : ℕ) = L.1 x + 2
      · rw [ind_of_not hE1, ind_of hE2]
        have : ((L.1 z : ℕ) : ℝ) = (L.1 x : ℕ) + 2 := by exact_mod_cast hE2
        linarith
      · rw [ind_of_not hE1, ind_of_not hE2]
        have h3' : (L.1 x : ℕ) + 3 ≤ (L.1 z : ℕ) := by omega
        have : ((L.1 x : ℕ) : ℝ) + 3 ≤ (L.1 z : ℕ) := by exact_mod_cast h3'
        linarith
  linarith

/-- `BFTCasesAB` from Case B: Case A is `bftCaseA`. -/
theorem bftCasesAB_of_caseB (hB : BFTCaseB) : BFTCasesAB := by
  intro β _ _ x y z hT hAB
  rcases hAB with hA | hB'
  · exact bftCaseA hT hA
  · exact hB β x y z hT hB'

end PosetSharedMiddle
