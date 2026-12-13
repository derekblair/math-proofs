import MathProofs.PosetSharedMiddle.ACPP.CaseD

/-!
# [BFT95, §5]: the Case D inequalities (2.1)–(2.2) of ACPP v2

ACPP v2 cites, for a BFT triple `(x, y, z)` in Case D, "the inequalities in
[BFT95, (5.2), (5.5), (5.7)–(5.8)]": `2a₁ + a₂ ≤ S`, `4a₁a₃ ≤ a₂²`,
`7 ≤ 9S + 7a₁ + 3a₂ + 3a₃` and `2a₂ + 2a₃ ≤ S` (`BFTCaseDIneq`; the first is `bftR_nonneg`).
This file derives them as [BFT95, §5] does. BFT write `X = B + B'` (here `bftS`),
`x₁ = p(1,1)`, `x₂ = p(1,2) + p(2,1)`, `x₃ = p(2,2)` (here `bftA1`, `bftA2`, `bftA3`), and
`x₄ = p(1,3) + p(3,1)`, `x₅ = p(2,3) + p(3,2)`, `x₆ = p(1,4) + p(4,1)` (`bftX4`, `bftX5`,
`bftX6`).

* (5.1), `4 ≤ 5X + 4x₁ + 2x₂ + 2x₃ + x₅`, from `h(z) - h(x) ≤ 2` (`bftIneq51`). BFT bound
  `∑ (i + j) p(i, j)` from below cell by cell and use `p(-1, j) = p(1, j - 1)` and
  `p(j, -1) = p(j - 1, 1)`; here the bound is a pointwise inequality between random variables
  (`bftIneq51_pointwise`), and its expectation gives (5.1).
* [BFT95, Lemma 5.1], `p(2,3) ≤ p(1,3) + p(1,4)`, by BFT's injection (`bftLemma51`), its
  mirror image `p(3,2) ≤ p(4,1) + p(3,1)` (`bftLemma51'`), and (5.3), `x₅ ≤ x₄ + x₆`
  (`bftIneq53`).
* (5.4), `X + x₁ + ⋯ + x₆ ≤ 1` (`bftIneq54`).
* (5.6)–(5.8) by adding (`bftIneq56`, `bftIneq57`, `bftIneq58`). These need no hypothesis.
* (5.5), `x₁x₃ ≤ x₂²/4`, from [BFT95, Theorem 3.2] (`bftIneq55`; the hypothesis
  `BFTCrossProduct`), which gives `BFTCaseDIneq` (`bftCaseDIneq_of_crossProduct`). Of the
  three inequalities in `BFTCaseDIneq`, only (5.5) uses `BFTCrossProduct`.
-/

namespace PosetSharedMiddle

universe u

section Events

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- The event of `p(i, j)` (`bftP`): `f(y) - f(x) = i` and `f(z) - f(y) = j`. -/
def bftE (x y z : α) (i j : ℤ) (L : LinExt α) : Prop :=
  ((L.1 y : ℕ) : ℤ) - (L.1 x : ℕ) = i ∧ ((L.1 z : ℕ) : ℤ) - (L.1 y : ℕ) = j

/-- The event of `p(i, j) + p(j, i)`. -/
def bftE₂ (x y z : α) (i j : ℤ) (L : LinExt α) : Prop :=
  bftE x y z i j L ∨ bftE x y z j i L

/-- The event `f(y) < f(x)` or `f(z) < f(y)`, of probability `X` in Case D. -/
def bftNeg (x y z : α) (L : LinExt α) : Prop :=
  (L.1 y : ℕ) < L.1 x ∨ (L.1 z : ℕ) < L.1 y

/-- [BFT95, §5]: `x₄ = p(1, 3) + p(3, 1)`. -/
noncomputable def bftX4 (x y z : α) : ℝ :=
  bftP x y z 1 3 + bftP x y z 3 1

/-- [BFT95, §5]: `x₅ = p(2, 3) + p(3, 2)`. -/
noncomputable def bftX5 (x y z : α) : ℝ :=
  bftP x y z 2 3 + bftP x y z 3 2

/-- [BFT95, §5]: `x₆ = p(1, 4) + p(4, 1)`. -/
noncomputable def bftX6 (x y z : α) : ℝ :=
  bftP x y z 1 4 + bftP x y z 4 1

theorem prob_bftE (x y z : α) (i j : ℤ) : prob (bftE x y z i j) = bftP x y z i j :=
  rfl

theorem prob_bftE₂ (x y z : α) (i j : ℤ) (h : i ≠ j) :
    prob (bftE₂ x y z i j) = bftP x y z i j + bftP x y z j i := by
  show prob (fun L => bftE x y z i j L ∨ bftE x y z j i L) =
    prob (bftE x y z i j) + prob (bftE x y z j i)
  exact prob_or_of_disjoint fun L hL => h (by unfold bftE at hL; omega)

/-- `P[f(y) < f(x) or f(z) < f(y)] = X` when `x ≺ z`, since the two events are disjoint. -/
theorem prob_bftNeg {x y z : α} (hxz : x < z) : prob (bftNeg x y z) = bftS x y z := by
  unfold bftS
  rw [← prob_or_of_disjoint fun L (h : L.Before y x ∧ L.Before z y) =>
    LinExt.before_asymm (L.before_trans h.2 h.1) (L.before_of_lt hxz)]
  rfl

end Events

/-! ### (5.1) -/

section Ineq51

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- The pointwise form of [BFT95, (5.1)]. With `i = f(y) - f(x)` and `j = f(z) - f(y)`, which
are nonzero with `i + j ≥ 1` because `x ≺ z`,
`i + j ≥ 6 - 5[i < 0 or j < 0] - 4[(1,1)] - 3[(1,2),(2,1)] - 2[(2,2)] - 2[(1,3),(3,1)]
  - [(2,3),(3,2)] - [(1,4),(4,1)] + [(-1,3),(3,-1)] + 2[(-1,4),(4,-1)] + 3[(-1,5),(5,-1)]`,
where `[(a,b),(c,d)]` is the indicator of `(i, j) ∈ {(a,b),(c,d)}`. BFT's lower bound for
`∑ (i + j) p(i, j)` is the expectation of the right-hand side. -/
theorem bftIneq51_pointwise {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x < z)
    (L : LinExt α) :
    6 - 5 * ind (bftNeg x y z) L - 4 * ind (bftE x y z 1 1) L - 3 * ind (bftE₂ x y z 1 2) L -
        2 * ind (bftE x y z 2 2) L - 2 * ind (bftE₂ x y z 1 3) L - ind (bftE₂ x y z 2 3) L -
        ind (bftE₂ x y z 1 4) L + ind (bftE₂ x y z (-1) 3) L +
        2 * ind (bftE₂ x y z (-1) 4) L + 3 * ind (bftE₂ x y z (-1) 5) L ≤
      ((L.1 z : ℕ) : ℝ) - (L.1 x : ℕ) := by
  have h1 := pos_ne_of_ne L hxy
  have h2 := pos_ne_of_ne L hyz
  have h3 : (L.1 x : ℕ) < L.1 z := L.before_of_lt hxz
  obtain ⟨i, hi⟩ : ∃ i : ℤ, ((L.1 y : ℕ) : ℤ) - (L.1 x : ℕ) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((L.1 z : ℕ) : ℤ) - (L.1 y : ℕ) = j := ⟨_, rfl⟩
  have hR : ((L.1 z : ℕ) : ℝ) - (L.1 x : ℕ) = ((i + j : ℤ) : ℝ) := by
    rw [← hi, ← hj]
    push_cast
    ring
  rw [hR]
  have hij : 1 ≤ i + j := by omega
  have hij' : (1 : ℝ) ≤ ((i + j : ℤ) : ℝ) := by exact_mod_cast hij
  rcases (show i < 0 ∨ j < 0 ∨ (0 < i ∧ 0 < j) by omega) with hneg | hneg | ⟨hip, hjp⟩
  · -- `i < 0`: only `[i < 0 or j < 0]` and the cells `(-1, j)` can be nonzero.
    by_cases hm : i = -1 ∧ j ≤ 5
    · obtain ⟨rfl, hj5⟩ := hm
      rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl <;>
      · simp (disch := (simp only [bftNeg, bftE₂, bftE]; omega)) only [ind_of, ind_of_not]
        norm_num
    · simp (disch := (simp only [bftNeg, bftE₂, bftE]; omega)) only [ind_of, ind_of_not]
      linarith
  · -- `j < 0`: only `[i < 0 or j < 0]` and the cells `(i, -1)` can be nonzero.
    by_cases hm : j = -1 ∧ i ≤ 5
    · obtain ⟨rfl, hi5⟩ := hm
      rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl <;>
      · simp (disch := (simp only [bftNeg, bftE₂, bftE]; omega)) only [ind_of, ind_of_not]
        norm_num
    · simp (disch := (simp only [bftNeg, bftE₂, bftE]; omega)) only [ind_of, ind_of_not]
      linarith
  · -- `i, j ≥ 1`: the bound is `min(i + j, 6)`.
    by_cases h6 : 6 ≤ i + j
    · have h6' : (6 : ℝ) ≤ ((i + j : ℤ) : ℝ) := by exact_mod_cast h6
      simp (disch := (simp only [bftNeg, bftE₂, bftE]; omega)) only [ind_of_not]
      linarith
    · rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl <;>
      · simp (disch := (simp only [bftNeg, bftE₂, bftE]; omega)) only [ind_of, ind_of_not]
        norm_num

/-- **[BFT95, (5.1)]**: `4 ≤ 5X + 4x₁ + 2x₂ + 2x₃ + x₅`, in the form
`4 + 2x₆ ≤ 5X + 4x₁ + 2x₂ + 2x₃ + x₅` that BFT's computation gives before they use
`x₆ ≥ 0`. -/
theorem bftIneq51 {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    4 + 2 * bftX6 x y z ≤ 5 * bftS x y z + 4 * bftA1 x y z + 2 * bftA2 x y z +
      2 * bftA3 x y z + bftX5 x y z := by
  obtain ⟨hxy, hxz, hyz, -, -, -, hzx⟩ := hT
  obtain ⟨hlt, hixy, hiyz⟩ := hD
  have hE := expect_mono (bftIneq51_pointwise hxy hyz hlt)
  rw [← height_sub] at hE
  simp only [expect_add, expect_sub, expect_const_mul, expect_const, expect_ind] at hE
  rw [prob_bftNeg hlt, prob_bftE, prob_bftE, prob_bftE₂ x y z 1 2 (by norm_num),
    prob_bftE₂ x y z 1 3 (by norm_num), prob_bftE₂ x y z 2 3 (by norm_num),
    prob_bftE₂ x y z 1 4 (by norm_num), prob_bftE₂ x y z (-1) 3 (by norm_num),
    prob_bftE₂ x y z (-1) 4 (by norm_num), prob_bftE₂ x y z (-1) 5 (by norm_num)] at hE
  -- `p(-1, j) = p(1, j - 1)` and `p(j, -1) = p(j - 1, 1)`, by swapping.
  have s3 : bftP x y z (-1) 3 = bftP x y z 1 2 := by
    rw [bftP_neg_one_left hixy hxz.symm hyz.symm]; norm_num
  have s4 : bftP x y z (-1) 4 = bftP x y z 1 3 := by
    rw [bftP_neg_one_left hixy hxz.symm hyz.symm]; norm_num
  have s5 : bftP x y z (-1) 5 = bftP x y z 1 4 := by
    rw [bftP_neg_one_left hixy hxz.symm hyz.symm]; norm_num
  have t3 : bftP x y z 3 (-1) = bftP x y z 2 1 := by
    rw [bftP_neg_one_right hiyz hxy hxz]; norm_num
  have t4 : bftP x y z 4 (-1) = bftP x y z 3 1 := by
    rw [bftP_neg_one_right hiyz hxy hxz]; norm_num
  have t5 : bftP x y z 5 (-1) = bftP x y z 4 1 := by
    rw [bftP_neg_one_right hiyz hxy hxz]; norm_num
  unfold bftA1 bftA2 bftA3 bftX5 bftX6
  linarith

end Ineq51

/-! ### Lemma 5.1 and (5.3) -/

section Lemma51

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- **[BFT95, Lemma 5.1]**: `p(2, 3) ≤ p(1, 3) + p(1, 4)`. BFT's proof: "For a linear
extension `λ` in `A`, there is exactly one element `w` with `x < w < y` in `λ`. If `x ∥ w` in
`P`, then swap `x` and `w` to obtain a linear extension in `A₁`. If not, then `w ∥ y` in `P`,
so we may swap `w` and `y` to obtain a linear extension in `A₂`. The map described is clearly
an injection." The two swaps are injective (`prob_le_of_swap_next`,
`prob_le_of_swap_prev`). -/
theorem bftLemma51 {x y z : α} (hxy : Incomp x y) (hxz : x ≠ z) (hyz : y ≠ z) :
    bftP x y z 2 3 ≤ bftP x y z 1 3 + bftP x y z 1 4 := by
  show prob (bftE x y z 2 3) ≤ prob (bftE x y z 1 3) + prob (bftE x y z 1 4)
  calc prob (bftE x y z 2 3)
      ≤ prob (fun L => bftE x y z 2 3 L ∧ ∃ w, Incomp x w ∧ (L.1 w : ℕ) = L.1 x + 1) +
          prob (fun L => bftE x y z 2 3 L ∧ ∃ w, Incomp w y ∧ (L.1 y : ℕ) = L.1 w + 1) := by
        refine (prob_mono fun L hL => ?_).trans (prob_or_le _ _)
        have h2 : (L.1 y : ℕ) = L.1 x + 2 := by
          unfold bftE at hL
          omega
        rcases L.exists_incomp_between hxy.1 h2 with h | h
        · exact Or.inl ⟨hL, h⟩
        · exact Or.inr ⟨hL, h⟩
    _ ≤ prob (bftE x y z 1 3) + prob (bftE x y z 1 4) := by
        refine add_le_add (prob_le_of_swap_next fun L w hxw hadj hL => ?_)
          (prob_le_of_swap_prev fun L w hwy hadj hL => ?_)
        · -- swap `x` and `w`: now `f(y) - f(x) = 1`, `f(z) - f(y) = 3`
          obtain ⟨h1, -, h3⟩ := L.swapAdj_val hxw hadj
          unfold bftE at hL ⊢
          have hyw : y ≠ w := by
            rintro rfl
            omega
          have hzw : z ≠ w := by
            rintro rfl
            omega
          have := h3 y hxy.ne.symm hyw
          have := h3 z hxz.symm hzw
          omega
        · -- swap `w` and `y`: now `f(y) - f(x) = 1`, `f(z) - f(y) = 4`
          obtain ⟨-, h2, h3⟩ := L.swapAdj_val hwy hadj
          unfold bftE at hL ⊢
          have hxw : x ≠ w := by
            rintro rfl
            omega
          have hzw : z ≠ w := by
            rintro rfl
            omega
          have := h3 x hxw hxy.ne
          have := h3 z hzw hyz.symm
          omega

/-- [BFT95, §5]: "Similarly we have `p(3, 2) ≤ p(3, 1) + p(4, 1)`": the element `w` between
`y` and `z` is incomparable to `y` (swap them: `(4, 1)`), or else to `z` (swap them:
`(3, 1)`). -/
theorem bftLemma51' {x y z : α} (hyz : Incomp y z) (hxy : x ≠ y) (hxz : x ≠ z) :
    bftP x y z 3 2 ≤ bftP x y z 4 1 + bftP x y z 3 1 := by
  show prob (bftE x y z 3 2) ≤ prob (bftE x y z 4 1) + prob (bftE x y z 3 1)
  calc prob (bftE x y z 3 2)
      ≤ prob (fun L => bftE x y z 3 2 L ∧ ∃ w, Incomp y w ∧ (L.1 w : ℕ) = L.1 y + 1) +
          prob (fun L => bftE x y z 3 2 L ∧ ∃ w, Incomp w z ∧ (L.1 z : ℕ) = L.1 w + 1) := by
        refine (prob_mono fun L hL => ?_).trans (prob_or_le _ _)
        have h2 : (L.1 z : ℕ) = L.1 y + 2 := by
          unfold bftE at hL
          omega
        rcases L.exists_incomp_between hyz.1 h2 with h | h
        · exact Or.inl ⟨hL, h⟩
        · exact Or.inr ⟨hL, h⟩
    _ ≤ prob (bftE x y z 4 1) + prob (bftE x y z 3 1) := by
        refine add_le_add (prob_le_of_swap_next fun L w hyw hadj hL => ?_)
          (prob_le_of_swap_prev fun L w hwz hadj hL => ?_)
        · -- swap `y` and `w`: now `f(y) - f(x) = 4`, `f(z) - f(y) = 1`
          obtain ⟨h1, -, h3⟩ := L.swapAdj_val hyw hadj
          unfold bftE at hL ⊢
          have hxw : x ≠ w := by
            rintro rfl
            omega
          have hzw : z ≠ w := by
            rintro rfl
            omega
          have := h3 x hxy hxw
          have := h3 z hyz.ne.symm hzw
          omega
        · -- swap `w` and `z`: now `f(y) - f(x) = 3`, `f(z) - f(y) = 1`
          obtain ⟨-, h2, h3⟩ := L.swapAdj_val hwz hadj
          unfold bftE at hL ⊢
          have hxw : x ≠ w := by
            rintro rfl
            omega
          have hyw : y ≠ w := by
            rintro rfl
            omega
          have := h3 x hxw hxz
          have := h3 y hyw hyz.ne
          omega

/-- **[BFT95, (5.3)]**: `x₅ ≤ x₄ + x₆`, adding Lemma 5.1 and its mirror image. -/
theorem bftIneq53 {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    bftX5 x y z ≤ bftX4 x y z + bftX6 x y z := by
  obtain ⟨hxy, hxz, hyz, -⟩ := hT
  have h1 := bftLemma51 hD.2.1 hxz hyz
  have h2 := bftLemma51' hD.2.2 hxy hxz
  unfold bftX4 bftX5 bftX6
  linarith

end Lemma51

/-! ### (5.4) -/

section Ineq54

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- **[BFT95, (5.4)]**: "Since the sum of all probability is one",
`X + x₁ + x₂ + x₃ + x₄ + x₅ + x₆ ≤ 1`: the events are disjoint when `x ≺ z`. -/
theorem bftIneq54 {x y z : α} (hxz : x < z) :
    bftS x y z + bftA1 x y z + bftA2 x y z + bftA3 x y z + bftX4 x y z + bftX5 x y z +
      bftX6 x y z ≤ 1 := by
  have h : prob (bftNeg x y z) + (prob (bftE x y z 1 1) + (prob (bftE₂ x y z 1 2) +
      (prob (bftE x y z 2 2) + (prob (bftE₂ x y z 1 3) + (prob (bftE₂ x y z 2 3) +
        prob (bftE₂ x y z 1 4)))))) ≤ 1 := by
    rw [← prob_or_of_disjoint fun L hL => by simp only [bftE₂, bftE] at hL; omega,
      ← prob_or_of_disjoint fun L hL => by simp only [bftE₂, bftE] at hL; omega,
      ← prob_or_of_disjoint fun L hL => by simp only [bftE₂, bftE] at hL; omega,
      ← prob_or_of_disjoint fun L hL => by simp only [bftE₂, bftE] at hL; omega,
      ← prob_or_of_disjoint fun L hL => by simp only [bftE₂, bftE] at hL; omega,
      ← prob_or_of_disjoint fun L hL => by simp only [bftNeg, bftE₂, bftE] at hL; omega]
    exact prob_le_one _
  rw [prob_bftNeg hxz, prob_bftE, prob_bftE, prob_bftE₂ x y z 1 2 (by norm_num),
    prob_bftE₂ x y z 1 3 (by norm_num), prob_bftE₂ x y z 2 3 (by norm_num),
    prob_bftE₂ x y z 1 4 (by norm_num)] at h
  unfold bftA1 bftA2 bftA3 bftX4 bftX5 bftX6
  linarith

end Ineq54

/-! ### (5.6)–(5.8)

These three need no cross product: they follow from (5.1), (5.3) and (5.4). -/

section Ineq58

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- **[BFT95, (5.6)]**: "adding (5.3) and (5.4) gives" `X + x₁ + x₂ + x₃ + 2x₅ ≤ 1`. -/
theorem bftIneq56 {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    bftS x y z + bftA1 x y z + bftA2 x y z + bftA3 x y z + 2 * bftX5 x y z ≤ 1 := by
  have h53 := bftIneq53 hT hD
  have h54 := bftIneq54 (y := y) hD.1
  linarith

/-- **[BFT95, (5.7)]**: "we take 2(5.1)+(5.6) and get" `7 ≤ 9X + 7x₁ + 3x₂ + 3x₃`. This is the
last inequality of ACPP v2, (2.2). -/
theorem bftIneq57 {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    7 ≤ 9 * bftS x y z + 7 * bftA1 x y z + 3 * bftA2 x y z + 3 * bftA3 x y z := by
  have h51 := bftIneq51 hT hD
  have h56 := bftIneq56 hT hD
  have hx6 : 0 ≤ bftX6 x y z := add_nonneg (prob_nonneg _) (prob_nonneg _)
  linarith

/-- **[BFT95, (5.8)]**: "we take 4(5.6)+(5.1) and note that `x₅ ≥ 0`, to obtain"
`2x₂ + 2x₃ ≤ X`. This is the second inequality of ACPP v2, (2.1). -/
theorem bftIneq58 {x y z : α} (hT : IsBFTTriple x y z) (hD : CaseD x y z) :
    2 * bftA2 x y z + 2 * bftA3 x y z ≤ bftS x y z := by
  have h51 := bftIneq51 hT hD
  have h56 := bftIneq56 hT hD
  have hx5 : 0 ≤ bftX5 x y z := add_nonneg (prob_nonneg _) (prob_nonneg _)
  have hx6 : 0 ≤ bftX6 x y z := add_nonneg (prob_nonneg _) (prob_nonneg _)
  linarith

end Ineq58

/-! ### (5.5), and the inequalities of ACPP v2 -/

section Assembly

variable {α : Type} [PartialOrder α] [Fintype α]

/-- **[BFT95, (5.5)]**: `x₁x₃ ≤ x₂²/4`, from [BFT95, Theorem 3.2], `p(1,1)p(2,2) ≤ p(1,2)p(2,1)`
(`BFTCrossProduct`), and "`p(1,2)p(2,1) ≤ (p(1,2) + p(2,1))²/4`". This is the first inequality
of ACPP v2, (2.2), and the only one of (2.1)–(2.2) that uses `BFTCrossProduct`. -/
theorem bftIneq55 (hX : BFTCrossProduct) {x y z : α} (hT : IsBFTTriple x y z) :
    4 * bftA1 x y z * bftA3 x y z ≤ bftA2 x y z ^ 2 := by
  obtain ⟨hxy, hxz, hyz, -⟩ := hT
  have h := hX α x y z hxy hxz hyz
  unfold bftA1 bftA2 bftA3
  nlinarith [sq_nonneg (bftP x y z 1 2 - bftP x y z 2 1)]

/-- **ACPP v2, (2.1)–(2.2)** (the inequalities cited as [BFT95, (5.5), (5.7)–(5.8)]), from the
Cross Product inequality [BFT95, Theorem 3.2]: (5.8) and (5.7) are `bftIneq58` and
`bftIneq57`, and (5.5) is `bftIneq55`. -/
theorem bftCaseDIneq_of_crossProduct (hX : BFTCrossProduct) : BFTCaseDIneq :=
  fun _ _ _ _ _ _ hT hD => ⟨bftIneq58 hT hD, bftIneq55 hX hT, bftIneq57 hT hD⟩

end Assembly

end PosetSharedMiddle
