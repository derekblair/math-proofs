import MathProofs.PosetSharedMiddle.ACPP.Shift
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The distance sequences of a pair

For elements `x, y` of a finite poset, `pairSeq x y i = P[f(y) - f(x) = i]`. For a fixed
ordered pair `(x, y)` of incomparable elements, [BFT95, §2] and [FT93, §2] write
`a_i = pairSeq x y i` and `b_i = pairSeq y x i`. This file proves the properties of these
sequences that the proof of Case B uses, other than log-concavity (`KSLogConcave`,
`Defs.lean`) and `a₁ = b₁` (`prob_succ_eq_prob_succ`, `CaseA.lean`):

* `pairSeq_eq_zero`: `a_i = 0` for `i ≥ |P|`;
* `sum_pairSeq`: `∑_{i ≥ 1} a_i = P[f(x) < f(y)]`;
* `height_sub_eq_sum`: `h(y) - h(x) = ∑ i (a_i - b_i)`;
* `pairSeq_noGap`, [BFT95, (2.2)]: `a_i = 0 → a_{i+1} = 0` for `i ≥ 1` (an element between
  `x` and `y` can be moved out: `exists_pairSeq_pred`);
* `pairSeq_one_pos`: `a₁ > 0`;
* `pairSeq_two_add_le`, [BFT95, (2.4)]: `a₂ + b₂ ≤ a₁ + b₁`, by four injections into
  disjoint events.
-/

namespace PosetSharedMiddle

open Finset

universe u

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- `P[f(y) - f(x) = i]`: the probability that `y` comes exactly `i` places after `x`. -/
noncomputable def pairSeq (x y : α) (i : ℕ) : ℝ :=
  prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + i

theorem pairSeq_nonneg (x y : α) (i : ℕ) : 0 ≤ pairSeq x y i :=
  prob_nonneg _

theorem pairSeq_eq_zero (x y : α) {i : ℕ} (hi : Fintype.card α ≤ i) : pairSeq x y i = 0 :=
  prob_eq_zero_of_forall_not fun L hL => by
    have := (L.1 y).isLt
    omega

/-- Elements at different positions are different. -/
theorem ne_of_pos_ne (L : LinExt α) {u v : α} (h : (L.1 u : ℕ) ≠ L.1 v) : u ≠ v := by
  rintro rfl
  exact h rfl

/-! ### Sums -/

/-- For each `L`, `∑_{1 ≤ i < |P|} g(i) [f(y) - f(x) = i] = [f(x) < f(y)] g(f(y) - f(x))`. -/
theorem sum_mul_ind_pairSeq (L : LinExt α) (x y : α) (g : ℕ → ℝ) :
    ∑ i ∈ Ico 1 (Fintype.card α), g i * ind (fun L : LinExt α => (L.1 y : ℕ) = L.1 x + i) L =
      ind (fun L : LinExt α => L.Before x y) L * g ((L.1 y : ℕ) - L.1 x) := by
  by_cases h : L.Before x y
  · have h' : (L.1 x : ℕ) < L.1 y := h
    obtain ⟨d, hd⟩ : ∃ d, (L.1 y : ℕ) - L.1 x = d := ⟨_, rfl⟩
    rw [ind_of h, one_mul, hd, sum_eq_single d]
    · rw [ind_of (E := fun M : LinExt α => (M.1 y : ℕ) = M.1 x + d) (L := L) (by omega),
        mul_one]
    · intro i _ hne
      rw [ind_of_not (E := fun M : LinExt α => (M.1 y : ℕ) = M.1 x + i) (L := L) (by omega),
        mul_zero]
    · intro hnot
      exfalso
      apply hnot
      have := (L.1 y).isLt
      rw [mem_Ico]
      omega
  · have h' : ¬ (L.1 x : ℕ) < L.1 y := h
    rw [ind_of_not h, zero_mul]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_Ico] at hi
    rw [ind_of_not (E := fun M : LinExt α => (M.1 y : ℕ) = M.1 x + i) (L := L) (by omega),
      mul_zero]

/-- `∑_{i ≥ 1} P[f(y) - f(x) = i] = P[f(x) < f(y)]`. -/
theorem sum_pairSeq (x y : α) :
    ∑ i ∈ Ico 1 (Fintype.card α), pairSeq x y i = prob fun L : LinExt α => L.Before x y := by
  unfold pairSeq
  simp_rw [← expect_ind]
  rw [← expect_sum]
  congr 1
  funext L
  simpa only [one_mul, mul_one] using sum_mul_ind_pairSeq L x y fun _ => 1

/-- `∑_{i ≥ 1} i P[f(y) - f(x) = i] = E[(f(y) - f(x))⁺]`. -/
theorem sum_mul_pairSeq (x y : α) :
    ∑ i ∈ Ico 1 (Fintype.card α), (i : ℝ) * pairSeq x y i =
      expect fun L : LinExt α =>
        ind (fun L : LinExt α => L.Before x y) L * (((L.1 y : ℕ) - L.1 x : ℕ) : ℝ) := by
  unfold pairSeq
  simp_rw [← expect_ind, ← expect_const_mul]
  rw [← expect_sum]
  congr 1
  funext L
  exact sum_mul_ind_pairSeq L x y fun i => (i : ℝ)

/-- [BFT95, Lemma 2.1]: the height of the pair, `h(y) - h(x) = ∑ i (a_i - b_i)`. -/
theorem height_sub_eq_sum {x y : α} (hxy : x ≠ y) :
    height y - height x =
      ∑ i ∈ Ico 1 (Fintype.card α), (i : ℝ) * pairSeq x y i -
        ∑ i ∈ Ico 1 (Fintype.card α), (i : ℝ) * pairSeq y x i := by
  rw [height_sub, sum_mul_pairSeq, sum_mul_pairSeq, ← expect_sub]
  congr 1
  funext L
  have hne := pos_ne_of_ne L hxy
  by_cases h : L.Before x y
  · have h' : (L.1 x : ℕ) < L.1 y := h
    have h2 : ¬ L.Before y x := fun h2 => by
      have : (L.1 y : ℕ) < L.1 x := h2
      omega
    rw [ind_of h, ind_of_not h2, Nat.cast_sub h'.le]
    ring
  · have h' : (L.1 y : ℕ) < L.1 x := by
      have : ¬ (L.1 x : ℕ) < L.1 y := h
      omega
    rw [ind_of_not h, ind_of (show L.Before y x from h'), Nat.cast_sub h'.le]
    ring

/-! ### No internal zeros -/

/-- [BFT95, (2.2)]: if `y` is `i + 1 ≥ 2` places after `x` in some linear extension, then it
is `i` places after `x` in another. If some element strictly between `x` and `y` is above
`x`, the last one, `m`, is incomparable to every later element up to `y`, and moves to the
place of `y`; otherwise the element just after `x` is incomparable to `x`, and swaps with it. -/
theorem exists_pairSeq_pred {x y : α} (hxy : Incomp x y) {L : LinExt α} {i : ℕ} (hi : 1 ≤ i)
    (hL : (L.1 y : ℕ) = L.1 x + (i + 1)) : ∃ L' : LinExt α, (L'.1 y : ℕ) = L'.1 x + i := by
  classical
  set S := univ.filter fun w : α => (L.1 x : ℕ) < L.1 w ∧ (L.1 w : ℕ) < L.1 y ∧ x ≤ w
    with hSdef
  by_cases hS : S.Nonempty
  · obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (fun w => (L.1 w : ℕ)) hS
    rw [hSdef, mem_filter] at hmS
    obtain ⟨-, hxm, hmy, hxm'⟩ := hmS
    have hinc : ∀ w, (L.1 m : ℕ) < L.1 w → (L.1 w : ℕ) ≤ L.1 y → Incomp m w := by
      intro w h1 h2
      refine ⟨fun hmw => ?_, fun hwm => ?_⟩
      · have hxw : x ≤ w := hxm'.trans hmw
        rcases Nat.lt_or_ge (L.1 w) (L.1 y) with h3 | h3
        · have := hmax w (by rw [hSdef, mem_filter]; exact ⟨mem_univ _, by omega, h3, hxw⟩)
          omega
        · have hwy : w = y := L.1.injective (Fin.ext (by omega))
          exact hxy.1 (hwy ▸ hxw)
      · have : (L.1 w : ℕ) ≤ L.1 m := L.2.monotone hwm
        omega
    obtain ⟨L', -, hlt, -, hmid⟩ := L.exists_moveRight m (L.1 y).isLt hmy.le hinc
    refine ⟨L', ?_⟩
    have h1 := hlt x hxm
    have h2 := hmid y hmy le_rfl
    omega
  · have hlt : (L.1 x : ℕ) + 1 < Fintype.card α := by
      have := (L.1 y).isLt
      omega
    set w := L.1.symm ⟨L.1 x + 1, hlt⟩ with hwdef
    have hw : (L.1 w : ℕ) = L.1 x + 1 := by rw [hwdef, Equiv.apply_symm_apply]
    have hxw : Incomp x w := by
      refine ⟨fun hle => hS ⟨w, ?_⟩, fun hle => ?_⟩
      · rw [hSdef, mem_filter]
        exact ⟨mem_univ _, by omega, by omega, hle⟩
      · have : (L.1 w : ℕ) ≤ L.1 x := L.2.monotone hle
        omega
    obtain ⟨h1, -, h3⟩ := L.swapAdj_val hxw hw
    refine ⟨L.swapAdj hxw hw, ?_⟩
    have hyw : y ≠ w := by
      rintro rfl
      omega
    have := h3 y hxy.ne.symm hyw
    omega

/-- [BFT95, (2.2)]: `a_i = 0 → a_{i+1} = 0` for `i ≥ 1`. -/
theorem pairSeq_noGap {x y : α} (hxy : Incomp x y) {i : ℕ} (hi : 1 ≤ i)
    (h : pairSeq x y i = 0) : pairSeq x y (i + 1) = 0 := by
  by_contra hne
  obtain ⟨L, hL⟩ : ∃ L : LinExt α, (L.1 y : ℕ) = L.1 x + (i + 1) := by
    by_contra hnot
    exact hne (prob_eq_zero_of_forall_not fun L hL => hnot ⟨L, hL⟩)
  have := prob_pos_of_exists (exists_pairSeq_pred hxy hi hL)
  exact this.ne' h

private theorem exists_pairSeq_one {x y : α} (hxy : Incomp x y) :
    ∀ d : ℕ, ∀ L : LinExt α, (L.1 y : ℕ) = L.1 x + (d + 1) →
      ∃ L' : LinExt α, (L'.1 y : ℕ) = L'.1 x + 1
  | 0, L, hL => ⟨L, hL⟩
  | d + 1, L, hL => by
    obtain ⟨L', hL'⟩ := exists_pairSeq_pred hxy (by omega) hL
    exact exists_pairSeq_one hxy d L' hL'

/-- `a₁ > 0`: `y` comes just after `x` in some linear extension. -/
theorem pairSeq_one_pos {x y : α} (hxy : Incomp x y) : 0 < pairSeq x y 1 := by
  obtain ⟨L, hL⟩ := exists_before hxy.2
  have hL' : (L.1 x : ℕ) < L.1 y := hL
  exact prob_pos_of_exists
    (exists_pairSeq_one hxy ((L.1 y : ℕ) - L.1 x - 1) L (by omega))

/-! ### [BFT95, (2.4)] -/

/-- `a₂ ≤ P[f(y) = f(x) + 1, the element after y is above x] +
P[f(x) = f(y) + 1, the element before y is incomparable to x]`: the element between `x` and
`y` is incomparable to `x` (swap it with `x`, then swap `x` and `y`), or above `x` and then
incomparable to `y` (swap it with `y`). -/
theorem pairSeq_two_le {x y : α} (hxy : Incomp x y) :
    pairSeq x y 2 ≤
      (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
        ∃ v, x ≤ v ∧ (L.1 v : ℕ) = L.1 y + 1) +
      prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
        ∃ v, Incomp v x ∧ (L.1 y : ℕ) = L.1 v + 1 := by
  unfold pairSeq
  calc (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 2)
      ≤ (prob fun L : LinExt α => ((L.1 y : ℕ) = L.1 x + 2 ∧
            ∀ v, (L.1 v : ℕ) = L.1 x + 1 → x ≤ v) ∧
            ∃ w, Incomp w y ∧ (L.1 y : ℕ) = L.1 w + 1) +
          prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 2 ∧
            ∃ w, Incomp x w ∧ (L.1 w : ℕ) = L.1 x + 1 := by
        refine (prob_mono fun L hL => ?_).trans (prob_or_le _ _)
        have hlt : (L.1 x : ℕ) + 1 < Fintype.card α := by
          have := (L.1 y).isLt
          omega
        set m := L.1.symm ⟨L.1 x + 1, hlt⟩ with hmdef
        have hm : (L.1 m : ℕ) = L.1 x + 1 := by rw [hmdef, Equiv.apply_symm_apply]
        by_cases hxm : Incomp x m
        · exact Or.inr ⟨hL, m, hxm, hm⟩
        · have hmx : ¬ m ≤ x := fun hle => by
            have : (L.1 m : ℕ) ≤ L.1 x := L.2.monotone hle
            omega
          have hxm' : x ≤ m := by
            by_contra hn
            exact hxm ⟨hn, hmx⟩
          refine Or.inl ⟨⟨hL, fun v hv => ?_⟩, m,
            ⟨fun hmy => hxy.1 (hxm'.trans hmy), fun hym => ?_⟩, by omega⟩
          · have : v = m := L.1.injective (Fin.ext (by omega))
            rw [this]
            exact hxm'
          · have : (L.1 y : ℕ) ≤ L.1 m := L.2.monotone hym
            omega
    _ ≤ (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
            ∃ v, x ≤ v ∧ (L.1 v : ℕ) = L.1 y + 1) +
          prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
            ∃ v, Incomp v x ∧ (L.1 y : ℕ) = L.1 v + 1 := by
        refine add_le_add (prob_le_of_swap_prev fun L w hwy hadj hL => ?_) ?_
        · -- swap `w` and `y`: `y` is now just after `x`, and `w`, above `x`, just after `y`
          obtain ⟨-, h2, h3⟩ := L.swapAdj_val hwy hadj
          obtain ⟨hL2, hup⟩ := hL
          have hxw : x ≠ w := ne_of_pos_ne L (by omega)
          have hx := h3 x hxw hxy.ne
          refine ⟨by omega, w, hup w (by omega), ?_⟩
          rw [LinExt.swapAdj_apply_left]
          omega
        · -- swap `x` with the element `w` after it, then `x` with `y`
          calc (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 2 ∧
                ∃ w, Incomp x w ∧ (L.1 w : ℕ) = L.1 x + 1)
              ≤ prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
                  ∃ v, Incomp v x ∧ (L.1 x : ℕ) = L.1 v + 1 := by
                refine prob_le_of_swap_next fun L w hxw hadj hL => ?_
                obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hxw hadj
                have hyw : y ≠ w := by
                  rintro rfl
                  omega
                have hy := h3 y hxy.ne.symm hyw
                exact ⟨by omega, w, hxw.symm, by omega⟩
            _ ≤ prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
                  (∃ v, Incomp v x ∧ (L.1 x : ℕ) = L.1 v + 1) ∧
                  ∃ w, Incomp x w ∧ (L.1 w : ℕ) = L.1 x + 1 :=
                prob_mono fun L hL => ⟨hL.1, hL.2, y, hxy, hL.1⟩
            _ ≤ prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
                  ∃ v, Incomp v x ∧ (L.1 y : ℕ) = L.1 v + 1 := by
                have h := prob_le_of_swap_next (a := x)
                  (E := fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
                    ∃ v, Incomp v x ∧ (L.1 x : ℕ) = L.1 v + 1)
                  (E' := fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
                    ∃ v, Incomp v x ∧ (L.1 y : ℕ) = L.1 v + 1)
                  fun L w hxw hadj hL => by
                    obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hxw hadj
                    obtain ⟨hL1, v, hvx, hv⟩ := hL
                    have hwy : w = y := L.1.injective (Fin.ext (by omega))
                    subst hwy
                    have hvw : v ≠ w := by
                      rintro rfl
                      omega
                    have hv' := h3 v hvx.ne hvw
                    exact ⟨by omega, v, hvx, by omega⟩
                refine le_trans (prob_mono fun L hL => ?_) h
                exact ⟨⟨hL.1, hL.2.1⟩, hL.2.2⟩

/-- `b₂ ≤ P[f(y) = f(x) + 1, the element after y is incomparable to x] +
P[f(x) = f(y) + 1, the element before y is below x]`: the element between `y` and `x` is
incomparable to `x` (swap it with `x`, then swap `y` and `x`), or below `x` and then
incomparable to `y` (swap it with `y`). -/
theorem pairSeq_two_le' {x y : α} (hxy : Incomp x y) :
    pairSeq y x 2 ≤
      (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
        ∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 y + 1) +
      prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
        ∃ v, v ≤ x ∧ (L.1 y : ℕ) = L.1 v + 1 := by
  unfold pairSeq
  calc (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 2)
      ≤ (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 2 ∧
            ∃ w, Incomp w x ∧ (L.1 x : ℕ) = L.1 w + 1) +
          prob fun L : LinExt α => ((L.1 x : ℕ) = L.1 y + 2 ∧
            ∀ v, (L.1 v : ℕ) = L.1 y + 1 → v ≤ x) ∧
            ∃ w, Incomp y w ∧ (L.1 w : ℕ) = L.1 y + 1 := by
        refine (prob_mono fun L hL => ?_).trans (prob_or_le _ _)
        have hlt : (L.1 y : ℕ) + 1 < Fintype.card α := by
          have := (L.1 x).isLt
          omega
        set m := L.1.symm ⟨L.1 y + 1, hlt⟩ with hmdef
        have hm : (L.1 m : ℕ) = L.1 y + 1 := by rw [hmdef, Equiv.apply_symm_apply]
        by_cases hmx : Incomp m x
        · exact Or.inl ⟨hL, m, hmx, by omega⟩
        · have hxm : ¬ x ≤ m := fun hle => by
            have : (L.1 x : ℕ) ≤ L.1 m := L.2.monotone hle
            omega
          have hmx' : m ≤ x := by
            by_contra hn
            exact hmx ⟨hn, hxm⟩
          refine Or.inr ⟨⟨hL, fun v hv => ?_⟩, m,
            ⟨fun hym => hxy.2 (hym.trans hmx'), fun hmy => ?_⟩, hm⟩
          · have : v = m := L.1.injective (Fin.ext (by omega))
            rw [this]
            exact hmx'
          · have : (L.1 m : ℕ) ≤ L.1 y := L.2.monotone hmy
            omega
    _ ≤ (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
            ∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 y + 1) +
          prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
            ∃ v, v ≤ x ∧ (L.1 y : ℕ) = L.1 v + 1 := by
        refine add_le_add ?_ (prob_le_of_swap_next fun L w hyw hadj hL => ?_)
        · -- swap the element `w` before `x` with `x`, then `y` with `x`
          calc (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 2 ∧
                ∃ w, Incomp w x ∧ (L.1 x : ℕ) = L.1 w + 1)
              ≤ prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
                  ∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 x + 1 := by
                refine prob_le_of_swap_prev fun L w hwx hadj hL => ?_
                obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hwx hadj
                have hyw : y ≠ w := by
                  rintro rfl
                  omega
                have hy := h3 y hyw hxy.ne.symm
                exact ⟨by omega, w, hwx.symm, by omega⟩
            _ ≤ prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
                  (∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 x + 1) ∧
                  ∃ w, Incomp y w ∧ (L.1 w : ℕ) = L.1 y + 1 :=
                prob_mono fun L hL => ⟨hL.1, hL.2, x, hxy.symm, hL.1⟩
            _ ≤ prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
                  ∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 y + 1 := by
                have h := prob_le_of_swap_next (a := y)
                  (E := fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
                    ∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 x + 1)
                  (E' := fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
                    ∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 y + 1)
                  fun L w hyw hadj hL => by
                    obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hyw hadj
                    obtain ⟨hL1, v, hxv, hv⟩ := hL
                    have hvy : v ≠ y := by
                      rintro rfl
                      omega
                    have hvw : v ≠ w := by
                      rintro rfl
                      omega
                    have hv' := h3 v hvy hvw
                    have hwx : w = x := L.1.injective (Fin.ext (by omega))
                    subst hwx
                    exact ⟨by omega, v, hxv, by omega⟩
                refine le_trans (prob_mono fun L hL => ?_) h
                exact ⟨⟨hL.1, hL.2.1⟩, hL.2.2⟩
        · -- swap `y` with the element `w` after it, which is below `x`
          obtain ⟨h1, h2, h3⟩ := L.swapAdj_val hyw hadj
          obtain ⟨hL2, hdown⟩ := hL
          have hxw : x ≠ w := ne_of_pos_ne L (by omega)
          have hx := h3 x hxy.ne hxw
          refine ⟨by omega, w, hdown w (by omega), ?_⟩
          rw [LinExt.swapAdj_apply_right]
          omega

/-- [BFT95, (2.4)]: `a₂ + b₂ ≤ a₁ + b₁`. The four injections of `pairSeq_two_le` and
`pairSeq_two_le'` have disjoint images: when `f(y) = f(x) + 1`, the element after `y` is
either above `x` or incomparable to `x`; when `f(x) = f(y) + 1`, the element before `y` is
either incomparable to `x` or below `x`. -/
theorem pairSeq_two_add_le {x y : α} (hxy : Incomp x y) :
    pairSeq x y 2 + pairSeq y x 2 ≤ pairSeq x y 1 + pairSeq y x 1 := by
  have h1 := pairSeq_two_le hxy
  have h2 := pairSeq_two_le' hxy
  have hA : (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
        ∃ v, x ≤ v ∧ (L.1 v : ℕ) = L.1 y + 1) +
      (prob fun L : LinExt α => (L.1 y : ℕ) = L.1 x + 1 ∧
        ∃ v, Incomp x v ∧ (L.1 v : ℕ) = L.1 y + 1) ≤ pairSeq x y 1 := by
    rw [← prob_or_of_disjoint fun L h => by
      obtain ⟨⟨-, v, hxv, hv⟩, ⟨-, v', hxv', hv'⟩⟩ := h
      have : v = v' := L.1.injective (Fin.ext (by omega))
      rw [this] at hxv
      exact hxv'.1 hxv]
    exact prob_mono fun L hL => hL.elim (fun h => h.1) fun h => h.1
  have hB : (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
        ∃ v, Incomp v x ∧ (L.1 y : ℕ) = L.1 v + 1) +
      (prob fun L : LinExt α => (L.1 x : ℕ) = L.1 y + 1 ∧
        ∃ v, v ≤ x ∧ (L.1 y : ℕ) = L.1 v + 1) ≤ pairSeq y x 1 := by
    rw [← prob_or_of_disjoint fun L h => by
      obtain ⟨⟨-, v, hvx, hv⟩, ⟨-, v', hvx', hv'⟩⟩ := h
      have : v = v' := L.1.injective (Fin.ext (by omega))
      rw [this] at hvx
      exact hvx.1 hvx']
    exact prob_mono fun L hL => hL.elim (fun h => h.1) fun h => h.1
  linarith

end PosetSharedMiddle
