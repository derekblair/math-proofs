import MathProofs.PosetSharedMiddle.ACPP.Expect

/-!
# Adjacent swaps and feasible orders

Two tools used throughout the formalization of ACPP v2:

* `exists_before3`: an order `a, b, c` of three elements that contradicts no comparison of the
  poset occurs in some linear extension (obtained by imposing `a < b`, then `b < c`).
* `LinExt.swapAdj`: exchanging two incomparable elements that occupy adjacent positions of a
  linear extension gives a linear extension. ACPP v2 uses such swaps in the proof of (2.6)
  ("swapping adjacent incomparable elements gives `p(-1, j) = p(1, j - 1)`") and, implicitly,
  in the proof of Claim 4.3. `prob_eq_of_swap` turns a swap into an equality of
  probabilities.
-/

namespace PosetSharedMiddle

universe u

section Order

variable {α : Type u} [PartialOrder α]

theorem Incomp.symm {x y : α} (h : Incomp x y) : Incomp y x :=
  ⟨h.2, h.1⟩

theorem Incomp.ne {x y : α} (h : Incomp x y) : x ≠ y :=
  fun e => h.1 (e ▸ le_rfl)

end Order

variable {α : Type u} [PartialOrder α] [Fintype α]

/-- If the order `a, b, c` contradicts no comparison of `α`, some linear extension puts `a`
before `b` and `b` before `c`. -/
theorem exists_before3 {a b c : α} (hba : ¬ b ≤ a) (hcb : ¬ c ≤ b) (hca : ¬ c ≤ a) :
    ∃ L : LinExt α, L.Before a b ∧ L.Before b c := by
  have hcb' : ¬ (Imposed.up c : Imposed a b hba) ≤ Imposed.up b := by
    rw [Imposed.le_up_iff]
    rintro (h | ⟨h, _⟩)
    · exact hcb h
    · exact hca h
  obtain ⟨L, hL⟩ := exists_before hcb'
  exact ⟨Imposed.down L, Imposed.down_before_a_b L, (Imposed.down_before_iff L).2 hL⟩

/-- Events whose linear extensions correspond bijectively have equal probability. -/
theorem prob_eq_of_equiv {E E' : LinExt α → Prop}
    (e : {L : LinExt α // E L} ≃ {L : LinExt α // E' L}) : prob E = prob E' := by
  unfold prob
  rw [Nat.card_congr e]

theorem LinExt.ext {L L' : LinExt α} (h : ∀ w, L.1 w = L'.1 w) : L = L' :=
  Subtype.ext (Equiv.ext h)

theorem pos_ne_of_ne (L : LinExt α) {u v : α} (h : u ≠ v) : (L.1 u : ℕ) ≠ L.1 v :=
  fun e => h (L.1.injective (Fin.ext e))

open Classical in
/-- Exchanging adjacent incomparable elements preserves monotonicity. -/
theorem swapAdj_strictMono (L : LinExt α) {a b : α} (hab : Incomp a b)
    (hadj : (L.1 b : ℕ) = L.1 a + 1) : StrictMono ((Equiv.swap a b).trans L.1) := by
  intro w w' hww'
  have hlt : (L.1 w : ℕ) < L.1 w' := L.2 hww'
  show (L.1 (Equiv.swap a b w) : ℕ) < L.1 (Equiv.swap a b w')
  by_cases hwa : w = a
  · have hw'a : w' ≠ a := fun h => hww'.ne (hwa.trans h.symm)
    have hw'b : w' ≠ b := fun h => hab.1 (by rw [← hwa, ← h]; exact hww'.le)
    have hpa : (L.1 w : ℕ) = L.1 a := by rw [hwa]
    rw [hwa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw'a hw'b]
    have := pos_ne_of_ne L hw'b
    omega
  · by_cases hwb : w = b
    · have hw'b : w' ≠ b := fun h => hww'.ne (hwb.trans h.symm)
      have hw'a : w' ≠ a := fun h => hab.2 (by rw [← hwb, ← h]; exact hww'.le)
      have hpb : (L.1 w : ℕ) = L.1 b := by rw [hwb]
      rw [hwb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hw'a hw'b]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]
      by_cases hw'a : w' = a
      · have hpa : (L.1 w' : ℕ) = L.1 a := by rw [hw'a]
        rw [hw'a, Equiv.swap_apply_left]
        omega
      · by_cases hw'b : w' = b
        · have hpb : (L.1 w' : ℕ) = L.1 b := by rw [hw'b]
          rw [hw'b, Equiv.swap_apply_right]
          have := pos_ne_of_ne L hwa
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hw'a hw'b]
          exact hlt

open Classical in
/-- The linear extension obtained from `L` by exchanging the incomparable elements `a` and
`b`, where `b` immediately follows `a` in `L`. -/
noncomputable def LinExt.swapAdj (L : LinExt α) {a b : α} (hab : Incomp a b)
    (hadj : (L.1 b : ℕ) = L.1 a + 1) : LinExt α :=
  ⟨(Equiv.swap a b).trans L.1, swapAdj_strictMono L hab hadj⟩

namespace LinExt

variable (L : LinExt α) {a b : α} (hab : Incomp a b) (hadj : (L.1 b : ℕ) = L.1 a + 1)

open Classical in
theorem swapAdj_apply (w : α) : (L.swapAdj hab hadj).1 w = L.1 (Equiv.swap a b w) :=
  rfl

theorem swapAdj_apply_left : (L.swapAdj hab hadj).1 a = L.1 b := by
  classical
  rw [swapAdj_apply, Equiv.swap_apply_left]

theorem swapAdj_apply_right : (L.swapAdj hab hadj).1 b = L.1 a := by
  classical
  rw [swapAdj_apply, Equiv.swap_apply_right]

theorem swapAdj_apply_of_ne {w : α} (hwa : w ≠ a) (hwb : w ≠ b) :
    (L.swapAdj hab hadj).1 w = L.1 w := by
  classical
  rw [swapAdj_apply, Equiv.swap_apply_of_ne_of_ne hwa hwb]

/-- After the exchange, `a` immediately follows `b`. -/
theorem swapAdj_adj : ((L.swapAdj hab hadj).1 a : ℕ) = (L.swapAdj hab hadj).1 b + 1 := by
  rw [swapAdj_apply_left, swapAdj_apply_right, hadj]

theorem swapAdj_swapAdj (hadj' : ((L.swapAdj hab hadj).1 a : ℕ) = (L.swapAdj hab hadj).1 b + 1) :
    (L.swapAdj hab hadj).swapAdj hab.symm hadj' = L := by
  refine LinExt.ext fun w => ?_
  by_cases hwa : w = a
  · rw [hwa, swapAdj_apply_right, swapAdj_apply_right]
  · by_cases hwb : w = b
    · rw [hwb, swapAdj_apply_left, swapAdj_apply_left]
    · rw [swapAdj_apply_of_ne _ _ _ hwb hwa, swapAdj_apply_of_ne _ _ _ hwa hwb]

end LinExt

/-- **Adjacent swap.** If in every extension of the event `E` the element `b` immediately
follows `a`, and exchanging them maps `E` into `E'`, and conversely, then `E` and `E'` have
equal probability. -/
theorem prob_eq_of_swap {a b : α} (hab : Incomp a b) {E E' : LinExt α → Prop}
    (hadj₁ : ∀ L, E L → (L.1 b : ℕ) = L.1 a + 1)
    (h₁ : ∀ L (hadj : (L.1 b : ℕ) = L.1 a + 1), E L → E' (L.swapAdj hab hadj))
    (hadj₂ : ∀ L, E' L → (L.1 a : ℕ) = L.1 b + 1)
    (h₂ : ∀ L (hadj : (L.1 a : ℕ) = L.1 b + 1), E' L → E (L.swapAdj hab.symm hadj)) :
    prob E = prob E' := by
  apply prob_eq_of_equiv
  exact
    { toFun := fun L => ⟨L.1.swapAdj hab (hadj₁ L.1 L.2), h₁ L.1 _ L.2⟩
      invFun := fun L => ⟨L.1.swapAdj hab.symm (hadj₂ L.1 L.2), h₂ L.1 _ L.2⟩
      left_inv := fun L => Subtype.ext
        (LinExt.swapAdj_swapAdj L.1 hab (hadj₁ L.1 L.2) (hadj₂ _ (h₁ L.1 _ L.2)))
      right_inv := fun L => Subtype.ext
        (LinExt.swapAdj_swapAdj L.1 hab.symm (hadj₂ L.1 L.2) (hadj₁ _ (h₂ L.1 _ L.2))) }

/-- The positions after an adjacent swap. -/
theorem LinExt.swapAdj_val (L : LinExt α) {a b : α} (hab : Incomp a b)
    (hadj : (L.1 b : ℕ) = L.1 a + 1) :
    ((L.swapAdj hab hadj).1 a : ℕ) = L.1 b ∧ ((L.swapAdj hab hadj).1 b : ℕ) = L.1 a ∧
      ∀ w, w ≠ a → w ≠ b → ((L.swapAdj hab hadj).1 w : ℕ) = L.1 w :=
  ⟨by rw [LinExt.swapAdj_apply_left], by rw [LinExt.swapAdj_apply_right],
    fun _ hwa hwb => by rw [LinExt.swapAdj_apply_of_ne L hab hadj hwa hwb]⟩

/-- In a two-element poset with incomparable elements, `δ(P; a, b) = 1/2`. -/
theorem pairBalance_eq_half_of_card_two (hcard : Fintype.card α = 2) {a b : α}
    (hab : Incomp a b) : pairBalance a b = 1 / 2 := by
  have hne : a ≠ b := hab.ne
  have hadj : ∀ (L : LinExt α) {u v : α}, u ≠ v → L.Before u v → (L.1 v : ℕ) = L.1 u + 1 := by
    intro L u v _ huv
    have hv : (L.1 v : ℕ) < 2 := hcard ▸ (L.1 v).isLt
    have : (L.1 u : ℕ) < L.1 v := huv
    omega
  have heq : (prob fun L : LinExt α => L.Before a b) = prob fun L : LinExt α => L.Before b a := by
    refine prob_eq_of_swap hab (fun L hL => hadj L hne hL) (fun L h hL => ?_)
      (fun L hL => hadj L hne.symm hL) (fun L h hL => ?_)
    · obtain ⟨h1, h2, -⟩ := L.swapAdj_val hab h
      show ((L.swapAdj hab h).1 b : ℕ) < (L.swapAdj hab h).1 a
      have : (L.1 a : ℕ) < L.1 b := hL
      omega
    · obtain ⟨h1, h2, -⟩ := L.swapAdj_val hab.symm h
      show ((L.swapAdj hab.symm h).1 a : ℕ) < (L.swapAdj hab.symm h).1 b
      have : (L.1 b : ℕ) < L.1 a := hL
      omega
  have hsum := prob_before_add (α := α) hne
  unfold pairBalance
  rw [← heq, min_self]
  linarith

end PosetSharedMiddle
