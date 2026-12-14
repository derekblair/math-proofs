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
* `prob_le_of_swap_next`, `prob_le_of_swap_prev`: swapping an element with its incomparable
  neighbour, chosen afresh in each linear extension, is injective, so it bounds probabilities.
  With `LinExt.exists_incomp_between` this is the proof of [BFT95, Lemma 5.1].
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

/-- An injection of the linear extensions of `E` into those of `E'` gives `P[E] ≤ P[E']`. -/
theorem prob_le_of_injective {E E' : LinExt α → Prop}
    (f : {L : LinExt α // E L} → {L : LinExt α // E' L}) (hf : Function.Injective f) :
    prob E ≤ prob E' := by
  unfold prob
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective f hf)
    (Nat.cast_nonneg _)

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

/-! ### Swaps with a neighbour chosen in each linear extension -/

/-- An adjacent swap of a fixed pair is injective. -/
theorem LinExt.swapAdj_inj {L L' : LinExt α} {a b : α} (hab : Incomp a b)
    (hadj : (L.1 b : ℕ) = L.1 a + 1) (hadj' : (L'.1 b : ℕ) = L'.1 a + 1)
    (h : L.swapAdj hab hadj = L'.swapAdj hab hadj') : L = L' := by
  classical
  refine LinExt.ext fun u => ?_
  have := congrArg (fun M : LinExt α => M.1 (Equiv.swap a b u)) h
  simpa only [LinExt.swapAdj_apply, Equiv.swap_apply_self] using this

/-- Swapping `a` with the element just after it: the result determines the extension, since
that element is the one just before `a` afterwards. -/
theorem LinExt.eq_of_swapAdj_eq_left {L L' : LinExt α} {a b b' : α} (hab : Incomp a b)
    (hab' : Incomp a b') (hadj : (L.1 b : ℕ) = L.1 a + 1) (hadj' : (L'.1 b' : ℕ) = L'.1 a + 1)
    (h : L.swapAdj hab hadj = L'.swapAdj hab' hadj') : L = L' := by
  obtain ⟨h1, h2, -⟩ := L.swapAdj_val hab hadj
  obtain ⟨h1', h2', -⟩ := L'.swapAdj_val hab' hadj'
  rw [h] at h1 h2
  obtain rfl : b = b' := (L'.swapAdj hab' hadj').1.injective (Fin.ext (by omega))
  exact LinExt.swapAdj_inj hab hadj hadj' h

/-- Swapping `b` with the element just before it: the result determines the extension, since
that element is the one just after `b` afterwards. -/
theorem LinExt.eq_of_swapAdj_eq_right {L L' : LinExt α} {a a' b : α} (hab : Incomp a b)
    (hab' : Incomp a' b) (hadj : (L.1 b : ℕ) = L.1 a + 1) (hadj' : (L'.1 b : ℕ) = L'.1 a' + 1)
    (h : L.swapAdj hab hadj = L'.swapAdj hab' hadj') : L = L' := by
  obtain ⟨h1, h2, -⟩ := L.swapAdj_val hab hadj
  obtain ⟨h1', h2', -⟩ := L'.swapAdj_val hab' hadj'
  rw [h] at h1 h2
  obtain rfl : a = a' := (L'.swapAdj hab' hadj').1.injective (Fin.ext (by omega))
  exact LinExt.swapAdj_inj hab hadj hadj' h

/-- If every swap of `a` with an incomparable element just after it maps `E` into `E'`, then
the extensions of `E` in which such a swap is possible are at most as likely as `E'`. -/
theorem prob_le_of_swap_next {a : α} {E E' : LinExt α → Prop}
    (h : ∀ (L : LinExt α) (w : α) (haw : Incomp a w) (hadj : (L.1 w : ℕ) = L.1 a + 1),
      E L → E' (L.swapAdj haw hadj)) :
    prob (fun L => E L ∧ ∃ w, Incomp a w ∧ (L.1 w : ℕ) = L.1 a + 1) ≤ prob E' :=
  prob_le_of_injective
    (fun L => ⟨L.1.swapAdj L.2.2.choose_spec.1 L.2.2.choose_spec.2, h _ _ _ _ L.2.1⟩)
    fun L L' hLL => Subtype.ext (LinExt.eq_of_swapAdj_eq_left L.2.2.choose_spec.1
      L'.2.2.choose_spec.1 L.2.2.choose_spec.2 L'.2.2.choose_spec.2 (congrArg Subtype.val hLL))

/-- If every swap of `b` with an incomparable element just before it maps `E` into `E'`, then
the extensions of `E` in which such a swap is possible are at most as likely as `E'`. -/
theorem prob_le_of_swap_prev {b : α} {E E' : LinExt α → Prop}
    (h : ∀ (L : LinExt α) (w : α) (hwb : Incomp w b) (hadj : (L.1 b : ℕ) = L.1 w + 1),
      E L → E' (L.swapAdj hwb hadj)) :
    prob (fun L => E L ∧ ∃ w, Incomp w b ∧ (L.1 b : ℕ) = L.1 w + 1) ≤ prob E' :=
  prob_le_of_injective
    (fun L => ⟨L.1.swapAdj L.2.2.choose_spec.1 L.2.2.choose_spec.2, h _ _ _ _ L.2.1⟩)
    fun L L' hLL => Subtype.ext (LinExt.eq_of_swapAdj_eq_right L.2.2.choose_spec.1
      L'.2.2.choose_spec.1 L.2.2.choose_spec.2 L'.2.2.choose_spec.2 (congrArg Subtype.val hLL))

/-- [BFT95, proof of Lemma 5.1]: if `b` comes two places after `a` and `a ≰ b`, the element
`w` between them is incomparable to `a`, or else `a < w` and `w` is incomparable to `b`. -/
theorem LinExt.exists_incomp_between (L : LinExt α) {a b : α} (hab : ¬ a ≤ b)
    (h : (L.1 b : ℕ) = L.1 a + 2) :
    (∃ w, Incomp a w ∧ (L.1 w : ℕ) = L.1 a + 1) ∨
      ∃ w, Incomp w b ∧ (L.1 b : ℕ) = L.1 w + 1 := by
  have hlt : (L.1 a : ℕ) + 1 < Fintype.card α := by
    have := (L.1 b).isLt
    omega
  set w := L.1.symm ⟨L.1 a + 1, hlt⟩ with hwdef
  have hw : (L.1 w : ℕ) = L.1 a + 1 := by rw [hwdef, Equiv.apply_symm_apply]
  by_cases haw : Incomp a w
  · exact Or.inl ⟨w, haw, hw⟩
  · have hwa : ¬ w ≤ a := fun hle => by
      have : (L.1 w : ℕ) ≤ L.1 a := L.2.monotone hle
      omega
    have haw' : a ≤ w := by
      by_contra hn
      exact haw ⟨hn, hwa⟩
    refine Or.inr ⟨w, ⟨fun hwb => hab (haw'.trans hwb), fun hbw => ?_⟩, by omega⟩
    have : (L.1 b : ℕ) ≤ L.1 w := L.2.monotone hbw
    omega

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
