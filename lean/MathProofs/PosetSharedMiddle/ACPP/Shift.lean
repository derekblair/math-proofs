import MathProofs.PosetSharedMiddle.ACPP.Swap

/-!
# Moving an element past a run of incomparable elements

`LinExt.exists_moveRight`: if every element after `e` in `L`, up to position `p`, is
incomparable to `e`, then the order obtained by moving `e` to position `p` (and the elements
in between one place to the left) is again a linear extension. It is the composite of
`p - L(e)` adjacent swaps (`LinExt.swapAdj`).
-/

namespace PosetSharedMiddle

universe u

variable {α : Type u} [PartialOrder α] [Fintype α]

private theorem exists_moveRight_aux (e : α) (p : ℕ) (hp : p < Fintype.card α) :
    ∀ k : ℕ, ∀ L : LinExt α, (L.1 e : ℕ) + k = p →
      (∀ w, (L.1 e : ℕ) < L.1 w → (L.1 w : ℕ) ≤ p → Incomp e w) →
      ∃ L' : LinExt α, (L'.1 e : ℕ) = p ∧
        (∀ w, (L.1 w : ℕ) < L.1 e → (L'.1 w : ℕ) = L.1 w) ∧
        (∀ w, p < (L.1 w : ℕ) → (L'.1 w : ℕ) = L.1 w) ∧
        (∀ w, (L.1 e : ℕ) < L.1 w → (L.1 w : ℕ) ≤ p → (L'.1 w : ℕ) + 1 = L.1 w) := by
  intro k
  induction k with
  | zero =>
    intro L hk _
    exact ⟨L, by omega, fun _ _ => rfl, fun _ _ => rfl, fun w h1 h2 => by omega⟩
  | succ k ih =>
    intro L hk h
    have hlt : (L.1 e : ℕ) + 1 < Fintype.card α := by omega
    set w₁ := L.1.symm ⟨L.1 e + 1, hlt⟩ with hw₁def
    have hw₁ : (L.1 w₁ : ℕ) = L.1 e + 1 := by rw [hw₁def, Equiv.apply_symm_apply]
    have hew₁ : Incomp e w₁ := h w₁ (by omega) (by omega)
    obtain ⟨h1e, h1w, h1o⟩ := L.swapAdj_val hew₁ hw₁
    -- after the swap, `e` is one place further right
    have hcond : ∀ w, ((L.swapAdj hew₁ hw₁).1 e : ℕ) < (L.swapAdj hew₁ hw₁).1 w →
        ((L.swapAdj hew₁ hw₁).1 w : ℕ) ≤ p → Incomp e w := by
      intro w hw1 hw2
      have hwe : w ≠ e := by
        rintro rfl
        omega
      have hww : w ≠ w₁ := by
        rintro rfl
        omega
      rw [h1o w hwe hww] at hw1 hw2
      exact h w (by omega) hw2
    obtain ⟨L', hL'e, hL'lt, hL'gt, hL'mid⟩ := ih (L.swapAdj hew₁ hw₁) (by omega) hcond
    refine ⟨L', hL'e, fun w hw => ?_, fun w hw => ?_, fun w hw1 hw2 => ?_⟩
    · have hwe : w ≠ e := by
        rintro rfl
        omega
      have hww : w ≠ w₁ := by
        rintro rfl
        omega
      have h0 := h1o w hwe hww
      rw [hL'lt w (by omega), h0]
    · have hwe : w ≠ e := by
        rintro rfl
        omega
      have hww : w ≠ w₁ := by
        rintro rfl
        omega
      have h0 := h1o w hwe hww
      rw [hL'gt w (by omega), h0]
    · by_cases hww : w = w₁
      · subst hww
        rw [hL'lt w₁ (by omega)]
        omega
      · have hwe : w ≠ e := by
          rintro rfl
          omega
        have h0 := h1o w hwe hww
        have hne : (L.1 w : ℕ) ≠ L.1 e + 1 := hw₁ ▸ pos_ne_of_ne L hww
        have := hL'mid w (by omega) (by omega)
        omega

/-- **Moving an element right.** If every element of `L` after `e`, up to position `p`, is
incomparable to `e`, some linear extension `L'` has `e` at position `p`, the elements at
positions `L(e) + 1, …, p` of `L` one place to the left, and every other element in place. -/
theorem LinExt.exists_moveRight (L : LinExt α) (e : α) {p : ℕ} (hp : p < Fintype.card α)
    (hep : (L.1 e : ℕ) ≤ p) (h : ∀ w, (L.1 e : ℕ) < L.1 w → (L.1 w : ℕ) ≤ p → Incomp e w) :
    ∃ L' : LinExt α, (L'.1 e : ℕ) = p ∧
      (∀ w, (L.1 w : ℕ) < L.1 e → (L'.1 w : ℕ) = L.1 w) ∧
      (∀ w, p < (L.1 w : ℕ) → (L'.1 w : ℕ) = L.1 w) ∧
      (∀ w, (L.1 e : ℕ) < L.1 w → (L.1 w : ℕ) ≤ p → (L'.1 w : ℕ) + 1 = L.1 w) :=
  exists_moveRight_aux e p hp (p - L.1 e) L (by omega) h

end PosetSharedMiddle
