import Mathlib

namespace BalanceAdjacentChord

/-- If the two endpoint cones cover a canonical segment, some adjacent
pair in that segment crosses from the left endpoint cone to the right. -/
theorem endpoint_crossing {V : Type*} [Preorder V] (word : ℕ → V)
    {a b : ℕ} (h : a < b) (hn : ¬ word a ≤ word b)
    (cover : ∀ i, a ≤ i → i ≤ b → word a ≤ word i ∨ word i ≤ word b) :
    ∃ i, a ≤ i ∧ i+1 ≤ b ∧ word a ≤ word i ∧ word (i+1) ≤ word b := by
  classical
  have ex : ∃ j, a ≤ j ∧ j ≤ b ∧ word j ≤ word b := ⟨b,h.le,le_rfl,le_rfl⟩
  let j := Nat.find ex
  have hs : a ≤ j ∧ j ≤ b ∧ word j ≤ word b := Nat.find_spec ex
  have ha : a < j := by
    refine lt_of_le_of_ne hs.1 ?_
    intro eq
    exact hn (eq.symm ▸ hs.2.2)
  let i := j-1
  have hi : i+1 = j := by omega
  have ia : a ≤ i := by omega
  have ib : i ≤ b := by have := hs.2.1; omega
  have nonR : ¬ word i ≤ word b := by
    intro hc
    have hf : j ≤ i := Nat.find_min' ex ⟨ia,ib,hc⟩
    omega
  exact ⟨i,ia,hi ▸ hs.2.1,(cover i ia ib).resolve_right nonR,hi ▸ hs.2.2⟩

/-- Any linear extension that reverses the chord also reverses the
chosen adjacent pair. Thus its minority event has at least the chord
count whenever this word is the strict-majority word. -/
theorem count_reversal {V L : Type*} [Preorder V] (F : Finset L)
    (pos : L → V → ℕ) (mono : ∀ l ∈ F, Monotone (pos l))
    {a b x y : V} (hx : a ≤ x) (hy : y ≤ b) :
    ((F.filter fun l => pos l b < pos l a).card) ≤
      ((F.filter fun l => pos l y < pos l x).card) := by
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hlF,hlba⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_filter.mpr ⟨hlF, (mono l hlF hy).trans_lt (hlba.trans_le (mono l hlF hx))⟩

#print axioms endpoint_crossing
#print axioms count_reversal
end BalanceAdjacentChord
