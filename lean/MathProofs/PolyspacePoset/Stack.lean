import MathProofs.PolyspacePoset.Counter

/-! A chain of live inner calls follows one successful split per level.
We track the sum of vector lengths along the chain. At a merge each
child vector has length at most that of its parent. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α] [DecidableLT α]

/-- The two child arguments in Rules.step. -/
structure Descent (Q A S B : Finset α) : Prop where
  big : 2 ≤ Q.card
  branch : ∃ L, Ideal Q L (Q.card / 2) ∧
    ((S = L ∧ B = early (Q \ L) A) ∨ (S = Q \ L ∧ B = A \ early (Q \ L) A))

variable {Q A S B : Finset α} {h cells : ℕ}

theorem Descent.shrink (e : Descent Q A S B) :
    2*S.card ≤ Q.card + 1 ∧ S ⊆ Q ∧ B ⊆ A := by
  obtain ⟨L,hl,which⟩ := e.branch
  have size := hl.size
  have bal := hl.balance
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by omega,hl.sub,early_sub _ _⟩
  · exact ⟨by omega,sdiff_subset,sdiff_subset⟩

/-- Height counts descents. The root is present even at height zero. -/
inductive Active : Finset α → Finset α → ℕ → ℕ → Prop where
  | root (Q A : Finset α) : Active Q A 0 (A.card+1)
  | step {Q A S B : Finset α} {h cells : ℕ} (e : Descent Q A S B) (rest : Active S B h cells) :
      Active Q A (h+1) (A.card+1+cells)

theorem Active.height (a : Active Q A h cells) :
    h = 0 ∨ 2^(h-1) < Q.card := by
  induction a with
  | root => exact .inl rfl
  | @step Q A S B h cells e rest ih =>
    right
    have big := e.big
    have small := e.shrink.1
    cases h with
    | zero => exact big
    | succ h =>
      simp only [Nat.succ_sub_one,pow_succ] at ih ⊢
      omega

theorem Active.lengths (a : Active Q A h cells) : cells ≤ (h+1) * (A.card+1) := by
  induction a with
  | root => simp
  | @step Q A S B h cells e rest ih =>
    have bound := ih.trans (Nat.mul_le_mul_left (h+1) (Nat.add_le_add_right
      (card_le_card e.shrink.2.2) 1))
    rw [Nat.succ_mul]
    omega

end PolyspacePoset
