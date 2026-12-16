import MathProofs.PrescribedCDC.TailProgram

/-!
# Joining batches of chunk checks

The chunks are checked in consecutive batches, each in its own declaration.
Two adjacent passing batches form one passing batch. This module needs
only the program, so that the checking modules stay small.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail

theorem dropR_eq {α : Type} : ∀ (n : Nat) (l : List α), dropR n l = l.drop n
  | 0, _ => rfl
  | n+1, [] => by
    change dropR n [] = _
    rw [dropR_eq n []]
    simp
  | n+1, _ :: l => by
    change dropR n l = _
    rw [dropR_eq n l]
    rfl

theorem checkUpTo_nil : ∀ n, checkUpTo n [] = true
  | 0 => rfl
  | _+1 => rfl

theorem checkUpTo_add : ∀ (n m : Nat) (l : List Chunk),
    checkUpTo (n + m) l = (checkUpTo n l && checkUpTo m (dropR n l))
  | 0, m, l => by rw [Nat.zero_add]; rfl
  | n+1, m, [] => by
    rw [show n + 1 + m = (n + m) + 1 by omega, dropR_eq]
    simp [checkUpTo_nil]
  | n+1, m, c :: t => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    change Bool.rec (motive := fun _ => Bool) false (checkUpTo (n + m) t) (check c) =
      (Bool.rec (motive := fun _ => Bool) false (checkUpTo n t) (check c) && checkUpTo m (dropR n t))
    cases check c
    · rfl
    · exact checkUpTo_add n m t

theorem batch_append {a n m : Nat} (h₁ : batch a n = true) (h₂ : batch (a + n) m = true) :
    batch a (n + m) = true := by
  unfold batch at *
  rw [checkUpTo_add, h₁, Bool.true_and]
  rw [dropR_eq, dropR_eq, List.drop_drop, ← dropR_eq]
  exact h₂

end MarkedTreeCut.FivePalette.Register.Tail
