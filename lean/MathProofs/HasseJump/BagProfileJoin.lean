import MathProofs.HasseJump.BagProfileAlign

/-! # Joining two boundary paths

With the same boundary on both sides, only the two disjoint interior
loads have to be added. The result is used at higher joins, so merely
preserving feasibility at one numerical threshold would not suffice.
-/

namespace HasseJump.Frontier.Profile

inductive SumPath : List ℕ → List ℕ → List ℕ → Prop
  | nil : SumPath [] [] []
  | step {x y xs ys s} : SumPath xs ys s →
      SumPath (x :: xs) (y :: ys) ((x+y) :: s)
  | left {x y xs ys s} : SumPath xs (y :: ys) s →
      SumPath (x :: xs) (y :: ys) ((x+y) :: s)
  | right {x y xs ys s} : SumPath (x :: xs) ys s →
      SumPath (x :: xs) (y :: ys) ((x+y) :: s)

namespace SumPath

variable {a b c d s : List ℕ}

theorem swap (h : SumPath a b s) : SumPath b a s := by
  induction h with
  | nil => exact .nil
  | step _ ih => rw [Nat.add_comm]; exact .step ih
  | left _ ih => rw [Nat.add_comm]; exact .right ih
  | right _ ih => rw [Nat.add_comm]; exact .left ih

private theorem pause {x y z : ℕ} {t : List ℕ}
    (p : SumPath (x :: a) (y :: b) t) (h : Below t s) (le : x ≤ z) :
    Below t ((z+y) :: s) := by
  cases p <;> exact .right (Nat.add_le_add_right le _) h

/-- Replace one summand by a smaller word while retaining a smaller
output word. When the shared index advances alone we pause the output. -/
theorem replaceLeft {a b c s : List ℕ} (h : Below a c) (g : SumPath c b s) :
    ∃ t, SumPath a b t ∧ Below t s := by
  cases h with
  | nil => cases g; exact ⟨[],.nil,.nil⟩
  | step e f =>
    cases g with
    | step v =>
      obtain ⟨_,p,r⟩ := replaceLeft f v
      exact ⟨_,.step p,.step (Nat.add_le_add_right e _) r⟩
    | left v =>
      obtain ⟨_,p,r⟩ := replaceLeft f v
      exact ⟨_,.left p,.step (Nat.add_le_add_right e _) r⟩
    | right v =>
      obtain ⟨_,p,r⟩ := replaceLeft (.step e f) v
      exact ⟨_,.right p,.step (Nat.add_le_add_right e _) r⟩
  | left e f =>
    cases b with
    | nil => cases g
    | cons y ys =>
      obtain ⟨_,p,r⟩ := replaceLeft f g
      exact ⟨_,.left p,.left (Nat.add_le_add_right e _) r⟩
  | right e f =>
    cases g with
    | step v =>
      obtain ⟨_,p,r⟩ := replaceLeft f v
      exact ⟨_,.right p,.step (Nat.add_le_add_right e _) r⟩
    | left v =>
      obtain ⟨_,p,r⟩ := replaceLeft f v
      exact ⟨_,p,pause p r e⟩
    | right v =>
      obtain ⟨_,p,r⟩ := replaceLeft (.right e f) v
      exact ⟨_,.right p,.step (Nat.add_le_add_right e _) r⟩
termination_by a.length + c.length + b.length
decreasing_by all_goals simp only [List.length_cons] <;> omega

theorem replaceBoth (h : Below a c) (i : Below b d) (g : SumPath c d s) :
    ∃ t, SumPath a b t ∧ Below t s := by
  obtain ⟨_,p,r⟩ := replaceLeft h g
  obtain ⟨_,q,u⟩ := replaceLeft i p.swap
  exact ⟨_,q.swap,u.trans r⟩

end SumPath
end HasseJump.Frontier.Profile
