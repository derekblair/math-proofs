import Mathlib.Data.Fintype.Option

namespace LowDual

def NAE (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

inductive Branch where
  | port (color : Bool)
  | split (left right : Branch)

def Allows (o : Option Bool) (x : Bool) : Prop :=
  match o with
  | none => True
  | some a => x = a

def merge (l r : Option Bool) : Option Bool :=
  match l, r with
  | some a, some b => if a = b then some (!a) else none
  | _, _ => none

def summary : Branch → Option Bool
  | .port c => some c
  | .split l r => merge (summary l) (summary r)

def Extends : Branch → Bool → Prop
  | .port c, x => x = c
  | .split l r, x => ∃ a b, Extends l a ∧ Extends r b ∧ NAE a b x

instance (a b c : Bool) : Decidable (NAE a b c) :=
  inferInstanceAs (Decidable (¬ (a = b ∧ b = c)))

instance (o : Option Bool) (x : Bool) : Decidable (Allows o x) := by
  cases o with
  | none => exact isTrue trivial
  | some a => exact inferInstanceAs (Decidable (x = a))

theorem glue (l r : Option Bool) (x : Bool) :
    (∃ a b, Allows l a ∧ Allows r b ∧ NAE a b x) ↔
      Allows (merge l r) x := by
  revert l r x
  decide

/-- The signed drain summary is exactly equivalent to all Boolean constraints
in the branch, at arbitrary depth. -/
theorem summary_exact (t : Branch) (x : Bool) :
    Extends t x ↔ Allows (summary t) x := by
  induction t generalizing x with
  | port c => rfl
  | split l r ihl ihr =>
    simp only [Extends, summary, ihl, ihr]
    exact glue (summary l) (summary r) x

theorem root_glue (l m r : Option Bool) :
    (∃ a b c, Allows l a ∧ Allows m b ∧ Allows r c ∧ NAE a b c) ↔
    ¬ (∃ x, l = some x ∧ m = some x ∧ r = some x) := by
  revert l m r
  decide

/-- Exact existence of a coloring at a root triangle. -/
theorem root_exact (l m r : Branch) :
    (∃ a b c, Extends l a ∧ Extends m b ∧ Extends r c ∧ NAE a b c) ↔
    ¬ (∃ x, summary l = some x ∧ summary m = some x ∧ summary r = some x) := by
  simp only [summary_exact]
  exact root_glue _ _ _

/-- The port colors all coincide after alternating their signs down the tree. -/
def Uniform : Branch → Bool → Prop
  | .port c, z => c = z
  | .split l r, z => Uniform l (!z) ∧ Uniform r (!z)

theorem merge_some (l r : Option Bool) (x : Bool) :
    merge l r = some x ↔ l = some (!x) ∧ r = some (!x) := by
  revert l r x
  decide

theorem signed_uniform_exact (t : Branch) (c : Bool) :
    summary t = some c ↔ Uniform t c := by
  induction t generalizing c with
  | port x => simp [summary, Uniform]
  | split l r ihl ihr =>
    simp only [summary, Uniform, merge_some, ihl, ihr]

theorem signed_root_exact (l m r : Branch) :
    (∃ a b c, Extends l a ∧ Extends m b ∧ Extends r c ∧ NAE a b c) ↔
    ¬ (∃ x, Uniform l x ∧ Uniform m x ∧ Uniform r x) := by
  rw [root_exact]
  simp only [signed_uniform_exact]

#print axioms signed_root_exact
#print axioms glue
#print axioms summary_exact
#print axioms root_exact

end LowDual
