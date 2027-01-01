import URMSlots

namespace URMForestLift.Reduction.Summary.Bits
open Finset RowJoin

variable {b n m : ℕ}

def vertexRank (s : Row b n m) (x : Fin b) : ℕ := (s.2.2.2.2 (.inl x)).val

def segment (s : Row b n m) (e : Fin m) : ℕ ×ₗ Bool :=
  toLex ((s.2.2.2.2 (.inr e)).val,!(s.2.2.2.1 e))

namespace Forget

variable (s : Row b n m) (x : Fin b)

def clear (a : Fin b → Bool) (i : Fin b) := if i = x then false else a i

/-- Move the old vertex out of the bag before compression. It can still
be a branch point. The vacated slot has no incident occurrences. -/
def move : Vertex b n → V b n 1
  | .inl i => if i = x then embed b n 1 (.inr (.inr 0)) else embed b n 1 (.inl i)
  | .inr j => embed b n 1 (.inr (.inl j))

def undo (z : V b n 1) : Vertex b n :=
  Sum.elim Sum.inl (Sum.elim Sum.inr (fun _ => .inl x)) ((embed b n 1).symm z)

theorem undo_move (v : Vertex b n) : undo x (move x v) = v := by
  cases v with
  | inl i => by_cases h : i = x <;> simp [move,undo,h]
  | inr j => simp [move,undo]

def pairs (e : Fin m) := Prod.map (move x) (move x) (s.2.2.1 e)

theorem pairs_forest (h : Acyclic s.2.2.1 (fun _ => True)) :
    Acyclic (pairs s x) (fun _ => True) := by
  intro i _ path
  have back (e : Fin m) : undo x (pairs s x e).1 = (s.2.2.1 e).1 ∧
      undo x (pairs s x e).2 = (s.2.2.1 e).2 := ⟨undo_move x _,undo_move x _⟩
  apply h i trivial
  rw [← (back i).1,← (back i).2]
  apply transport (undo x) _ path
  intro e he
  rw [(back e).1,(back e).2]
  exact direct e he

/-- Old terminals still include the forgotten rank at its original slot.
Only the new mask participates in the second set of the projection. -/
def branch : Option (Output.Entry b) :=
  if s.1 x = true → s.2.1 x = true then
    scanSlots (clear x s.1) (clear x s.2.1) (onBag 0 (vertexRank s)) (segment s)
      (pairs s x) (terminals n 1 s.1)
  else none

theorem branch_iff (h : Acyclic s.2.2.1 (fun _ => True)) :
    (branch s x).isSome = true ↔ (s.1 x = true → s.2.1 x = true) := by
  unfold branch
  split
  next ok =>
    refine iff_of_true ?_ ok
    rw [scanSlots_iff]
    intro i _
    by_contra miss
    apply pairs_forest s x h i trivial
    have run := accepted_on (pairs s x) (segment s) (fun e => e ∈ (univ : Finset (Fin m)))
    apply transport id _ (run.span i (mem_univ _))
    intro e he
    exact direct e ⟨trivial,by rintro rfl; exact miss he.1⟩
  next bad => exact iff_of_false Bool.false_ne_true bad

theorem proper (hs : Clean s) {z} (hz : branch s x = some z) : Output.Proper z := by
  unfold branch at hz
  split at hz
  · refine scanSlots_proper _ _ _ _ _ _ ?_ ?_ hz
    · intro i hi
      by_cases h : i = x
      · simp [clear,h]
      · simp only [clear,if_neg h] at hi ⊢
        exact (hs.unused i hi).1
    · intro e
      refine clean_map s hs (move x) (Allowed (clear x s.1)) ?_ ?_ e
      · intro i hi
        by_cases h : i = x
        · simp only [move,if_pos h]
          exact allowed_private _ _
        · simp [move,h,allowed_bag,clear,hi]
      · intro i
        exact allowed_private _ _
  · contradiction

end Forget
end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.Forget.undo_move
#print axioms URMForestLift.Reduction.Summary.Bits.Forget.pairs_forest
#print axioms URMForestLift.Reduction.Summary.Bits.Forget.branch_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Forget.proper
