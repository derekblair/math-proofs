import URMPostorderGraphLinks

/-!
Serial handoffs. A segment charges every state before its return,
so that the new owner counts the returned tapes exactly once.
The two endpoint tracks can be exchanged by an explicit pair of turns.
-/
set_option autoImplicit false
namespace URMBitRun.Graph

inductive Segment {α : Type} (f : α → Option α) (P : α → Prop) : α → Nat → α → Prop where
  | nil (s : α) : Segment f P s 0 s
  | next {s t u : α} {n : Nat} : P s → f s = some t →
      Segment f P t n u → Segment f P s (n+1) u

namespace Segment
variable {α β : Type} {f : α → Option α} {P : α → Prop} {s t u : α}
  {g : β → Option β} {Q : β → Prop} {n m : Nat}

theorem run (a : Segment f P s n t) : Run f s n t := by
  induction a with
  | nil => exact .nil _
  | next _ e _ ih => exact .next e ih

theorem append (a : Segment f P s n t) (b : Segment f P t m u) :
    Segment f P s (n+m) u := by
  induction a with
  | nil => simpa using b
  | next h e _ ih => rw [Nat.succ_add]; exact .next h e (ih b)

theorem embed (a : Segment f P s n t) (i : α → β)
    (fits : ∀ x, P x → Q (i x))
    (move : ∀ x y, f x = some y → g (i x) = some (i y)) :
    Segment g Q (i s) n (i t) := by
  induction a with
  | nil => exact .nil _
  | next h e _ ih => exact .next (fits _ h) (move _ _ e) ih

theorem stage {size : α → Nat} {bound : Nat} {z : β}
    (a : Span f size bound s n t) (i : α → β)
    (fits : ∀ x, size x ≤ bound → Q (i x))
    (move : ∀ x y, f x = some y → g (i x) = some (i y))
    (exit : g (i t) = some z) :
    Segment g Q (i s) (n+1) z := by
  induction a with
  | stop h => exact .next (fits _ h) exit (.nil _)
  | next h e _ ih => exact .next (fits _ h) (move _ _ e) (ih exit)

theorem close {size : α → Nat} {b : Nat}
    (a : Segment f (fun x => size x ≤ b) s n t) (h : size t ≤ b) :
    Span f size b s n t := by
  induction a with
  | nil => exact .stop h
  | next ok e _ ih => exact .next ok e (ih h)

theorem prefixBound (a : Segment f P s n t) (h : P t) (b : Run f s m u) (le : m ≤ n) : P u := by
  induction a generalizing m with
  | nil => cases b with
    | nil => exact h
    | next => omega
  | next ok e _ ih =>
    cases b with
    | nil => exact ok
    | next e' tail =>
      cases Option.some.inj (e.symm.trans e')
      exact ih h tail (by omega)

end Segment

namespace Exchange
open Links (Tape)

inductive State where
  | out (i via : Tape)
  | back (via o : Tape)
  | done (o : Tape)

def step : State → Option State
  | .out (x::xs) via => some (.out xs (x.swap::via))
  | .out [] via => some (.back via [])
  | .back (x::xs) o => some (.back xs (x::o))
  | .back [] o => some (.done o)
  | .done _ => none

def cells : State → Nat
  | .out i via | .back i via => 2*(i.length+via.length)+2
  | .done o => 2*o.length+2

private theorem backward (v o : Tape) :
    Run step (.back v o) (v.length+1) (.done (v.reverse ++ o)) := by
  induction v generalizing o with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem forward (i v : Tape) :
    Run step (.out i v) (i.length+1) (.back ((i.map Prod.swap).reverse ++ v) []) := by
  induction i generalizing v with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

theorem pass (i : Tape) :
    Span step cells (2*i.length+2) (.out i []) (2*i.length+2) (.done (i.map Prod.swap)) := by
  have f := forward i []
  have b := backward (i.map Prod.swap).reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map] at f b
  have r := f.append b
  rw [show i.length+1+(i.length+1) = 2*i.length+2 by omega] at r
  suffices ∀ s t n, Run step s n t → cells s ≤ 2*i.length+2 →
      Span step cells (2*i.length+2) s n t from this _ _ _ r (Nat.le_refl _)
  intro s t n run
  induction run with
  | nil => exact fun h => .stop h
  | @next x y _ _ e _ ih =>
    intro h
    refine .next h e (ih ?_)
    cases x with
    | done => contradiction
    | out i v | back i v => cases i <;> cases e <;> simp [cells] at * <;> omega

theorem restore (i : Tape) :
    Span step cells (2*i.length+2) (.out (i.map Prod.swap) []) (2*i.length+2) (.done i) := by
  have a := pass (i.map Prod.swap)
  simpa [Function.comp_def] using a

end Exchange
end URMBitRun.Graph

#print axioms URMBitRun.Graph.Segment.stage
#print axioms URMBitRun.Graph.Segment.prefixBound
#print axioms URMBitRun.Graph.Exchange.pass
#print axioms URMBitRun.Graph.Exchange.restore
