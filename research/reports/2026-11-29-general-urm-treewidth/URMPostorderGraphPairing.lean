import URMPostorderGraphSeparate

/-!
Charge the pairing of two separate endpoint columns. The loop stalls
on a mismatched end. Both physical turns work at zero name width.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pairing
open Links (Tape)
open Trial (Word)

inductive State where
  | collect (x y : Word) (via : Tape)
  | turn (via o : Tape)
  | done (o : Tape)

def step : State → Option State
  | .collect (x::xs) (y::ys) i => some (.collect xs ys ((x,y)::i))
  | .collect [] [] i => some (.turn i [])
  | .turn (z::zs) o => some (.turn zs (z::o))
  | .turn [] o => some (.done o)
  | _ => none

def cells : State → Nat
  | .collect x y i => x.length+y.length+2*i.length+2
  | .turn i o => 2*(i.length+o.length)+2
  | .done i => 2*i.length+2

private theorem collect (t i : Tape) :
    Run step (.collect t.unzip.1 t.unzip.2 i) (t.length+1) (.turn (t.reverse++i) []) := by
  induction t generalizing i with
  | nil => exact .one rfl
  | cons z t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem turn (i o : Tape) :
    Run step (.turn i o) (i.length+1) (.done (i.reverse++o)) := by
  induction i generalizing o with
  | nil => exact .one rfl
  | cons z t ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem constant {x y : State} {n : Nat} (h : Run step x n y) :
    Span step cells (cells y) x n y := by
  induction h with
  | nil => exact .stop (Nat.le_refl _)
  | @next x y _ _ e _ ih =>
    have eq : cells x = cells y := by
      revert e; fun_cases step x <;> intro h <;> cases h <;> simp [cells] <;> omega
    exact .next (eq.symm ▸ ih.bound (.nil _) (Nat.zero_le _)) e ih

theorem pass {p w : Nat} (es : List (Row p w)) :
    Span step cells (2*(es.length*p)+2) (.collect (columns es).x (columns es).y [])
      (2*(es.length*p)+2) (.done (Weave.endpoints es)) := by
  have a := collect (Probe.tape (columns es)) []
  have b := turn (Probe.tape (columns es)).reverse []
  rw [(Probe.layout es).1,List.append_nil] at a
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  have u := constant (a.append b)
  rw [cells,Query.tape_length,show es.length*p+1+(es.length*p+1) = 2*(es.length*p)+2 by omega] at u
  exact u

end URMBitRun.Graph.Pairing

#print axioms URMBitRun.Graph.Pairing.step
#print axioms URMBitRun.Graph.Pairing.pass
