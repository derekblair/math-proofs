import URMPostorderGraphColumns
import URMPostorderTrialService

/-!
Destructive addition on two equally wide little-endian score stacks.
Only the carry and phase survive in the control. The final carry is
discarded. A return pass gives the sum with its low bit exposed.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Ripple
open Trial (Word)
variable {R i : Nat}

inductive State where
  | add (carry : Bool) (x y back : Word)
  | turn (back out : Word)
  | done (out : Word)
  deriving DecidableEq, Repr

def step : State → Option State
  | .add c (a::x) (b::y) z =>
    some (.add (Bool.atLeastTwo a b c) x y ((a ^^ (b ^^ c))::z))
  | .add _ [] [] z => some (.turn z [])
  | .turn (b::z) u => some (.turn z (b::u))
  | .turn [] u => some (.done u)
  | _ => none

def cells : State → Nat
  | .add _ x y z => 3+x.length+y.length+z.length
  | .turn z u => 3+z.length+u.length
  | .done u => 3+u.length

def time (R : Nat) := 2*R+2
def space (R : Nat) := 3+2*R

theorem shrink (s t : State) (e : step s = some t) : cells t ≤ cells s := by
  unfold step at e
  split at e <;> cases e <;> simp only [cells,List.length_cons,List.length_nil] <;> omega

private theorem low (x y : BitVec R) (h : i ≤ R) :
    Run step (.add false (word x) (word y) []) i
      (.add (BitVec.carry i x y false) ((word x).drop i) ((word y).drop i)
        ((word (x+y)).take i).reverse) := by
  induction i with
  | zero =>
    simp only [BitVec.carry_zero,List.drop_zero,List.take_zero,List.reverse_nil]
    exact .nil _
  | succ i ih =>
    have p := ih (Nat.le_of_succ_le h)
    have len (z : BitVec R) : i < (word z).length := by rw [length_word]; exact h
    have atBit (z : BitVec R) : (word z)[i]'(len z) = z.getLsbD i := by
      simp only [word,List.getElem_ofFn]
    refine p.append (n := 1) (.one ?_)
    rw [List.drop_eq_getElem_cons (len x),List.drop_eq_getElem_cons (len y),
      List.take_succ_eq_append_getElem (len (x+y)),List.reverse_append,List.reverse_singleton,
      List.singleton_append,atBit,atBit,atBit,BitVec.getLsbD_add h,BitVec.carry_succ]
    rfl

private theorem turn (z u : Word) :
    Run step (.turn z u) (z.length+1) (.done (z.reverse++u)) := by
  induction z generalizing u with
  | nil => exact .one rfl
  | cons x z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

theorem pass (x y : BitVec R) :
    Span step cells (space R) (.add false (word x) (word y) []) (time R)
      (.done (word (x+y))) := by
  have a := low x y (Nat.le_refl _)
  rw [List.drop_of_length_le (Nat.le_of_eq (length_word x)),
      List.drop_of_length_le (Nat.le_of_eq (length_word y)),
      List.take_of_length_le (Nat.le_of_eq (length_word (x+y)))] at a
  have b := turn (word (x+y)).reverse []
  rw [List.length_reverse,length_word,List.reverse_reverse,List.append_nil] at b
  have lift {s u : State} {n : Nat} (r : Run step s n u) (ok : cells s ≤ space R) :
      Span step cells (space R) s n u := by
    induction r with
    | nil => exact .stop ok
    | next e _ ih => exact .next ok e (ih (Nat.le_trans (shrink _ _ e) ok))
  rw [show time R = R+(R+1+1) by unfold time; omega]
  exact lift (a.append (.next rfl b)) (by simp only [space,cells,length_word,List.length_nil]; omega)

theorem signed (a b : Int) (R : Nat) :
    Span step cells (space R)
      (.add false (word (BitVec.ofInt R a)) (word (BitVec.ofInt R b)) []) (time R)
      (.done (word (BitVec.ofInt R (a+b)))) := by
  rw [BitVec.ofInt_add]
  exact pass _ _

end URMBitRun.Graph.Ripple

#print axioms URMBitRun.Graph.Ripple.step
#print axioms URMBitRun.Graph.Ripple.shrink
#print axioms URMBitRun.Graph.Ripple.pass
#print axioms URMBitRun.Graph.Ripple.signed
