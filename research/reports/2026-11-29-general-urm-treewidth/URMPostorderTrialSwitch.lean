import URMPostorderGraphScript
import URMPostorderTrialLookup

/-!
A physical close and operand switch. An accumulator and both operands
use Lookup's two-bit tape symbols. The waiting stack uses a third bit
to distinguish the end of a table from the end of a row. Store each
waiting table reversed so the transfer to the reader restores its order.
-/
namespace URMBitRun.Trial.Switch
open Graph.Script Lookup

abbrev Stack := List (Option (Option Bool))
def stash (xs : Table) : Stack := (encode xs).reverse.map some ++ [none]
def stack (ts : List Table) : Stack := ts.flatMap stash

inductive Arity where
  | zero | one | two
  deriving DecidableEq, Repr

inductive Mode where
  | clearL | clearR | mark | push | select | right | left | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  next : Arity
  l : Tape
  r : Tape
  acc : Tape
  saved : Stack
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  match s.pc with
  | .clearL => match s.l with
    | _::xs => some {s with l := xs}
    | [] => some {s with pc := .clearR}
  | .clearR => match s.r with
    | _::xs => some {s with r := xs}
    | [] => some {s with pc := .mark}
  | .mark => some {s with pc := .push, saved := none::s.saved}
  | .push => match s.acc with
    | a::xs => some {s with acc := xs, saved := some a::s.saved}
    | [] => some {s with pc := .select}
  | .select => match s.next with
    | .zero => some {s with pc := .done, l := none::s.l, r := none::s.r}
    | .one => some {s with pc := .left, r := none::s.r}
    | .two => some {s with pc := .right}
  | .right => match s.saved with
    | some b::xs => some {s with saved := xs, r := b::s.r}
    | none::xs => some {s with pc := .left, saved := xs}
    | [] => none
  | .left => match s.saved with
    | some b::xs => some {s with saved := xs, l := b::s.l}
    | none::xs => some {s with pc := .done, saved := xs}
    | [] => none
  | .done => none

/-- Five control bits. Reserve a third bit per accumulator symbol,
three bits for its delimiter and four for possible dummy operands. -/
def credit (s : State) :=
  5+2*(s.l.length+s.r.length)+3*(s.acc.length+s.saved.length)+match s.pc with
    | .clearL | .clearR | .mark => 7
    | .push | .select => 4
    | _ => 0

theorem conserve (s t : State) (e : step s = some t) : credit t ≤ credit s := by
  obtain ⟨pc,a,l,r,x,w⟩ := s
  simp only [step] at e
  split at e <;> repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    subst_vars
    simp only [credit,List.length_cons,List.length_nil]
    omega

private theorem left (a : Arity) (xs l r : Tape) (s : Stack) :
    Run step ⟨.left,a,l,r,[],xs.map some ++ none::s⟩ (xs.length+1)
      ⟨.done,a,xs.reverse ++ l,r,[],s⟩ := by
  induction xs generalizing l with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .next rfl (ih _)

private theorem right (xs r : Tape) (s : Stack) :
    Run step ⟨.right,.two,[],r,[],xs.map some ++ none::s⟩ (xs.length+1)
      ⟨.left,.two,[],xs.reverse ++ r,[],s⟩ := by
  induction xs generalizing r with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .next rfl (ih _)

private theorem push (a : Arity) (xs : Tape) (s : Stack) :
    Run step ⟨.push,a,[],[],xs,s⟩ (xs.length+1)
      ⟨.select,a,[],[],[],xs.reverse.map some ++ s⟩ := by
  induction xs generalizing s with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
    exact .next rfl (ih _)

def size (x : Table) := (encode x).length

def beginClose (a : Arity) (l r x : Table) (ts : List Table) : State :=
  ⟨.clearL,a,encode l,encode r,encode x,stack ts⟩

def switch (a : Arity) (ts : List Table) : State := ⟨.select,a,[],[],[],stack ts⟩

theorem close (a : Arity) (l r x : Table) (ts : List Table) :
    Run step (beginClose a l r x ts) (size l+size r+size x+4) (switch a (x::ts)) := by
  have first (ys : Tape) : Run step ⟨.clearL,a,ys,encode r,encode x,stack ts⟩
      (ys.length+1) ⟨.clearR,a,[],encode r,encode x,stack ts⟩ := by
    induction ys with
    | nil => exact .one rfl
    | cons _ _ ih => exact .next rfl ih
  have second (ys : Tape) : Run step ⟨.clearR,a,[],ys,encode x,stack ts⟩
      (ys.length+1) ⟨.mark,a,[],[],encode x,stack ts⟩ := by
    induction ys with
    | nil => exact .one rfl
    | cons _ _ ih => exact .next rfl ih
  have last := push a (encode x) (none::stack ts)
  rw [switch,stack,List.flatMap_cons,stash,List.append_assoc,List.singleton_append,
    show size l+size r+size x+4 = (size l+1)+(size r+1)+(size x+1+1) by omega]
  exact ((first _).append (second _)).append (.next rfl last)

variable {t : Nat}

def arity : List (Cmd t) → Arity
  | .one _::_ => .one
  | .join::_ => .two
  | _ => .zero

def enough (e : Env t) := match arity e.1 with
  | .zero => True
  | .one => 1 ≤ e.2.length
  | .two => 2 ≤ e.2.length

def finish (e : Env t) : State :=
  ⟨.done,arity e.1,encode (args e).1,encode (args e).2.1,[],stack (args e).2.2⟩

def time (e : Env t) := size (args e).1+size (args e).2.1+3

theorem select (e : Env t) (ok : enough e) :
    ∃ n, n ≤ time e ∧ Run step (switch (arity e.1) e.2) n (finish e) := by
  obtain ⟨cs,ts⟩ := e
  cases cs with
  | nil => exact ⟨1,by unfold time; omega,.one rfl⟩
  | cons c cs =>
    cases c with
    | leaf => exact ⟨1,by unfold time; omega,.one rfl⟩
    | one u =>
      cases ts with
      | nil => simp [enough,arity] at ok
      | cons x ts =>
        have z := left .one (encode x).reverse [] [none] (stack ts)
        rw [List.reverse_reverse,List.length_reverse,List.append_nil] at z
        refine ⟨size x+1+1,by simp only [time,args]; omega,.next rfl ?_⟩
        simpa only [finish,args,arity,switch,stack,List.flatMap_cons,stash,List.append_assoc,
          List.singleton_append,size,show dummy = [[]] from rfl,encode,frame,List.flatMap_nil,
          List.reverse_nil,List.map_nil,List.nil_append,List.append_nil] using z
    | join =>
      cases ts with
      | nil => simp [enough,arity] at ok
      | cons y ts =>
        cases ts with
        | nil => simp [enough,arity] at ok
        | cons x ts =>
          have r := right (encode y).reverse [] (stack (x::ts))
          have l := left .two (encode x).reverse [] (encode y) (stack ts)
          rw [List.reverse_reverse,List.length_reverse,List.append_nil] at l r
          have link : stack (x::ts) = (encode x).reverse.map some ++ none::stack ts := by
            rw [stack,List.flatMap_cons,stash,List.append_assoc]; rfl
          rw [link] at r
          refine ⟨size y+1+(size x+1)+1,by simp only [time,args]; omega,.next rfl ?_⟩
          simpa only [finish,args,arity,switch,stack,List.flatMap_cons,stash,List.append_assoc,
            List.singleton_append,size] using r.append l

/-- The completed accumulator goes on top even if empty. The next
command may be absent (park the final result) or have any arity.
Inputs are already reset at the heads and the arity is supplied. -/
theorem handoff (cs : List (Cmd t)) (l r x : Table) (ts : List Table)
    (ok : enough (cs,x::ts)) :
    let s := beginClose (arity cs) l r x ts
    ∃ n, n ≤ size l+size r+size x+4+time (cs,x::ts) ∧
      Span step credit (credit s) s n (finish (cs,x::ts)) := by
  intro s
  obtain ⟨n,le,v⟩ := select (cs,x::ts) ok
  have trace := (close (arity cs) l r x ts).append v
  have bounded {a b : State} {i : Nat} (run : Run step a i b) (h : credit a ≤ credit s) :
      Span step credit (credit s) a i b := by
    induction run with
    | nil => exact .stop h
    | next e _ ih => exact .next h e (ih (Nat.le_trans (conserve _ _ e) h))
  exact ⟨_,Nat.add_le_add_left le _,bounded trace (Nat.le_refl _)⟩

end URMBitRun.Trial.Switch

#print axioms URMBitRun.Trial.Switch.step
#print axioms URMBitRun.Trial.Switch.conserve
#print axioms URMBitRun.Trial.Switch.close
#print axioms URMBitRun.Trial.Switch.select
#print axioms URMBitRun.Trial.Switch.handoff
