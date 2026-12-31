import URMPostorderGraphColumns
import URMPostorderTrialService

/-!
Demultiplex the framed payload into five tapes. A single spare unary
stack times both name fields, then the signed score. The incoming and
completed row counts share a fixed supply of marks.
-/
namespace URMBitRun.Graph.Reader

open Packet

inductive Mode where
  | boot | row | left | right | require | allow | weight | reset | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  data : Bits
  p : Nat
  w : Nat
  todo : Nat
  count : Nat
  spare : Nat
  out : Columns
  deriving DecidableEq, Repr

def start (p w m : Nat) (xs : Bits) : State := ⟨.boot,xs,p,w,m,0,0,{}⟩

def finish (p w m : Nat) (c : Columns) : State := ⟨.done,[],p,w,0,m,0,c⟩

def step (s : State) : Option State :=
  match s.pc with
  | .boot => some {s with pc := .row, w := s.w+1}
  | .row => match s.todo with
    | 0 => some {s with pc := .done, w := s.w-1}
    | n+1 => some {s with pc := .left, todo := n, count := s.count+1}
  | .left => match s.p with
    | 0 => some {s with pc := .right}
    | k+1 => match s.data with
      | [] => none
      | b::bs => some {s with data := bs, p := k, spare := s.spare+1, out := {s.out with x := b::s.out.x}}
  | .right => match s.spare with
    | 0 => some {s with pc := .require}
    | k+1 => match s.data with
      | [] => none
      | b::bs => some {s with data := bs, p := s.p+1, spare := k, out := {s.out with y := b::s.out.y}}
  | .require => match s.data with
    | [] => none
    | b::bs => some {s with pc := .allow, data := bs, out := {s.out with required := b::s.out.required}}
  | .allow => match s.data with
    | [] => none
    | b::bs => some {s with pc := .weight, data := bs, out := {s.out with allowed := b::s.out.allowed}}
  | .weight => match s.w with
    | 0 => some {s with pc := .reset}
    | k+1 => match s.data with
      | [] => none
      | b::bs => some {s with data := bs, w := k, spare := s.spare+1, out := {s.out with score := b::s.out.score}}
  | .reset => match s.spare with
    | 0 => some {s with pc := .row}
    | k+1 => some {s with spare := k, w := s.w+1}
  | .done => none

/-- Four control bits and one reserved mark for the sign tick at boot. -/
def cells (s : State) :=
  s.data.length + s.p + s.w + s.todo + s.count + s.spare + s.out.bits + 4 +
    (if s.pc = .boot then 1 else 0)

theorem conserve (s t : State) (e : step s = some t) : cells t ≤ cells s := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp [cells,Columns.bits, *] <;> omega)

private theorem left (xs rest : Bits) (w n m a : Nat) (c : Columns) :
    Run step ⟨.left,xs ++ rest,xs.length,w,n,m,a,c⟩ (xs.length+1)
      ⟨.right,rest,0,w,n,m,a+xs.length,{c with x := xs.reverse ++ c.x}⟩ := by
  induction xs generalizing a c with
  | nil => exact .one rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show a+(xs.length+1) = a+1+xs.length by omega]
    exact .next rfl (ih _ _)

private theorem right (xs rest : Bits) (p w n m : Nat) (c : Columns) :
    Run step ⟨.right,xs ++ rest,p,w,n,m,xs.length,c⟩ (xs.length+1)
      ⟨.require,rest,p+xs.length,w,n,m,0,{c with y := xs.reverse ++ c.y}⟩ := by
  induction xs generalizing p c with
  | nil => exact .one rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show p+(xs.length+1) = p+1+xs.length by omega]
    exact .next rfl (ih _ _)

private theorem weight (xs rest : Bits) (p n m a : Nat) (c : Columns) :
    Run step ⟨.weight,xs ++ rest,p,xs.length,n,m,a,c⟩ (xs.length+1)
      ⟨.reset,rest,p,0,n,m,a+xs.length,{c with score := xs.reverse ++ c.score}⟩ := by
  induction xs generalizing a c with
  | nil => exact .one rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show a+(xs.length+1) = a+1+xs.length by omega]
    exact .next rfl (ih _ _)

private theorem reset (rest : Bits) (p w n m a : Nat) (c : Columns) :
    Run step ⟨.reset,rest,p,w,n,m,a,c⟩ (a+1) ⟨.row,rest,p,w+a,n,m,0,c⟩ := by
  induction a generalizing w with
  | zero => exact .one rfl
  | succ a ih =>
    rw [show w+(a+1) = w+1+a by omega]
    exact .next rfl (ih _)

def cost (p w : Nat) := 2*p+2*w+9

variable {p w : Nat}

theorem one (e : Row p w) (rest : Bits) (n m : Nat) (c : Columns) :
    Run step ⟨.row,record e ++ rest,p,w+1,n+1,m,0,c⟩ (cost p w)
      ⟨.row,rest,p,w+1,n,m+1,0,push e c⟩ := by
  let z := word e.2.2.2 ++ rest
  let flags := e.2.1 :: e.2.2.1 :: z
  let cx := {c with x := (word e.1.1).reverse ++ c.x}
  let cy := {cx with y := (word e.1.2).reverse ++ c.y}
  let cf := {cy with required := e.2.1::c.required, allowed := e.2.2.1::c.allowed}
  have l := left (word e.1.1) (word e.1.2 ++ flags) (w+1) n (m+1) 0 c
  have r := right (word e.1.2) flags 0 (w+1) n (m+1) cx
  have u := weight (word e.2.2.2) rest p n (m+1) 0 cf
  have v := reset rest p 0 n (m+1) (w+1) (push e c)
  simp only [length_word,Nat.zero_add] at l r u v
  have f : Run step ⟨.require,flags,p,w+1,n,m+1,0,cy⟩ 2
      ⟨.weight,z,p,w+1,n,m+1,0,cf⟩ := .next rfl (.one rfl)
  rw [show cost p w = (p+1+(p+1)+2+(w+1+1)+(w+1+1))+1 by unfold cost; omega,
    record,List.append_assoc,List.append_assoc,List.cons_append,List.cons_append]
  exact .next rfl ((((l.append r).append f).append u).append v)

private theorem allRows (es : List (Row p w)) (m : Nat) (c : Columns) :
    Run step ⟨.row,payload es,p,w+1,es.length,m,0,c⟩ (es.length * cost p w)
      ⟨.row,[],p,w+1,0,m+es.length,0,es.reverse.foldr push c⟩ := by
  induction es generalizing m c with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact .nil _
  | cons e es ih =>
    rw [List.length_cons,List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,
      show m+(es.length+1) = m+1+es.length by omega,Nat.succ_mul,Nat.add_comm _ (cost p w)]
    exact (one e (payload es) es.length m c).append (ih _ _)

def time (p w m : Nat) := m * cost p w + 2

theorem read (es : List (Row p w)) :
    Run step (start p w es.length (payload es)) (time p w es.length)
      (finish p w es.length (columns es)) := by
  have r := allRows es 0 {}
  rw [Nat.zero_add] at r
  exact .next rfl (r.append (.one rfl))

theorem budget (es : List (Row p w)) :
    let s := start p w es.length (payload es)
    time p w es.length ≤ 3*(payload es).length + 2 ∧
    Span step cells (cells s) s (time p w es.length) (finish p w es.length (columns es)) := by
  intro s
  constructor
  · rw [time,length_payload,Nat.mul_left_comm 3]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold cost stride; omega)) _
  · have bounded {x y : State} {n : Nat} (r : Run step x n y) (h : cells x ≤ cells s) :
        Span step cells (cells s) x n y := by
      induction r with
      | nil => exact .stop h
      | next e _ ih => exact .next h e (ih (Nat.le_trans (conserve _ _ e) h))
    exact bounded (read es) (Nat.le_refl _)

end URMBitRun.Graph.Reader

#print axioms URMBitRun.Graph.Reader.step
#print axioms URMBitRun.Graph.Reader.conserve
#print axioms URMBitRun.Graph.Reader.one
#print axioms URMBitRun.Graph.Reader.read
#print axioms URMBitRun.Graph.Reader.budget
