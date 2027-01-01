import URMPostorderGraphRelease
import URMPostorderGraphAddresses

/-!
Dereference unary addresses on the three payload columns. A true
mark skips a record, a false mark also copies it and rewinds the
whole visited prefix. Keep the address symbols for later traversal.
No row, numeric address or list operation is an input to the control.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Pick
open Trial (Word)
open Trim (File code)
open URMSeparator
variable {p w : Nat}

structure Fields where
  required : Word := []
  allowed : Word := []
  score : Word := []
  deriving DecidableEq, Repr

def Fields.size (x : Fields) := x.required.length+x.allowed.length+x.score.length
def take (c : Columns) : Fields := ⟨c.required,c.allowed,c.score⟩

inductive Mode where
  | turn (last : Bool)
  | read
  | allow (skip : Bool)
  | score (skip : Bool)
  | back (skip : Bool)
  | rewind
  | copy (k : Nat)
  | restore (k : Nat)
  | done (k : Nat)
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  tape : File
  saved : File
  src : Fields
  past : Fields
  out : Fields
  deriving DecidableEq, Repr

def emit (skip x : Bool) (u : Word) := if skip then u else x::u

def step (s : State) : Option State :=
  let a := s.src
  let b := s.past
  let c := s.out
  match s.pc with
  | .turn last => match b with
    | ⟨x::xs,_,_⟩ => some {s with src := {a with required := x::a.required},
                                   past := {b with required := xs}}
    | ⟨[],x::xs,_⟩ => some {s with src := {a with allowed := x::a.allowed},
                                    past := {b with allowed := xs}}
    | ⟨[],[],x::xs⟩ => some {s with src := {a with score := x::a.score},
                                     past := {b with score := xs}}
    | ⟨[],[],[]⟩ => some {s with pc := if last then .rewind else .read}
  | .read => match s.tape with
    | none::t => some {s with tape := t, saved := none::s.saved}
    | some d::t => match a.required with
      | [] => none
      | x::xs => some {s with pc := .allow d, tape := t, saved := some d::s.saved,
                               src := {a with required := xs}, past := {b with required := x::b.required},
                               out := {c with required := emit d x c.required}}
    -- Exchange the two bank roles once for the final turn.
    | [] => some {s with pc := .turn true, src := b, past := a}
  | .allow d => match a.allowed with
    | [] => none
    | x::xs => some {s with pc := .score d, src := {a with allowed := xs},
                             past := {b with allowed := x::b.allowed},
                             out := {c with allowed := emit d x c.allowed}}
  | .score d => match a.score,s.clock with
    | [],_ => none
    | x::xs,n+1 => some {s with clock := n, spent := s.spent+1, src := {a with score := xs},
                                 past := {b with score := x::b.score},
                                 out := {c with score := emit d x c.score}}
    | x::xs,0 => some {s with pc := .back d, src := {a with score := xs},
                               past := {b with score := x::b.score},
                               out := {c with score := emit d x c.score}}
  | .back d => match s.spent with
    | n+1 => some {s with clock := s.clock+1, spent := n}
    | 0 => some {s with pc := if d then .read else .turn false}
  | .rewind => match s.saved with
    | x::xs => some {s with tape := x::s.tape, saved := xs}
    | [] => some {s with pc := .copy 0}
  | .copy k => match s.clock with
    | n+1 => some {s with pc := .copy (k+1), clock := n, spent := s.spent+1}
    | 0 => some {s with pc := .restore k}
  | .restore k => match s.spent with
    | n+1 => some {s with clock := s.clock+1, spent := n}
    | 0 => some {s with pc := .done k}
  | .done _ => none

def extra : Mode → Nat
  | .copy k | .restore k | .done k => k
  | _ => 0

/-- Two bits per file symbol and four for control. The two source
banks always contain the same total number of bits. -/
def cells (s : State) :=
  2*(s.tape.length+s.saved.length)+s.clock+s.spent+s.src.size+s.past.size+s.out.size+extra s.pc+4

theorem mono (s z : State) (e : step s = some z) : cells s ≤ cells z := by
  simp only [step] at e
  split at e <;> repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    simp only [cells,Fields.size, *,emit,extra,List.length_cons,List.length_nil]
  all_goals repeat' split
  all_goals try simp only [List.length_cons,extra]
  all_goals omega

theorem bound {s z : State} {n L : Nat} (r : Run step s n z) (h : cells z ≤ L) :
    Span step cells L s n z := by
  induction r with
  | nil => exact .stop h
  | next e _ ih =>
    have t := ih h
    exact .next (Nat.le_trans (mono _ _ e) (t.bound (.nil _) (Nat.zero_le _))) e t

def flip (a b : Fields) : Fields :=
  ⟨a.required.reverse++b.required,a.allowed.reverse++b.allowed,a.score.reverse++b.score⟩

theorem turn (last : Bool) (w : Nat) (u v : File) (a b c : Fields) :
    Run step ⟨.turn last,w,0,u,v,a,b,c⟩ (b.size+1)
      ⟨if last then .rewind else .read,w,0,u,v,flip b a,{},c⟩ := by
  obtain ⟨rs,as',bs⟩ := b
  induction rs generalizing a with
  | cons x xs ih =>
    simp only [flip,Fields.size,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,Nat.succ_add] at *
    exact .next rfl (ih _)
  | nil =>
    induction as' generalizing a with
    | cons x xs ih =>
      simp only [flip,Fields.size,List.length_nil,Nat.zero_add,List.length_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append,Nat.succ_add] at *
      exact .next rfl (ih _)
    | nil =>
      induction bs generalizing a with
      | nil => exact .one rfl
      | cons x xs ih =>
        simp only [flip,Fields.size,List.length_nil,Nat.zero_add,List.length_cons,List.reverse_cons,
          List.append_assoc,List.singleton_append] at *
        exact .next rfl (ih _)

def load (e : Row p w) (a : Fields) : Fields :=
  ⟨e.2.1::a.required,e.2.2.1::a.allowed,word e.2.2.2 ++ a.score⟩

def put (e : Row p w) (a : Fields) : Fields :=
  ⟨e.2.1::a.required,e.2.2.1::a.allowed,(word e.2.2.2).reverse ++ a.score⟩

def file (es : List (Row p w)) := es.foldr load {}

theorem put_size (e : Row p w) (a : Fields) : (put e a).size = a.size+(w+3) := by
  simp only [put,Fields.size,List.length_cons,List.length_append,List.length_reverse,length_word]
  omega

theorem file_size (es : List (Row p w)) : (file es).size = es.length*(w+3) := by
  induction es with
  | nil => simp [file,Fields.size]
  | cons e es ih =>
    change (load e (file es)).size = _
    rw [List.length_cons,Nat.succ_mul,← ih]
    simp only [load,Fields.size,List.length_cons,List.length_append,length_word]
    omega

theorem flipped (e : Row p w) (a b : Fields) : flip (put e b) a = flip b (load e a) := by
  simp only [flip,put,load,List.reverse_cons,List.reverse_append,List.reverse_reverse,
    List.append_assoc,List.singleton_append]

private theorem scores (d : Bool) (n k : Nat) (u v : File) (a b c : Fields)
    (xs : Word) (h : xs.length = n+1) :
    Run step ⟨.score d,n,k,u,v,{a with score := xs++a.score},b,c⟩ (n+1)
      ⟨.back d,0,k+n,u,v,a,{b with score := xs.reverse++b.score},
        if d then c else {c with score := xs.reverse++c.score}⟩ := by
  induction n generalizing xs k b c with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
    cases d <;> exact .one rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.length_cons,Nat.succ.injEq] at h
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_assoc,
        List.singleton_append,show k+(n+1) = k+1+n by omega]
      cases d <;> exact .next rfl (ih _ _ _ _ h)

private theorem back (d : Bool) (n k : Nat) (u v : File) (a b c : Fields) :
    Run step ⟨.back d,k,n,u,v,a,b,c⟩ (n+1)
      ⟨if d then .read else .turn false,k+n,0,u,v,a,b,c⟩ := by
  induction n generalizing k with
  | zero => exact .one rfl
  | succ n ih =>
    rw [show k+(n+1) = k+1+n by omega]
    exact .next rfl (ih _)

theorem record (d : Bool) (e : Row p w) (u v : File) (a b c : Fields) :
    Run step ⟨.read,w,0,some d::u,v,load e a,b,c⟩ (2*w+4)
      ⟨if d then .read else .turn false,w,0,u,some d::v,a,put e b,if d then c else put e c⟩ := by
  let before (x : Fields) := {x with required := e.2.1::x.required, allowed := e.2.2.1::x.allowed}
  have r := scores d w 0 u (some d::v) a (before b) (if d then c else before c)
    (word e.2.2.2) (length_word _)
  have z := back d w 0 u (some d::v) a (put e b) (if d then c else put e c)
  rw [Nat.zero_add] at r z
  rw [show 2*w+4 = w+1+(w+1)+1+1 by omega]
  cases d <;> exact .next rfl (.next rfl (r.append z))

theorem address (es : List (Row p w)) (i : Nat) (ok : i < es.length)
    (u v : File) (b c : Fields) :
    let t := code (.edge i)
    Run step ⟨.read,w,0,t++u,v,file es,b,c⟩ ((i+1)*(3*w+7)+b.size+1)
      ⟨.read,w,0,u,t.reverse++v,flip b (file es),{},put (Trim.row es i) c⟩ := by
  induction es generalizing i v b with
  | nil => simp at ok
  | cons e es ih =>
    cases i with
    | zero =>
      have r := record false e u v (file es) b c
      have z := turn false w u (some false::v) (file es) (put e b) (put e c)
      rw [put_size,flipped] at z
      intro t
      rw [show (0+1)*(3*w+7)+b.size+1 = 2*w+4+(b.size+(w+3)+1) by omega]
      exact r.append z
    | succ i =>
      have h := ih i (Nat.lt_of_succ_lt_succ ok) (some true::v) (put e b)
      dsimp only at h
      rw [put_size,flipped] at h
      intro t
      have q : t = some true::code (.edge i) := by
        simp only [t,code,List.replicate_succ,List.cons_append]
      rw [q,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
        Nat.succ_mul (i+1) (3*w+7),
        show (i+1)*(3*w+7)+(3*w+7)+b.size+1 =
          2*w+4+((i+1)*(3*w+7)+(b.size+(w+3))+1) by omega]
      exact (record true e _ v (file es) b c).append h

end URMBitRun.Graph.Pick

#print axioms URMBitRun.Graph.Pick.step
#print axioms URMBitRun.Graph.Pick.mono
#print axioms URMBitRun.Graph.Pick.bound
#print axioms URMBitRun.Graph.Pick.turn
#print axioms URMBitRun.Graph.Pick.put_size
#print axioms URMBitRun.Graph.Pick.file_size
#print axioms URMBitRun.Graph.Pick.flipped
#print axioms URMBitRun.Graph.Pick.record
#print axioms URMBitRun.Graph.Pick.address
