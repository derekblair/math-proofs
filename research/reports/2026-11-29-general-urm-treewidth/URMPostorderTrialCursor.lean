import URMPostorderGraphTape
import URMPostorderTrialSwitch

/-!
Discard the completed command and determine the next arity without
decoding any integer fields. Frames hold reversed words. The last two
bits encountered are the command prefix. Restore the entire next frame.
-/
namespace URMBitRun.Trial.Cursor
open Graph Graph.Script Lookup Switch

inductive Mode where
  | discard | inspect | undo | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  code : Lookup.Tape
  rev : Lookup.Tape
  hi : Bool
  lo : Bool
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  match s.pc with
  | .discard => match s.code with
    | [] => none
    | none::xs => some {s with pc := .inspect,code := xs}
    | some _::xs => some {s with code := xs}
  | .inspect => match s.code with
    | some b::xs => some ⟨.inspect,xs,some b::s.rev,b,s.hi⟩
    | _ => some {s with pc := .undo}
  | .undo => match s.rev with
    | [] => some {s with pc := .done}
    | b::xs => some {s with rev := xs,code := b::s.code}
  | .done => none

def cells (s : State) := 4+2*(s.code.length+s.rev.length)
def result (s : State) : Arity := if s.hi then .one else if s.lo then .two else .zero

theorem conserve (s t : State) (e : step s = some t) : cells t ≤ cells s := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals first | contradiction | (cases e; simp only [cells, *,List.length_cons]; omega)

private theorem discard (xs : Word) (t : Lookup.Tape) :
    Run step ⟨.discard,xs.map some ++ none::t,[],false,false⟩ (xs.length+1)
      ⟨.inspect,t,[],false,false⟩ := by
  induction xs with
  | nil => exact .one rfl
  | cons _ _ ih => exact .next rfl ih

private theorem inspect (xs : Word) (t r : Lookup.Tape) (a b : Bool) :
    ∃ u v, Run step ⟨.inspect,xs.map some ++ t,r,a,b⟩ xs.length
      ⟨.inspect,t,xs.reverse.map some ++ r,u,v⟩ := by
  induction xs generalizing a b r with
  | nil => exact ⟨a,b,.nil _⟩
  | cons c xs ih =>
    obtain ⟨u,v,z⟩ := ih (some c::r) c a
    rw [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc]
    exact ⟨u,v,.next rfl z⟩

private theorem undo (t r : Lookup.Tape) (u v : Bool) :
    Run step ⟨.undo,t,r,u,v⟩ (r.length+1) ⟨.done,r.reverse ++ t,[],u,v⟩ := by
  induction r generalizing t with
  | nil => exact .one rfl
  | cons b r ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .next rfl (ih _)

private theorem peek (u v : Bool) (xs : Word) (t : Lookup.Tape) :
    Run step ⟨.inspect,frame (u::v::xs) ++ t,[],false,false⟩ (2*(u::v::xs).length+2)
      ⟨.done,frame (u::v::xs) ++ t,[],u,v⟩ := by
  obtain ⟨a,b,r⟩ := inspect xs.reverse (some v::some u::none::t) [] false false
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at r
  have z := undo (none::t) (some u::some v::xs.map some) u v
  simp only [List.length_cons,List.length_map,List.reverse_cons,List.append_assoc,
    ← List.map_reverse,List.singleton_append] at z
  simp only [frame,List.reverse_cons,List.map_append,List.append_assoc,
    List.singleton_append,List.length_cons]
  rw [show 2*(xs.length+1+1)+2 = xs.length+(xs.length+1+1+1+1+1+1) by omega]
  exact r.append (.next rfl (.next rfl (.next rfl z)))

variable {t : Nat}
def file (w : Nat) (cs : List (Cmd t)) := encode (cs.map (Graph.Tape.write w))
def start (w : Nat) (cs : List (Cmd t)) : State := ⟨.discard,file w cs,[],false,false⟩

def head (w : Nat) : List (Cmd t) → Nat
  | [] => 0
  | c::_ => (Graph.Tape.write w c).length

theorem advance (w : Nat) (c : Cmd t) (cs : List (Cmd t)) :
    ∃ s, s.pc = .done ∧ s.code = file w cs ∧ s.rev = [] ∧ result s = arity cs ∧
      Span step cells (cells (start w (c::cs))) (start w (c::cs))
        ((Graph.Tape.write w c).length+1+(2*head w cs+2)) s := by
  have after : ∃ s, s.pc = .done ∧ s.code = file w cs ∧ s.rev = [] ∧ result s = arity cs ∧
      Run step ⟨.inspect,file w cs,[],false,false⟩ (2*head w cs+2) s := by
    cases cs with
    | nil => exact ⟨⟨.done,[],[],false,false⟩,rfl,rfl,rfl,rfl,.next rfl (.one rfl)⟩
    | cons cmd cs =>
      have h : ∃ u v xs, Graph.Tape.write w cmd = u::v::xs ∧
          result ⟨.done,[],[],u,v⟩ = arity (cmd::cs) := by
        cases cmd with
        | leaf => exact ⟨false,false,[],rfl,rfl⟩
        | join => exact ⟨false,true,[],rfl,rfl⟩
        | one op => cases op <;> exact ⟨_,_,_,rfl,rfl⟩
      obtain ⟨u,v,xs,e,a⟩ := h
      refine ⟨⟨.done,file w (cmd::cs),[],u,v⟩,rfl,rfl,rfl,a,?_⟩
      rw [file,List.map_cons,encode,List.flatMap_cons,head,e]
      exact peek _ _ _ _
  obtain ⟨s,done,eq,clear,a,r⟩ := after
  have first := discard (Graph.Tape.write w c).reverse (file w cs)
  rw [List.length_reverse] at first
  have bound {x y : State} {n} (q : Run step x n y) {K} (le : cells x ≤ K) :
      Span step cells K x n y := by
    induction q with
    | nil => exact .stop le
    | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))
  refine ⟨s,done,eq,clear,a,?_⟩
  have init : start w (c::cs) =
      State.mk .discard ((Graph.Tape.write w c).reverse.map some ++ none::file w cs) [] false false := by
    rw [start,file,List.map_cons,encode,List.flatMap_cons,frame,List.append_assoc]; rfl
  rw [init]
  exact bound (first.append r) (Nat.le_refl _)

end URMBitRun.Trial.Cursor

#print axioms URMBitRun.Trial.Cursor.step
#print axioms URMBitRun.Trial.Cursor.conserve
#print axioms URMBitRun.Trial.Cursor.advance
