import Mathproofs.Combinatorics.ErdosGyarfasClassTwoRankTwo

/-! Finite certificate for the embedded 16-fold theta at degree two. The
Magnus substitution theorem and the graph-family consequence are separate. -/
namespace Mathproofs.ErdosGyarfasUniformTheta

abbrev Mark := Nat × Int × Int × Int
abbrev State := Nat × Int × Int × Int × Int × Int

def mark (s : State) : Mark :=
  let (v,x,y,z,_,_) := s
  (v,x,y,z)

def lead (s : State) : Int × Int :=
  let (_,_,_,_,a,b) := s
  (a,b)

def origin : State := (1,0,0,0,0,0)

open Mathproofs.ErdosGyarfasClassTwoRankTwo in
def advance (s : State) (v : Nat) : Option State := do
  let (u,x,y,z,r,t) := s
  let (a,b) ← lookup u v (edges 0)
  let xx := x*(x-1)/2
  let xy := x*y-z
  return (v,x+a,y+b,z+y*a,r+xx*b,t+xy*b+(if b = -1 then x else 0))

def trace : State → List Nat → Option (List State)
  | s, [] => some [s]
  | s, v::vs => do
    let t ← advance s v
    let rest ← trace t vs
    return s::rest

def traceArm (W : List Nat) : Option (List State) :=
  if W.head? = some 1 then trace origin (W.drop 1) else none

def phases (P Q R : List State) : List Mark :=
  (P ++ (Q.drop 1).dropLast ++ (R.drop 1).dropLast).map mark

def det (P Q R : List State) : Int :=
  let (x,y) := lead (P.getLast?.getD origin)
  let (u,v) := lead (Q.getLast?.getD origin)
  let (a,b) := lead (R.getLast?.getD origin)
  (u-x)*(b-y) - (v-y)*(a-x)


def markEq (P Q : Mark) : Bool :=
  let (u,x,y,z) := P
  let (v,a,b,c) := Q
  decide (u=v) && decide (x=a) && decide (y=b) && decide (z=c)

def endEq : Option State → Option State → Bool
  | some a, some b => markEq (mark a) (mark b)
  | _, _ => false

def phasesDistinct (S : List Mark) : Bool :=
  decide (S.Pairwise (fun a b => markEq a b = false))

def valid (P Q R : List State) : Prop :=
  (decide (P.length = 17) && decide (Q.length = 49) && decide (R.length = 49) &&
   endEq P.head? (some origin) && endEq Q.head? (some origin) && endEq R.head? (some origin) &&
   endEq P.getLast? Q.getLast? && endEq P.getLast? R.getLast? &&
   phasesDistinct (phases P Q R) && decide (det P Q R = -8)) = true

instance (P Q R : List State) : Decidable (valid P Q R) := by
  unfold valid
  infer_instance

def armShort : List Nat := [1,0,3,4,1,2,5,4,3,0,1,2,5,4,3,0,1]
def armLeft : List Nat := [1,2,5,4,1,2,5,4,3,0,1,2,5,4,1,2,5,4,1,0,3,4,1,0,3,4,1,2,5,4,3,0,1,4,5,2,1,4,3,0,1,4,5,2,1,4,5,2,1]
def armRight : List Nat := [1,4,5,2,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,0,3,4,1,2,5,4,1,2,5,4,1,2,5,4,3,0,1,4,3,0,1,2,5,4,1]

def supplied : Option (List State × List State × List State) := do
  let P ← traceArm armShort
  let Q ← traceArm armLeft
  let R ← traceArm armRight
  return (P,Q,R)

def checked : Bool :=
  match supplied with
  | none => false
  | some (P,Q,R) => decide (valid P Q R)

theorem checked_sound (h : checked = true) :
    ∃ P Q R, supplied = some (P,Q,R) ∧ valid P Q R := by
  cases ht : supplied with
  | none => simp [checked,ht] at h
  | some A =>
    rcases A with ⟨P,Q,R⟩
    refine ⟨P,Q,R, ?_, ?_⟩
    · first | exact ht | rfl
    · apply of_decide_eq_true
      simpa only [checked,ht] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem checked_theta : checked = true := by decide

#print axioms checked_sound
#print axioms checked_theta

end Mathproofs.ErdosGyarfasUniformTheta
