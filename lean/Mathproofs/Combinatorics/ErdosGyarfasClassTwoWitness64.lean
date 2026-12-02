import Mathlib

/-! Exact finite cycle witness for the class-two lift of a two-cell ladder.
This module checks the literal witness, not absence of shorter cycles or
the universal assertion in the parent research note. -/
namespace Mathproofs.ErdosGyarfasClassTwoWitness64

abbrev State := Nat × Int × Int × Int

def start : State := (1,0,0,0)

def forward : Nat → Nat → Option (Int × Int)
  | 0, 1 => some (0,0)
  | 1, 2 => some (0,0)
  | 0, 3 => some (0,0)
  | 1, 4 => some (0,0)
  | 2, 5 => some (0,0)
  | 3, 4 => some (1,0)
  | 4, 5 => some (0,1)
  | _, _ => none

def label (u v : Nat) : Option (Int × Int) :=
  if u < v then forward u v else (forward v u).map (fun (a,b) => (-a,-b))

def normalize (p k : Int) : Int := if p=0 then k else k % p

/-- Multiplication by a signed chord generator or a zero-labelled tree edge.
The central coordinate uses the lower-triangular convention y*a. -/
def step (p : Int) (s : State) (v : Nat) : Option State := do
  let (u,x,y,z) := s
  let (a,b) ← label u v
  return (v,normalize p (x+a),normalize p (y+b),normalize p (z+y*a))

def traceFrom (p : Int) : State → List Nat → Option (List State)
  | s, [] => some [s]
  | s, v::vs => do
    let next ← step p s v
    let rest ← traceFrom p next vs
    return s::rest

/-- Destinations, including the repeated starting base vertex at the end. -/
def destinations : List Nat :=
  [2,5,4,3,0,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,4,5,2,1,0,3,4,5,2,1,4,3,
   0,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,1,0,3,4,1,0,3,4,1,2,5,4,3,0,1]

def run (p : Int) : Option (List State) := traceFrom p start destinations

def goodTrace (S : List State) : Prop :=
  S.length = 65 ∧ S.getLast? = some start ∧ S.dropLast.Nodup

def accepted (p : Int) : Bool :=
  match run p with
  | none => false
  | some S => decide (S.length = 65 ∧ S.getLast? = some start ∧ S.dropLast.Nodup)

theorem accepted_sound (p : Int) (h : accepted p = true) :
    ∃ S, run p = some S ∧ goodTrace S := by
  cases hs : run p with
  | none => simp [accepted,hs] at h
  | some S =>
    refine ⟨S, ?_, ?_⟩
    · first | exact hs | rfl
    · unfold goodTrace
      apply of_decide_eq_true
      simpa only [accepted,hs] using h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem integral_witness : ∃ S, run 0 = some S ∧ goodTrace S :=
  accepted_sound 0 (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite67_witness : ∃ S, run 67 = some S ∧ goodTrace S :=
  accepted_sound 67 (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite1009_witness : ∃ S, run 1009 = some S ∧ goodTrace S :=
  accepted_sound 1009 (by decide)

#print axioms Mathproofs.ErdosGyarfasClassTwoWitness64.accepted_sound
#print axioms Mathproofs.ErdosGyarfasClassTwoWitness64.integral_witness
#print axioms Mathproofs.ErdosGyarfasClassTwoWitness64.finite67_witness
#print axioms Mathproofs.ErdosGyarfasClassTwoWitness64.finite1009_witness

end Mathproofs.ErdosGyarfasClassTwoWitness64
