import Mathlib

/-! Literal checks for the twelve two-generator certificates. This does not formalize
the torsion quotient, the rank-two group reduction, or the full ladder theorem. -/
namespace Mathproofs.ErdosGyarfasClassTwoRankTwo

abbrev State := Nat × Int × Int × Int
abbrev Edge := Nat × Nat × Int × Int

structure Fixture where
  shape : Nat
  modulus : Int
  word : List Nat

def edges (shape : Nat) : List Edge :=
  if shape=0 then
    [(0,1,0,0),(1,2,0,0),(0,3,0,0),(1,4,0,0),(2,5,0,0),(3,4,1,0),(4,5,0,1)]
  else
    [(0,1,0,0),(1,2,0,0),(2,3,0,0),(0,3,1,0),
     (4,5,0,0),(5,6,0,0),(6,7,0,0),(4,7,0,1)] ++
    (if shape=1 then [(0,4,0,0)] else [(0,8,0,0),(4,8,0,0)])

def lookup (u v : Nat) : List Edge → Option (Int × Int)
  | [] => none
  | (a,b,x,y)::e =>
    if u=a ∧ v=b then some (x,y)
    else if u=b ∧ v=a then some (-x,-y)
    else lookup u v e

def reduceMod (m x : Int) : Int := if m=0 then x else x % m

def step (f : Fixture) (s : State) (v : Nat) : Option State := do
  let (u,x,y,z) := s
  let (a,b) ← lookup u v (edges f.shape)
  return (v,x+a,y+b,reduceMod f.modulus (z+y*a))

def traceFrom (f : Fixture) : State → List Nat → Option (List State)
  | s, [] => some [s]
  | s, v::vs => do
    let t ← step f s v
    let rest ← traceFrom f t vs
    return s::rest

def beginning (f : Fixture) : State := (f.word.headD 0,0,0,0)

def run (f : Fixture) : Option (List State) :=
  traceFrom f (beginning f) (f.word.drop 1 ++ [f.word.headD 0])

def goodPair (m : Int) (a b : State) : Bool :=
  let (u,x,y,z) := a
  let (v,t,w,q) := b
  if u ≠ v then true else
    if m=0 then decide (a ≠ b ∧ (x-t).natAbs ≤ 5 ∧ (y-w).natAbs ≤ 5 ∧ (z-q).natAbs ≤ 5)
    else
      if reduceMod m x = reduceMod m t ∧ reduceMod m y = reduceMod m w then
        decide (x=t ∧ y=w ∧ reduceMod m z ≠ reduceMod m q)
      else true

def goodTrace (f : Fixture) (S : List State) : Prop :=
  S.length = 65 ∧ S.getLast? = some (beginning f) ∧
    S.dropLast.Pairwise (fun a b => goodPair f.modulus a b = true)

def checked (f : Fixture) : Bool :=
  match run f with
  | none => false
  | some S => decide (S.length = 65 ∧ S.getLast? = some (beginning f) ∧
      S.dropLast.Pairwise (fun a b => goodPair f.modulus a b = true))

theorem checked_sound (f : Fixture) (h : checked f = true) :
    ∃ S, run f = some S ∧ goodTrace f S := by
  cases hs : run f with
  | none => simp [checked,hs] at h
  | some S =>
    refine ⟨S, ?_, ?_⟩
    · first | exact hs | rfl
    · unfold goodTrace
      apply of_decide_eq_true
      simpa only [checked,hs] using h

def fixtures : List Fixture := [
  ⟨0, 0, [1,2,5,4,3,0,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,4,5,2,1,0,3,4,5,2,1,4,3,0,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,1,0,3,4,1,0,3,4,1,2,5,4,3,0 ]⟩,
  ⟨1, 0, [0,3,2,1,0,3,2,1,0,3,2,1,0,3,2,1,0,4,5,6,7,4,0,1,2,3,0,1,2,3,0,4,7,6,5,4,0,1,2,3,0,4,7,6,5,4,0,1,2,3,0,1,2,3,0,4,5,6,7,4,0,3,2,1 ]⟩,
  ⟨2, 0, [0,3,2,1,0,3,2,1,0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,8,4,7,6,5,4,8,0,1,2,3,0,1,2,3,0,8,4,7,6,5,4,8,0,1,2,3,0,8,4,5,6,7,4,8,0,3,2,1 ]⟩,
  ⟨0, 3, [0,3,4,1,0,3,4,1,0,3,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,4,3,0,1,2,5,4,3,0,1,2,5,4,1,0,3,4,1,2,5,4,3,0,1,4,5,2,1,4,3,0,1,4,5,2,1 ]⟩,
  ⟨0, 4, [0,3,4,1,0,3,4,1,0,3,4,1,0,3,4,5,2,1,0,3,4,1,0,3,4,5,2,1,4,3,0,1,4,3,0,1,2,5,4,3,0,1,2,5,4,1,2,5,4,3,0,1,4,3,0,1,4,3,0,1,4,5,2,1 ]⟩,
  ⟨0, 5, [0,3,4,1,0,3,4,1,0,3,4,1,0,3,4,1,0,3,4,5,2,1,0,3,4,5,2,1,4,3,0,1,2,5,4,3,0,1,4,3,0,1,2,5,4,1,2,5,4,3,0,1,4,3,0,1,4,3,0,1,4,5,2,1 ]⟩,
  ⟨1, 3, [0,3,2,1,0,4,5,6,7,4,5,6,7,4,0,1,2,3,0,1,2,3,0,4,7,6,5,4,7,6,5,4,0,3,2,1,0,4,5,6,7,4,5,6,7,4,0,1,2,3,0,4,7,6,5,4,7,6,5,4,0,3,2,1 ]⟩,
  ⟨1, 4, [0,3,2,1,0,3,2,1,0,4,5,6,7,4,5,6,7,4,5,6,7,4,0,1,2,3,0,1,2,3,0,1,2,3,0,4,7,6,5,4,0,3,2,1,0,4,7,6,5,4,0,1,2,3,0,4,7,6,5,4,0,3,2,1 ]⟩,
  ⟨1, 5, [0,3,2,1,0,3,2,1,0,3,2,1,0,4,5,6,7,4,5,6,7,4,0,1,2,3,0,1,2,3,0,4,7,6,5,4,7,6,5,4,0,1,2,3,0,4,5,6,7,4,0,1,2,3,0,4,7,6,5,4,0,3,2,1 ]⟩,
  ⟨2, 3, [0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,1,2,3,0,8,4,5,6,7,4,8,0,3,2,1,0,3,2,1,0,8,4,7,6,5,4,8,0,1,2,3,0,1,2,3,0,8,4,7,6,5,4,8,0,3,2,1 ]⟩,
  ⟨2, 4, [0,3,2,1,0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,1,2,3,0,1,2,3,0,8,4,7,6,5,4,8,0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,8,4,7,6,5,4,8,0,3,2,1 ]⟩,
  ⟨2, 5, [0,3,2,1,0,3,2,1,0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,1,2,3,0,8,4,5,6,7,4,8,0,1,2,3,0,8,4,7,6,5,4,8,0,1,2,3,0,8,4,7,6,5,4,8,0,3,2,1 ]⟩
]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16384 in
theorem checked_all : fixtures.all checked = true := by decide

#print axioms Mathproofs.ErdosGyarfasClassTwoRankTwo.checked_sound
#print axioms Mathproofs.ErdosGyarfasClassTwoRankTwo.checked_all
end Mathproofs.ErdosGyarfasClassTwoRankTwo
