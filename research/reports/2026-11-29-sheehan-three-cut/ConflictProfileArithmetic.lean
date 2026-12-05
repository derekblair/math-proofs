import Std.Tactic

namespace ConflictProfile

def choices (k r : Bool) : Nat :=
  if k then (if r then 1 else 0) else (if r then 2 else 1)

def totalChoices : List (Bool × Bool) → Nat
  | [] => 1
  | (k,r)::xs => choices k r * totalChoices xs

def equalProfile : List (Bool × Bool) → Bool
  | [] => true
  | (k,r)::xs => (k == r) && equalProfile xs

theorem mobius_indicator (xs : List (Bool × Bool)) :
    totalChoices xs % 2 = if equalProfile xs then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    rcases h with ⟨k,r⟩
    cases k <;> cases r <;> simp [totalChoices, choices, equalProfile, ih] 
  
def perms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap (fun x => (perms n (xs.erase x)).map (x::·))

def graphEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(0,2),(0,4),(2,4),(1,5),(1,3),(3,5)]

def edge (a b : Nat) : Nat × Nat := (min a b, max a b)
def cycleEdges (ys : List Nat) : List (Nat × Nat) :=
  (ys.zip (ys.drop 1 ++ [0])).map (fun (a,b) => edge a b)
def ms : List (Nat × Nat) := [(0,1),(2,3),(4,5)]

def cyclesWithProfileTwo : List (List Nat) :=
  ((perms 5 [1,2,3,4,5]).map (0::·)).filter (fun ys =>
    let es := cycleEdges ys
    decide (ys[1]! < ys[5]!) && es.all (fun p => graphEdges.contains p) &&
      es.contains (0,1) && es.contains (2,3) && !(es.contains (4,5)))

theorem octahedron_regular :
    (List.range 6).map (fun i => (graphEdges.filter (fun e => e.1==i || e.2==i)).length) =
    [4,4,4,4,4,4] := by decide

theorem octahedron_profile_two :
    cyclesWithProfileTwo = [[0,1,5,3,2,4]] := by decide

#print axioms mobius_indicator
#print axioms octahedron_regular
#print axioms octahedron_profile_two
end ConflictProfile
