import Std

namespace RareShaft

abbrev State := List Nat × List Nat

def H : List Nat := [1,2,3]
def bits : List Nat := [0,1]

def xorSet (q d : Nat) : Nat :=
  (List.range 4).foldl (fun x a =>
   if q.testBit a then x ||| (1 <<< (a ^^^ d)) else x) 0

def step (S : State) (letter : Nat) : State :=
  let R := H.flatMap fun a => H.map fun c =>
    H.foldl (fun out b => if b == c then out else
      let q := S.1[(a-1)*3 + b-1]!
      out ||| xorSet q (if letter == 1 then b ^^^ c else 0)) 0
  let C := bits.flatMap fun a => bits.map fun c =>
    bits.foldl (fun y b => min y
      (S.2[2*a+b]! + (if letter != b then 1 else 0) + (if b != c then 1 else 0))) 4
  (R,C)

def start : State := ([1,0,0,0,1,0,0,0,1],[0,1,1,0])
def eval (w : List Nat) : State := w.foldl step start
def full (S : State) : Bool := S.1.all (· == 15)
def fullScalar (S : State) : Bool :=
  S.1.all fun q => (q &&& 3) != 0 && (q &&& 12) != 0

def words : List (List Nat) :=[[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [0, 0, 1, 0, 1], [0, 1, 0, 1, 0], [0, 1, 0, 1, 1], [0, 1, 1, 0, 0], [1, 0, 1, 0, 1], [1, 0, 1, 1, 0], [0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0], [1, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 1], [1, 0, 1, 1, 0, 0], [0, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 1, 0], [0, 0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 1, 0, 0]]

def states : List State := words.map eval
def closed : Bool :=
  states.all fun s => bits.all fun d => states.contains (step s d)
def narrowBounds : Bool :=
  words.all fun w => (full (eval w) || w.length <= 5) &&
                     (fullScalar (eval w) || w.length <= 4)
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
def runWords : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, bit => (runWords n (1-bit)).flatMap fun w => [bit :: w, bit :: bit :: w]
def clippedRuns (n : Nat) : List (List Nat) := runWords n 0 ++ runWords n 1
theorem scalar_every_four_runs :
  (clippedRuns 4).all (fun w => fullScalar (eval w)) = true := by decide
theorem vector_every_six_runs :
  (clippedRuns 6).all (fun w => full (eval w)) = true := by decide
theorem sharp_three_scalar_and_five_vector :
  fullScalar (eval [0,1,0]) = false ∧ full (eval [0,1,0,1,0]) = false := by decide
theorem closed_exact : closed = true := by decide
theorem narrow_bounds : narrowBounds = true := by decide
theorem state_count : states.eraseDups.length = 42 := by decide
theorem complete_count :
  (states.filter full).length = 20 ∧ (states.filter fullScalar).length = 28 := by decide
#print axioms closed_exact
#print axioms narrow_bounds
#print axioms state_count
#print axioms complete_count
end RareShaft
