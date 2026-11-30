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

def size (s : Nat) : Nat := ((List.range 4).filter s.testBit).length
def best (w : List Nat) : Nat :=
  ((eval w).1.map size).foldl max 0

def run (n b : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | k+1 => (run k (1-b)).flatMap fun w => [b::w,b::b::w]

theorem three_run_rank_neutral :
    (run 3 0 ++ run 3 1).all (fun w => best w >= 3) = true := by decide
theorem four_run_rank_neutral :
    (run 4 0 ++ run 4 1).all (fun w => best w == 4) = true := by decide
theorem two_long_runs :
    best [0,0,1,1] = 3 ∧ best [1,1,0,0] = 3 := by decide

def pairs : List (List Nat) :=
  [[0,1],[1,0],[0,0,1],[0,1,1],[1,0,0],[1,1,0]]
theorem diagonal_pair_lines :
    pairs.all (fun w =>
      (((eval w).1[0]!) == 12) &&
      (((eval w).1[4]!) == 10) &&
      (((eval w).1[8]!) == 6)) = true := by decide

theorem filtered_model_bounds :
    38+2*(4*3+13*2) = 114 ∧ 38+2*(1*4+16*2) = 110 ∧
    38+2*(3*3+16*2+2) = 124 ∧
    38+2*(3*3+15*2+1) = 118 := by decide

#print axioms three_run_rank_neutral
#print axioms four_run_rank_neutral
#print axioms two_long_runs
#print axioms diagonal_pair_lines
#print axioms filtered_model_bounds
end RareShaft
