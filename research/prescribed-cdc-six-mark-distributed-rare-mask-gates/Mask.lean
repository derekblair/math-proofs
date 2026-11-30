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

def sumset (A B : Nat) : Nat :=
  (List.range 4).foldl (fun z x =>
    if A.testBit x then z ||| xorSet B x else z) 0

def size (A : Nat) : Nat := ((List.range 4).filter A.testBit).length

def lowerCardinal : Bool :=
  (List.range 16).all fun a =>
   (List.range 16).all fun b =>
    if size a + size b > 4 then sumset a b == 15 else true

theorem cardinal_sumset : lowerCardinal = true := by decide

theorem independent_pair_lines :
    H.all (fun a => H.all fun b =>
      if a != b then sumset (1 ||| 1 <<< a) (1 ||| 1 <<< b) == 15 else true)
    = true := by decide

def A : List Nat := [12,10,6]
def N : List Nat := [14,14,14]
def R : List Nat := [13,11,7]
def F : List Nat := [15,15,15]

def graft (P : List Nat) (leaf : Nat) : List Nat :=
  H.map fun h => H.foldl (fun a c => if h == c then a else
    a ||| xorSet P[c-1]! (if leaf == 1 then h ^^^ c else 0)) 0

theorem rare_pendant :
    graft A 0 = N ∧ graft A 1 = R ∧
    graft N 0 = N ∧ graft N 1 = F ∧
    graft R 0 = F ∧ graft R 1 = R ∧
    graft F 0 = F ∧ graft F 1 = F := by decide

theorem alternating_masks :
    [[0,1,0,1],[1,0,1,0],[0,1,0,1,0],[1,0,1,0,1]].all
        (fun w => (eval w).1.all (fun m => size m >= 3)) = true := by decide

theorem adjacent_0110 :
    (eval [0,1,1,0]).1 =
    [3,15,15,15,5,15,15,15,9] := by decide

#print axioms cardinal_sumset
#print axioms independent_pair_lines
#print axioms rare_pendant
#print axioms alternating_masks
#print axioms adjacent_0110

end RareShaft
