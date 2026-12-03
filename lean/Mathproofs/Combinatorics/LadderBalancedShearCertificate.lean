import Mathlib

/-! The balanced four-gain word, including its cyclic reduction and all
matching-site comparison divisors. This file certifies the finite integer
arithmetic; the affine quotient and regular-cover reduction are separate. -/
namespace Mathproofs.LadderBalancedShearCertificate
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def a : List Nat := [0, 1, 4, 1, 3, 5, 0, 5, 4, 7]
def b : List Nat := [6, 5, 4, 7, 2, 3, 0, 1]

def inverseLetter (i : Nat) : Nat := (i + 4) % 8
def inverseWord (w : List Nat) : List Nat := w.reverse.map inverseLetter
def walks (i : Nat) : List Nat :=
  let j := i % 4
  let p := List.range (j+1) ++ [5+j, 6+j, j+1] ++ (List.range (j+1)).reverse
  if i < 4 then p else p.reverse

def pushReduced (v : List Nat) (x : Nat) : List Nat :=
  match v with
  | p :: q :: v => if x == q then q :: v else x :: p :: q :: v
  | v => x :: v

def cyclicallyTrim : Nat → List Nat → List Nat
  | 0, xs => xs
  | k+1, xs =>
    if decide (4 ≤ xs.length) && xs[1]? == xs.reverse[1]? then
      cyclicallyTrim k xs.tail.dropLast
    else xs

def walk : List Nat :=
  let w := a ++ b ++ inverseWord a ++ inverseWord b
  let z := (w.flatMap fun i => (walks i).tail).foldl pushReduced [0]
  cyclicallyTrim z.length z.reverse

structure Phase where
  top : Int
  first : Int
  second : Int
  bottom : Int
  sign : Int
  shear : Int
  deriving DecidableEq

def neutral : Phase := ⟨0, 0, 0, 0, 1, 0⟩

def mul (p q : Phase) : Phase :=
  ⟨p.top + p.sign*q.top, p.first + p.sign*q.first,
    p.second + p.sign*q.second, p.bottom + p.sign*(q.bottom+p.shear*q.top),
    p.sign*q.sign, p.shear+q.shear⟩

def inv (p : Phase) : Phase :=
  ⟨-p.sign*p.top, -p.sign*p.first, -p.sign*p.second,
    -p.sign*(p.bottom-p.shear*p.top), p.sign, -p.shear⟩

def forward (i : Nat) : Phase :=
  match i with
  | 0 => ⟨0, 0, 0, 0, -1, 0⟩
  | 1 => ⟨0, 1, 0, 0, 1, 1⟩
  | 2 => ⟨0, 0, 1, 0, 1, -1⟩
  | 3 => ⟨1, 0, 0, 0, -1, 0⟩
  | _ => neutral

def edgeGain (u v : Nat) : Phase :=
  if decide (5 ≤ u ∧ u < 9 ∧ v = u+1) then forward (u-5)
  else if decide (5 ≤ v ∧ v < 9 ∧ u = v+1) then inv (forward (v-5))
  else neutral

def isEdge (u v : Nat) : Prop :=
  (u < 4 ∧ v = u+1) ∨ (v < 4 ∧ u = v+1) ∨
    (5 ≤ u ∧ u < 9 ∧ v = u+1) ∨ (5 ≤ v ∧ v < 9 ∧ u = v+1) ∨
    (u < 5 ∧ v = u+5) ∨ (v < 5 ∧ u = v+5)

instance (u v : Nat) : Decidable (isEdge u v) := by
  unfold isEdge
  infer_instance

def edges : List (Nat × Nat) := walk.zip walk.tail

def traced : Phase × List (Nat × Phase) :=
  edges.foldl (fun st edge =>
    (mul st.1 (edgeGain edge.1 edge.2), (edge.1, st.1) :: st.2))
    (neutral, [])

def comparisonDivisor (p q : Phase) : Nat :=
  let y := p.top-q.top
  let s := p.shear-q.shear
  if decide (y = 0 ∧ p.first = q.first ∧ p.second = q.second) then
    Nat.gcd s.natAbs (p.bottom-q.bottom).natAbs
  else Nat.gcd y.natAbs s.natAbs

def pairDivisors : List (Nat × Phase) → List Nat
  | [] => []
  | (i,p) :: tail =>
    (tail.filterMap fun (j,q) =>
      if decide (i = j ∧ p.sign = q.sign) then some (comparisonDivisor p q)
      else none) ++ pairDivisors tail

def balanced (w : List Nat) : Bool :=
  (List.range 4).all fun i => decide (w.count i = w.count (i+4))
def selectedDivisors : List Nat := pairDivisors traced.2

theorem certificate_raw_balance : balanced a = true ∧ balanced b = true := by decide
theorem certificate_is_closed_ladder_walk :
    edges.length = 2^7 ∧ walk.head? = walk.getLast? ∧
      edges.all (fun e => decide (isEdge e.1 e.2)) = true := by decide
theorem certificate_closes_in_integer_marker : traced.1 = neutral := by decide

theorem certificate_all_comparisons :
    selectedDivisors.count 1 = 406 ∧ selectedDivisors.count 2 = 49 ∧
      selectedDivisors.all (fun d => decide (d = 1 ∨ d = 2)) = true := by decide

theorem no_odd_prime_divides_comparison_divisors {p d : Nat}
    (hp : 3 ≤ p) (hd : d = 1 ∨ d = 2) : ¬ p ∣ d := by
  have hpos : 0 < d := by rcases hd with rfl | rfl <;> decide
  have hlt : d < p := by rcases hd with rfl | rfl <;> omega
  intro h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos h)

#print axioms certificate_raw_balance
#print axioms certificate_is_closed_ladder_walk
#print axioms certificate_closes_in_integer_marker
#print axioms certificate_all_comparisons
#print axioms no_odd_prime_divides_comparison_divisors

end Mathproofs.LadderBalancedShearCertificate
