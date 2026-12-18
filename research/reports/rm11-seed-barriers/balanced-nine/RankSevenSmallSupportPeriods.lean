import Lean

namespace BalancedNine.SmallSupportPeriods

def scaleSum (s : Int) : List Int → Int
  | [] => 0
  | x :: xs => s*x + scaleSum s xs

theorem scaleSum_eq (s : Int) (xs : List Int) : scaleSum s xs = s*xs.sum := by
  induction xs with
  | nil => simp [scaleSum]
  | cons x xs ih => simp [scaleSum, ih, Int.mul_add]

theorem period_zero (s : Int) (xs : List Int) (hs : s=1 ∨ s= -1) :
    scaleSum s xs % 3 = 0 ↔ xs.sum % 3 = 0 := by
  rw [scaleSum_eq]
  rcases hs with h | h <;> rw [h] <;> simp <;> omega

theorem directed_cost_formula (target chosen overlap : Nat)
    (ht : overlap ≤ target) (hc : overlap ≤ chosen) :
    2*(target-overlap)+(chosen-overlap)+3*overlap = 2*target+chosen := by omega

def basis (r : Nat) : List Nat := 0 :: (List.range r).map (fun i => 2^i)

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (choose k xs).map (x::·) ++ choose (k+1) xs

def character (r u x : Nat) : Int :=
  if ((List.range r).countP (fun j => (((u >>> j) &&& (x >>> j)) &&& 1) == 1)) % 2 == 0
  then 1 else -1

def signedCoefficient (r u : Nat) (b extra : List Nat) (neg : Nat) : Int :=
  (b.map (character r u)).sum +
  (extra.zipIdx.map (fun (x,j) => if (neg >>> j) &&& 1 == 1
    then -(character r u x) else character r u x)).sum

def localWeights (w r : Nat) : List Nat :=
  let b := basis r
  let rest := (List.range (2^r)).filter (fun x => !b.contains x)
  let t := (choose (w-r-1) rest).flatMap (fun extra =>
    (List.range (2^extra.length)).map (fun m =>
      (List.range (2^r)).countP (fun u => signedCoefficient r u b extra m % 3 != 0)))
  (List.range (2^r+1)).filter (fun v => t.contains v)

theorem exact_small_table :
    localWeights 1 0 = [1] ∧
    localWeights 2 1 = [1] ∧
    localWeights 3 2 = [3] ∧
    localWeights 4 2 = [1,4] ∧ localWeights 4 3 = [5] ∧
    localWeights 5 3 = [4,7] ∧ localWeights 5 4 = [11] := by decide

#print axioms period_zero
#print axioms directed_cost_formula
#print axioms exact_small_table
end BalancedNine.SmallSupportPeriods
