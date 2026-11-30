import Mathlib

namespace TwoThirdTransitivity

def b (n k : Nat) := Nat.fast_choose n k

def fsum (k : Nat) (f : Nat → Nat → Nat) : Nat :=
  (List.range (k+1)).foldl (fun z i =>
    z + (List.range (k+1)).foldl (fun w j => w + f i j) 0) 0

def pref (a k i j : Nat) :=
  b (a+i) i * b (a+k-j) (k-j)

def total (a d k : Nat) : Nat :=
  fsum k fun i j =>
    pref a k i j * b (2*d-1+j) j * b (2*d-1+j+k-i) (k-i)

def noShort (a d k : Nat) : Nat :=
  fsum k fun i j =>
    pref a k i j * b (d-1+j) j * b (2*d-1+j+k-i) (k-i)

def noLong (a d k : Nat) : Nat :=
  fsum k fun i j =>
    pref a k i j * b (2*d-1+j+k-i) (2*d-1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem counts :
    total 89 13 9 = 234905028726770229262050460 ∧
    total 89 13 9 - noShort 89 13 9 = 156649336406549555102090375 ∧
    total 89 13 9 - noLong 89 13 9 = 156521157806275909266847929 := by
  decide

/-- Exact arithmetic certificate for the three-chain interleavings.
The report supplies the word-bijection interpretation of these sums. -/
theorem exact_thresholds :
    let t := total 89 13 9
    let p := t - noShort 89 13 9
    let q := t - noLong 89 13 9
    2*t < 3*p ∧ t < 2*q ∧ 3*q < 2*t := by
  dsimp only
  rw [counts.2.1, counts.2.2, counts.1]
  decide

theorem choose_correct (n k : Nat) : b n k = n.choose k := by
  unfold b
  rw [Nat.choose_eq_fast_choose]

#print axioms counts
#print axioms exact_thresholds
#print axioms choose_correct
end TwoThirdTransitivity
