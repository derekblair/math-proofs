prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

namespace TwoSurvivorSmallArithmetic

def chooseTwo (n : Nat) : Nat := n*(n-1)/2

def productPowers (n j : Nat) : Nat :=
  let u := chooseTwo (n-j)
  let v := chooseTwo j
  let s := j*(n-j)
  u^u*v^v*s^s

/-- Cleared positive integer comparison of (N^N/(u^u v^v s^s))^(1/s).
For j,k interior counts its consequence for log ratios uses monotone log. -/
def ratioLE (n j k : Nat) : Bool :=
  let N := chooseTwo n
  let m := N^N
  let sj := j*(n-j)
  let sk := k*(n-k)
  decide (m^sk * productPowers n k ^ sj ≤ m^sj * productPowers n j ^ sk)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem checked_low_weights :
    ([2,3,4,5,6,7] : List Nat).all
      (fun n => ((List.range (n-1)).map Nat.succ).all (fun j => ratioLE n (n/2) j)) = true := by
  decide

/-- Cleared small-n check for the concavity-boundary f(n-2) >= f(2). -/
def boundaryLE (n : Nat) : Bool :=
  let N := chooseTwo n
  let a := n-2
  decide (N^4 * chooseTwo a ^ (a*a) ≤ N^(a*a))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem checked_low_deriv_boundary :
    ([4,5,6,7] : List Nat).all boundaryLE = true := by decide

def ratioLT (n j k : Nat) : Bool :=
  let N := chooseTwo n
  let m := N^N
  let sj := j*(n-j)
  let sk := k*(n-k)
  decide (m^sk * productPowers n k ^ sj < m^sj * productPowers n j ^ sk)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem checked_strict_off_balance :
    ([2,3,4,5,6,7] : List Nat).all
      (fun n => ((List.range (n-1)).map Nat.succ).all
        (fun j => if j = n/2 ∨ j = n-n/2 then true else ratioLT n (n/2) j)) = true := by
  decide

#print axioms checked_strict_off_balance
#print axioms checked_low_weights
#print axioms checked_low_deriv_boundary

end TwoSurvivorSmallArithmetic
