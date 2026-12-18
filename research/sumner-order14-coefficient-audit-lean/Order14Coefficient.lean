import Init.Data.Nat.Div.Basic
import Init.Data.List.Nat.Range
import Init.Data.List.OfFn

namespace SumnerCount

/-- Coefficient of z^j in (1-z)^(-a), computed by the multiplicative
binomial recurrence rather than huge factorials. -/
def multisetCoeff (a : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (multisetCoeff a j * (a+j)) / (j+1)

/-- Truncated convolution by the factor for 2a signed child types of size k. -/
def factor (width k a : Nat) (old : List Nat) : List Nat :=
  (List.range width).map (fun i =>
    let terms := (List.range (i / k + 1)).map
      (fun j => old[i - j*k]! * multisetCoeff (2*a) j)
    terms.sum)

/-- Sequential stabilization: before child size k is added, the coefficient
of z^(k-1) is already independent of all unprocessed factors. -/
def step (width : Nat) (st : List Nat × List Nat) (k₀ : Nat) : List Nat × List Nat :=
  let k := k₀ + 1
  let a := st.2[k₀]!
  (st.1 ++ [a], factor width k a st.2)

def rootedCoefficients (width : Nat) : List Nat :=
  ((List.range width).foldl (step width) ([0], 1 :: List.replicate (width-1) 0)).1

def unrootedDirectedCoefficient (n : Nat) (a : List Nat) : Nat :=
  a[n]! - ((List.range n).map (fun i => a[i]! * a[n-i]!)).sum

def reversalFixedEven (n : Nat) (a : List Nat) : Nat := a[n / 2]!

def order14 : Nat :=
  let a := rootedCoefficients 14
  (unrootedDirectedCoefficient 14 a + reversalFixedEven 14 a) / 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem rooted_control : rootedCoefficients 14 =
    [0,1,2,7,26,107,458,2058,9498,44947,216598,1059952,5251806,26297238,132856766] := by decide

theorem unrooted_control :
    unrootedDirectedCoefficient 14 (rootedCoefficients 14) = 10598452 := by
  rw [rooted_control]
  decide

theorem fixed_control : reversalFixedEven 14 (rootedCoefficients 14) = 2058 := by
  rw [rooted_control]
  decide

theorem quotient_control : order14 = 5300255 := by
  simp only [order14, unrooted_control, fixed_control]

#print axioms rooted_control
#print axioms unrooted_control
#print axioms fixed_control
#print axioms quotient_control
end SumnerCount
