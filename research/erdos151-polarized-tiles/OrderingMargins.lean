import Std
namespace Erdos151PolarOrder

def choose : Nat → Nat → Nat
| _, 0 => 1
| 0, _ + 1 => 0
| n + 1, k + 1 => choose n k + choose n (k + 1)

def full (n k : Nat) : Rat :=
  1 / (((n + 1) * choose n k : Nat) : Rat)

def trunc (n k : Nat) (a : Rat) : Rat :=
  ((List.range (n - k + 1)).map fun j =>
     ((if j % 2 = 0 then (1 : Rat) else -1) * (choose (n-k) j : Rat)) *
     a ^ (k+j+1) / ((k+j+1 : Nat) : Rat)).sum

def p0 : Rat := full 12 0 + 12 * full 12 1 + 30 * full 12 2 + 39 * full 12 3
def p1 : Rat :=
  trunc 11 0 (1/2) + 11 * trunc 11 1 (1/2) + 25 * trunc 11 2 (1/2) + 28 * trunc 11 3 (1/2)
def p2 : Rat :=
  trunc 11 0 (1/2) + 10 * trunc 11 1 (1/2) + 20 * trunc 11 2 (1/2) + 19 * trunc 11 3 (1/2)
def pU1 : Rat := full 12 0 + 11 * full 12 1 + 25 * full 12 2 + 28 * full 12 3
def pU2 : Rat := full 12 0 + 10 * full 12 1 + 20 * full 12 2 + 19 * full 12 3
def pCycle5 : Rat :=
  trunc 10 0 (2/5) + 10 * trunc 10 1 (2/5) + 20 * trunc 10 2 (2/5) + 19 * trunc 10 3 (2/5)

def pBip : Rat :=
  trunc 11 0 (1/2) + 10 * trunc 11 1 (1/2) + 20 * trunc 11 2 (1/2) +
  20 * trunc 11 3 (1/2) + 10 * trunc 11 4 (1/2) + 2 * trunc 11 5 (1/2)

def pNonbip : Rat :=
  trunc 11 0 (1/2) + 10 * trunc 11 1 (1/2) + 24 * trunc 11 2 (1/2) +
  19 * trunc 11 3 (1/2)

theorem p0_exact : p0 = (579 : Rat) / 2860 := by decide +kernel
theorem p1_exact : p1 = (1756961 : Rat) / 8110080 := by decide +kernel
theorem p2_exact : p2 = (200161 : Rat) / 1013760 := by decide +kernel
theorem pBip_exact : pBip = (22957 : Rat) / 114688 := by decide +kernel
theorem pNonbip_gt_pBip : pBip < pNonbip := by decide +kernel
theorem n60_boundary :
    12 < 60 * p0 ∧ 12 < 60 * p1 ∧ 12 < 60 * pBip ∧ 12 < 60 * pNonbip := by
  decide +kernel

#print axioms n60_boundary
#print axioms pNonbip_gt_pBip
end Erdos151PolarOrder
