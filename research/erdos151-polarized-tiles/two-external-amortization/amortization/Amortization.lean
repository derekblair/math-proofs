import Std
namespace Erdos151TileAmortization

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

def low (e : Nat) : Rat :=
  trunc (9+e) 0 (1/2) + 9 * trunc (9+e) 1 (1/2) +
  16 * trunc (9+e) 2 (1/2) + 12 * trunc (9+e) 3 (1/2)

theorem two_integrals : low 0 = (40751 : Rat)/161280 ∧
    low 2 = (24421 : Rat)/135168 ∧ (1 : Rat)/4 < low 0 ∧ (9 : Rat)/50 < low 2 := by
  decide +kernel

theorem margins :
    (79 : Rat)/400 ≤ 1/5 ∧
    12 < (61 : Rat)*79/400 ∧
    (79 : Rat)/400 ≤ 1/4 ∧
    (79 : Rat)/400 ≤ (1/4+9/50)/2 ∧
    (79 : Rat)/400 ≤ (1/4+2*9/50)/3 ∧
    (79 : Rat)/400 ≤ (1/4+3*9/50)/4 := by decide +kernel

#print axioms two_integrals
#print axioms margins
end Erdos151TileAmortization
