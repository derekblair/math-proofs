import Std
namespace Erdos151TileSharp60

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
def primitive (k : Nat) : Rat := (1 - (1/2 : Rat)^(k+1))/((k+1 : Nat):Rat)
def bip (e : Nat) : Rat := primitive (4+e) + primitive (5+e) - primitive (9+e)
def other (e : Nat) : Rat :=
  trunc (9+e) 0 (1/2) + 9*trunc (9+e) 1 (1/2) +
  19*trunc (9+e) 2 (1/2) + 12*trunc (9+e) 3 (1/2)
def cap (l : Nat) := l + (9-l)*(l/2) + (9-l)^2/4
theorem sharp_margins : bip 0 = (2641 : Rat)/10240 ∧
    bip 2 = (20981 : Rat)/114688 ∧
    other 0 = (84043 : Rat)/322560 ∧ other 2 = (500471 : Rat)/2703360 ∧
    bip 0 < other 0 ∧ bip 2 < other 2 ∧
    (1 : Rat)/5 < bip 0 ∧
    (1 : Rat)/5 < (bip 0 + bip 2)/2 ∧
    (1 : Rat)/5 < (bip 0 + 2*bip 2)/3 ∧
    (1 : Rat)/5 < (bip 0 + 3*bip 2)/4 ∧
    cap 5 ≤ 17 ∧ cap 7 ≤ 17 ∧ cap 9 ≤ 17 := by decide +kernel
#print axioms sharp_margins
end Erdos151TileSharp60
