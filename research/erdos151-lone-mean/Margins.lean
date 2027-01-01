import Std
namespace Erdos151LoneMean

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
def half (counts : List Nat) : Rat :=
  (counts.zipIdx.map fun (x,i) => (x : Rat) * trunc 11 i (1/2)).sum
def p (k : Nat) : Rat := (1-(1/2 : Rat)^(k+1))/((k+1 : Nat):Rat)
def oddCap (t l : Nat) : Nat := l + (t-l)*(l/2)+(t-l)^2/4
def tail : List (Nat × List Nat) := [
  (3,[1,9,16,12]), (4,[1,8,12,7]), (5,[1,7,9,4]), (6,[1,6,6,2]),
  (7,[1,5,4,0]), (8,[1,4,2,0]), (9,[1,3,1,0]), (10,[1,2,0]), (11,[1,1]), (12,[1])]
theorem all_margins :
    (11 : Rat)/50 < p 5+p 6-p 11 ∧
    (10 : Rat)/50 < p 6+p 6-p 11 ∧
    (11 : Rat)/50 < half [1,11,29,28] ∧
    (10 : Rat)/50 < half [1,10,24,19] ∧
    (([5,7,9,11] : List Nat).all fun l => decide (oddCap 11 l ≤ 26)) = true ∧
    (([5,7,9] : List Nat).all fun l => decide (oddCap 10 l ≤ 21)) = true ∧
    (tail.all fun (l,v) => decide (((12-l : Nat) : Rat)/50 < half v)) = true ∧
    (1 : Rat)/5 < full 12 0 + 12*full 12 1 + 30*full 12 2 + 39*full 12 3 := by decide +kernel
#print axioms all_margins
end Erdos151LoneMean
