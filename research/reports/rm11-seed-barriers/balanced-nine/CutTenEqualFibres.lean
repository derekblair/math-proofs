import Lean
namespace CutTenEqualFibres

def fit (a b c d i j k l : Nat) : Bool :=
  if i+j+k+l < 12 || 32-a+i > 21 then true
  else
    let h1 := (b-j)+i
    let h2 := (c-k)+j
    let h3 := (d-l)+k
    let h4 := l
    let t := min 9 h1
    let w := min (9-t) (h3+h4)
    4*h1 + 2*h2 + 3*h3 + h4 - (4*t+w) > 12

def allFit (a b c d : Nat) : Bool :=
  (List.range (a+1)).all fun i =>
  (List.range (b+1)).all fun j =>
  (List.range (c+1)).all fun k =>
  (List.range (d+1)).all fun l => fit a b c d i j k l

theorem twoEqual  : allFit 12 4 4 12 = true := by decide
theorem union20   : allFit 12 0 12 8 = true := by decide
theorem union21   : allFit 11 3 9 9 = true := by decide

def chi (a : Bool) : Int := if a then -1 else 1
theorem fourCharacterSum (p q : Bool) :
    1 + chi p + chi q + chi (p != q) = if !p && !q then 4 else 0 := by
  cases p <;> cases q <;> decide

theorem noThreeSmall (a b c : Int) (ha : a ≤ -4) (hb : b ≤ -4)
    (hc : c ≤ -4) (h : 0 ≤ 6 + a + b + c) : False := by omega

#print axioms twoEqual
#print axioms union20
#print axioms union21
#print axioms fourCharacterSum
#print axioms noThreeSmall
end CutTenEqualFibres
