import Std

namespace DisconnectedSeparator
structure F where
  n : Nat
  d : Nat
def f (n d : Nat) : F := ⟨n,d⟩
def mul (x y : F) : F := f (x.n*y.n) (x.d*y.d)
def add (x y : F) : F := f (x.n*y.d+y.n*x.d) (x.d*y.d)
def power (x : F) (k : Nat) : F := f (x.n^k) (x.d^k)
def cmp (x y : F) : Bool := x.n*y.d < y.n*x.d
def sum (xs : List F) : F := xs.foldl add (f 0 1)
def complement (x : F) : F := f (x.d-x.n) x.d
def survival (m c j : Nat) : F :=
  (List.range j).foldl (fun prod i => mul prod (f (m-i) (m+c-i))) (f 1 1)
def saving (m c : Nat) (b : F) : F :=
  mul (complement b) (sum ((List.range (min m 4)).map
    (fun j => mul (power b j) (survival m c (j+1)))))
def admissible (m c : Nat) : Bool :=
  (59*(m+c) < 100*m) && (100*m < 72*(m+c))
def verify (m c : Nat) : Bool :=
  if admissible m c && !(m == 3 && c == 2) then
    let b := f (36*(m+c)) (100*m)
    cmp (f 1 1) (add (mul (f 2 1) (saving m c b)) (saving (m-1) c b))
  else true

theorem bounded_range :
    ((List.range 48).all fun i =>
      (List.range (i+2)).all fun j => verify (i+2) (j+1)) = true := by decide

theorem large_range :
    let b := f 36 59
    let y := f 569 1000
    cmp (f 1 3) (mul (complement b) (sum ((List.range 4).map
      (fun j => mul (power b j) (power y (j+1)))))) = true := by decide

theorem ratio_bound : (46 : Nat)*59*1000 > 569*(50*100-4*59) := by decide
theorem lower_slots : cmp (f 25 18) (add (f 1 1) (power (f 43 68) 2)) = true := by decide
theorem small_x_exclusion : (41 : Nat)*123 > 5000 := by decide
theorem lower_middle : (28 : Nat)*124*3 > 10000 := by decide

theorem five_margin_fixture :
    3*1027 > (2 : Nat)*1540 ∧
    3*1027*26 < (1540 : Nat)*53 ∧
    3*1378*7 < (1540 : Nat)*19 := by decide

#print axioms bounded_range
#print axioms large_range
#print axioms ratio_bound
#print axioms lower_slots
#print axioms small_x_exclusion
#print axioms lower_middle
#print axioms five_margin_fixture
end DisconnectedSeparator
