import Lean

namespace FranklS4OneException

def cap (q n b : Nat) : Nat :=
  if q = 0 then b*(n+3)+2 else b*(n+4)+1

def need (q n : Nat) : Nat := if q = 0 then 10 else n-1

def quota (u r : Nat) : Nat :=
  ((List.range 3).filter (fun i => u > (r-u)*2^i)).length

def sumCap (i rx ry : Nat) : Nat :=
  ((List.range (i+1)).map (fun j =>
    (2^j*rx)/(2^j+1) + (2^(i-j)*ry)/(2^(i-j)+1))).foldl max 0

def l2 (u : Nat) : Nat :=
  ((List.range 8).filter (fun i => 2^i < u)).length

def second (n b d u v : Nat) : Bool :=
  let R := n+1
  let P := n-b-2-l2 v
  let D := n+1
  let E := n-1
  l2 u + l2 v ≤ n-b-2 &&
  (E+3*D)*R ≤ (2*R+2*b+P)*R+(b-2)*(u-1)*v &&
  2*(u-1)*v+R*((d-1)^2+(D-d)*(quota u (n+3)+quota v (n+2))) ≤ (2*R+P)*R

def testExact (q n b d : Nat) : Bool := Id.run do
  let R := n+2
  let D := n+q
  let W := 2*R+q*(n-b-2)
  let E := need q n
  let H := 2*R+q*(n-2)+b
  for u in List.range' 1 R do
    for v in List.range' 1 R do
      if (b-1)*(D+2*R-d-u-v) ≤ cap q n b &&
          (E+3*D)*R ≤ H*R+(b-2)*u*v &&
          2*u*v + R*((d-1)^2+(D-d)*(quota u (n+3)+quota v (n+3-q))) ≤ W*R && (q = 0 || second n b d u v)
      then return false
  return true

def test (q n b d : Nat) : Bool :=
  let R := n+2
  let D := n+q
  let W := 2*R+q*(n-b-2)
  let H := 2*R+q*(n-2)+b
  let L := D+2*R-d-cap q n b/(b-1)
  let U := max (R*(L-R)) ((R*(need q n+3*D-H)+b-3)/(b-2))
  let G := ((List.range 3).filter (fun i =>
    let C := sumCap i (n+3) (n+3-q)
    L > C || 4*U > C^2)).length
  (W < (d-1)^2) || (R^2 < U) ||
    (W*R < 2*U+R*((d-1)^2+(D-d)*G)) || testExact q n b d

def bank (start len : Nat) : Bool :=
  [0,1].all (fun q => (List.range' start len).all (fun n =>
    (List.range' 4 (n-5)).all (fun b => (List.range (n-b)).all (test q n b))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem census13_23 : bank 13 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem census24_43 : bank 24 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem census44_63 : bank 44 20 = true := by decide +kernel

#print axioms census13_23
#print axioms census24_43
#print axioms census44_63
end FranklS4OneException
