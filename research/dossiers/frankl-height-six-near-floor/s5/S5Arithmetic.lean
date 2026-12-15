import Lean

namespace FranklS5OneException

def quota (u r : Nat) : Nat :=
  ((List.range 4).filter (fun i => u > (r-u)*2^i)).length

def lg (u : Nat) : Nat :=
  ((List.range 8).filter (fun i => 2^i < u)).length

def sumCap (i rx ry : Nat) : Nat :=
  ((List.range (i+1)).map (fun j =>
    (2^j*rx)/(2^j+1) + (2^(i-j)*ry)/(2^(i-j)+1))).foldl max 0

def fits (q n b d u v : Nat) : Bool := Id.run do
  let R := n+3
  let T := R-1
  let D := n+q
  let W := 2*R+q*(n-b-2)
  let E := n-2+q
  let H := 2*R+q*(n-2)+b
  let C := b*(n+4+q)+2-q
  let g := quota u (n+4) + quota v (n+4-q)
  let base := (d-1)^2
  if (b-1)*(D+2*R-d-u-v) > C ||
      (3*D+E)*R > H*R+(b-2)*u*v ||
      2*u*v+R*(base+(D-d)*g) > W*R ||
      lg u + lg v > n-b-2 then
    return false
  let P := n-b-2-lg v
  let P2 := (u-1)*(if q = 0 then v-1 else v)
  if 2*P2+T*(base+(D-d)*g) > (2*T+q*P)*T then
    return false
  for o in List.range (n-b-1) do
    for h in [b-1,b] do
      let m := h+o
      let e := D + (m+2)/3 - 4
      if m ≥ 5 && D ≤ 2^m-1-m-m*(m-1)/2 &&
          (3*D+e)*R ≤ (2*R+q*m+h)*R+(b-2)*u*v &&
          2*u*v+R*(base+o+(D-d-1)*g) ≤ (2*R+q*o)*R &&
          (3*D+e)*T ≤ (2*T+2*h+q*min P o)*T+(b-2)*P2 then
        return true
  return false

def exact (q n b d : Nat) : Bool := Id.run do
  let R := n+3
  let L := n+q+2*R-d-(b*(n+4+q)+2-q)/(b-1)
  for u in List.range' 1 R do
    let lo := max 1 (L-u)
    for v in List.range' lo (R+1-lo) do
      if fits q n b d u v then return false
  return true

def test (q n b d : Nat) : Bool :=
  let R := n+3
  let D := n+q
  let W := 2*R+q*(n-b-2)
  let H := 2*R+q*(n-2)+b
  let L := D+2*R-d-(b*(n+4+q)+2-q)/(b-1)
  let U := max (R*(L-R)) ((R*(n-2+q+3*D-H)+b-3)/(b-2))
  let G := ((List.range 4).filter (fun i =>
    let C := sumCap i (n+4) (n+4-q)
    L > C || 4*U > C^2)).length
  (W < (d-1)^2) || (R^2 < U) ||
    (W*R < 2*U+R*((d-1)^2+(D-d)*G)) || exact q n b d

def bank (start len : Nat) : Bool :=
  [0,1].all (fun q => (List.range' start len).all (fun n =>
    (List.range' 3 (n-4)).all (fun b => (List.range (n-b)).all (test q n b))))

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
end FranklS5OneException
