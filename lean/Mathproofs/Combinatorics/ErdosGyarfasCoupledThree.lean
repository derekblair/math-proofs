import Mathlib

/-! Exact finite certificate replay for the final characteristic-three local covers. -/
namespace Mathproofs.ErdosGyarfasCoupledThree

structure Phase where
  x : Int
  z : Int
  y : Int
  neg : Bool
  u : Int
  v : Int
  deriving Inhabited

def ident : Phase := ⟨0, 0, 0, false, 0, 0⟩
def sign (b : Bool) : Int := if b then -1 else 1

def compose (g h : Phase) : Phase :=
  let s := sign g.neg
  ⟨g.x + s * (h.x + g.u * h.y), g.z + s * (h.z + g.v * h.y),
   g.y + s * h.y, (g.neg != h.neg), g.u + h.u, g.v + h.v⟩

def inverse (g : Phase) : Phase :=
  let s := -(sign g.neg)
  ⟨s * (g.x - g.u * g.y), s * (g.z - g.v * g.y),
   s * g.y, g.neg, -g.u, -g.v⟩

def xgain (mode : Nat) : Phase := ⟨0, 0, 0, true, if mode == 0 then 1 else 0, 0⟩
def ygain (mode t : Nat) : Phase :=
  ⟨0, 0, 1, t == 1, if mode == 0 then 0 else 1, if mode == 0 then 1 else 0⟩

def edge (mode t a b : Nat) : Phase :=
  if a == 2 && b == 1 then xgain mode
  else if a == 1 && b == 2 then inverse (xgain mode)
  else if a == 3 && b == 1 then ygain mode t
  else if a == 1 && b == 3 then inverse (ygain mode t)
  else ident

def edgeOK (a b : Nat) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (b == 0 && (a == 1 || a == 2 || a == 3)) ||
  (a == 1 && (b == 2 || b == 3)) || (b == 1 && (a == 2 || a == 3))

def exactEq (g h : Phase) : Bool :=
  g.x == h.x && g.z == h.z && g.y == h.y && g.neg == h.neg && g.u == h.u && g.v == h.v

def modEq (g h : Phase) : Bool :=
  ((g.x-h.x)%3 == 0) && ((g.z-h.z)%3 == 0) && ((g.y-h.y)%3 == 0) &&
  g.neg == h.neg && ((g.u-h.u)%3 == 0) && ((g.v-h.v)%3 == 0)

def letter (a : Nat) : List Nat :=
  if a == 0 then [2,1,0] else if a == 1 then [3,1,0]
  else if a == 3 then [1,2,0] else if a == 4 then [1,3,0] else []

def rawOK (w : List Nat) : Bool :=
  w.all (fun k => k == 0 || k == 1 || k == 3 || k == 4) &&
  w.count 0 == w.count 3 && w.count 1 == w.count 4

def invWord (w : List Nat) : List Nat := w.reverse.map (fun k => (k+3)%6)

def stepReduce (q : List Nat) (v : Nat) : List Nat :=
  match q with
  | a :: b :: rest => if b == v then b :: rest else v :: a :: b :: rest
  | _ => v :: q

def trimCycle : Nat → List Nat → List Nat
  | 0, l => l
  | n+1, l =>
    if decide (4 ≤ l.length) && l[1]! == l[l.length-2]! then trimCycle n (l.drop 1).dropLast else l

def commuteWalk (u v : List Nat) : List Nat :=
  let L := (u ++ v ++ invWord u ++ invWord v).flatMap letter
  trimCycle L.length (L.foldl stepReduce [0]).reverse

def trace (mode t : Nat) : List (Nat × Nat) → Phase → List (Nat × Phase) × Phase
  | [], h => ([], h)
  | (a,b) :: next, h =>
    let (v,g) := trace mode t next (compose h (edge mode t a b))
    ((a,h) :: v,g)

def sep (s order c : Int) (a b : Nat × Phase) : Bool :=
  let g := a.2
  let h := b.2
  let z := (g.x-h.x) + s*(g.z-h.z)
  let u := (g.u-h.u) + s*(g.v-h.v)
  let y := g.y-h.y
  a.1 != b.1 || g.neg != h.neg || u%3 != 0 ||
  (if c == 0 then y%order != 0 || z%3 != 0 else (y + c*(order/3)*z)%order != 0)

def smallTop (a b : Nat × Phase) : Bool :=
  a.1 != b.1 || a.2.neg != b.2.neg || decide ((a.2.y-b.2.y).natAbs < 9)

def pairwise (f : (Nat × Phase) → (Nat × Phase) → Bool) : List (Nat × Phase) → Bool
  | [] => true
  | a :: l => l.all (f a) && pairwise f l

abbrev Direct := Nat × Nat × Int × Int × Int × List Nat × List Nat

def validDirect (row : Direct) : Bool :=
  let (mode,t,s,order,c,u,v) := row
  let L := commuteWalk u v
  let E := L.zip (L.drop 1)
  let (A,last) := trace mode t E ident
  rawOK u && rawOK v && u.length > 0 && v.length > 0 && L.length == 65 &&
  L.head? == L.getLast? && E.all (fun (a,b) => edgeOK a b) && exactEq last ident &&
  (if order == 27 then pairwise smallTop A &&
     ([0,1,2] : List Int).all (fun d => pairwise (sep s 27 d) A)
   else pairwise (sep s order c) A)

abbrev Uniform := Nat × List (List Nat)

def endPhase (t : Nat) (L : List Nat) (g : Phase) : Phase :=
  (trace 1 t (L.zip (L.drop 1)) g).2

def validUniform (row : Uniform) : Bool := Id.run do
  let (t,paths) := row
  if paths.length != 6 || !(paths.all (fun P => P.length == 17)) then return false
  let p0 := paths[0]!
  let p1 := paths[1]!
  let p2 := paths[2]!
  let b0 := p0[0]!
  let r0 := ident
  let r1 := endPhase t p0 r0
  let r2 := endPhase t p1 r0
  let r3 := endPhase t p2 r0
  let bs := [b0,p0[16]!,p1[16]!,p2[16]!]
  let rs := [r0,r1,r2,r3]
  let mut all := bs.zip rs
  let es := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  for (L,(u,v)) in paths.zip es do
    let edges := L.zip (L.drop 1)
    if L[0]! != bs[u]! || L[16]! != bs[v]! ||
      !(edges.all (fun (a,b) => edgeOK a b)) then return false
    let (points,last) := trace 1 t edges rs[u]!
    if !(modEq last rs[v]!) then return false
    all := all ++ points.drop 1
  return all.length == 94 && pairwise (fun a b => a.1 != b.1 || !(modEq a.2 b.2)) all


def direct0 : Direct := (0,0,0,3,0,[1, 0, 0, 0, 1, 4, 4, 3, 3, 1, 3, 4],[1, 0, 3, 3, 4, 0])
def direct1 : Direct := (0,0,0,9,0,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct2 : Direct := (0,0,0,9,1,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct3 : Direct := (0,0,0,9,2,[1, 0, 0, 0, 1, 4, 4, 3, 3, 1, 3, 4],[1, 0, 3, 3, 4, 0])
def direct4 : Direct := (0,0,0,27,0,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct5 : Direct := (0,0,1,3,0,[0, 1, 1, 3, 4, 3, 0, 4],[1, 0, 0, 3, 3, 3, 0, 4, 0, 0, 0, 0, 3, 1, 3, 3, 3, 4])
def direct6 : Direct := (0,0,1,9,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct7 : Direct := (0,0,1,9,1,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct8 : Direct := (0,0,1,9,2,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct9 : Direct := (0,0,1,27,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct10 : Direct := (0,0,2,3,0,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct11 : Direct := (0,0,2,9,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct12 : Direct := (0,0,2,9,1,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct13 : Direct := (0,0,2,9,2,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct14 : Direct := (0,0,2,27,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct15 : Direct := (0,1,0,3,0,[3, 4, 0, 4, 0, 4, 3, 3, 1, 3, 1, 0, 0, 3, 1, 0],[1, 4, 4, 3, 1, 0, 1, 4])
def direct16 : Direct := (0,1,0,9,0,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct17 : Direct := (0,1,0,9,1,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct18 : Direct := (0,1,0,9,2,[0, 0, 3, 4, 3, 1],[1, 3, 1, 1, 3, 4, 0, 4, 0, 4])
def direct19 : Direct := (0,1,0,27,0,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct20 : Direct := (0,1,1,3,0,[3, 4, 1, 1, 0, 4, 4, 1],[3, 1, 3, 4, 4, 3, 1, 1, 1, 4, 0, 0, 4, 0])
def direct21 : Direct := (0,1,1,9,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct22 : Direct := (0,1,1,9,1,[3, 4, 1, 1, 0, 4, 4, 1],[3, 1, 3, 4, 4, 3, 1, 1, 1, 4, 0, 0, 4, 0])
def direct23 : Direct := (0,1,1,9,2,[3, 4, 3, 0, 0, 1],[1, 3, 3, 0, 1, 0, 0, 4, 4, 3])
def direct24 : Direct := (0,1,1,27,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct25 : Direct := (0,1,2,3,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct26 : Direct := (0,1,2,9,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct27 : Direct := (0,1,2,9,1,[0, 0, 4, 1, 0, 4, 3, 1, 3, 3],[3, 4, 0, 0, 1, 3, 1, 4, 3, 4, 0, 3, 1, 0])
def direct28 : Direct := (0,1,2,9,2,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct29 : Direct := (0,1,2,27,0,[3, 0, 0, 0, 4, 3, 3, 0, 3, 1],[1, 0, 1, 4, 3, 1, 1, 4, 0, 1, 4, 4, 3, 4])
def direct30 : Direct := (1,0,0,9,0,[3, 1, 1, 0, 4, 3, 4, 0],[4, 4, 0, 3, 1, 1, 3, 4, 4, 0, 1, 1])
def direct31 : Direct := (1,0,0,9,1,[0, 0, 4, 0, 4, 0, 4, 3, 1, 3, 1, 1, 3, 3],[0, 0, 1, 1, 4, 3, 4, 4, 3, 0, 1, 3])
def direct32 : Direct := (1,0,0,9,2,[0, 1, 3, 1, 3, 4, 0, 4],[3, 0, 0, 4, 4, 3, 1, 1])
def direct33 : Direct := (1,0,0,27,0,[3, 1, 1, 0, 4, 3, 4, 0],[4, 4, 0, 3, 1, 1, 3, 4, 4, 0, 1, 1])
def direct34 : Direct := (1,1,0,9,0,[3, 1, 1, 0, 4, 3, 4, 0],[4, 4, 0, 3, 1, 1, 3, 4, 4, 0, 1, 1])
def direct35 : Direct := (1,1,0,9,1,[3, 1, 1, 0, 4, 3, 4, 0],[4, 4, 0, 3, 1, 1, 3, 4, 4, 0, 1, 1])
def direct36 : Direct := (1,1,0,9,2,[4, 1, 1, 3, 1, 4, 4, 4, 0, 1],[4, 4, 3, 4, 4, 1, 0, 1, 1, 1])
def direct37 : Direct := (1,1,0,27,0,[3, 1, 1, 0, 4, 3, 4, 0],[4, 4, 0, 3, 1, 1, 3, 4, 4, 0, 1, 1])
def uniform0 : Uniform := (0,[[0, 2, 1, 3, 0, 2, 1, 0, 2, 1, 3, 0, 2, 1, 3, 0, 1], [0, 3, 1, 0, 2, 1, 0, 3, 1, 0, 2, 1, 0, 3, 1, 2, 0], [0, 1, 3, 0, 1, 2, 0, 1, 3, 0, 1, 3, 0, 2, 1, 3, 0], [1, 3, 0, 2, 1, 3, 0, 1, 2, 0, 3, 1, 2, 0, 3, 1, 0], [1, 2, 0, 1, 3, 0, 2, 1, 3, 0, 1, 2, 0, 3, 1, 2, 0], [0, 3, 1, 0, 2, 1, 3, 0, 1, 2, 0, 1, 3, 0, 2, 1, 0]])
def uniform1 : Uniform := (1,[[0, 3, 1, 2, 0, 1, 2, 0, 3, 1, 2, 0, 3, 1, 2, 0, 1], [0, 1, 3, 0, 1, 3, 0, 2, 1, 3, 0, 1, 3, 0, 2, 1, 0], [0, 2, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 2, 0], [1, 3, 0, 2, 1, 0, 2, 1, 3, 0, 1, 3, 0, 2, 1, 3, 0], [1, 2, 0, 3, 1, 0, 2, 1, 3, 0, 2, 1, 0, 2, 1, 3, 0], [0, 2, 1, 3, 0, 1, 3, 0, 1, 2, 0, 3, 1, 0, 3, 1, 0]])
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem directCertificates0 : ([direct0, direct1, direct2, direct3, direct4, direct5, direct6, direct7].all validDirect) = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem directCertificates1 : ([direct8, direct9, direct10, direct11, direct12, direct13, direct14, direct15].all validDirect) = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem directCertificates2 : ([direct16, direct17, direct18, direct19, direct20, direct21, direct22, direct23].all validDirect) = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem directCertificates3 : ([direct24, direct25, direct26, direct27, direct28, direct29, direct30, direct31].all validDirect) = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem directCertificates4 : ([direct32, direct33, direct34, direct35, direct36, direct37].all validDirect) = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem uniformCertificates : ([uniform0, uniform1].all validUniform) = true := by decide
#print axioms directCertificates0
#print axioms directCertificates1
#print axioms directCertificates2
#print axioms directCertificates3
#print axioms directCertificates4
#print axioms uniformCertificates

end Mathproofs.ErdosGyarfasCoupledThree
