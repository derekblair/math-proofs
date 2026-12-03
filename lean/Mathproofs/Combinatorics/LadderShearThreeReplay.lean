import Mathproofs.Combinatorics.ErdosGyarfasCoupledThree

/-! Arithmetic certificate replay for the alternate ladder cores at prime 3.
The imported affine arithmetic is shared with the tetrahedron certificates.
The dependence of the group-theoretic reduction on these certificates is separate. -/
namespace Mathproofs.LadderShearThreeReplay

open Mathproofs.ErdosGyarfasCoupledThree

abbrev Skeleton := List Nat × List Nat × (Nat × Nat) × (Nat × Nat)

def theta (a b : Nat) : Skeleton :=
  let u := (List.range (a-1)).map (·+2)
  let v := (List.range (b-1)).map (·+(a+1))
  (0::u ++ [1,0], 0::v ++ [1,0], (a,1), (a+b-1,1))

def barbell : Skeleton :=
  ([0,1,2,3,4,5,0],[0,6,7,8,9,6,0],(5,0),(9,6))

def frame (shape : Nat) : Skeleton :=
  match shape with
  | 0 => theta 3 5
  | 1 => theta 5 3
  | 2 => theta 3 7
  | 3 => theta 7 3
  | 4 => theta 5 5
  | _ => barbell

def chord (shape i : Nat) : List Nat :=
  let (x,y,_,_) := frame shape
  if i == 0 then x else if i == 1 then y else if i == 3 then x.reverse else y.reverse

def skeletonEdges (shape : Nat) : List (Nat×Nat) :=
  let (x,y,_,_) := frame shape
  x.zip x.tail ++ y.zip y.tail

def hasEdge (shape a b : Nat) : Bool :=
  (skeletonEdges shape).contains (a,b) || (skeletonEdges shape).contains (b,a)

def gain (shape mode t a b : Nat) : Phase :=
  let (_,_,x,y) := frame shape
  if (a,b) == x then xgain mode
  else if (b,a) == x then inverse (xgain mode)
  else if (a,b) == y then ygain mode t
  else if (b,a) == y then inverse (ygain mode t)
  else ident

def walk (shape : Nat) (u v : List Nat) : List Nat :=
  let L := (u ++ v ++ invWord u ++ invWord v).flatMap (fun i => (chord shape i).tail)
  trimCycle L.length (L.foldl stepReduce [0]).reverse

def traceCore (shape mode t : Nat) :
    List (Nat × Nat) → Phase → List (Nat × Phase) × Phase
  | [], h => ([], h)
  | (a,b) :: rest, h =>
    let (w,g) := traceCore shape mode t rest (compose h (gain shape mode t a b))
    ((a,h) :: w,g)

abbrev Slot := Nat × Nat × Nat × Int × Int × Int
abbrev Direct := Slot × List Nat × List Nat
abbrev Uniform := Slot × Nat × List (List Nat)

def dyadicLength (n : Nat) : Bool := n == 32 || n == 64 || n == 128 || n == 256

def validDirect (row : Direct) : Bool :=
  let ((h,m,t,s,n,c),u,v) := row
  let L := walk h u v
  let P := L.zip L.tail
  let (q,last) := traceCore h m t P ident
  rawOK u && rawOK v && u.length > 0 && v.length > 0 &&
    dyadicLength P.length && L.head? == L.getLast? &&
    P.all (fun e => hasEdge h e.1 e.2) && exactEq last ident &&
    (if n == 27 then pairwise smallTop q &&
      ([0,1,2] : List Int).all (fun i => pairwise (sep s 27 i) q)
     else pairwise (sep s n c) q)

abbrev Mark := Nat × Bool × Int × Int × Int

def normalize (s n c : Int) (x : Nat × Phase) : Mark :=
  let (p,g) := x
  let b := g.x+s*g.z
  let u := (g.u+s*g.v)%3
  if c == 0 then (p,g.neg,g.y%n,b%3,u)
  else (p,g.neg,(g.y+c*(n/3)*b)%n,0,u)

def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def validUniform (row : Uniform) : Bool := Id.run do
  let ((h,m,t,s,n,c),e,L) := row
  if !(e == 8 || e == 16 || e == 32 || e == 64) || L.length != 6 then return false
  if !(L.all (fun p => p.length == e+1)) then return false
  let endAt (p : List Nat) (z : Phase) :=
    (traceCore h m t (p.zip p.tail) z).2
  let b₀ := (L[0]!.headD 99,ident)
  let b₁ := (L[0]!.getLastD 99,endAt L[0]! ident)
  let b₂ := (L[1]!.getLastD 99,endAt L[1]! ident)
  let b₃ := (L[2]!.getLastD 99,endAt L[2]! ident)
  let B := #[b₀,b₁,b₂,b₃]
  let mut used := B.toList.map (normalize s n c)
  for (P,(i,j)) in L.zip pairs do
    let u := B[i]!
    let v := B[j]!
    if P.head? != some u.1 || P.getLast? != some v.1 then return false
    let edges := P.zip P.tail
    if !(edges.all (fun x => hasEdge h x.1 x.2)) then return false
    let (vertices,endMark) := traceCore h m t edges u.2
    if normalize s n c (v.1,endMark) != normalize s n c v then return false
    used := used ++ (vertices.drop 1).map (normalize s n c)
  return used.length == 4+6*(e-1) && decide used.Nodup

end Mathproofs.LadderShearThreeReplay
