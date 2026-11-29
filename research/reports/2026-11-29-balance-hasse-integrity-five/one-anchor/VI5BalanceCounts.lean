import Std
namespace VI5Balance
abbrev Arc := Nat × Nat
structure CType where
  size : Nat
  arcs : List Arc

structure Row where
  types : List Nat
  first : Nat
  second : Nat
  total : Nat
  oriented : Nat

def assemble (cat : Array CType) (types : List Nat) : Nat × List Arc :=
  types.foldl (fun (n,E) i =>
    match cat[i]? with
    | none => (n,E)
    | some C =>
      let place := fun j => if j = 0 then 0 else n+j-1
      (n+C.size, E ++ C.arcs.map (fun (a,b) => (place a, place b)))) (1,[])

def grow (E : List Arc) (remaining : List Nat) (A : List Nat) : List Nat :=
  remaining.filter (fun v => A.contains v || E.any (fun (x,y) =>
    (x == v && A.contains y) || (y == v && A.contains x)))

def comps (E : List Arc) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _+1, [] => []
  | fuel+1, x::xs =>
    let R := x::xs
    let A := (List.range R.length).foldl (fun C _ => grow E R C) [x]
    A :: comps E fuel (R.filter (fun v => !(A.contains v)))

def predMasks (vs : Array Nat) (E : List Arc) : Array Nat :=
  vs.map (fun target => (List.range vs.size).foldl
    (fun m j => if E.contains (vs[j]!,target) then m ||| (1 <<< j) else m) 0)

def prefixWays (pre : Array Nat) : Array Nat := Id.run do
  let lim := 1 <<< pre.size
  let mut dp := Array.replicate lim 0
  dp := dp.set! 0 1
  for mask in [1:lim] do
    let mut s := 0
    for i in [0:pre.size] do
      if mask.testBit i then
        let prev := mask - (1 <<< i)
        if (pre[i]! &&& prev) == pre[i]! then s := s + dp[prev]!
    dp := dp.set! mask s
  return dp

def localDistribution (C : List Nat) (E : List Arc) : Array Nat := Id.run do
  let vs := (0::C).toArray
  let pre := predMasks vs E
  let f := prefixWays pre
  let r := prefixWays (predMasks vs (E.map Prod.swap))
  let lim := 1 <<< vs.size
  let mut out := Array.replicate vs.size 0
  for mask in [0:lim] do
    if !mask.testBit 0 && (mask &&& pre[0]!) == pre[0]! then
      let suffix := lim-1-(mask+1)
      let ways := f[mask]! * r[suffix]!
      if ways != 0 then
        let j := ((List.range vs.size).filter (fun i => mask.testBit i)).length
        out := out.set! j (out[j]! + ways)
  return out

def fact (n : Nat) : Nat := (List.range n).foldl (fun a b => a*(b+1)) 1

def choose (n k : Nat) : Nat := if k>n then 0 else fact n / (fact k * fact (n-k))

def shuffle (A B : Array Nat) : Array Nat := Id.run do
  let N := A.size-1; let M := B.size-1
  let mut C := Array.replicate (N+M+1) 0
  for i in [0:A.size] do
    let a := A[i]!
    if a != 0 then
      for j in [0:B.size] do
        let b := B[j]!
        if b != 0 then
          let ways := a*b*choose (i+j) i*choose (N-i+M-j) (N-i)
          C := C.set! (i+j) (C[i+j]! + ways)
  return C

def count (n : Nat) (E : List Arc) : Nat :=
  let cs := comps E n ((List.range n).drop 1)
  let D := cs.foldl (fun a c => shuffle a (localDistribution c E)) #[1]
  D.foldl (· + ·) 0

def check (cat : Array CType) (r : Row) : Bool :=
  let (n,E) := assemble cat r.types
  let z := count n E
  let c := count n ((r.first,r.second)::E)
  let d := count n ((r.second,r.first)::E)
  z > 0 && z == r.total && c == r.oriented && c+d == z &&
    z <= 3*c && 3*c <= 2*z
end VI5Balance
