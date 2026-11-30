import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace PetersenFivePump

def B := 12

def insideNbr (l mask : Nat) (a : Array Nat) (u : Nat) : List Nat :=
  let j := u/2
  let c := a[j]!
  let e := 2*l
  if u%2=0 then
    (if j=0 then (if mask.testBit 0 then [e+6] else [])
      else if a[j-1]!.testBit 0 then [2*(j-1)] else []) ++
    (if c.testBit 0 then [if j+1<l then 2*(j+1) else e] else []) ++
    (if c.testBit 2 then [u+1] else [])
  else
    (if j<5 then (if mask.testBit (j+1) then [e+7+j] else [])
      else if a[j-5]!.testBit 1 then [2*(j-5)+1] else []) ++
    (if c.testBit 1 then [if j+5<l then 2*(j+5)+1 else e+1+j+5-l] else []) ++
    (if c.testBit 2 then [u-1] else [])

def exitNbr (l mask : Nat) (a : Array Nat) (i : Nat) : List Nat :=
  if i=0 then (if a[l-1]!.testBit 0 then [2*(l-1)] else [])
  else if i<6 then
    let j:=l+i-6
    if a[j]!.testBit 1 then [2*j+1] else []
  else if i=6 then (if mask.testBit 0 then [0] else [])
  else if i<12 then (if mask.testBit (i-6) then [2*(i-7)+1] else [])
  else []

def follow (l mask : Nat) (a:Array Nat) : Nat → Nat → Nat → Nat → Option (Nat×Nat)
  | 0, _, _, _ => none
  | fuel+1, prev, u, seen =>
    if seen.testBit u then none
    else
      let seen := seen + 2^u
      if 2*l≤u then some (u-2*l,seen)
      else
        match (insideNbr l mask a u).filter (· != prev) with
        | [v] => follow l mask a fuel u v seen
        | _ => none

def trace (l mask : Nat) (a : Array Nat) : Nat → Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, seen, p =>
    if (List.range (2*l)).all (fun u => seen.testBit u) then some p else none
  | fuel+1, j, seen, p =>
    if seen.testBit (2*l+j) then trace l mask a fuel (j+1) seen p
    else match exitNbr l mask a j with
    | [] => trace l mask a fuel (j+1) seen p
    | [u] =>
      match follow l mask a (2*l+1) (2*l+j) u (seen+2^(2*l+j)) with
      | some (v,z) => trace l mask a fuel (j+1) z ((p.set! j v).set! v j)
      | none => none
    | _ => none

def literal (l mask : Nat) (data : List Nat) : Option (Array Nat) :=
  let a := data.toArray
  if data.length≠l then none
  else if !(data.all (fun b => decide (b<8))) then none
  else if !((List.range (2*l)).all (fun u => decide ((insideNbr l mask a u).length=2))) then none
  else trace l mask a 12 0 0 (Array.replicate 12 B)

def oldWord (spokes : Nat) : Nat → Nat → Nat → Option (List Nat)
  | 0, _, _ => some []
  | l+1, col, mask =>
    let a:=mask%2; let x:=mask/2%2; let s:=spokes/2^col%2
    let b:=2-a-s; let y:=2-x-s
    if b>1 ∨ y>1 then none
    else (oldWord spokes l (col+1) (mask/4*2+b+32*y)).map ((b+2*y+4*s)::·)

def perfect : Nat → List Nat → Array Nat → List (Array Nat)
  | _, [], E => [E]
  | 0, _::_, _ => []
  | f+1, a::xs, E =>
    xs.flatMap (fun b => perfect f (xs.erase b) ((E.set! a b).set! b a))

def sameSupport (p q : Array Nat) : Bool :=
  (List.range 12).all (fun i => decide (p[i]!<B ↔ q[i]!<B))

def joins (M E : Array Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, v, left =>
    let x := E[v]!
    if x=13 then decide (left=0)
    else if x≥B then false
    else
      let y:=M[x]!
      if y≥B then false else joins M E f y (left-2)

def lifted (old : Array Nat) (new : List (Array Nat)) : Bool :=
  if new.contains old then true else
    let xs := (List.range 12).filter (fun i => decide (old[i]!<B))
    let es := perfect 7 (xs++[12,13]) (Array.replicate 14 14)
    es.all (fun E =>
      !(joins old E 8 12 xs.length) ||
        new.any (fun z => sameSupport old z && joins z E 8 12 xs.length))

def test (mask : Nat) (codes : List (List Nat)) : Bool :=
  let v := codes.map (literal 35 mask)
  (v.all Option.isSome) &&
    (List.range 32).all (fun s =>
       match (oldWord s 5 0 mask).bind (literal 5 mask) with
       | none => true
       | some p => lifted p (v.filterMap id))

end PetersenFivePump
