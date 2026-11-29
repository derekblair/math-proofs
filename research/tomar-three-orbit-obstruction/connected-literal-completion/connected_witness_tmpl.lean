def points := List.range 27
def blocks := List.range 117
def roles := List.range 13
def pairs (p : List Nat) : List Nat :=
  p.flatMap fun x => (p.filter (fun y => x<y)).map fun y => 27*x+y
def pointGood (T : List (List Nat)) : Bool :=
  let ps := T.flatMap pairs
  T.length==117 && T.all (fun x => x.length==3 && x.all (·<27) && x.toArray[0]! < x.toArray[1]! && x.toArray[1]! < x.toArray[2]!) &&
  ps.length==351 && (pairs points).all ps.contains
def parallel (T : Array (List Nat)) (L : List Nat) : Bool :=
  let q := L.flatMap (fun i => T[i]!)
  L.length==9 && q.length==27 && points.all q.contains
def projective (q : List Nat) : Bool :=
  q.length==3 && q.all (·<3) && (q.find? (· != 0)).getD 0 == 1
def dot (x y : List Nat) : Nat :=
  ((x.zip y).foldl (fun z (a,b) => z+a*b) 0) % 3
def on (labels lines : Array (List Nat)) (l r : Nat) : Bool :=
  dot labels[r]! lines[l]! == 0
def checkGeometry (labels lines : List (List Nat)) : Bool :=
  labels.length == 13 && labels.all projective && (labels.eraseDups).length==13 &&
  lines.length==2 && lines.all projective && (lines.eraseDups).length==2 &&
  [0,1].all (fun l => roles.countP (on labels.toArray lines.toArray l)==4) &&
  roles.countP (fun r => on labels.toArray lines.toArray 0 r && on labels.toArray lines.toArray 1 r)==1

def checkWitness (c : List (List Nat) × List (List Nat) × List (List Nat) × List (List (List Nat))) : Bool :=
  let (ts,l,n,a) := c
  let T := ts.toArray
  let L := l.toArray
  let N := n.toArray
  let A := a.toArray
  checkGeometry l n &&
  roles.all (fun r => parallel T (blocks.filter fun b => b/9==r)) &&
  [0,1].all (fun i => A[i]!.length==9 &&
    A[i]!.all (fun q => parallel T q && roles.all
      (fun r => q.countP (fun u => u/9 == r) == if on L N i r then 0 else 1)) &&
    blocks.all (fun b => (A[i]!.flatten).count b == if on L N i (b/9) then 0 else 1)) &&
  A[0]!.all (fun x => A[1]!.all fun y => x.countP y.contains≤1)

theorem steiner_systems : (F.all fun d => pointGood d.1)=true := by decide
theorem actual_compatible_pairs : F.all checkWitness = true := by decide
#print axioms steiner_systems
#print axioms actual_compatible_pairs

def graphCheck (T : Array (List Nat)) (L N : Array (List Nat)) (i : Nat) (g : Forest) : Bool :=
  let (c,d,parent,roots,sizes) := g
  let C := c.toArray
  let D := d.toArray
  let P := parent.toArray
  let Q := roots.toArray
  let S := sizes.toArray
  let allowed := blocks.filter fun b => on L N i (b/9)
  c.length==27 && d.length==27 && parent.length==27 && roots.length==sizes.length &&
  (List.range Q.size).all (fun j => points.countP (fun p => C[p]! == j)==S[j]!) &&
  points.all (fun p => C[p]! < Q.size &&
    if D[p]! == 0 then p == Q[C[p]!]! else
      P[p]! < 27 && C[P[p]!]! == C[p]! && D[P[p]!]! < D[p]! &&
      allowed.any (fun b => T[b]!.contains p && T[b]!.contains P[p]!)) &&
  allowed.all (fun b => match T[b]! with
    | [p,q,r] => C[p]! == C[q]! && C[p]! == C[r]!
    | _ => false)

def profile (f : List Forest) : List (List Nat) := f.map fun (_,_,_,_,k) => k
theorem connected_and_split_profiles :
    (G.map profile) = [[[27],[27]],[[27],[27]],[[27],[9,9,9]]] ∧
    ((F.zip G).all (fun ((T,L,N,_),graphs) => [0,1].all
      (fun i => graphCheck T.toArray L.toArray N.toArray i graphs.toArray[i]!))) = true := by decide
#print axioms connected_and_split_profiles
end ConnectedWitnesses
