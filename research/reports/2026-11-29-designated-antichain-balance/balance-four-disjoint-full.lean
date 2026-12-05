import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace FourMatchingPartition
abbrev Mode := List (List Nat)
abbrev Matching := List (Nat × Nat)
def labels : List Nat := [0,1,2,3]
def pairs : List (Nat×Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def insertAll (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b::bs => (a::b::bs) :: (insertAll a bs).map (b::·)
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | a::as => (perms as).flatMap (insertAll a)
def extOrders := perms labels
def before (a b : Nat) : List Nat → Bool
  | [] => false
  | x::xs => if x == a then true else if x == b then false else before a b xs
def modes (m : Matching) : List Mode :=
  [[[]]] ++ ((labels.filter (fun a => !(m.any fun p => p.1 == a || p.2 == a))).map (fun a => [[a]])) ++
    (m.flatMap fun p => [[[p.1],[p.2]], [[p.1,p.2],[p.2,p.1]]])
def accepts (u : Mode) (w : List Nat) : Bool :=
  u.contains (w.take (u.headD []).length)
def row (u v : Mode) : Nat × List Int :=
  let fs := extOrders.filter (fun o => accepts u o && accepts v o.reverse)
  (fs.length,pairs.map (fun (a,b) => (fs.map (fun o => if before a b o then (1:Int) else -1)).sum))
def wdot (w s : List Int) : Int := ((w.zip s).map (fun (a,b) => a*b)).sum
def checkRow (w : List Int) (n : Nat) (s : List Int) : Bool :=
  decide (3*wdot w s ≤ (n:Int)*w.sum)
def checkDual (a b : Matching) (w : List Int) : Bool :=
  w.length == 6 && w.any (· > 0) && w.all (· ≥ 0) &&
  (modes a).all (fun u => (modes b).all (fun v => let (n,s) := row u v; checkRow w n s))
def checkedMix (a b : Matching) (p q s : Nat×Nat) : Bool :=
  let takeRow (pair : Nat×Nat) := row ((modes a)[pair.1]?.getD []) ((modes b)[pair.2]?.getD [])
  let (n,x) := takeRow p
  let (m,y) := takeRow q
  let (k,z) := takeRow s
  n > 0 && m > 0 && k > 0 &&
    ((x.zip y).zip z).all (fun ((u,v),w) =>
      decide (2*(n:Int)*m*k ≤ 2*(m:Int)*k*u + (n:Int)*k*v + (n:Int)*m*w))

def matchList : List Matching := [[],[(2,3)],[(1,2)],[(1,3)],[(0,1)],[(0,1),(2,3)],[(0,2)],[(0,2),(1,3)],[(0,3)],[(0,3),(1,2)]]
def dual : List (Nat × Nat × List Int) := [(0,1,[0,0,0,1,0,2]),(0,2,[1,0,0,2,0,0]),(0,3,[1,0,0,0,2,0]),(0,5,[0,0,0,1,0,2]),(0,7,[1,0,0,0,2,0]),(0,9,[1,0,0,2,0,0]),(1,1,[0,0,0,0,0,1]),(1,2,[1,0,0,2,0,0]),(1,3,[1,0,0,0,2,0]),(1,5,[0,0,0,0,0,1]),(1,7,[1,0,0,0,2,0]),(1,9,[1,0,0,2,0,0]),(2,0,[0,0,0,2,0,1]),(2,1,[0,1,0,0,0,2]),(2,2,[0,0,0,1,0,0]),(2,3,[0,0,0,2,0,1]),(2,4,[0,0,0,2,0,1]),(2,5,[0,1,0,0,0,2]),(2,6,[0,0,0,2,0,1]),(2,7,[0,0,0,2,0,1]),(2,8,[0,0,0,2,0,1]),(2,9,[0,0,0,1,0,0]),(3,1,[0,0,0,1,0,2]),(3,2,[1,0,0,2,0,0]),(3,3,[0,0,0,0,1,0]),(3,5,[0,0,0,1,0,2]),(3,7,[0,0,0,0,1,0]),(3,9,[1,0,0,2,0,0]),(4,0,[2,0,0,0,1,0]),(4,1,[0,0,0,1,0,2]),(4,2,[2,0,0,0,1,0]),(4,3,[2,0,0,1,0,0]),(4,4,[1,0,0,0,0,0]),(4,5,[0,0,0,1,0,2]),(4,6,[2,0,0,0,1,0]),(4,7,[2,0,0,1,0,0]),(4,8,[2,0,0,0,1,0]),(4,9,[2,0,0,0,1,0]),(5,0,[2,0,0,0,1,0]),(5,1,[0,0,0,0,0,1]),(5,2,[2,0,0,0,1,0]),(5,3,[2,0,0,1,0,0]),(5,4,[1,0,0,0,0,0]),(5,5,[0,0,0,0,0,1]),(5,6,[2,0,0,0,1,0]),(5,7,[2,0,0,1,0,0]),(5,8,[2,0,0,0,1,0]),(5,9,[2,0,0,0,1,0]),(6,0,[0,2,0,0,0,1]),(6,1,[0,0,0,1,0,2]),(6,2,[0,2,0,0,0,1]),(6,3,[0,2,0,0,0,1]),(6,4,[0,2,0,0,0,1]),(6,5,[0,0,0,1,0,2]),(6,6,[0,1,0,0,0,0]),(6,7,[0,1,0,0,0,0]),(6,8,[0,1,0,1,0,1]),(6,9,[0,1,0,1,0,1]),(7,0,[0,2,0,0,0,1]),(7,1,[0,0,0,1,0,2]),(7,2,[0,2,0,0,0,1]),(7,3,[0,0,0,0,1,0]),(7,4,[0,2,0,0,0,1]),(7,5,[0,0,0,1,0,2]),(7,6,[0,1,0,0,0,0]),(7,7,[0,0,0,0,1,0]),(7,8,[0,1,0,1,0,1]),(7,9,[0,1,0,1,0,1]),(8,1,[0,0,0,1,0,2]),(8,2,[1,0,0,2,0,0]),(8,3,[1,0,0,0,2,0]),(8,5,[0,0,0,1,0,2]),(8,7,[1,0,0,0,2,0]),(8,8,[0,0,1,0,0,0]),(8,9,[0,0,1,0,0,0]),(9,0,[0,0,0,2,0,1]),(9,1,[0,1,0,0,0,2]),(9,2,[0,0,0,1,0,0]),(9,3,[0,0,0,2,0,1]),(9,4,[0,0,0,2,0,1]),(9,5,[0,1,0,0,0,2]),(9,6,[0,0,0,2,0,1]),(9,7,[0,0,0,2,0,1]),(9,8,[0,0,0,2,0,1]),(9,9,[0,0,0,1,0,0])]
def primal : List (Nat × Nat × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) := [(0,0,(1,4),(1,3),(2,4)),(0,4,(1,2),(1,1),(2,2)),(0,6,(1,2),(1,3),(2,2)),(0,8,(1,3),(1,2),(2,4)),(1,0,(1,4),(1,3),(2,4)),(1,4,(1,2),(1,1),(2,2)),(1,6,(1,2),(1,3),(2,2)),(1,8,(1,3),(1,2),(2,4)),(3,0,(1,4),(1,3),(3,4)),(3,4,(1,2),(1,1),(3,2)),(3,6,(1,2),(1,3),(3,2)),(3,8,(1,3),(1,2),(3,4)),(8,0,(3,4),(1,4),(4,3)),(8,4,(3,2),(1,2),(4,1)),(8,6,(3,2),(1,2),(4,3))]

def getMatch (i : Nat) : Matching := matchList[i]?.getD []
def dualPairs := dual.map (fun (a,b,_) => (a,b))
def primalPairs := primal.map (fun (a,b,_,_,_) => (a,b))
def allPairs := ((List.range 10).flatMap fun a => (List.range 10).map fun b => (a,b))
def expectedBad := allPairs.filter (fun (a,b) =>
  let l := getMatch a
  let r := getMatch b
  (l.isEmpty || (l.length == 1 && l.any (·.2 == 3))) &&
  (r.isEmpty || (r.length == 1 && r.any (·.1 == 0))) &&
  !(l == [(0,3)] && r == [(0,3)]))
theorem checkedClassification :
    dualPairs.length = 85 ∧ primalPairs.length = 15 ∧
    primalPairs = expectedBad ∧
    (allPairs.all fun p => dualPairs.contains p || primalPairs.contains p) = true := by decide +kernel
theorem checkedDualPartition :
    (dual.all fun (a,b,w) => checkDual (getMatch a) (getMatch b) w) = true := by decide +kernel
theorem checkedPrimalPartition :
    (primal.all fun (a,b,p,q,r) => checkedMix (getMatch a) (getMatch b) p q r) = true := by decide +kernel
#print axioms checkedClassification
#print axioms checkedDualPartition
#print axioms checkedPrimalPartition
abbrev LocalMode := Nat×Nat
abbrev SideCells := List (LocalMode×LocalMode)
def groups (a : Matching) : List (List Nat) :=
  a.map (fun (x,y) => [x,y]) ++
    ((labels.filter (fun x => !(a.any fun p => p.1 == x || p.2 == x))).map (fun x => [x]))
def localModes (g : List (List Nat)) : List LocalMode :=
  (99,0) :: ((List.range g.length).flatMap fun i =>
    (List.range (g[i]?.getD []).length).map fun r => (i,r+1))
def acceptsLocal (g : List (List Nat)) (mode : LocalMode) (o : List Nat) : Bool :=
  (o.take mode.2).all (fun a => (g[mode.1]?.getD []).contains a)
def cellRows (a b : Matching) : List ((LocalMode×LocalMode) × Nat × List Int) :=
  let g := groups a
  let h := groups b
  ((localModes g).flatMap fun u => (localModes h).map fun v =>
    let fs := extOrders.filter (fun o => acceptsLocal g u o && acceptsLocal h v o.reverse)
    ((u,v),fs.length,pairs.map (fun (i,j) => (fs.map (fun o => if before i j o then (1:Int) else -1)).sum)))
  |>.filter (fun (_,n,_) => n > 0)
structure Chop where
  kind : Nat
  side : Nat
  a : Nat
  depth : Nat
  subset : List Nat
  p : Nat
  q : Nat
  r : Nat
  s : Nat
inductive Tree where
  | leaf (w : List Int)
  | node (c : Chop) (l r : Tree)
def rows0 (data : List ((LocalMode×LocalMode) × Nat × List Int)) : List (List Int) :=
  (List.range 6).map fun i => data.map fun (_,n,s) => n - 3*(s[i]?.getD 0)
def rowOf (cut : Chop) (isLeft : Bool) (desc : SideCells) : List Int :=
  desc.map fun (x,y) =>
    let (k,d) := if cut.side == 0 then x else y
    let (l,e) := if cut.side == 0 then y else x
    let opp := e == 0 || (l == cut.a && e ≤ cut.depth)
    let base : Int := if opp && d == 0 then 1 else 0
    let eligible := opp && (if cut.kind == 1 then d == 1 else d > 0)
    let hit := cut.subset.contains k
    let exc : Int := if eligible && hit == isLeft then 1 else 0
    let total := if cut.kind == 2 then exc + base else exc
    if isLeft then cut.q*total-cut.p*base else cut.s*total-cut.r*base
def checkCut (a b : Matching) (c : Chop) : Bool :=
  let gs := if c.side == 0 then groups a else groups b
  let hs := if c.side == 0 then groups b else groups a
  c.side ≤ 1 && (localModes hs).contains (c.a,c.depth) &&
  !c.subset.isEmpty && c.subset.length == c.subset.eraseDups.length &&
  c.subset.length < gs.length && c.subset.all (· < gs.length) &&
  c.p > 0 && c.q > 0 && c.r > 0 && c.s > 0 &&
  (if c.kind == 1 then decide (c.q*c.s ≤ c.p*c.r)
   else c.kind == 2 && c.depth ≤ 1 && c.p == 4 && c.q == 1 && c.r == 4 && c.s == 1)
def checkLeaf (w : List Int) (rows : List (List Int)) (n : Nat) : Bool :=
  let m := (w.take 6).sum
  let dot i := ((w.zip rows).map fun (x,row) => x*(row[i]?.getD 0)).sum
  w.length == rows.length && w.all (· ≥ 0) && m > 0 &&
  dot 0 ≥ 8*m && (List.range n).all (fun i => dot i ≥ 0)
def checkTree (a b : Matching) (desc : SideCells) : Tree → List (List Int) → Bool
  | .leaf w, rows => checkLeaf w rows desc.length
  | .node c left right, rows =>
    checkCut a b c &&
    checkTree a b desc left (rows ++ [rowOf c true desc]) &&
    checkTree a b desc right (rows ++ [rowOf c false desc])
def checkFullTree (a b : Matching) (t : Tree) : Bool :=
  let cells := cellRows a b
  let desc : SideCells := cells.map (·.1)
  desc.head? == some ((99,0),(99,0)) && checkTree a b desc t (rows0 cells)

def branch0 : Matching × Matching × Tree := ([],[],.node ⟨1,1,0,1,[3],1,1,1,1⟩ (.node ⟨1,0,3,1,[1,3],1,1,1,1⟩ (.leaf [3,0,0,5,0,4,18,12]) (.leaf [1,0,0,1,0,1,3,3])) (.node ⟨1,0,3,1,[1,3],1,1,1,1⟩ (.node ⟨1,1,0,1,[3],2,1,1,2⟩ (.leaf [2,0,0,5,0,3,4,16,10]) (.node ⟨1,0,3,1,[1,3],1,2,2,1⟩ (.node ⟨1,1,1,1,[2,3],1,1,1,1⟩ (.node ⟨1,0,0,1,[1,3],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,0,4,4,14]) (.leaf [0,0,1,2,0,0,0,0,6,18,18,6])) (.node ⟨1,0,2,1,[3],1,1,1,1⟩ (.leaf [3,0,0,10,0,2,0,0,36,24,12,18]) (.node ⟨1,1,3,1,[3],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,0,12,6,0,12]) (.leaf [3,0,0,8,0,1,0,0,18,12,6,0,18])))) (.leaf [2,0,0,3,0,1,0,0,6,6]))) (.leaf [4,0,0,5,0,3,12,18])))
def branch1 : Matching × Matching × Tree := ([],[(0,1)],.node ⟨1,1,0,1,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[1,3],1,1,1,1⟩ (.leaf [3,0,0,5,0,4,18,12]) (.leaf [1,0,0,1,0,1,3,3])) (.node ⟨1,0,2,1,[1,3],1,1,1,1⟩ (.node ⟨1,0,2,1,[1,3],1,2,2,1⟩ (.node ⟨1,1,0,1,[2],2,1,1,2⟩ (.leaf [1,0,0,3,0,2,0,0,6,6]) (.node ⟨1,1,1,1,[1,2],1,1,1,1⟩ (.node ⟨1,0,0,2,[1,3],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,4,0,4,14]) (.leaf [0,0,1,2,0,0,0,0,18,6,18,6])) (.node ⟨1,0,1,1,[3],1,1,1,1⟩ (.leaf [3,0,0,10,0,2,0,0,24,36,12,18]) (.node ⟨1,1,3,1,[2],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,12,0,6,0,12]) (.leaf [3,0,0,8,0,1,0,0,12,18,6,0,18]))))) (.leaf [3,0,0,5,0,2,16,4,10])) (.leaf [4,0,0,5,0,3,12,18])))
def branch2 : Matching × Matching × Tree := ([],[(0,2)],.node ⟨1,1,0,1,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[1,3],1,1,1,1⟩ (.leaf [3,0,0,5,0,4,18,12]) (.leaf [1,0,0,1,0,1,3,3])) (.node ⟨1,0,2,1,[1,3],1,1,1,1⟩ (.node ⟨1,1,0,1,[2],2,1,1,2⟩ (.leaf [2,0,0,5,0,3,4,16,10]) (.node ⟨1,0,0,2,[1,3],1,1,1,1⟩ (.node ⟨1,1,0,1,[2],3,1,1,3⟩ (.leaf [7,0,0,19,0,4,0,36,36,0,6]) (.node ⟨1,1,0,1,[2],4,1,1,4⟩ (.leaf [17,0,0,44,0,8,0,72,0,0,60,12]) (.node ⟨1,0,0,1,[1,3],1,1,1,1⟩ (.leaf [6,0,0,14,0,1,0,12,0,0,0,18,6]) (.leaf [5,0,0,10,0,0,0,0,0,0,0,12,12])))) (.node ⟨1,1,0,1,[2],3,1,1,3⟩ (.leaf [7,0,0,19,0,4,0,36,36,0,6]) (.node ⟨1,0,0,1,[1,3],1,1,1,1⟩ (.leaf [9,0,0,22,0,2,0,24,0,0,36,12]) (.leaf [1,0,0,2,0,0,0,0,0,0,3,3]))))) (.leaf [4,0,0,5,0,3,12,18])))
def branch3 : Matching × Matching × Tree := ([],[(0,3)],.node ⟨1,1,0,1,[2],1,1,1,1⟩ (.node ⟨1,0,0,2,[1,3],1,1,1,1⟩ (.node ⟨1,0,0,1,[1,3],1,1,1,1⟩ (.node ⟨1,0,0,2,[1,3],1,2,2,1⟩ (.node ⟨1,0,2,1,[3],1,1,1,1⟩ (.leaf [3,0,0,22,0,8,72,0,0,72,18]) (.leaf [0,0,2,10,0,3,48,0,30,24,12])) (.leaf [1,0,0,1,0,1,0,0,0,6])) (.leaf [1,0,0,1,0,1,0,0,6])) (.leaf [1,0,0,1,0,1,0,6])) (.node ⟨1,0,0,2,[1,3],1,1,1,1⟩ (.leaf [3,0,0,5,0,4,18,12]) (.leaf [1,0,0,1,0,1,3,3])))
def branch4 : Matching × Matching × Tree := ([(0,3)],[],.node ⟨1,1,0,2,[3],1,1,1,1⟩ (.leaf [1,0,0,1,0,1,6]) (.node ⟨1,0,3,1,[1,2],1,1,1,1⟩ (.node ⟨1,1,0,1,[3],1,1,1,1⟩ (.leaf [1,0,0,1,1,0,0,0,6]) (.node ⟨1,1,0,2,[3],2,1,1,2⟩ (.leaf [1,0,0,1,1,0,0,0,0,6]) (.node ⟨1,1,1,1,[2,3],1,1,1,1⟩ (.leaf [3,0,2,10,0,0,0,48,30,24,12]) (.leaf [8,0,0,22,0,3,0,72,0,72,18])))) (.leaf [4,0,0,5,2,1,12,18])))
def branch5 : Matching × Matching × Tree := ([(0,3)],[(0,1)],.node ⟨1,1,0,2,[2],1,1,1,1⟩ (.leaf [1,0,0,1,1,0,6]) (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.node ⟨1,1,0,1,[2],1,1,1,1⟩ (.leaf [1,0,0,1,1,0,0,0,6]) (.node ⟨1,1,0,2,[2],2,1,1,2⟩ (.leaf [1,0,0,1,1,0,0,0,0,6]) (.node ⟨1,1,1,1,[1,2],1,1,1,1⟩ (.leaf [3,0,2,10,0,0,0,48,30,24,12]) (.leaf [8,0,0,22,0,3,0,72,0,72,18])))) (.leaf [4,0,0,5,2,1,12,18])))
def branch6 : Matching × Matching × Tree := ([(0,3)],[(0,2)],.node ⟨1,1,0,2,[2],1,1,1,1⟩ (.leaf [1,0,0,1,0,1,6]) (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.node ⟨1,1,0,2,[2],2,1,1,2⟩ (.leaf [1,0,0,1,0,1,0,0,6]) (.node ⟨1,1,0,2,[2],3,1,1,3⟩ (.leaf [12,0,0,29,0,4,0,36,66,6]) (.node ⟨1,1,0,2,[2],4,1,1,4⟩ (.leaf [16,0,0,37,0,4,0,36,0,60,6]) (.node ⟨1,0,2,1,[1,2],1,2,2,1⟩ (.node ⟨1,0,2,1,[1,2],1,3,3,1⟩ (.node ⟨1,0,2,1,[1,2],1,4,4,1⟩ (.node ⟨2,0,0,1,[1,2],4,1,4,1⟩ (.leaf [8,0,0,18,0,1,0,0,0,0,24,0,0,3,6]) (.leaf [5,0,0,10,0,0,0,0,0,0,12,0,0,0,12])) (.leaf [29,0,0,63,0,4,0,0,0,0,84,0,12,6])) (.leaf [29,0,0,63,0,4,0,0,0,0,84,18,6])) (.leaf [5,0,0,9,1,0,0,0,0,0,12,6]))))) (.leaf [4,0,0,5,0,3,12,18])))
def branch7 : Matching × Matching × Tree := ([(1,3)],[],.node ⟨1,1,1,1,[3],1,1,1,1⟩ (.node ⟨1,0,3,1,[1,2],1,1,1,1⟩ (.leaf [1,0,0,1,0,1,3,3]) (.leaf [3,0,0,5,0,4,18,12])) (.node ⟨1,0,3,1,[1,2],1,1,1,1⟩ (.leaf [4,0,0,5,0,3,12,18]) (.node ⟨1,0,3,1,[1,2],2,1,1,2⟩ (.leaf [3,0,0,5,0,2,16,4,10]) (.node ⟨1,1,0,2,[3],1,1,1,1⟩ (.node ⟨1,0,3,1,[1,2],3,1,1,3⟩ (.leaf [4,0,0,19,0,7,36,0,36,0,6]) (.node ⟨1,1,0,1,[3],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,0,0,3,3]) (.leaf [2,0,0,22,0,9,24,0,0,0,36,12]))) (.node ⟨1,0,3,1,[1,2],3,1,1,3⟩ (.leaf [4,0,0,19,0,7,36,0,36,0,6]) (.node ⟨1,0,3,1,[1,2],4,1,1,4⟩ (.leaf [8,0,0,44,0,17,72,0,0,0,60,12]) (.node ⟨1,1,0,1,[3],1,1,1,1⟩ (.leaf [0,0,0,10,0,5,0,0,0,0,0,12,12]) (.leaf [1,0,0,14,0,6,12,0,0,0,0,18,6]))))))))
def branch8 : Matching × Matching × Tree := ([(1,3)],[(0,1)],.node ⟨1,1,1,1,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.leaf [1,0,0,1,0,1,3,3]) (.leaf [3,0,0,5,0,4,18,12])) (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.leaf [4,0,0,5,0,3,12,18]) (.node ⟨1,0,2,1,[1,2],2,1,1,2⟩ (.leaf [3,0,0,5,0,2,16,4,10]) (.node ⟨1,1,0,2,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[1,2],3,1,1,3⟩ (.leaf [4,0,0,19,0,7,36,0,36,0,6]) (.node ⟨1,1,0,1,[2],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,0,0,3,3]) (.leaf [2,0,0,22,0,9,24,0,0,0,36,12]))) (.node ⟨1,0,2,1,[1,2],3,1,1,3⟩ (.leaf [4,0,0,19,0,7,36,0,36,0,6]) (.node ⟨1,0,2,1,[1,2],4,1,1,4⟩ (.leaf [8,0,0,44,0,17,72,0,0,0,60,12]) (.node ⟨1,1,0,1,[2],1,1,1,1⟩ (.leaf [0,0,0,10,0,5,0,0,0,0,0,12,12]) (.leaf [1,0,0,14,0,6,12,0,0,0,0,18,6]))))))))
def branch9 : Matching × Matching × Tree := ([(1,3)],[(0,2)],.node ⟨1,1,1,1,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.leaf [1,0,0,1,0,1,3,3]) (.leaf [3,0,0,5,0,4,18,12])) (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.leaf [4,0,0,5,0,3,12,18]) (.leaf [3,0,0,10,0,2,36,24])))
def branch10 : Matching × Matching × Tree := ([(1,3)],[(0,3)],.node ⟨1,1,1,1,[2],1,1,1,1⟩ (.node ⟨1,0,0,2,[1,2],1,1,1,1⟩ (.leaf [0,1,0,1,0,1,0,6]) (.node ⟨1,0,0,2,[1,2],2,1,1,2⟩ (.leaf [1,0,0,1,0,1,0,0,6]) (.node ⟨1,0,0,2,[1,2],3,1,1,3⟩ (.leaf [4,0,0,29,0,12,36,0,66,6]) (.node ⟨1,0,0,2,[1,2],4,1,1,4⟩ (.leaf [4,0,0,37,0,16,36,0,0,60,6]) (.node ⟨1,1,1,1,[2],1,2,2,1⟩ (.node ⟨1,1,1,1,[2],1,3,3,1⟩ (.node ⟨1,1,1,1,[2],1,4,4,1⟩ (.node ⟨2,1,0,1,[2],4,1,4,1⟩ (.leaf [1,0,0,18,0,8,0,0,0,0,24,0,0,3,6]) (.leaf [0,0,0,10,0,5,0,0,0,0,12,0,0,0,12])) (.leaf [4,0,0,63,0,29,0,0,0,0,84,0,12,6])) (.leaf [4,0,0,63,0,29,0,0,0,0,84,18,6])) (.leaf [1,0,0,9,0,5,0,0,0,0,12,6])))))) (.node ⟨1,0,0,2,[1,2],1,1,1,1⟩ (.leaf [1,0,0,1,0,1,3,3]) (.leaf [3,0,0,5,0,4,18,12])))
def branch11 : Matching × Matching × Tree := ([(2,3)],[],.node ⟨1,1,1,1,[3],1,1,1,1⟩ (.node ⟨1,0,3,1,[2],1,1,1,1⟩ (.leaf [3,0,0,5,0,4,18,12]) (.leaf [1,0,0,1,0,1,3,3])) (.node ⟨1,0,3,1,[2],1,1,1,1⟩ (.node ⟨1,0,3,1,[2],1,2,2,1⟩ (.node ⟨1,1,1,1,[3],2,1,1,2⟩ (.leaf [1,0,0,3,0,2,0,0,6,6]) (.node ⟨1,1,2,1,[2,3],1,1,1,1⟩ (.node ⟨1,0,0,1,[2],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,4,0,4,14]) (.leaf [0,0,1,2,0,0,0,0,18,6,18,6])) (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.node ⟨1,1,0,2,[3],1,1,1,1⟩ (.leaf [0,0,0,2,0,1,0,0,12,0,6,0,12]) (.leaf [3,0,0,8,0,1,0,0,12,18,6,0,18])) (.leaf [2,0,0,10,0,3,0,0,36,24,18,12])))) (.leaf [3,0,0,5,0,2,16,4,10])) (.leaf [4,0,0,5,0,3,12,18])))
def branch12 : Matching × Matching × Tree := ([(2,3)],[(0,1)],.node ⟨1,1,1,1,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[2],1,1,1,1⟩ (.leaf [3,0,0,5,0,4,18,12]) (.leaf [1,0,0,1,0,1,3,3])) (.node ⟨1,0,2,1,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[2],1,2,2,1⟩ (.node ⟨1,0,1,1,[1,2],1,1,1,1⟩ (.node ⟨1,1,1,1,[2],2,1,1,2⟩ (.leaf [1,0,0,3,0,2,0,0,6,0,6]) (.node ⟨1,1,0,2,[2],1,1,1,1⟩ (.leaf [0,0,1,2,0,0,0,0,6,18,18,6]) (.leaf [1,0,0,2,0,0,0,0,0,4,4,14]))) (.node ⟨1,1,1,1,[2],2,1,1,2⟩ (.leaf [1,0,0,3,0,2,0,0,6,0,6]) (.node ⟨1,1,2,1,[1,2],1,1,1,1⟩ (.node ⟨1,0,0,2,[2],1,1,1,1⟩ (.leaf [1,0,0,8,0,3,0,0,18,6,12,0,18]) (.leaf [1,0,0,2,0,0,0,0,0,6,12,0,12])) (.leaf [3,0,0,10,0,2,0,0,24,18,36,12])))) (.leaf [3,0,0,5,0,2,16,4,10])) (.leaf [4,0,0,5,0,3,12,18])))
def branch13 : Matching × Matching × Tree := ([(2,3)],[(0,2)],.node ⟨1,1,1,1,[2],1,1,1,1⟩ (.node ⟨1,0,2,1,[2],1,1,1,1⟩ (.leaf [3,0,0,5,0,4,18,12]) (.leaf [1,0,0,1,0,1,3,3])) (.node ⟨1,0,2,1,[2],1,1,1,1⟩ (.node ⟨1,1,1,1,[2],2,1,1,2⟩ (.leaf [2,0,0,5,0,3,4,16,10]) (.node ⟨1,0,0,2,[2],1,1,1,1⟩ (.node ⟨1,1,1,1,[2],3,1,1,3⟩ (.leaf [7,0,0,19,0,4,0,36,36,0,6]) (.node ⟨1,1,1,1,[2],4,1,1,4⟩ (.leaf [17,0,0,44,0,8,0,72,0,0,60,12]) (.node ⟨1,0,0,1,[2],1,1,1,1⟩ (.leaf [6,0,0,14,0,1,0,12,0,0,0,18,6]) (.leaf [5,0,0,10,0,0,0,0,0,0,0,12,12])))) (.node ⟨1,1,1,1,[2],3,1,1,3⟩ (.leaf [7,0,0,19,0,4,0,36,36,0,6]) (.node ⟨1,0,0,1,[2],1,1,1,1⟩ (.leaf [9,0,0,22,0,2,0,24,0,0,36,12]) (.leaf [1,0,0,2,0,0,0,0,0,0,3,3]))))) (.leaf [4,0,0,5,0,3,12,18])))
def branch14 : Matching × Matching × Tree := ([(2,3)],[(0,3)],.node ⟨1,1,1,1,[2],1,1,1,1⟩ (.node ⟨1,0,0,2,[2],1,1,1,1⟩ (.node ⟨1,0,0,1,[2],1,1,1,1⟩ (.node ⟨1,0,0,2,[2],1,2,2,1⟩ (.node ⟨1,0,2,1,[1,2],1,1,1,1⟩ (.leaf [0,0,2,10,0,3,48,0,30,24,12]) (.leaf [3,0,0,22,0,8,72,0,0,72,18])) (.leaf [0,1,0,1,0,1,0,0,0,6])) (.leaf [0,1,0,1,0,1,0,0,6])) (.leaf [0,1,0,1,0,1,0,6])) (.node ⟨1,0,0,2,[2],1,1,1,1⟩ (.leaf [1,2,0,5,0,4,18,12]) (.leaf [0,1,0,1,0,1,3,3])))
def branches : List (Matching × Matching × Tree) := [branch0,branch1,branch2,branch3,branch4,branch5,branch6,branch7,branch8,branch9,branch10,branch11,branch12,branch13,branch14]

def branchMatches := branches.map (fun (a,b,_) => (a,b))
def exceptionalMatches := primalPairs.map (fun (a,b) => (getMatch a,getMatch b))
theorem checkedBranchCoverage :
    branchMatches.length = 15 ∧
    (branchMatches.all fun p => exceptionalMatches.contains p) = true ∧
    (exceptionalMatches.all fun p => branchMatches.contains p) = true := by decide +kernel
theorem checkedBranchTrees :
    (branches.all fun (a,b,t) => checkFullTree a b t) = true := by decide +kernel
#print axioms checkedBranchCoverage
#print axioms checkedBranchTrees
end FourMatchingPartition

