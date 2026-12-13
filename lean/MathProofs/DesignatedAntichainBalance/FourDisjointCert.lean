import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificate and Soundness Algebra for Four-Label Disjoint-Omission Balance

Pure kernel-verified certificate for all `10 × 10 = 100` ordered matching profiles of a 4-element
designated antichain with disjoint cap-2 omissions (`balance-four-disjoint-full.md`):
- 85 dual-weight profiles verified by `checkDualLocal`,
- 15 branching-tree profiles (`branch0`..`branch14`, 136 leaves total, 119 rank-1 cuts, 2 rank-2
  cuts) verified by `checkFullTree`,
- Every finite check uses plain kernel `by decide`, split into small batches so default reduction
  limits suffice with wide margin,
- Generic real-valued soundness theorem `fourDisjoint_profile_sound`: for any `(a, b) ∈ [0..9]²`
  and any nonnegative real cell vector `x` satisfying the rank-1/rank-2 cut disjunctions, at least
  one of the six canonical pairs `(i < j)` has `Z - 3 * S_p ≥ 8 * x_0`.
-/

namespace DesignatedAntichainBalance.FourDisjointCert

abbrev Matching := List (Nat × Nat)
abbrev LocalMode := Nat × Nat
abbrev SideCells := List (LocalMode × LocalMode)

def labels : List Nat := [0, 1, 2, 3]

def pairs : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- All 24 permutations of `[0, 1, 2, 3]` as a literal constant list for fast kernel reduction. -/
def extOrders : List (List Nat) :=
  [[0, 1, 2, 3], [1, 0, 2, 3], [1, 2, 0, 3], [1, 2, 3, 0],
   [0, 2, 1, 3], [2, 0, 1, 3], [2, 1, 0, 3], [2, 1, 3, 0],
   [0, 2, 3, 1], [2, 0, 3, 1], [2, 3, 0, 1], [2, 3, 1, 0],
   [0, 1, 3, 2], [1, 0, 3, 2], [1, 3, 0, 2], [1, 3, 2, 0],
   [0, 3, 1, 2], [3, 0, 1, 2], [3, 1, 0, 2], [3, 1, 2, 0],
   [0, 3, 2, 1], [3, 0, 2, 1], [3, 2, 0, 1], [3, 2, 1, 0]]

def before (a b : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x == a then true else if x == b then false else before a b xs

def groups (a : Matching) : List (List Nat) :=
  a.map (fun (x, y) => [x, y]) ++
    ((labels.filter (fun x => !(a.any fun p => p.1 == x || p.2 == x))).map (fun x => [x]))

def localModes (g : List (List Nat)) : List LocalMode :=
  (99, 0) :: ((List.range g.length).flatMap fun i =>
    (List.range (g[i]?.getD []).length).map fun r => (i, r + 1))

def acceptsLocal (g : List (List Nat)) (mode : LocalMode) (o : List Nat) : Bool :=
  (o.take mode.2).all (fun a => (g[mode.1]?.getD []).contains a)

def cellRows (a b : Matching) : List ((LocalMode × LocalMode) × Nat × List Int) :=
  let g := groups a
  let h := groups b
  ((localModes g).flatMap fun u => (localModes h).map fun v =>
    let fs := extOrders.filter (fun o => acceptsLocal g u o && acceptsLocal h v o.reverse)
    ((u, v), fs.length,
      pairs.map (fun (i, j) => (fs.map (fun o => if before i j o then (1 : Int) else -1)).sum)))
  |>.filter (fun (_, n, _) => n > 0)

def wdot (w s : List Int) : Int :=
  ((w.zip s).map (fun (a, b) => a * b)).sum

def checkDualLocal (a b : Matching) (w : List Int) : Bool :=
  let cells := cellRows a b
  cells.head?.map (·.1) == some ((99, 0), (99, 0)) &&
  w.length == 6 && w.any (· > 0) && w.all (· ≥ 0) &&
  cells.all fun (_, n, s) => decide (3 * wdot w s ≤ (n : Int) * w.sum)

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

def rows0 (data : List ((LocalMode × LocalMode) × Nat × List Int)) : List (List Int) :=
  (List.range 6).map fun i => data.map fun (_, n, s) => (n : Int) - 3 * (s[i]?.getD 0)

def rowOf (cut : Chop) (isLeft : Bool) (desc : SideCells) : List Int :=
  desc.map fun (x, y) =>
    let (k, d) := if cut.side == 0 then x else y
    let (l, e) := if cut.side == 0 then y else x
    let opp := e == 0 || (l == cut.a && e ≤ cut.depth)
    let base : Int := if opp && d == 0 then 1 else 0
    let eligible := opp && (if cut.kind == 1 then d == 1 else d > 0)
    let hit := cut.subset.contains k
    let exc : Int := if eligible && hit == isLeft then 1 else 0
    let total := if cut.kind == 2 then exc + base else exc
    if isLeft then (cut.q : Int) * total - (cut.p : Int) * base
    else (cut.s : Int) * total - (cut.r : Int) * base

def checkCut (a b : Matching) (c : Chop) : Bool :=
  let gs := if c.side == 0 then groups a else groups b
  let hs := if c.side == 0 then groups b else groups a
  c.side ≤ 1 && (localModes hs).contains (c.a, c.depth) &&
  !c.subset.isEmpty && c.subset.length == c.subset.eraseDups.length &&
  c.subset.length < gs.length && c.subset.all (· < gs.length) &&
  c.p > 0 && c.q > 0 && c.r > 0 && c.s > 0 &&
  (if c.kind == 1 then decide (c.q * c.s ≤ c.p * c.r)
   else c.kind == 2 && c.depth ≤ 1 && c.p == 4 && c.q == 1 && c.r == 4 && c.s == 1)

def checkLeaf (w : List Int) (rows : List (List Int)) (n : Nat) : Bool :=
  let m := (w.take 6).sum
  let dot i := ((w.zip rows).map fun (x, row) => x * (row[i]?.getD 0)).sum
  w.length == rows.length && w.all (· ≥ 0) && m > 0 &&
  dot 0 ≥ 8 * m && (List.range n).all (fun i => dot i ≥ 0)

def checkTree (a b : Matching) (desc : SideCells) : Tree → List (List Int) → Bool
  | .leaf w, rows => checkLeaf w rows desc.length
  | .node c left right, rows =>
    checkCut a b c &&
    checkTree a b desc left (rows ++ [rowOf c true desc]) &&
    checkTree a b desc right (rows ++ [rowOf c false desc])

def checkFullTree (a b : Matching) (t : Tree) : Bool :=
  let cells := cellRows a b
  let desc : SideCells := cells.map (·.1)
  desc.head? == some ((99, 0), (99, 0)) && checkTree a b desc t (rows0 cells)

/-- All 10 matchings on `{0, 1, 2, 3}`. -/
def matchList : List Matching :=
  [[], [(2, 3)], [(1, 2)], [(1, 3)], [(0, 1)],
   [(0, 1), (2, 3)], [(0, 2)], [(0, 2), (1, 3)], [(0, 3)], [(0, 3), (1, 2)]]

def getMatch (i : Nat) : Matching := matchList[i]?.getD []

/-- All 85 dual-certificate profiles `(aIdx, bIdx, w)`. -/
def dualList : List (Nat × Nat × List Int) :=
  [(0, 1, [0, 0, 0, 1, 0, 2]), (0, 2, [1, 0, 0, 2, 0, 0]), (0, 3, [1, 0, 0, 0, 2, 0]),
   (0, 5, [0, 0, 0, 1, 0, 2]), (0, 7, [1, 0, 0, 0, 2, 0]), (0, 9, [1, 0, 0, 2, 0, 0]),
   (1, 1, [0, 0, 0, 0, 0, 1]), (1, 2, [1, 0, 0, 2, 0, 0]), (1, 3, [1, 0, 0, 0, 2, 0]),
   (1, 5, [0, 0, 0, 0, 0, 1]), (1, 7, [1, 0, 0, 0, 2, 0]), (1, 9, [1, 0, 0, 2, 0, 0]),
   (2, 0, [0, 0, 0, 2, 0, 1]), (2, 1, [0, 1, 0, 0, 0, 2]), (2, 2, [0, 0, 0, 1, 0, 0]),
   (2, 3, [0, 0, 0, 2, 0, 1]), (2, 4, [0, 0, 0, 2, 0, 1]), (2, 5, [0, 1, 0, 0, 0, 2]),
   (2, 6, [0, 0, 0, 2, 0, 1]), (2, 7, [0, 0, 0, 2, 0, 1]), (2, 8, [0, 0, 0, 2, 0, 1]),
   (2, 9, [0, 0, 0, 1, 0, 0]), (3, 1, [0, 0, 0, 1, 0, 2]), (3, 2, [1, 0, 0, 2, 0, 0]),
   (3, 3, [0, 0, 0, 0, 1, 0]), (3, 5, [0, 0, 0, 1, 0, 2]), (3, 7, [0, 0, 0, 0, 1, 0]),
   (3, 9, [1, 0, 0, 2, 0, 0]), (4, 0, [2, 0, 0, 0, 1, 0]), (4, 1, [0, 0, 0, 1, 0, 2]),
   (4, 2, [2, 0, 0, 0, 1, 0]), (4, 3, [2, 0, 0, 1, 0, 0]), (4, 4, [1, 0, 0, 0, 0, 0]),
   (4, 5, [0, 0, 0, 1, 0, 2]), (4, 6, [2, 0, 0, 0, 1, 0]), (4, 7, [2, 0, 0, 1, 0, 0]),
   (4, 8, [2, 0, 0, 0, 1, 0]), (4, 9, [2, 0, 0, 0, 1, 0]), (5, 0, [2, 0, 0, 0, 1, 0]),
   (5, 1, [0, 0, 0, 0, 0, 1]), (5, 2, [2, 0, 0, 0, 1, 0]), (5, 3, [2, 0, 0, 1, 0, 0]),
   (5, 4, [1, 0, 0, 0, 0, 0]), (5, 5, [0, 0, 0, 0, 0, 1]), (5, 6, [2, 0, 0, 0, 1, 0]),
   (5, 7, [2, 0, 0, 1, 0, 0]), (5, 8, [2, 0, 0, 0, 1, 0]), (5, 9, [2, 0, 0, 0, 1, 0]),
   (6, 0, [0, 2, 0, 0, 0, 1]), (6, 1, [0, 0, 0, 1, 0, 2]), (6, 2, [0, 2, 0, 0, 0, 1]),
   (6, 3, [0, 2, 0, 0, 0, 1]), (6, 4, [0, 2, 0, 0, 0, 1]), (6, 5, [0, 0, 0, 1, 0, 2]),
   (6, 6, [0, 1, 0, 0, 0, 0]), (6, 7, [0, 1, 0, 0, 0, 0]), (6, 8, [0, 1, 0, 1, 0, 1]),
   (6, 9, [0, 1, 0, 1, 0, 1]), (7, 0, [0, 2, 0, 0, 0, 1]), (7, 1, [0, 0, 0, 1, 0, 2]),
   (7, 2, [0, 2, 0, 0, 0, 1]), (7, 3, [0, 0, 0, 0, 1, 0]), (7, 4, [0, 2, 0, 0, 0, 1]),
   (7, 5, [0, 0, 0, 1, 0, 2]), (7, 6, [0, 1, 0, 0, 0, 0]), (7, 7, [0, 0, 0, 0, 1, 0]),
   (7, 8, [0, 1, 0, 1, 0, 1]), (7, 9, [0, 1, 0, 1, 0, 1]), (8, 1, [0, 0, 0, 1, 0, 2]),
   (8, 2, [1, 0, 0, 2, 0, 0]), (8, 3, [1, 0, 0, 0, 2, 0]), (8, 5, [0, 0, 0, 1, 0, 2]),
   (8, 7, [1, 0, 0, 0, 2, 0]), (8, 8, [0, 0, 1, 0, 0, 0]), (8, 9, [0, 0, 1, 0, 0, 0]),
   (9, 0, [0, 0, 0, 2, 0, 1]), (9, 1, [0, 1, 0, 0, 0, 2]), (9, 2, [0, 0, 0, 1, 0, 0]),
   (9, 3, [0, 0, 0, 2, 0, 1]), (9, 4, [0, 0, 0, 2, 0, 1]), (9, 5, [0, 1, 0, 0, 0, 2]),
   (9, 6, [0, 0, 0, 2, 0, 1]), (9, 7, [0, 0, 0, 2, 0, 1]), (9, 8, [0, 0, 0, 2, 0, 1]),
   (9, 9, [0, 0, 0, 1, 0, 0])]

def branch0 : Nat × Nat × Tree :=
  (0, 0,
    .node ⟨1, 1, 0, 1, [3], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 3, 1, [1, 3], 1, 1, 1, 1⟩
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3]))
      (.node ⟨1, 0, 3, 1, [1, 3], 1, 1, 1, 1⟩
        (.node ⟨1, 1, 0, 1, [3], 2, 1, 1, 2⟩
          (.leaf [2, 0, 0, 5, 0, 3, 4, 16, 10])
          (.node ⟨1, 0, 3, 1, [1, 3], 1, 2, 2, 1⟩
            (.node ⟨1, 1, 1, 1, [2, 3], 1, 1, 1, 1⟩
              (.node ⟨1, 0, 0, 1, [1, 3], 1, 1, 1, 1⟩
                (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 0, 4, 4, 14])
                (.leaf [0, 0, 1, 2, 0, 0, 0, 0, 6, 18, 18, 6]))
              (.node ⟨1, 0, 2, 1, [3], 1, 1, 1, 1⟩
                (.leaf [3, 0, 0, 10, 0, 2, 0, 0, 36, 24, 12, 18])
                (.node ⟨1, 1, 3, 1, [3], 1, 1, 1, 1⟩
                  (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 0, 12, 6, 0, 12])
                  (.leaf [3, 0, 0, 8, 0, 1, 0, 0, 18, 12, 6, 0, 18]))))
            (.leaf [2, 0, 0, 3, 0, 1, 0, 0, 6, 6])))
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])))

def branch1 : Nat × Nat × Tree :=
  (0, 4,
    .node ⟨1, 1, 0, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 2, 1, [1, 3], 1, 1, 1, 1⟩
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3]))
      (.node ⟨1, 0, 2, 1, [1, 3], 1, 1, 1, 1⟩
        (.node ⟨1, 0, 2, 1, [1, 3], 1, 2, 2, 1⟩
          (.node ⟨1, 1, 0, 1, [2], 2, 1, 1, 2⟩
            (.leaf [1, 0, 0, 3, 0, 2, 0, 0, 6, 6])
            (.node ⟨1, 1, 1, 1, [1, 2], 1, 1, 1, 1⟩
              (.node ⟨1, 0, 0, 2, [1, 3], 1, 1, 1, 1⟩
                (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 4, 0, 4, 14])
                (.leaf [0, 0, 1, 2, 0, 0, 0, 0, 18, 6, 18, 6]))
              (.node ⟨1, 0, 1, 1, [3], 1, 1, 1, 1⟩
                (.leaf [3, 0, 0, 10, 0, 2, 0, 0, 24, 36, 12, 18])
                (.node ⟨1, 1, 3, 1, [2], 1, 1, 1, 1⟩
                  (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 12, 0, 6, 0, 12])
                  (.leaf [3, 0, 0, 8, 0, 1, 0, 0, 12, 18, 6, 0, 18])))))
          (.leaf [3, 0, 0, 5, 0, 2, 16, 4, 10]))
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])))

def branch2 : Nat × Nat × Tree :=
  (0, 6,
    .node ⟨1, 1, 0, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 2, 1, [1, 3], 1, 1, 1, 1⟩
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3]))
      (.node ⟨1, 0, 2, 1, [1, 3], 1, 1, 1, 1⟩
        (.node ⟨1, 1, 0, 1, [2], 2, 1, 1, 2⟩
          (.leaf [2, 0, 0, 5, 0, 3, 4, 16, 10])
          (.node ⟨1, 0, 0, 2, [1, 3], 1, 1, 1, 1⟩
            (.node ⟨1, 1, 0, 1, [2], 3, 1, 1, 3⟩
              (.leaf [7, 0, 0, 19, 0, 4, 0, 36, 36, 0, 6])
              (.node ⟨1, 1, 0, 1, [2], 4, 1, 1, 4⟩
                (.leaf [17, 0, 0, 44, 0, 8, 0, 72, 0, 0, 60, 12])
                (.node ⟨1, 0, 0, 1, [1, 3], 1, 1, 1, 1⟩
                  (.leaf [6, 0, 0, 14, 0, 1, 0, 12, 0, 0, 0, 18, 6])
                  (.leaf [5, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 12, 12]))))
            (.node ⟨1, 1, 0, 1, [2], 3, 1, 1, 3⟩
              (.leaf [7, 0, 0, 19, 0, 4, 0, 36, 36, 0, 6])
              (.node ⟨1, 0, 0, 1, [1, 3], 1, 1, 1, 1⟩
                (.leaf [9, 0, 0, 22, 0, 2, 0, 24, 0, 0, 36, 12])
                (.leaf [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 3])))))
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])))

def branch3 : Nat × Nat × Tree :=
  (0, 8,
    .node ⟨1, 1, 0, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 0, 2, [1, 3], 1, 1, 1, 1⟩
        (.node ⟨1, 0, 0, 1, [1, 3], 1, 1, 1, 1⟩
          (.node ⟨1, 0, 0, 2, [1, 3], 1, 2, 2, 1⟩
            (.node ⟨1, 0, 2, 1, [3], 1, 1, 1, 1⟩
              (.leaf [3, 0, 0, 22, 0, 8, 72, 0, 0, 72, 18])
              (.leaf [0, 0, 2, 10, 0, 3, 48, 0, 30, 24, 12]))
            (.leaf [1, 0, 0, 1, 0, 1, 0, 0, 0, 6]))
          (.leaf [1, 0, 0, 1, 0, 1, 0, 0, 6]))
        (.leaf [1, 0, 0, 1, 0, 1, 0, 6]))
      (.node ⟨1, 0, 0, 2, [1, 3], 1, 1, 1, 1⟩
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3])))

def branch4 : Nat × Nat × Tree :=
  (8, 0,
    .node ⟨1, 1, 0, 2, [3], 1, 1, 1, 1⟩
      (.leaf [1, 0, 0, 1, 0, 1, 6])
      (.node ⟨1, 0, 3, 1, [1, 2], 1, 1, 1, 1⟩
        (.node ⟨1, 1, 0, 1, [3], 1, 1, 1, 1⟩
          (.leaf [1, 0, 0, 1, 1, 0, 0, 0, 6])
          (.node ⟨1, 1, 0, 2, [3], 2, 1, 1, 2⟩
            (.leaf [1, 0, 0, 1, 1, 0, 0, 0, 0, 6])
            (.node ⟨1, 1, 1, 1, [2, 3], 1, 1, 1, 1⟩
              (.leaf [3, 0, 2, 10, 0, 0, 0, 48, 30, 24, 12])
              (.leaf [8, 0, 0, 22, 0, 3, 0, 72, 0, 72, 18]))))
        (.leaf [4, 0, 0, 5, 2, 1, 12, 18])))

def branch5 : Nat × Nat × Tree :=
  (8, 4,
    .node ⟨1, 1, 0, 2, [2], 1, 1, 1, 1⟩
      (.leaf [1, 0, 0, 1, 1, 0, 6])
      (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
        (.node ⟨1, 1, 0, 1, [2], 1, 1, 1, 1⟩
          (.leaf [1, 0, 0, 1, 1, 0, 0, 0, 6])
          (.node ⟨1, 1, 0, 2, [2], 2, 1, 1, 2⟩
            (.leaf [1, 0, 0, 1, 1, 0, 0, 0, 0, 6])
            (.node ⟨1, 1, 1, 1, [1, 2], 1, 1, 1, 1⟩
              (.leaf [3, 0, 2, 10, 0, 0, 0, 48, 30, 24, 12])
              (.leaf [8, 0, 0, 22, 0, 3, 0, 72, 0, 72, 18]))))
        (.leaf [4, 0, 0, 5, 2, 1, 12, 18])))

def branch6 : Nat × Nat × Tree :=
  (8, 6,
    .node ⟨1, 1, 0, 2, [2], 1, 1, 1, 1⟩
      (.leaf [1, 0, 0, 1, 0, 1, 6])
      (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
        (.node ⟨1, 1, 0, 2, [2], 2, 1, 1, 2⟩
          (.leaf [1, 0, 0, 1, 0, 1, 0, 0, 6])
          (.node ⟨1, 1, 0, 2, [2], 3, 1, 1, 3⟩
            (.leaf [12, 0, 0, 29, 0, 4, 0, 36, 66, 6])
            (.node ⟨1, 1, 0, 2, [2], 4, 1, 1, 4⟩
              (.leaf [16, 0, 0, 37, 0, 4, 0, 36, 0, 60, 6])
              (.node ⟨1, 0, 2, 1, [1, 2], 1, 2, 2, 1⟩
                (.node ⟨1, 0, 2, 1, [1, 2], 1, 3, 3, 1⟩
                  (.node ⟨1, 0, 2, 1, [1, 2], 1, 4, 4, 1⟩
                    (.node ⟨2, 0, 0, 1, [1, 2], 4, 1, 4, 1⟩
                      (.leaf [8, 0, 0, 18, 0, 1, 0, 0, 0, 0, 24, 0, 0, 3, 6])
                      (.leaf [5, 0, 0, 10, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12]))
                    (.leaf [29, 0, 0, 63, 0, 4, 0, 0, 0, 0, 84, 0, 12, 6]))
                  (.leaf [29, 0, 0, 63, 0, 4, 0, 0, 0, 0, 84, 18, 6]))
                (.leaf [5, 0, 0, 9, 1, 0, 0, 0, 0, 0, 12, 6])))))
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])))

def branch7 : Nat × Nat × Tree :=
  (3, 0,
    .node ⟨1, 1, 1, 1, [3], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 3, 1, [1, 2], 1, 1, 1, 1⟩
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3])
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12]))
      (.node ⟨1, 0, 3, 1, [1, 2], 1, 1, 1, 1⟩
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])
        (.node ⟨1, 0, 3, 1, [1, 2], 2, 1, 1, 2⟩
          (.leaf [3, 0, 0, 5, 0, 2, 16, 4, 10])
          (.node ⟨1, 1, 0, 2, [3], 1, 1, 1, 1⟩
            (.node ⟨1, 0, 3, 1, [1, 2], 3, 1, 1, 3⟩
              (.leaf [4, 0, 0, 19, 0, 7, 36, 0, 36, 0, 6])
              (.node ⟨1, 1, 0, 1, [3], 1, 1, 1, 1⟩
                (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 3, 3])
                (.leaf [2, 0, 0, 22, 0, 9, 24, 0, 0, 0, 36, 12])))
            (.node ⟨1, 0, 3, 1, [1, 2], 3, 1, 1, 3⟩
              (.leaf [4, 0, 0, 19, 0, 7, 36, 0, 36, 0, 6])
              (.node ⟨1, 0, 3, 1, [1, 2], 4, 1, 1, 4⟩
                (.leaf [8, 0, 0, 44, 0, 17, 72, 0, 0, 0, 60, 12])
                (.node ⟨1, 1, 0, 1, [3], 1, 1, 1, 1⟩
                  (.leaf [0, 0, 0, 10, 0, 5, 0, 0, 0, 0, 0, 12, 12])
                  (.leaf [1, 0, 0, 14, 0, 6, 12, 0, 0, 0, 0, 18, 6]))))))))

def branch8 : Nat × Nat × Tree :=
  (3, 4,
    .node ⟨1, 1, 1, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3])
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12]))
      (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])
        (.node ⟨1, 0, 2, 1, [1, 2], 2, 1, 1, 2⟩
          (.leaf [3, 0, 0, 5, 0, 2, 16, 4, 10])
          (.node ⟨1, 1, 0, 2, [2], 1, 1, 1, 1⟩
            (.node ⟨1, 0, 2, 1, [1, 2], 3, 1, 1, 3⟩
              (.leaf [4, 0, 0, 19, 0, 7, 36, 0, 36, 0, 6])
              (.node ⟨1, 1, 0, 1, [2], 1, 1, 1, 1⟩
                (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 3, 3])
                (.leaf [2, 0, 0, 22, 0, 9, 24, 0, 0, 0, 36, 12])))
            (.node ⟨1, 0, 2, 1, [1, 2], 3, 1, 1, 3⟩
              (.leaf [4, 0, 0, 19, 0, 7, 36, 0, 36, 0, 6])
              (.node ⟨1, 0, 2, 1, [1, 2], 4, 1, 1, 4⟩
                (.leaf [8, 0, 0, 44, 0, 17, 72, 0, 0, 0, 60, 12])
                (.node ⟨1, 1, 0, 1, [2], 1, 1, 1, 1⟩
                  (.leaf [0, 0, 0, 10, 0, 5, 0, 0, 0, 0, 0, 12, 12])
                  (.leaf [1, 0, 0, 14, 0, 6, 12, 0, 0, 0, 0, 18, 6]))))))))

def branch9 : Nat × Nat × Tree :=
  (3, 6,
    .node ⟨1, 1, 1, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3])
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12]))
      (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])
        (.leaf [3, 0, 0, 10, 0, 2, 36, 24])))

def branch10 : Nat × Nat × Tree :=
  (3, 8,
    .node ⟨1, 1, 1, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 0, 2, [1, 2], 1, 1, 1, 1⟩
        (.leaf [0, 1, 0, 1, 0, 1, 0, 6])
        (.node ⟨1, 0, 0, 2, [1, 2], 2, 1, 1, 2⟩
          (.leaf [1, 0, 0, 1, 0, 1, 0, 0, 6])
          (.node ⟨1, 0, 0, 2, [1, 2], 3, 1, 1, 3⟩
            (.leaf [4, 0, 0, 29, 0, 12, 36, 0, 66, 6])
            (.node ⟨1, 0, 0, 2, [1, 2], 4, 1, 1, 4⟩
              (.leaf [4, 0, 0, 37, 0, 16, 36, 0, 0, 60, 6])
              (.node ⟨1, 1, 1, 1, [2], 1, 2, 2, 1⟩
                (.node ⟨1, 1, 1, 1, [2], 1, 3, 3, 1⟩
                  (.node ⟨1, 1, 1, 1, [2], 1, 4, 4, 1⟩
                    (.node ⟨2, 1, 0, 1, [2], 4, 1, 4, 1⟩
                      (.leaf [1, 0, 0, 18, 0, 8, 0, 0, 0, 0, 24, 0, 0, 3, 6])
                      (.leaf [0, 0, 0, 10, 0, 5, 0, 0, 0, 0, 12, 0, 0, 0, 12]))
                    (.leaf [4, 0, 0, 63, 0, 29, 0, 0, 0, 0, 84, 0, 12, 6]))
                  (.leaf [4, 0, 0, 63, 0, 29, 0, 0, 0, 0, 84, 18, 6]))
                (.leaf [1, 0, 0, 9, 0, 5, 0, 0, 0, 0, 12, 6]))))))
      (.node ⟨1, 0, 0, 2, [1, 2], 1, 1, 1, 1⟩
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3])
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])))

def branch11 : Nat × Nat × Tree :=
  (1, 0,
    .node ⟨1, 1, 1, 1, [3], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 3, 1, [2], 1, 1, 1, 1⟩
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3]))
      (.node ⟨1, 0, 3, 1, [2], 1, 1, 1, 1⟩
        (.node ⟨1, 0, 3, 1, [2], 1, 2, 2, 1⟩
          (.node ⟨1, 1, 1, 1, [3], 2, 1, 1, 2⟩
            (.leaf [1, 0, 0, 3, 0, 2, 0, 0, 6, 6])
            (.node ⟨1, 1, 2, 1, [2, 3], 1, 1, 1, 1⟩
              (.node ⟨1, 0, 0, 1, [2], 1, 1, 1, 1⟩
                (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 4, 0, 4, 14])
                (.leaf [0, 0, 1, 2, 0, 0, 0, 0, 18, 6, 18, 6]))
              (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
                (.node ⟨1, 1, 0, 2, [3], 1, 1, 1, 1⟩
                  (.leaf [0, 0, 0, 2, 0, 1, 0, 0, 12, 0, 6, 0, 12])
                  (.leaf [3, 0, 0, 8, 0, 1, 0, 0, 12, 18, 6, 0, 18]))
                (.leaf [2, 0, 0, 10, 0, 3, 0, 0, 36, 24, 18, 12]))))
          (.leaf [3, 0, 0, 5, 0, 2, 16, 4, 10]))
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])))

def branch12 : Nat × Nat × Tree :=
  (1, 4,
    .node ⟨1, 1, 1, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 2, 1, [2], 1, 1, 1, 1⟩
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3]))
      (.node ⟨1, 0, 2, 1, [2], 1, 1, 1, 1⟩
        (.node ⟨1, 0, 2, 1, [2], 1, 2, 2, 1⟩
          (.node ⟨1, 0, 1, 1, [1, 2], 1, 1, 1, 1⟩
            (.node ⟨1, 1, 1, 1, [2], 2, 1, 1, 2⟩
              (.leaf [1, 0, 0, 3, 0, 2, 0, 0, 6, 0, 6])
              (.node ⟨1, 1, 0, 2, [2], 1, 1, 1, 1⟩
                (.leaf [0, 0, 1, 2, 0, 0, 0, 0, 6, 18, 18, 6])
                (.leaf [1, 0, 0, 2, 0, 0, 0, 0, 0, 4, 4, 14])))
            (.node ⟨1, 1, 1, 1, [2], 2, 1, 1, 2⟩
              (.leaf [1, 0, 0, 3, 0, 2, 0, 0, 6, 0, 6])
              (.node ⟨1, 1, 2, 1, [1, 2], 1, 1, 1, 1⟩
                (.node ⟨1, 0, 0, 2, [2], 1, 1, 1, 1⟩
                  (.leaf [1, 0, 0, 8, 0, 3, 0, 0, 18, 6, 12, 0, 18])
                  (.leaf [1, 0, 0, 2, 0, 0, 0, 0, 0, 6, 12, 0, 12]))
                (.leaf [3, 0, 0, 10, 0, 2, 0, 0, 24, 18, 36, 12]))))
          (.leaf [3, 0, 0, 5, 0, 2, 16, 4, 10]))
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])))

def branch13 : Nat × Nat × Tree :=
  (1, 6,
    .node ⟨1, 1, 1, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 2, 1, [2], 1, 1, 1, 1⟩
        (.leaf [3, 0, 0, 5, 0, 4, 18, 12])
        (.leaf [1, 0, 0, 1, 0, 1, 3, 3]))
      (.node ⟨1, 0, 2, 1, [2], 1, 1, 1, 1⟩
        (.node ⟨1, 1, 1, 1, [2], 2, 1, 1, 2⟩
          (.leaf [2, 0, 0, 5, 0, 3, 4, 16, 10])
          (.node ⟨1, 0, 0, 2, [2], 1, 1, 1, 1⟩
            (.node ⟨1, 1, 1, 1, [2], 3, 1, 1, 3⟩
              (.leaf [7, 0, 0, 19, 0, 4, 0, 36, 36, 0, 6])
              (.node ⟨1, 1, 1, 1, [2], 4, 1, 1, 4⟩
                (.leaf [17, 0, 0, 44, 0, 8, 0, 72, 0, 0, 60, 12])
                (.node ⟨1, 0, 0, 1, [2], 1, 1, 1, 1⟩
                  (.leaf [6, 0, 0, 14, 0, 1, 0, 12, 0, 0, 0, 18, 6])
                  (.leaf [5, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 12, 12]))))
            (.node ⟨1, 1, 1, 1, [2], 3, 1, 1, 3⟩
              (.leaf [7, 0, 0, 19, 0, 4, 0, 36, 36, 0, 6])
              (.node ⟨1, 0, 0, 1, [2], 1, 1, 1, 1⟩
                (.leaf [9, 0, 0, 22, 0, 2, 0, 24, 0, 0, 36, 12])
                (.leaf [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 3])))))
        (.leaf [4, 0, 0, 5, 0, 3, 12, 18])))

def branch14 : Nat × Nat × Tree :=
  (1, 8,
    .node ⟨1, 1, 1, 1, [2], 1, 1, 1, 1⟩
      (.node ⟨1, 0, 0, 2, [2], 1, 1, 1, 1⟩
        (.node ⟨1, 0, 0, 1, [2], 1, 1, 1, 1⟩
          (.node ⟨1, 0, 0, 2, [2], 1, 2, 2, 1⟩
            (.node ⟨1, 0, 2, 1, [1, 2], 1, 1, 1, 1⟩
              (.leaf [0, 0, 2, 10, 0, 3, 48, 0, 30, 24, 12])
              (.leaf [3, 0, 0, 22, 0, 8, 72, 0, 0, 72, 18]))
            (.leaf [0, 1, 0, 1, 0, 1, 0, 0, 0, 6]))
          (.leaf [0, 1, 0, 1, 0, 1, 0, 0, 6]))
        (.leaf [0, 1, 0, 1, 0, 1, 0, 6]))
      (.node ⟨1, 0, 0, 2, [2], 1, 1, 1, 1⟩
        (.leaf [1, 2, 0, 5, 0, 4, 18, 12])
        (.leaf [0, 1, 0, 1, 0, 1, 3, 3])))

def branchList : List (Nat × Nat × Tree) :=
  [branch0, branch1, branch2, branch3, branch4, branch5, branch6, branch7,
   branch8, branch9, branch10, branch11, branch12, branch13, branch14]

/-! ### Split pure-kernel verification of all 85 duals, 15 branches, and full 100-profile cover -/

private def checkDualSlice (lo hi : Nat) : Bool :=
  ((dualList.drop lo).take (hi - lo)).all fun (a, b, w) =>
    checkDualLocal (getMatch a) (getMatch b) w

private lemma dual_slice_0 : checkDualSlice 0 10 = true := by decide
private lemma dual_slice_1 : checkDualSlice 10 20 = true := by decide
private lemma dual_slice_2 : checkDualSlice 20 30 = true := by decide
private lemma dual_slice_3 : checkDualSlice 30 40 = true := by decide
private lemma dual_slice_4 : checkDualSlice 40 50 = true := by decide
private lemma dual_slice_5 : checkDualSlice 50 60 = true := by decide
private lemma dual_slice_6 : checkDualSlice 60 70 = true := by decide
private lemma dual_slice_7 : checkDualSlice 70 80 = true := by decide
private lemma dual_slice_8 : checkDualSlice 80 85 = true := by decide

private lemma all_of_slices {α : Type*} (l : List α) (p : α → Bool) (lo mid hi : Nat)
    (h1 : ((l.drop lo).take (mid - lo)).all p = true)
    (h2 : ((l.drop mid).take (hi - mid)).all p = true) (hlo : lo ≤ mid) (hmid : mid ≤ hi) :
    ((l.drop lo).take (hi - lo)).all p = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi', rfl⟩ := hx
  have hlen : i < hi - lo := by
    have := List.length_take_le (hi - lo) (l.drop lo); omega
  have hlt_l : lo + i < l.length := by
    have hlt' : i < (l.drop lo).length := by
      have := List.length_take_le' (hi - lo) (l.drop lo); omega
    rw [List.length_drop] at hlt'; omega
  by_cases hsplit : i < mid - lo
  · apply h1
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [List.length_drop]; omega, ?_⟩
    simp [List.getElem_take, List.getElem_drop]
  · apply h2
    rw [List.mem_iff_getElem]
    refine ⟨i - (mid - lo), by simp [List.length_drop]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

theorem dualList_ok :
    (dualList.all fun (a, b, w) => checkDualLocal (getMatch a) (getMatch b) w) = true := by
  have h01 := all_of_slices dualList _ 0 10 20 dual_slice_0 dual_slice_1 (by omega) (by omega)
  have h02 := all_of_slices dualList _ 0 20 30 h01 dual_slice_2 (by omega) (by omega)
  have h03 := all_of_slices dualList _ 0 30 40 h02 dual_slice_3 (by omega) (by omega)
  have h04 := all_of_slices dualList _ 0 40 50 h03 dual_slice_4 (by omega) (by omega)
  have h05 := all_of_slices dualList _ 0 50 60 h04 dual_slice_5 (by omega) (by omega)
  have h06 := all_of_slices dualList _ 0 60 70 h05 dual_slice_6 (by omega) (by omega)
  have h07 := all_of_slices dualList _ 0 70 80 h06 dual_slice_7 (by omega) (by omega)
  have h08 := all_of_slices dualList _ 0 80 85 h07 dual_slice_8 (by omega) (by omega)
  have hlen : dualList.length = 85 := by decide
  rw [← hlen, Nat.sub_zero, List.drop_zero, List.take_length] at h08
  exact h08

private lemma branch0_ok :
    checkFullTree (getMatch branch0.1) (getMatch branch0.2.1) branch0.2.2 = true := by decide
private lemma branch1_ok :
    checkFullTree (getMatch branch1.1) (getMatch branch1.2.1) branch1.2.2 = true := by decide
private lemma branch2_ok :
    checkFullTree (getMatch branch2.1) (getMatch branch2.2.1) branch2.2.2 = true := by decide
private lemma branch3_ok :
    checkFullTree (getMatch branch3.1) (getMatch branch3.2.1) branch3.2.2 = true := by decide
private lemma branch4_ok :
    checkFullTree (getMatch branch4.1) (getMatch branch4.2.1) branch4.2.2 = true := by decide
private lemma branch5_ok :
    checkFullTree (getMatch branch5.1) (getMatch branch5.2.1) branch5.2.2 = true := by decide
private lemma branch6_ok :
    checkFullTree (getMatch branch6.1) (getMatch branch6.2.1) branch6.2.2 = true := by decide
private lemma branch7_ok :
    checkFullTree (getMatch branch7.1) (getMatch branch7.2.1) branch7.2.2 = true := by decide
private lemma branch8_ok :
    checkFullTree (getMatch branch8.1) (getMatch branch8.2.1) branch8.2.2 = true := by decide
private lemma branch9_ok :
    checkFullTree (getMatch branch9.1) (getMatch branch9.2.1) branch9.2.2 = true := by decide
private lemma branch10_ok :
    checkFullTree (getMatch branch10.1) (getMatch branch10.2.1) branch10.2.2 = true := by decide
private lemma branch11_ok :
    checkFullTree (getMatch branch11.1) (getMatch branch11.2.1) branch11.2.2 = true := by decide
private lemma branch12_ok :
    checkFullTree (getMatch branch12.1) (getMatch branch12.2.1) branch12.2.2 = true := by decide
private lemma branch13_ok :
    checkFullTree (getMatch branch13.1) (getMatch branch13.2.1) branch13.2.2 = true := by decide
private lemma branch14_ok :
    checkFullTree (getMatch branch14.1) (getMatch branch14.2.1) branch14.2.2 = true := by decide

theorem branchList_ok :
    (branchList.all fun (a, b, t) => checkFullTree (getMatch a) (getMatch b) t) = true := by
  simp only [branchList, List.all_cons, List.all_nil, Bool.and_true,
    branch0_ok, branch1_ok, branch2_ok, branch3_ok, branch4_ok, branch5_ok, branch6_ok,
    branch7_ok, branch8_ok, branch9_ok, branch10_ok, branch11_ok, branch12_ok, branch13_ok,
    branch14_ok]

theorem profile_covered (a b : Fin 10) :
    (∃ w, (a.val, b.val, w) ∈ dualList) ∨ (∃ t, (a.val, b.val, t) ∈ branchList) := by
  have hcov : ((List.range 10).all fun i => (List.range 10).all fun j =>
      (dualList.any fun p => p.1 == i && p.2.1 == j) ||
      (branchList.any fun p => p.1 == i && p.2.1 == j)) = true := by decide
  rw [List.all_eq_true] at hcov
  have ha := hcov a.val (List.mem_range.2 a.isLt)
  rw [List.all_eq_true] at ha
  have hab := ha b.val (List.mem_range.2 b.isLt)
  rcases Bool.or_eq_true_iff.1 hab with hD | hB
  · left
    rw [List.any_eq_true] at hD
    obtain ⟨⟨i, j, w⟩, hmem, hEq⟩ := hD
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq
    exact ⟨w, hEq.1 ▸ hEq.2 ▸ hmem⟩
  · right
    rw [List.any_eq_true] at hB
    obtain ⟨⟨i, j, t⟩, hmem, hEq⟩ := hB
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq
    exact ⟨t, hEq.1 ▸ hEq.2 ▸ hmem⟩

/-! ### Generic real-valued soundness of dual weights and branching trees -/

/-- Dot product of an integer row against a real cell vector `x : Nat → ℝ`. -/
def rowDot (row : List Int) (x : Nat → ℝ) : ℝ :=
  ((List.range row.length).map fun i => ((row[i]?.getD 0 : Int) : ℝ) * x i).sum

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_sum_map_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (List.mem_cons_self ..))
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (hfg : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg a (List.mem_cons_self ..))
      (ih fun b hb => hfg b (List.mem_cons_of_mem _ hb))

private lemma list_sum_map_swap {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → ℝ) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l₂ with
    | nil => simp
    | cons b tl ih => rw [List.map_cons, List.sum_cons, ← ih, add_zero]
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, list_sum_map_add, ih]

private lemma list_sum_int_cast (l : List Int) :
    ((l.sum : Int) : ℝ) = (l.map fun z : Int => (z : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

private lemma list_sum_zip_eq_range (w : List Int) (rows : List (List Int))
    (hlen : w.length = rows.length) (f : Int → List Int → ℝ) :
    ((w.zip rows).map fun p => f p.1 p.2).sum =
      ((List.range w.length).map fun i => f (w[i]?.getD 0) (rows[i]?.getD [])).sum := by
  induction w generalizing rows with
  | nil =>
    cases rows with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a wt ih =>
    cases rows with
    | nil => simp at hlen
    | cons r rt =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
        List.range_succ_eq_map, List.map_map, Function.comp_def]
      congr 1
      rw [ih rt hlen]
      congr 1

private lemma wdot_cast (w s : List Int) (hw : w.length = 6) (hs : s.length = 6) :
    ((wdot w s : Int) : ℝ) =
      ((List.range 6).map fun p =>
        ((w[p]?.getD 0 : Int) : ℝ) * ((s[p]?.getD 0 : Int) : ℝ)).sum := by
  unfold wdot
  rw [list_sum_int_cast, List.map_map]
  have hgen : ∀ (u v : List Int), u.length = v.length →
      ((u.zip v).map fun p : Int × Int => (p.1 : ℝ) * (p.2 : ℝ)).sum =
      ((List.range u.length).map fun p =>
        ((u[p]?.getD 0 : Int) : ℝ) * ((v[p]?.getD 0 : Int) : ℝ)).sum := by
    intro u
    induction u with
    | nil =>
      intro v hv
      cases v with
      | nil => simp
      | cons _ _ => simp at hv
    | cons a ut ih =>
      intro v hv
      cases v with
      | nil => simp at hv
      | cons b vt =>
        simp only [List.length_cons, Nat.succ.injEq] at hv
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons,
          List.length_cons, List.range_succ_eq_map, List.map_map, Function.comp_def,
          List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
        congr 1
        exact ih vt hv
  have hres := hgen w s (hw.trans hs.symm)
  rw [hw] at hres
  simpa [Function.comp_def, Int.cast_mul] using hres

private lemma cellRows_head_baseline (a b : Matching) :
    (cellRows a b).head? = some (((99, 0), (99, 0)), 24, [0, 0, 0, 0, 0, 0]) := by
  unfold cellRows localModes
  have hfs : extOrders.filter (fun o => acceptsLocal (groups a) (99, 0) o &&
      acceptsLocal (groups b) (99, 0) o.reverse) = extOrders := by
    have hacc : ∀ (g : List (List Nat)) (o : List Nat), acceptsLocal g (99, 0) o = true := by
      intro g o; simp [acceptsLocal]
    simp [hacc]
  have hlen : extOrders.length = 24 := by decide
  have hsum : pairs.map (fun (i, j) =>
      (extOrders.map (fun o => if before i j o then (1 : Int) else -1)).sum) =
      [0, 0, 0, 0, 0, 0] := by decide
  simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.filter_cons,
    hfs, hlen, hsum, show decide (24 > 0) = true by decide, ↓reduceIte, List.head?_cons]

private lemma cellRows_s_len (a b : Matching)
    (c : (LocalMode × LocalMode) × Nat × List Int) (hc : c ∈ cellRows a b) :
    c.2.2.length = 6 := by
  unfold cellRows at hc
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨⟨_, _, _, _, rfl⟩, _⟩ := hc
  simp [pairs]

/-- Soundness of a single dual certificate `checkDualLocal a b w = true`. -/
theorem checkDualLocal_sound (a b : Matching) (w : List Int)
    (hok : checkDualLocal a b w = true) (x : Nat → ℝ)
    (hx_nn : ∀ i < (cellRows a b).length, 0 ≤ x i) (hx0 : 0 < x 0)
    (hstrict : ∀ p < 6, rowDot ((rows0 (cellRows a b))[p]?.getD []) x < 8 * x 0) :
    False := by
  unfold checkDualLocal at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨_, hwlen⟩, ⟨w₀, hw₀m, hw₀pos⟩⟩, hwnn⟩, hcells⟩ := hok
  set cells := cellRows a b with hcells_def
  have hwsum_pos : (0 : ℝ) < (w.sum : ℝ) := by
    have h1 : (0 : Int) < w.sum := by
      have haux : ∀ l : List Int, (∀ z ∈ l, z ≥ 0) → (∃ z ∈ l, z > 0) → 0 < l.sum := by
        intro l; induction l with
        | nil => intro _ ⟨_, hm, _⟩; cases hm
        | cons z tl ih =>
          intro hnn ⟨y, hy, hypos⟩
          simp only [List.sum_cons]
          have hznn : 0 ≤ z := hnn z (List.mem_cons_self ..)
          have htlnn : 0 ≤ tl.sum := by
            have hnn_sum : ∀ l' : List Int, (∀ u ∈ l', u ≥ 0) → 0 ≤ l'.sum := by
              intro l'; induction l' with
              | nil => intro _; simp
              | cons u ut ihu =>
                intro hu
                simp only [List.sum_cons]
                exact add_nonneg (hu u (List.mem_cons_self ..))
                  (ihu fun v hv => hu v (List.mem_cons_of_mem _ hv))
            exact hnn_sum tl fun v hv => hnn v (List.mem_cons_of_mem _ hv)
          rcases List.mem_cons.1 hy with rfl | hytl
          · omega
          · have := ih (fun v hv => hnn v (List.mem_cons_of_mem _ hv)) ⟨y, hytl, hypos⟩
            omega
      exact haux w hwnn ⟨w₀, hw₀m, hw₀pos⟩
    exact_mod_cast h1
  have hhead := cellRows_head_baseline a b
  rw [← hcells_def] at hhead
  have hcells_pos : 0 < cells.length := by
    cases hc : cells with
    | nil => rw [hc] at hhead; simp at hhead
    | cons _ _ => simp
  have hcell0 : cells[0]? = some (((99, 0), (99, 0)), 24, [0, 0, 0, 0, 0, 0]) := by
    cases hc : cells with
    | nil => rw [hc] at hhead; simp at hhead
    | cons c cs =>
      rw [hc] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]
  -- Weighted sum of `rows0` against `w`:
  have hLHS : ((List.range 6).map fun p =>
      ((w[p]?.getD 0 : Int) : ℝ) * rowDot ((rows0 cells)[p]?.getD []) x).sum <
      8 * (w.sum : ℝ) * x 0 := by
    have hlt : ((List.range 6).map fun p =>
        ((w[p]?.getD 0 : Int) : ℝ) * rowDot ((rows0 cells)[p]?.getD []) x).sum <
        ((List.range 6).map fun p => ((w[p]?.getD 0 : Int) : ℝ) * (8 * x 0)).sum := by
      have hidx_pos : ∃ p₀ ∈ List.range 6, (0 : ℝ) < ((w[p₀]?.getD 0 : Int) : ℝ) := by
        rw [List.mem_iff_getElem] at hw₀m
        obtain ⟨idx, hidx, rfl⟩ := hw₀m
        refine ⟨idx, List.mem_range.2 (hwlen ▸ hidx), ?_⟩
        simp only [List.getElem?_eq_getElem hidx, Option.getD_some]
        exact_mod_cast hw₀pos
      obtain ⟨p₀, hp₀, hwp₀⟩ := hidx_pos
      have hle_all : ∀ p ∈ List.range 6,
          ((w[p]?.getD 0 : Int) : ℝ) * rowDot ((rows0 cells)[p]?.getD []) x ≤
          ((w[p]?.getD 0 : Int) : ℝ) * (8 * x 0) := by
        intro p hp
        have hp6 := List.mem_range.1 hp
        have hwp : (0 : ℝ) ≤ ((w[p]?.getD 0 : Int) : ℝ) := by
          have hp' : p < w.length := hwlen.symm ▸ hp6
          simp only [List.getElem?_eq_getElem hp', Option.getD_some]
          exact_mod_cast hwnn w[p] (List.getElem_mem hp')
        exact mul_le_mul_of_nonneg_left (hstrict p hp6).le hwp
      have hlt_one : ((w[p₀]?.getD 0 : Int) : ℝ) * rowDot ((rows0 cells)[p₀]?.getD []) x <
          ((w[p₀]?.getD 0 : Int) : ℝ) * (8 * x 0) :=
        mul_lt_mul_of_pos_left (hstrict p₀ (List.mem_range.1 hp₀)) hwp₀
      have hsum_lt : ∀ (l : List Nat) (f g : Nat → ℝ),
          (∀ p ∈ l, f p ≤ g p) → (∃ p ∈ l, f p < g p) → (l.map f).sum < (l.map g).sum := by
        intro l; induction l with
        | nil => intro _ _ _ ⟨_, hm, _⟩; cases hm
        | cons u ut ih =>
          intro f g hle ⟨y, hy, hylt⟩
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 hy with rfl | hyut
          · exact add_lt_add_of_lt_of_le hylt
              (list_sum_map_le ut f g fun z hz => hle z (List.mem_cons_of_mem _ hz))
          · exact add_lt_add_of_le_of_lt (hle u (List.mem_cons_self ..))
              (ih f g (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨y, hyut, hylt⟩)
      exact hsum_lt (List.range 6) _ _ hle_all ⟨p₀, hp₀, hlt_one⟩
    have hrhs : ((List.range 6).map fun p => ((w[p]?.getD 0 : Int) : ℝ) * (8 * x 0)).sum =
        8 * (w.sum : ℝ) * x 0 := by
      rw [list_sum_map_mul_right, list_sum_int_cast]
      have hmap : ((List.range 6).map fun p => ((w[p]?.getD 0 : Int) : ℝ)) =
          w.map fun z : Int => (z : ℝ) := by
        have hgen : ∀ l : List Int,
            ((List.range l.length).map fun p => ((l[p]?.getD 0 : Int) : ℝ)) =
              l.map fun z : Int => (z : ℝ) := by
          intro l; induction l with
          | nil => simp
          | cons z tl ih =>
            simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
              Function.comp_def, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
            congr 1
        rw [← hwlen]; exact hgen w
      rw [hmap]; ring
    linarith
  -- Swap the order of summation to evaluate cell by cell:
  let dflt : (LocalMode × LocalMode) × Nat × List Int := (((99, 0), (99, 0)), 0, [])
  have hRHS : 24 * (w.sum : ℝ) * x 0 ≤ ((List.range 6).map fun p =>
      ((w[p]?.getD 0 : Int) : ℝ) * rowDot ((rows0 cells)[p]?.getD []) x).sum := by
    have hrew : ((List.range 6).map fun p =>
        ((w[p]?.getD 0 : Int) : ℝ) * rowDot ((rows0 cells)[p]?.getD []) x).sum =
        ((List.range cells.length).map fun i =>
          ((List.range 6).map fun p =>
            ((w[p]?.getD 0 : Int) : ℝ) *
              ((((cells[i]?.getD dflt).2.1 : Nat) : ℝ) -
                3 * (((cells[i]?.getD dflt).2.2[p]?.getD 0 : Int) : ℝ))).sum *
          x i).sum := by
      have h1 : ∀ p ∈ List.range 6,
          ((w[p]?.getD 0 : Int) : ℝ) * rowDot ((rows0 cells)[p]?.getD []) x =
          ((List.range cells.length).map fun i =>
            ((w[p]?.getD 0 : Int) : ℝ) *
              ((((cells[i]?.getD dflt).2.1 : Nat) : ℝ) -
                3 * (((cells[i]?.getD dflt).2.2[p]?.getD 0 : Int) : ℝ)) *
              x i).sum := by
        intro p hp
        have hp6 := List.mem_range.1 hp
        have hrow_p : (rows0 cells)[p]?.getD [] =
            cells.map fun (_, n, s) => (n : Int) - 3 * (s[p]?.getD 0) := by
          unfold rows0
          simp [List.getElem?_map, List.getElem?_range hp6]
        rw [hrow_p]; unfold rowDot
        rw [List.length_map, ← list_sum_map_mul_left]
        congr 1; apply List.map_congr_left
        intro i hi
        have hil := List.mem_range.1 hi
        simp only [List.getElem?_map, List.getElem?_eq_getElem hil, Option.map_some,
          Option.getD_some, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        ring
      rw [List.map_congr_left h1, list_sum_map_swap]
      congr 1; apply List.map_congr_left
      intro i _
      rw [list_sum_map_mul_right]
    rw [hrew]
    -- Each cell term `i` equals `((n_i * w.sum - 3 * wdot w s_i) : ℝ) * x i ≥ 0`,
    -- and cell `0` equals `24 * (w.sum : ℝ) * x 0`!
    have hcell_val : ∀ i < cells.length,
        ((List.range 6).map fun p =>
          ((w[p]?.getD 0 : Int) : ℝ) *
            ((((cells[i]?.getD dflt).2.1 : Nat) : ℝ) -
              3 * (((cells[i]?.getD dflt).2.2[p]?.getD 0 : Int) : ℝ))).sum =
        (((cells[i]?.getD dflt).2.1 : Nat) : ℝ) * (w.sum : ℝ) -
          3 * ((wdot w (cells[i]?.getD dflt).2.2 : Int) : ℝ) := by
      intro i hi
      let ci := cells[i]
      have hci : cells[i]?.getD dflt = ci := by
        simp [ci, List.getElem?_eq_getElem hi]
      rw [hci]
      have hslen : ci.2.2.length = 6 := cellRows_s_len a b ci (List.getElem_mem hi)
      rw [wdot_cast w ci.2.2 hwlen hslen]
      have hsub : ((List.range 6).map fun p =>
          ((w[p]?.getD 0 : Int) : ℝ) *
            (((ci.2.1 : Nat) : ℝ) - 3 * ((ci.2.2[p]?.getD 0 : Int) : ℝ))).sum =
          ((List.range 6).map fun p =>
            ((w[p]?.getD 0 : Int) : ℝ) * ((ci.2.1 : Nat) : ℝ) +
            (-3) * (((w[p]?.getD 0 : Int) : ℝ) * ((ci.2.2[p]?.getD 0 : Int) : ℝ))).sum := by
        congr 1; apply List.map_congr_left; intro p _; ring
      rw [hsub, list_sum_map_add, list_sum_map_mul_right, list_sum_map_mul_left, list_sum_int_cast]
      have hmap : ((List.range 6).map fun p => ((w[p]?.getD 0 : Int) : ℝ)) =
          w.map fun z : Int => (z : ℝ) := by
        have hgen : ∀ l : List Int,
            ((List.range l.length).map fun p => ((l[p]?.getD 0 : Int) : ℝ)) =
              l.map fun z : Int => (z : ℝ) := by
          intro l; induction l with
          | nil => simp
          | cons z tl ih =>
            simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
              Function.comp_def, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
            congr 1
        rw [← hwlen]; exact hgen w
      rw [hmap]; ring
    -- Split off `i = 0` from `List.range cells.length`:
    obtain ⟨m, hm⟩ : ∃ m, cells.length = m + 1 := ⟨cells.length - 1, by omega⟩
    rw [hm, List.range_succ_eq_map (n := m), List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def]
    have h0_eq : ((List.range 6).map fun p =>
        ((w[p]?.getD 0 : Int) : ℝ) *
          ((((cells[0]?.getD dflt).2.1 : Nat) : ℝ) -
            3 * (((cells[0]?.getD dflt).2.2[p]?.getD 0 : Int) : ℝ))).sum *
        x 0 = 24 * (w.sum : ℝ) * x 0 := by
      rw [hcell_val 0 hcells_pos, hcell0]; simp only [Option.getD_some]
      have hw0 : wdot w [0, 0, 0, 0, 0, 0] = 0 := by
        have hgen : ∀ l : List Int, l.length = 6 → wdot l [0, 0, 0, 0, 0, 0] = 0 := by
          intro l hl
          rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
            simp [wdot] at hl ⊢
        exact hgen w hwlen
      rw [hw0]; norm_num
    have hrest_nn : 0 ≤ ((List.range m).map fun i =>
        ((List.range 6).map fun p =>
          ((w[p]?.getD 0 : Int) : ℝ) *
            ((((cells[i + 1]?.getD dflt).2.1 : Nat) : ℝ) -
              3 * (((cells[i + 1]?.getD dflt).2.2[p]?.getD 0 : Int) : ℝ))).sum *
        x (i + 1)).sum := by
      apply list_sum_map_nonneg
      intro i hi
      have hil : i + 1 < cells.length := by have := List.mem_range.1 hi; omega
      rw [hcell_val (i + 1) hil]
      have hci_mem : cells[i + 1] ∈ cells := List.getElem_mem hil
      have hbound : 3 * wdot w cells[i + 1].2.2 ≤ (cells[i + 1].2.1 : Int) * w.sum :=
        hcells cells[i + 1] hci_mem
      have hboundR : (3 : ℝ) * ((wdot w cells[i + 1].2.2 : Int) : ℝ) ≤
          ((cells[i + 1].2.1 : Nat) : ℝ) * (w.sum : ℝ) := by exact_mod_cast hbound
      have hget : cells[i + 1]?.getD dflt = cells[i + 1] := by
        simp [List.getElem?_eq_getElem hil]
      rw [hget]
      exact mul_nonneg (by linarith) (hx_nn (i + 1) hil)
    linarith
  have hpos_prod : 0 < (w.sum : ℝ) * x 0 := mul_pos hwsum_pos hx0
  linarith

/-- Soundness of a leaf check `checkLeaf w rows n = true`. -/
private theorem checkLeaf_sound (w : List Int) (rows : List (List Int)) (n : Nat)
    (hok : checkLeaf w rows n = true) (h6 : 6 ≤ rows.length)
    (hrowlen : ∀ r ∈ rows, r.length = n) (hn : 0 < n) (x : Nat → ℝ)
    (hx_nn : ∀ i < n, 0 ≤ x i) (hx0 : 0 < x 0)
    (hstrict : ∀ p < 6, rowDot (rows[p]?.getD []) x < 8 * x 0)
    (hcuts : ∀ j, 6 ≤ j → j < rows.length → rowDot (rows[j]?.getD []) x ≤ 0) :
    False := by
  unfold checkLeaf at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hwlen, hwnn⟩, hmpos⟩, hdot0⟩, hdotnn⟩ := hok
  set m : Int := (w.take 6).sum with hm_def
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  -- Upper bound `∑_k w_k * rowDot (rows[k]) x < 8 * m * x 0`:
  have hLHS : ((List.range rows.length).map fun k =>
      ((w[k]?.getD 0 : Int) : ℝ) * rowDot (rows[k]?.getD []) x).sum < 8 * (m : ℝ) * x 0 := by
    have hsplit : List.range rows.length =
        List.range 6 ++ (List.range (rows.length - 6)).map (· + 6) := by
      have h1 : rows.length = 6 + (rows.length - 6) := by omega
      conv_lhs => rw [h1, List.range_add]
      congr 1; apply List.map_congr_left; intro i _; omega
    rw [hsplit, List.map_append, List.sum_append]
    have htail : (((List.range (rows.length - 6)).map (· + 6)).map fun k =>
        ((w[k]?.getD 0 : Int) : ℝ) * rowDot (rows[k]?.getD []) x).sum ≤ 0 := by
      rw [List.map_map]
      have hneg : ∀ i ∈ List.range (rows.length - 6),
          ((w[i + 6]?.getD 0 : Int) : ℝ) * rowDot (rows[i + 6]?.getD []) x ≤ 0 := by
        intro i hi
        have hil : i + 6 < rows.length := by have := List.mem_range.1 hi; omega
        have hwk : (0 : ℝ) ≤ ((w[i + 6]?.getD 0 : Int) : ℝ) := by
          have hk' : i + 6 < w.length := hwlen.symm ▸ hil
          simp only [List.getElem?_eq_getElem hk', Option.getD_some]
          exact_mod_cast hwnn w[i + 6] (List.getElem_mem hk')
        exact mul_nonpos_of_nonneg_of_nonpos hwk (hcuts (i + 6) (by omega) hil)
      have := list_sum_map_le (List.range (rows.length - 6))
        (fun i => ((w[i + 6]?.getD 0 : Int) : ℝ) * rowDot (rows[i + 6]?.getD []) x)
        (fun _ => (0 : ℝ)) hneg
      simpa [Function.comp_def] using this
    have hhead_lt : ((List.range 6).map fun k =>
        ((w[k]?.getD 0 : Int) : ℝ) * rowDot (rows[k]?.getD []) x).sum < 8 * (m : ℝ) * x 0 := by
      have h6le : 6 ≤ w.length := by omega
      have htake_sum : ((List.range 6).map fun k => ((w[k]?.getD 0 : Int) : ℝ)).sum = (m : ℝ) := by
        rw [hm_def, list_sum_int_cast]
        have hgen : ∀ (l : List Int) (k : Nat), k ≤ l.length →
            ((List.range k).map fun i => ((l[i]?.getD 0 : Int) : ℝ)) =
              (l.take k).map fun z : Int => (z : ℝ) := by
          intro l; induction l with
          | nil => intro k hk; cases k; simp; simp at hk
          | cons z tl ih =>
            intro k hk
            cases k with
            | zero => simp
            | succ k' =>
              simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
                List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ,
                List.take_succ_cons]
              congr 1; exact ih k' (by simp at hk; omega)
        rw [hgen w 6 h6le]
      have hex_pos : ∃ p₀ ∈ List.range 6, (0 : ℝ) < ((w[p₀]?.getD 0 : Int) : ℝ) := by
        by_contra hall; push Not at hall
        have hle0 : ((List.range 6).map fun k => ((w[k]?.getD 0 : Int) : ℝ)).sum ≤ 0 := by
          have := list_sum_map_le (List.range 6) (fun k => ((w[k]?.getD 0 : Int) : ℝ))
            (fun _ => 0) hall
          simpa using this
        linarith
      obtain ⟨p₀, hp₀, hwp₀⟩ := hex_pos
      have hle_all : ∀ k ∈ List.range 6,
          ((w[k]?.getD 0 : Int) : ℝ) * rowDot (rows[k]?.getD []) x ≤
          ((w[k]?.getD 0 : Int) : ℝ) * (8 * x 0) := by
        intro k hk
        have hk6 := List.mem_range.1 hk
        have hwk : (0 : ℝ) ≤ ((w[k]?.getD 0 : Int) : ℝ) := by
          have hk' : k < w.length := by omega
          simp only [List.getElem?_eq_getElem hk', Option.getD_some]
          exact_mod_cast hwnn w[k] (List.getElem_mem hk')
        exact mul_le_mul_of_nonneg_left (hstrict k hk6).le hwk
      have hlt_one : ((w[p₀]?.getD 0 : Int) : ℝ) * rowDot (rows[p₀]?.getD []) x <
          ((w[p₀]?.getD 0 : Int) : ℝ) * (8 * x 0) :=
        mul_lt_mul_of_pos_left (hstrict p₀ (List.mem_range.1 hp₀)) hwp₀
      have hsum_lt : ∀ (l : List Nat) (f g : Nat → ℝ),
          (∀ p ∈ l, f p ≤ g p) → (∃ p ∈ l, f p < g p) → (l.map f).sum < (l.map g).sum := by
        intro l; induction l with
        | nil => intro _ _ _ ⟨_, hm, _⟩; cases hm
        | cons u ut ih =>
          intro f g hle ⟨y, hy, hylt⟩
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 hy with rfl | hyut
          · exact add_lt_add_of_lt_of_le hylt
              (list_sum_map_le ut f g fun z hz => hle z (List.mem_cons_of_mem _ hz))
          · exact add_lt_add_of_le_of_lt (hle u (List.mem_cons_self ..))
              (ih f g (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨y, hyut, hylt⟩)
      have hlt' := hsum_lt (List.range 6) _ _ hle_all ⟨p₀, hp₀, hlt_one⟩
      rw [list_sum_map_mul_right, htake_sum] at hlt'
      linarith
    linarith
  -- Lower bound by swapping sums: `∑_i dot(i) * x i ≥ 8 * m * x 0`:
  have hRHS : 8 * (m : ℝ) * x 0 ≤ ((List.range rows.length).map fun k =>
      ((w[k]?.getD 0 : Int) : ℝ) * rowDot (rows[k]?.getD []) x).sum := by
    let colSum (i : Nat) : Int :=
      ((w.zip rows).map fun p => p.1 * (p.2[i]?.getD (0 : Int))).sum
    have hrew : ((List.range rows.length).map fun k =>
        ((w[k]?.getD 0 : Int) : ℝ) * rowDot (rows[k]?.getD []) x).sum =
        ((List.range n).map fun i => (colSum i : ℝ) * x i).sum := by
      have h1 : ∀ k ∈ List.range rows.length,
          ((w[k]?.getD 0 : Int) : ℝ) * rowDot (rows[k]?.getD []) x =
          ((List.range n).map fun i =>
            ((w[k]?.getD 0 : Int) : ℝ) *
              (((rows[k]?.getD [])[i]?.getD (0 : Int) : Int) : ℝ) * x i).sum := by
        intro k hk
        have hkl := List.mem_range.1 hk
        have hrlen : (rows[k]?.getD []).length = n := by
          simp only [List.getElem?_eq_getElem hkl, Option.getD_some]
          exact hrowlen rows[k] (List.getElem_mem hkl)
        unfold rowDot
        rw [hrlen, ← list_sum_map_mul_left]
        congr 1; apply List.map_congr_left; intro i _; ring
      rw [List.map_congr_left h1, list_sum_map_swap]
      congr 1; apply List.map_congr_left
      intro i _
      rw [list_sum_map_mul_right]
      congr 1
      dsimp only [colSum]
      rw [list_sum_int_cast, List.map_map]
      have hzip := list_sum_zip_eq_range w rows hwlen
        (fun z row => ((z : ℝ) * ((row[i]?.getD (0 : Int) : Int) : ℝ)))
      rw [hwlen] at hzip
      simpa [Function.comp_def, Int.cast_mul] using hzip.symm
    rw [hrew]
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [hn', List.range_succ_eq_map (n := n'), List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def]
    have h0_ge : 8 * (m : ℝ) * x 0 ≤ (colSum 0 : ℝ) * x 0 := by
      have h0R : (8 : ℝ) * (m : ℝ) ≤ (colSum 0 : ℝ) := by
        have h0I : 8 * m ≤ colSum 0 := hdot0
        exact_mod_cast h0I
      exact mul_le_mul_of_nonneg_right h0R hx0.le
    have hrest_nn : 0 ≤ ((List.range n').map fun i => (colSum i.succ : ℝ) * x i.succ).sum := by
      apply list_sum_map_nonneg
      intro i hi
      have hil : i.succ < n := by have := List.mem_range.1 hi; omega
      have hnnR : (0 : ℝ) ≤ (colSum i.succ : ℝ) := by
        have hnnI : 0 ≤ colSum i.succ := hdotnn i.succ (List.mem_range.2 hil)
        exact_mod_cast hnnI
      exact mul_nonneg hnnR (hx_nn i.succ hil)
    linarith
  linarith

private theorem checkTree_sound (a b : Matching) (desc : SideCells) (t : Tree)
    (rows : List (List Int)) (hok : checkTree a b desc t rows = true)
    (h6 : 6 ≤ rows.length) (hrowlen : ∀ r ∈ rows, r.length = desc.length)
    (hdesc_pos : 0 < desc.length) (x : Nat → ℝ)
    (hx_nn : ∀ i < desc.length, 0 ≤ x i) (hx0 : 0 < x 0)
    (hstrict : ∀ p < 6, rowDot (rows[p]?.getD []) x < 8 * x 0)
    (hcuts_init : ∀ j, 6 ≤ j → j < rows.length → rowDot (rows[j]?.getD []) x ≤ 0)
    (hvalid_cut : ∀ c : Chop, checkCut a b c = true →
      rowDot (rowOf c true desc) x ≤ 0 ∨ rowDot (rowOf c false desc) x ≤ 0) :
    False := by
  induction t generalizing rows with
  | leaf w =>
    exact checkLeaf_sound w rows desc.length hok h6 hrowlen hdesc_pos x hx_nn hx0 hstrict hcuts_init
  | node c l r ihl ihr =>
    unfold checkTree at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hcut, hl⟩, hr⟩ := hok
    have hlen_row : ∀ flag, (rowOf c flag desc).length = desc.length := fun flag => by
      simp [rowOf]
    rcases hvalid_cut c hcut with hL | hR
    · refine ihl (rows ++ [rowOf c true desc]) hl (by simp; omega)
        (fun s hs => by
          rcases List.mem_append.1 hs with hs | hs
          · exact hrowlen s hs
          · simp only [List.mem_singleton] at hs; rw [hs]; exact hlen_row true)
        (fun p hp => by
          have hp' : p < rows.length := by omega
          simpa [List.getElem?_append_left hp'] using hstrict p hp)
        (fun j hj6 hjl => by
          by_cases hlt : j < rows.length
          · simpa [List.getElem?_append_left hlt] using hcuts_init j hj6 hlt
          · have hj_eq : j = rows.length := by simp at hjl; omega
            subst hj_eq
            simpa [List.getElem?_append_right le_rfl] using hL)
    · refine ihr (rows ++ [rowOf c false desc]) hr (by simp; omega)
        (fun s hs => by
          rcases List.mem_append.1 hs with hs | hs
          · exact hrowlen s hs
          · simp only [List.mem_singleton] at hs; rw [hs]; exact hlen_row false)
        (fun p hp => by
          have hp' : p < rows.length := by omega
          simpa [List.getElem?_append_left hp'] using hstrict p hp)
        (fun j hj6 hjl => by
          by_cases hlt : j < rows.length
          · simpa [List.getElem?_append_left hlt] using hcuts_init j hj6 hlt
          · have hj_eq : j = rows.length := by simp at hjl; omega
            subst hj_eq
            simpa [List.getElem?_append_right le_rfl] using hR)

/-- **Master Certificate Soundness Theorem**: for ANY matching pair `(a, b) ∈ Fin 10 × Fin 10`
and any nonnegative real cell weights `x` with `x 0 > 0` satisfying all valid rank-1/rank-2
cuts (`checkCut`), it is impossible for all six canonical pairs to satisfy
`Z - 3 * S_p < 8 * x 0`. -/
theorem fourDisjoint_profile_sound (a b : Fin 10) (x : Nat → ℝ)
    (hx_nn : ∀ i < (cellRows (getMatch a.val) (getMatch b.val)).length, 0 ≤ x i)
    (hx0 : 0 < x 0)
    (hstrict : ∀ p < 6,
      rowDot ((rows0 (cellRows (getMatch a.val) (getMatch b.val)))[p]?.getD []) x < 8 * x 0)
    (hvalid_cut : ∀ c : Chop, checkCut (getMatch a.val) (getMatch b.val) c = true →
      rowDot (rowOf c true ((cellRows (getMatch a.val) (getMatch b.val)).map (·.1))) x ≤ 0 ∨
      rowDot (rowOf c false ((cellRows (getMatch a.val) (getMatch b.val)).map (·.1))) x ≤ 0) :
    False := by
  rcases profile_covered a b with ⟨w, hw⟩ | ⟨t, ht⟩
  · have hok : checkDualLocal (getMatch a.val) (getMatch b.val) w = true :=
      (List.all_eq_true.1 dualList_ok) (a.val, b.val, w) hw
    exact checkDualLocal_sound (getMatch a.val) (getMatch b.val) w hok x hx_nn hx0 hstrict
  · have hok : checkFullTree (getMatch a.val) (getMatch b.val) t = true :=
      (List.all_eq_true.1 branchList_ok) (a.val, b.val, t) ht
    unfold checkFullTree at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    set cells := cellRows (getMatch a.val) (getMatch b.val) with hcells_def
    set desc := cells.map (·.1)
    have hdesc_len : desc.length = cells.length := List.length_map _
    have hdesc_pos : 0 < desc.length := by
      have hhd := cellRows_head_baseline (getMatch a.val) (getMatch b.val)
      rw [← hcells_def] at hhd
      rw [hdesc_len]
      cases hc : cells with
      | nil => rw [hc] at hhd; simp at hhd
      | cons _ _ => simp
    refine checkTree_sound (getMatch a.val) (getMatch b.val) desc t (rows0 cells) hok.2
      (by simp [rows0]) (fun r hr => by
        unfold rows0 at hr; simp only [List.mem_map] at hr
        obtain ⟨_, _, rfl⟩ := hr; simp [hdesc_len])
      hdesc_pos x (fun i hi => hx_nn i (hdesc_len ▸ hi)) hx0 hstrict
      (fun j hj6 hjl => by simp [rows0] at hjl; omega) hvalid_cut

end DesignatedAntichainBalance.FourDisjointCert
