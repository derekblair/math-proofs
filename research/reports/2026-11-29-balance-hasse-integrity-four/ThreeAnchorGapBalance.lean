import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Finite arithmetic for the three-anchor, independent-residual case.
The accompanying written reduction handles repeated signatures and small order. -/

namespace ThreeAnchorGapBalance

abbrev Sign := Nat × Nat
abbrev Edge := Nat × Nat

def axes : List Nat := [0,1,2]
def gaps : List Nat := [0,1,2,3]

def forms : List (List Edge) :=
  [[], [(0,1)], [(0,1),(0,2)], [(0,2),(1,2)], [(0,1),(0,2),(1,2)]]

def orders : List (List Nat) := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def valid (A : List Edge) (L U : Nat) : Bool :=
  axes.all (fun a => !(L.testBit a && U.testBit a)) &&
  A.all (fun (a,b) => (!L.testBit b || L.testBit a) && (!U.testBit a || U.testBit b)) &&
  axes.all (fun a => axes.all (fun b => !L.testBit a || !U.testBit b || A.contains (a,b)))

def signatures (A : List Edge) : List Sign :=
  (List.range 8).flatMap fun L => ((List.range 8).filter (valid A L)).map fun U => (L,U)

def position (O : List Nat) (a : Nat) : Nat := O.idxOf a

def allowed (O : List Nat) (s : Sign) (g : Nat) : Bool :=
  axes.all (fun a => (!s.1.testBit a || decide (position O a < g)) &&
                     (!s.2.testBit a || decide (g ≤ position O a)))

def choices (O : List Nat) (S : List Sign) : List (List Nat) :=
  match S with
  | [] => [[]]
  | s :: tail => (choices O tail).flatMap fun G =>
      (gaps.filter (allowed O s)).map fun g => g :: G

def blockWeight (G : List Nat) : Nat :=
  (gaps.map (fun g => (G.count g).factorial)).prod

def countRows (A : List Edge) (S : List Sign) : List (List Nat × List Nat × Nat) :=
  (orders.filter (fun O => A.all fun (a,b) => decide (position O a < position O b))).flatMap fun O =>
     (choices O S).map fun G => (O,G,blockWeight G)

def powers : List Sign → List (List Sign)
  | [] => [[]]
  | x :: xs => let p := powers xs; p ++ p.map (x :: ·)

def central (n c : Nat) : Bool := decide (0 < n ∧ n ≤ 3*c ∧ 3*c ≤ 2*n)

def pass (A : List Edge) (S : List Sign) : Bool := Id.run do
  let rows := countRows A S
  let n := (rows.map fun (_,_,w) => w).sum
  let pick (p : List Nat → List Nat → Bool) :=
    (rows.map fun (O,G,w) => if p O G then w else 0).sum
  let anchorPair := [(0,1),(0,2),(1,2)].any fun (a,b) =>
    central n (pick fun O _ => decide (position O a < position O b))
  return anchorPair ||
    (S.contains (0,0) &&
      central n (pick fun O G => decide (position O 0 < G[S.idxOf (0,0)]!)))

def aboveFourteen : Bool :=
  forms.all fun A => ((powers (signatures A)).filter fun S => decide (12 ≤ S.length)).all (pass A)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computedAboveFourteen : aboveFourteen = true := by native_decide

#print axioms computedAboveFourteen
end ThreeAnchorGapBalance
