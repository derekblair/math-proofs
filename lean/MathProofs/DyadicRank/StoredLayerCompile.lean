import MathProofs.DyadicRank.StoredLayerBody
import MathProofs.DyadicRank.StoredNetSupply

/-! Extend the bound through both orientations at every node.
Each internal node contributes three two-base scalar sums. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Net scalar joinGate plus)
open StoredJet (Site)
open StoredBuild (Lists Carry)
open Route (Input)
variable {I : Type} {n p : ℕ}

def scalarFlow (a : Tape.Formula I) : Flow (scalar a) (4*(scalar a).cost) := by
  have ha : 1 ≤ (scalar a).cost := table_width (fun _ : Unit => a)
  exact (stage (fun _ : Unit => a)).reserve (show 1 ≤ 4*(scalar a).cost by omega)

def plusFlow {a b : Net I Unit} (l : Flow a (4*a.cost)) (r : Flow b (4*b.cost)) :
    Flow (plus a b) (4*(plus a b).cost) := by
  refine (l.fork r (stage (fun _ : Unit => joinGate))).reserve ?_
  rw [StoredNet.plus_cost]
  omega

set_option maxHeartbeats 2000000 in
def compileFlow (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (B : Lists n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    Flow (StoredNet.compile q b N B d vs k C) (4*(StoredNet.compile q b N B d vs k C).cost) := by
  induction d generalizing vs k C with
  | zero =>
    rw [StoredNet.compile]
    exact scalarFlow _
  | succ d ih =>
    rw [StoredNet.compile]
    refine plusFlow (plusFlow (plusFlow (ih _ _ _) (ih _ _ _)) ?_) ?_
    · exact rectangleFlow q b _ _ _ _ _
    · exact rectangleFlow q b _ _ _ _ _

end DyadicRank.StoredLayer
