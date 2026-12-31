import MathProofs.DyadicRank.StoredCoeffGrid
import MathProofs.DyadicRank.StoredLayerCompile

/-! Accumulate the tensor-column meter across the actual choice
in each directed rectangle. Direct bodies request no tensor digits. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open StoredNet (Net table scalar body moments rectangle plus joinGate)
open StoredBuild (Col bank Lists Carry)
open StoredJet (Site)
open StoredLayer (table_width pair_passes)
variable {I : Type} {q b n p : ℕ} [Fact q.Prime]

def bodyPass (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (s t : Finset (Fin n))
    (p R : ℕ) (hr : 1 ≤ R) :
    Pass (body q b s t p R hr) (4*(body q b s t p R hr).cost-1) := by
  unfold body
  split
  · let a := StoredBuild.direct s t p p R
    have ha : 1 ≤ (scalar a).cost := table_width (fun _ : Unit => a)
    exact (plain (fun _ : Unit => a)).reserve (show 1 ≤ 4*(scalar a).cost-1 by omega)
  · unfold moments
    exact (pairPass hq ho _ hr _ _ _ _).reserve (pair_passes q b _ hr _ _ _ _)

def rectanglePass (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (R : ℕ) (hr : 1 ≤ R) :
    Pass (rectangle q b s t a R hr) (4*(rectangle q b s t a R hr).cost) := by
  have hc : 1 ≤ (body q b s t p R hr).cost := (bodyPass hq ho s t p R hr).flow.width
  refine ((plain (bank s t R a)).bind (bodyPass hq ho s t p R hr)).reserve ?_
  rw [rectangle,Net.bind_cost]
  omega

def plusPass {a c : Net I Unit} (l : Pass a (4*a.cost)) (r : Pass c (4*c.cost)) :
    Pass (plus a c) (4*(plus a c).cost) := by
  refine (l.fork r (plain (fun _ : Unit => joinGate))).reserve ?_
  rw [StoredNet.plus_cost]
  omega

set_option maxHeartbeats 2000000 in
def compilePass (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (N : Route.Input n) (B : Lists n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    Pass (StoredNet.compile q b N B d vs k C) (4*(StoredNet.compile q b N B d vs k C).cost) := by
  induction d generalizing vs k C with
  | zero =>
    rw [StoredNet.compile]
    exact ⟨StoredLayer.scalarFlow _,0,Nat.zero_le _⟩
  | succ d ih =>
    rw [StoredNet.compile]
    refine plusPass (plusPass (plusPass (ih _ _ _) (ih _ _ _)) ?_) ?_
    · exact rectanglePass hq ho _ _ _ _ _
    · exact rectanglePass hq ho _ _ _ _ _

end DyadicRank.StoredCoeff
