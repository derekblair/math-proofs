import MathProofs.DyadicRank.StoredLayerShore
import MathProofs.DyadicRank.StoredNetRectangle

/-! Keep a single pass of slack for the coordinate bank even
when it has no rows. The dot has one output on every instance. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Net table scalar body moments rectangle)
open StoredNet.Moment (pair dot)
open StoredBuild (Col bank)
open StoredJet (Site)
variable {I : Type} {n p k l R m z : ℕ}

set_option maxHeartbeats 1400000 in
def pairFlow (q : ℕ) [Fact q.Prime] (b : ℕ) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (v : Fin z → I)
    (f : Fin m → Fin p → Fin R → I) (g : Fin z → Fin p → Fin R → I) :
    Flow (pair q b h hr u v f g) (4*Nat.clog 4 (R^k)+9) := by
  rw [pair,show 4*Nat.clog 4 (R^k)+9 =
    (2*Nat.clog 4 (R^k)+4)+(2*Nat.clog 4 (R^k)+4)+1 by omega]
  exact (shoreFlow q b h hr u f).fork (shoreFlow q b h hr v g) (stage (dot (R^k) (R^l)))

set_option maxHeartbeats 1400000 in
theorem pair_passes (q : ℕ) [Fact q.Prime] (b : ℕ) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (v : Fin z → I)
    (f : Fin m → Fin p → Fin R → I) (g : Fin z → Fin p → Fin R → I) :
    4*Nat.clog 4 (R^k)+9 ≤ 4*(pair q b h hr u v f g).cost-1 := by
  have hl := shore_passes (Nat.one_le_pow k R hr) (Nat.one_le_pow l R hr) (shoreFlow q b h hr u f).width
  have hr' := shore_passes (Nat.one_le_pow k R hr) (Nat.one_le_pow l R hr) (shoreFlow q b h hr v g).width
  have hd : 1 ≤ (table (dot (R^k) (R^l))).cost := table_width (dot (R^k) (R^l))
  rw [pair,Net.seq_cost,Net.both_cost]
  omega

def bodyFlow (q : ℕ) [Fact q.Prime] (b : ℕ) (s t : Finset (Fin n))
    (p R : ℕ) (hr : 1 ≤ R) :
    Flow (body q b s t p R hr) (4*(body q b s t p R hr).cost-1) := by
  unfold body
  split
  · let a := StoredBuild.direct s t p p R
    have ha : 1 ≤ (scalar a).cost := table_width (fun _ : Unit => a)
    exact (stage (fun _ : Unit => a)).reserve (show 1 ≤ 4*(scalar a).cost-1 by omega)
  · unfold moments
    exact (pairFlow q b _ hr _ _ _ _).reserve (pair_passes q b _ hr _ _ _ _)

def rectangleFlow (q : ℕ) [Fact q.Prime] (b : ℕ) (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (R : ℕ) (hr : 1 ≤ R) :
    Flow (rectangle q b s t a R hr) (4*(rectangle q b s t a R hr).cost) := by
  have hc : 1 ≤ (body q b s t p R hr).cost := (bodyFlow q b s t p R hr).width
  refine ((stage (bank s t R a)).bind (bodyFlow q b s t p R hr)).reserve ?_
  rw [rectangle,Net.bind_cost]
  omega

end DyadicRank.StoredLayer
