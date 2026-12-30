import MathProofs.DyadicRank.StoredLayerSeq
import MathProofs.DyadicRank.StoredNetGrid

/-! All 48 subproducts at a depth use a single enlarged batch.
Only the two enclosing tables add passes at that depth. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout square grid GridBatch scalarMix preMix postMix Branch gridPorts gridSum)

set_option maxHeartbeats 1200000 in
def squareLine (X : Type) [Layout X] (q : ℕ) [Fact q.Prime] (b m : ℕ) :
    Line (square X q b m) (2*m+1) := by
  induction m generalizing X with
  | zero => rw [square]; exact single (scalarMix X)
  | succ m ih =>
    rw [square,show 2*(m+1)+1 = 1+(2*m+1)+1 by omega]
    exact ((single (preMix X b q m)).seq (ih (Branch X))).seq (single (postMix X b q m))

set_option maxHeartbeats 1200000 in
def gridLine (q : ℕ) [Fact q.Prime] (b d z e : ℕ) (hd : 0 < d) :
    Line (grid q b d z e hd) (2*Nat.clog 4 d+3) := by
  rw [grid,show 2*Nat.clog 4 d+3 = 1+(2*Nat.clog 4 d+1)+1 by omega]
  exact ((single (gridPorts d z e)).seq (squareLine (GridBatch d z e) q b (Nat.clog 4 d))).seq
    (single (gridSum hd z e))

def capacity (b d S e : ℕ) :=
  max (d*S+S*e) (10*StoredFast.gridCost b d d S e + d*e)

theorem grid_capacity {q b d z e S : ℕ} [Fact q.Prime] (hq : q ≤ 2^b)
    (ho : (16 : ZMod q) ≠ 0) (hd : 0 < d) (hz : z ≤ S) :
    span (StoredNet.GridInput d z e) ≤ capacity b d S e ∧
      (grid q b d z e hd).cost ≤ capacity b d S e := by
  have hi : d*z+z*e ≤ d*S+S*e := Nat.add_le_add (Nat.mul_le_mul_left _ hz)
    (Nat.mul_le_mul_right _ hz)
  exact ⟨hi.trans (le_max_left _ _),
    (StoredNet.grid_spec (e := e) hq ho hd hz).2.1.trans (le_max_right _ _)⟩

end DyadicRank.StoredLayer
