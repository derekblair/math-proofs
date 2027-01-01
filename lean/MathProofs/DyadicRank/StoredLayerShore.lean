import MathProofs.DyadicRank.StoredLayerFork
import MathProofs.DyadicRank.StoredNetMoment

/-! A feature pass joins the grid on each shore. Positive outer
dimensions let the last output vector pay even for the empty
tables of a zero inner dimension. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout square Branch GridBatch grid scalarMix preMix postMix gridPorts gridSum)
open StoredNet.Moment (shore ports)
variable {I : Type} {p k l R m : ℕ}

set_option maxHeartbeats 1200000 in
def squareFlow (X : Type) [Layout X] (q : ℕ) [Fact q.Prime] (b m : ℕ) :
    Flow (square X q b m) (2*m+1) := by
  induction m generalizing X with
  | zero => rw [square]; exact stage (scalarMix X)
  | succ m ih =>
    rw [square,show 2*(m+1)+1 = 1+(2*m+1)+1 by omega]
    exact ((stage (preMix X b q m)).seq (ih (Branch X))).seq (stage (postMix X b q m))

set_option maxHeartbeats 1200000 in
def gridFlow (q : ℕ) [Fact q.Prime] (b d z e : ℕ) (hd : 0 < d) :
    Flow (grid q b d z e hd) (2*Nat.clog 4 d+3) := by
  rw [grid,show 2*Nat.clog 4 d+3 = 1+(2*Nat.clog 4 d+1)+1 by omega]
  exact ((stage (gridPorts d z e)).seq (squareFlow (GridBatch d z e) q b (Nat.clog 4 d))).seq
    (stage (gridSum hd z e))

def shoreFlow (q : ℕ) [Fact q.Prime] (b : ℕ) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (f : Fin m → Fin p → Fin R → I) :
    Flow (shore q b h hr u f) (2*Nat.clog 4 (R^k)+4) := by
  rw [shore,show 2*Nat.clog 4 (R^k)+4 = 1+(2*Nat.clog 4 (R^k)+3) by omega]
  exact (stage (ports h u f)).seq (gridFlow q b (R^k) m (R^l) (pow_pos hr k))

theorem shore_passes {d e c : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hc : d*e ≤ c) :
    2*Nat.clog 4 d+4 ≤ 4*c := by
  have hl : Nat.clog 4 d ≤ d-1 := by
    apply Nat.clog_le_of_le_pow
    have h := Nat.lt_two_pow_self (n := d-1)
    exact (show d ≤ 2^(d-1) by omega).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  have := (Nat.le_mul_of_pos_right d he).trans hc
  omega

end DyadicRank.StoredLayer
