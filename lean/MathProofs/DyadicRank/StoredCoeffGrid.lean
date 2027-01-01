import MathProofs.DyadicRank.StoredCoeffPass
import MathProofs.DyadicRank.StoredLayerBody

/-! Supply every mixture, including the enlarged recursive batch.
Feature, padding, scalar, collection and dot tables retain the
ordinary writer. Their tensor-column counter is zero. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open StoredNet (Layout square grid scalarMix preMix postMix Branch GridBatch gridPorts gridSum)
open StoredNet.Moment (shore ports pair dot)
variable {I : Type} {q b p k l R m z : ℕ} [Fact q.Prime]

set_option maxHeartbeats 1600000 in
def squarePass (X : Type) [Layout X] (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (m : ℕ) :
    Pass (square X q b m) (2*m+1) := by
  induction m generalizing X with
  | zero => rw [square]; exact plain (scalarMix X)
  | succ m ih =>
    rw [square,show 2*(m+1)+1 = 1+(2*m+1)+1 by omega]
    let u := produce (before b q m) (preMix X b q m) (before_spec hq)
    let v := produce (after b q m) (postMix X b q m) (after_spec hq ho)
    exact (u.seq (ih (Branch X))).seq v

set_option maxHeartbeats 1200000 in
def gridPass (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (d z e : ℕ) (hd : 0 < d) :
    Pass (grid q b d z e hd) (2*Nat.clog 4 d+3) := by
  rw [grid,show 2*Nat.clog 4 d+3 = 1+(2*Nat.clog 4 d+1)+1 by omega]
  exact ((plain (gridPorts d z e)).seq
    (squarePass (GridBatch d z e) hq ho (Nat.clog 4 d))).seq (plain (gridSum hd z e))

def shorePass (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (f : Fin m → Fin p → Fin R → I) :
    Pass (shore q b h hr u f) (2*Nat.clog 4 (R^k)+4) := by
  rw [shore,show 2*Nat.clog 4 (R^k)+4 = 1+(2*Nat.clog 4 (R^k)+3) by omega]
  exact (plain (ports h u f)).seq (gridPass hq ho (R^k) m (R^l) (pow_pos hr k))

set_option maxHeartbeats 1400000 in
def pairPass (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (v : Fin z → I)
    (f : Fin m → Fin p → Fin R → I) (g : Fin z → Fin p → Fin R → I) :
    Pass (pair q b h hr u v f g) (4*Nat.clog 4 (R^k)+9) := by
  rw [pair,show 4*Nat.clog 4 (R^k)+9 =
    (2*Nat.clog 4 (R^k)+4)+(2*Nat.clog 4 (R^k)+4)+1 by omega]
  exact (shorePass hq ho h hr u f).fork (shorePass hq ho h hr v g) (plain (dot (R^k) (R^l)))

end DyadicRank.StoredCoeff
