import MathProofs.DyadicRank.StoredSinkProgram
import MathProofs.DyadicRank.StoredNetRectangle

/-! The same direct writer covers a rank-48 batch at every depth,
the grids of both shores, and either branch of a rectangle. -/
noncomputable section
namespace DyadicRank.StoredSink
open StoredJet (Site)
open StoredNet (Layout Branch GridBatch)
open StoredBuild (Col)
variable {n p : ℕ}

def square (X : Type) [Layout X] (q : ℕ) [Fact q.Prime] (b m : ℕ) :
    Writer (StoredNet.square X q b m) := by
  induction m generalizing X with
  | zero =>
    rw [StoredNet.square]
    exact table _
  | succ m ih =>
    rw [StoredNet.square]
    exact ((table _).seq (ih (Branch X))).seq (table _)

def grid (q : ℕ) [Fact q.Prime] (b d z e : ℕ) (hd : 0 < d) :
    Writer (StoredNet.grid q b d z e hd) := by
  unfold StoredNet.grid
  exact ((table _).seq (square (GridBatch d z e) q b (Nat.clog 4 d))).seq (table _)

def shore {I : Type} {k l R m : ℕ} (q : ℕ) [Fact q.Prime] (b : ℕ) (h : k+l = p)
    (hr : 1 ≤ R) (u : Fin m → I) (f : Fin m → Fin p → Fin R → I) :
    Writer (StoredNet.Moment.shore q b h hr u f) := by
  unfold StoredNet.Moment.shore
  exact (table _).seq (grid q b (R^k) m (R^l) (pow_pos hr k))

def moments (q : ℕ) [Fact q.Prime] (b : ℕ) (s t : Finset (Fin n)) (p R : ℕ)
    (hr : 1 ≤ R) : Writer (StoredNet.moments q b s t p R hr) := by
  unfold StoredNet.moments StoredNet.Moment.pair
  refine Writer.seq (Writer.both ?_ ?_) (table _)
  · exact shore q b _ hr _ _
  · exact shore q b _ hr _ _

def rectangle (q : ℕ) [Fact q.Prime] (b : ℕ) (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (R : ℕ) (hr : 1 ≤ R) :
    Writer (StoredNet.rectangle q b s t a R hr) := by
  unfold StoredNet.rectangle StoredNet.body
  refine Writer.bind (table _) ?_
  split
  · exact scalar _
  · exact moments q b s t p R hr

end DyadicRank.StoredSink
