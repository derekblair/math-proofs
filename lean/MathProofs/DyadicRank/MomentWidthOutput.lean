import MathProofs.DyadicRank.MomentWidthSurvey

/-! A bit-length bound for the dense profile returned by the
degree-filtered solver, affine in the supported pin count. -/
noncomputable section
namespace DyadicRank.MomentWidth
open Batch (bits)
open Cache.Slots.Deferred.Direct
open Cache (readInts)
open Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p : ℕ}

def frontPrice (n e α u p h : ℕ) :=
  front n e α u p h + p*(p*(n*crossColumns u)) + (2+p)*n*(2*port h p+1)

def pinEstimate (n A α e r M p z : ℕ) :=
  frontPrice n e α (bits M) p (bits n) + (pinFixed n A α e r M p + z*pinMarginal n α r M p)
    + dense n p (bits n) (bits M)

theorem pinEstimate_bound (n A α e r M p z : ℕ) :
    pinBudget n A α e r M p z + sendFee (outputBits n M p+1) ((2+p)*n) ≤
      pinEstimate n A α e r M p z := by
  have hk : keyFee n p ≤ (2+p)*n*(2*port (bits n) p+1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (port_bound n p)))
  have hf := Nat.add_le_add (Nat.add_le_add_right (front_bound n e α M p) (testLimit n p M)) hk
  have ht := Nat.add_le_add (pinFixed_bound n A α e r M p)
    (Nat.mul_le_mul_left z (pinMarginal_bound n α r M p))
  exact Nat.add_le_add (Nat.add_le_add hf ht) (dense_bound n M p)

set_option maxHeartbeats 1000000 in
theorem writeSparse_bound (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (old : BankWord n M p) :
    let t := writeSparse A α o N hr hr' M w old
    let e := Arena.entries N
    let L := pinEstimate n A α e r M p
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧ t.2 ≤ L (pinSupport N M w) ∧ t.2 ≤ L (pinCap n e p p) := by
  obtain ⟨he,hs,ha,hb⟩ := writeSparse_fast A α o N hr hr' hn M w hm hw hp old
  exact ⟨he,hs,ha.trans (pinEstimate_bound n A α _ r M p _),
    hb.trans (pinEstimate_bound n A α _ r M p _)⟩

end DyadicRank.MomentWidth
