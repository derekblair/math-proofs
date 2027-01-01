import MathProofs.DyadicRank.MomentPeelStart

/-! Include physical traffic and the logical scans on every
successful probe. Use the old discovery allowance without having
to build another panel to test the split. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Batch (bits)
open MomentDuo (price mergeRate)
open MomentRediscover (extra surcharge extra_bound)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p z : ℕ}

def frontRate (h p : ℕ) := surcharge h + visits h p + (9*h+13)
def rate (h u p : ℕ) := frontRate h p + (MomentFive.jointRate h u p + mergeRate h u p)

theorem moves_le (h : n+1 ≤ z) : moves n ≤ z*(9*bits n+13) := by
  have he : n*bits n ≤ z*bits n := Nat.mul_le_mul_right _ (by omega)
  unfold moves traffic space
  rw [Nat.mul_add z,← Nat.mul_assoc z 9,Nat.mul_comm z 9,Nat.mul_assoc 9]
  omega

theorem front_le (N : Input n) (p : ℕ) (h : n+1+Arena.entries N ≤ z) :
    setup N p + moves n ≤ z*frontRate (bits n) p := by
  have hn : n+1 ≤ z := by omega
  have hd : (MomentTwin.discover N).2 ≤ extra N :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  rw [frontRate,Nat.mul_add z,Nat.mul_add z]
  exact Nat.add_le_add (Nat.add_le_add (hd.trans (extra_bound N hn (by omega)))
    (Nat.mul_le_mul_right _ h)) (moves_le hn)

def budget (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  units o N M w * MomentFive.jointRate (bits n) (bits M) p + price n M p

theorem total_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (hz : units o N M w ≤ z) :
    setup N p + moves n + budget o N M w ≤ z*rate (bits n) (bits M) p := by
  have h := (base o N M w).trans hz
  rw [rate,Nat.mul_add z,Nat.mul_add z (MomentFive.jointRate _ _ _)]
  exact Nat.add_le_add (front_le N p h) (Nat.add_le_add (Nat.mul_le_mul_right _ hz)
    (MomentDuo.price_le M p (by omega)))

end DyadicRank.MomentPeel
