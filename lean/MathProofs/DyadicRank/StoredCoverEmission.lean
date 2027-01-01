import MathProofs.DyadicRank.StoredCoverReady

/-! Count the unfiltered events, one extra representative
probe per touched pair, and reserve label fetches in the
formula traversal. These are logical generation charges. -/
noncomputable section
namespace DyadicRank.StoredCover
open Finset Batch
open Route (Input)
open MomentTwin (transposePrice)
open StoredQuot (restrict labels reps expansion binFee bin_bound panelPrice restrict_bound rowRate)
open Sieve.Pinned.Discovery (prepare prepare_cost keys walkRate testRate)
variable {n U : ℕ}

theorem entries (N : Input n) : Arena.entries (loops N) = Arena.entries N + n := by
  simp [Arena.entries,loops,sum_add_distrib]

def stepRate (n p : ℕ) := walkRate n+testRate n (p+2)+(Route.height n+2)

def treeRate (n : ℕ) := 5+2*(Route.height n+2)

def emission (N : Input n) (p : ℕ) :=
  let B := loops N
  let C := labels B
  let b := prepare B
  let c := restrict B C.right
  let m := ∑ x ∈ (reps C.left).toFinset, (Sieve.Pinned.Discovery.expand (keys c.1) (keys b.1 x)).length
  binFee C.left + binFee C.right + b.2 + c.2 +
    (n+1+Arena.entries B)*rowRate n + m*stepRate n p +
    (generate N p).code.length*treeRate n

def emitPrice (n e p U : ℕ) :=
  let t := transposePrice n n (bits n)
  t+t+panelPrice n (e+n)+panelPrice n (e+n)+
    (n+1+(e+n))*rowRate n+U*stepRate n p+U*rate p*treeRate n

theorem emit_bound (N : Input n) (p : ℕ) (hn : n+1 ≤ U) (hv : visits N ≤ U) :
    emission N p ≤ emitPrice n (Arena.entries N) p U := by
  dsimp only [emission,emitPrice]
  rw [expansion,← entries N]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (bin_bound _) (bin_bound _)) (prepare_cost (loops N)))
    (restrict_bound _ _ le_rfl)) _) (Nat.mul_le_mul_right _ hv))
    (Nat.mul_le_mul_right _ (fits N p hn hv))

end DyadicRank.StoredCover
