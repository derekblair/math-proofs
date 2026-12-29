import MathProofs.DyadicRank.StoredCoverEmission

/-! Preserve the early exit. On a first-pass success the
schedule never charges the augmented survey. Even on a double
miss neither expansion is charged. -/
noncomputable section
namespace DyadicRank.StoredCover
open Route (Input)
open StoredQuot (checkFee checkPrice check_bound labels over over_spec count)
variable {n U : ℕ}

def second (N : Input n) (p U : ℕ) :=
  let B := loops N
  let C := labels B
  (n+1)*(Route.height n+2) + checkFee B C U +
    if (over B C U).1 then 0 else emission N p

def setup (N : Input n) (p U : ℕ) :=
  StoredQuot.setup N p U +
    if (over N (labels N) U).1 then second N p U else 0

def nextPrice (n e p U : ℕ) :=
  (n+1)*(Route.height n+2)+checkPrice n (e+n) U + emitPrice n e p U

def price (n e p U : ℕ) :=
  checkPrice n e U + max (StoredQuot.emitPrice n e p U) (nextPrice n e p U)

theorem second_bound (N : Input n) (p : ℕ) (hn : n+1 ≤ U) :
    second N p U ≤ nextPrice n (Arena.entries N) p U := by
  have hc := check_bound (loops N) U
  rw [entries] at hc
  dsimp only [second,nextPrice]
  refine Nat.add_le_add (Nat.add_le_add_left hc _) ?_
  rw [(over_spec (loops N) (labels (loops N)) U).1]
  split
  · exact Nat.zero_le _
  next h => exact emit_bound N p hn (le_of_not_gt (fun ht => h (decide_eq_true ht)))

theorem setup_bound (N : Input n) (p : ℕ) (hn : n+1 ≤ U) (he : Arena.entries N ≤ U) :
    setup N p U ≤ price n (Arena.entries N) p U := by
  unfold setup StoredQuot.setup price
  rw [Nat.add_assoc,(over_spec N (labels N) U).1]
  refine Nat.add_le_add (check_bound N U) ?_
  split
  · rw [zero_add]
    exact (second_bound N p hn).trans (le_max_right _ _)
  next h =>
    rw [add_zero]
    exact (StoredQuot.emit_bound N p hn he (le_of_not_gt (fun ht => h (decide_eq_true ht)))).trans
      (le_max_left _ _)

end DyadicRank.StoredCover
