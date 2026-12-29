import MathProofs.DyadicRank.StoredChainSelect

/-! Logical emission reserve. Count one row lookup per collector,
one more for each vertex in the main body, and charge indexed tree
construction, size, emission and transfers against the tape length.
This is a schedule, not a memory implementation of the generator. -/
noncomputable section
namespace DyadicRank.StoredChain
open Route (Input height)
open Sieve.Pinned.Discovery (prepare prepare_cost)
variable {n U : ℕ}

def heads (n p : ℕ) := (2*boxes p*n+n)*(height n+2)

def unit (p : ℕ) := 5+2*(p+1)^2

def emitFee (N : Input n) (p : ℕ) :=
  (prepare N).2 + heads n p + (generate N p).code.length*unit p

def emitPrice (n e p U : ℕ) :=
  StoredQuot.panelPrice n e + heads n p + U*rate p*unit p

def setup (N : Input n) (p U : ℕ) :=
  testFee N + if test N then emitFee N p else StoredCover.setup N p U

def price (n e p U : ℕ) :=
  testPrice n e + max (emitPrice n e p U) (StoredCover.price n e p U)

theorem emit_bound (N : Input n) (p : ℕ) (hu : n+1 ≤ U) (he : Arena.entries N ≤ U) :
    emitFee N p ≤ emitPrice n (Arena.entries N) p U :=
  Nat.add_le_add (Nat.add_le_add_right (prepare_cost N) _)
    (Nat.mul_le_mul_right _ ((generate_spec N p).2.2.trans (fit N p hu he)))

theorem setup_bound (N : Input n) (p : ℕ) (hu : n+1 ≤ U) (he : Arena.entries N ≤ U) :
    setup N p U ≤ price n (Arena.entries N) p U := by
  unfold setup price
  refine Nat.add_le_add (test_bound N) ?_
  split
  · exact (emit_bound N p hu he).trans (le_max_left _ _)
  · exact (StoredCover.setup_bound N p hu he).trans (le_max_right _ _)

end DyadicRank.StoredChain
