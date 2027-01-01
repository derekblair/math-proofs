import MathProofs.DyadicRank.StoredBitRate

/-! The reserve of Section 585 with the constant of Section 594. This is
an allocation ledger; it does not assert that an implementation refines
to it. -/
namespace DyadicRank.StoredBit
open DyadicRank.StoredUniform
variable {n e p r q : ℕ} [Fact q.Prime]

theorem reserve_bound (o : Order (Fin n)) (N : Route.Input n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    reserve o N p r q ≤ 2308 + 2 * ((p + 2) * n) +
      p.factorial * (MomentLocal.quota n (Arena.entries N) r p *
        (10 ^ 7 * (p + 1) * (depth o + 2) ^ (p + 2))) :=
  (reserve_le (q := q) o N hr hp ha).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (heapRate_le p (by omega) _))) _)

end DyadicRank.StoredBit
