import MathProofs.DyadicRank.FermatRec
import MathProofs.DyadicRank.ExclusionTraffic

/-! The products of Sections 20 and 24 formed by the recursion of `FermatRec`.
The product tree of a remainder tree and the exclusion product, with its
traffic, addresses and control, stay within the earlier bounds at the rate
`Fermat.rate`. The remainders of the screen are still charged through an
assumed rate. -/
noncomputable section
namespace DyadicRank

/-- The product tree over any list, formed by the recursion. -/
theorem Batch.products_fermat (l : List ℕ) :
    ((Batch.balanced l).prodRun Fermat.multiplier).1 = l.prod ∧
    ((Batch.balanced l).prodRun Fermat.multiplier).2 ≤
      Nat.clog 2 l.length * Fermat.rate ((l.map Batch.bits).sum + 1) :=
  Batch.products_run Fermat.rate_spec Fermat.multiplier l

namespace Cache
open Arena Route Batch
variable {n : ℕ}

/-- The exclusion product formed by the recursion from the archive, with the
traffic, addresses and control of `exclusion_laid`, at the rate `Fermat.rate`. -/
theorem exclusion_fermat (A : ℕ) (o : Order (Fin n)) (N : Input n) (r : ℕ)
    (hr : bounded (Sparse.host N) r (depth o) o.vertices) :
    let a := Arena.compile o N
    let v := restore n a
    let z := prepare (shared n) v.mem (depth o) o.vertices v.root
    let W := (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) +
      capacity n r (height n) n + 2^height n
    let R := exclusionRun Fermat.multiplier (depth o) o.vertices z.saved
    R.1 = Sparse.common N (depth o) o.vertices ∧
    R.2 + ((exclusionLog (depth o) o.vertices z.saved).sum +
        A * (exclusionLog (depth o) o.vertices z.saved).length) + (2 * 2^(depth o) - 1) ≤
      3 * height n * Fermat.rate W + ((4 * height n + 1) * W + A * (10 * 2^height n)) +
        2 * 2^height n := by
  obtain ⟨h₁, h₂⟩ := exclusion_laid Fermat.rate_spec A o N r hr
  exact ⟨(exclusionRun_spec _ _ _ _).1.trans h₁, (exclusionRun_laid _ A _ _ _).trans h₂⟩

end Cache

end DyadicRank
