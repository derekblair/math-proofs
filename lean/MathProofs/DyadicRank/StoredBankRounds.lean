import MathProofs.DyadicRank.StoredBankPrimes
import MathProofs.DyadicRank.StoredWordPanelSupply
import MathProofs.DyadicRank.StoredHitRounds

/-! One routed directory for the exact screened sequence. The bound
counts routing once and the strip work once per field. -/
noncomputable section
namespace DyadicRank.StoredBank
open Radix
open Batch (bits)
open StoredHead (capacity)
open StoredFast (oddBits odd_pos)
open Route (Input route)
open StoredStream (clean routing readRate)
open StoredHit (width expected)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n c k r p : ℕ} {a m s : Bank} {N : Input n}

theorem screened (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (hk : bounded (Sparse.host N) r (depth o) o.vertices)
    (hd : capacity N ≤ a.size)
    (hm : c+2*r*(2*r*oddBits 2 B) ≤ m.size)
    (hs : k+2*r*width (oddBits 2 B) c k (2*r) ≤ s.size) :
    let b := oddBits 2 B
    let A := width b c k (2*r)
    let H := bits (capacity N)
    let T := route (clean N) (depth o) o.vertices
    let z := many H c k r o T.1 a (StoredHit.moduli σ B) m s
    z.1 = (StoredHit.moduli σ B).map (expected o N) ∧
      Window c (c+2*r*(2*r*b)) m z.2.1 ∧ Window k (k+2*r*A) s z.2.2.1 ∧
      T.2 + (z.2.2.2 + reads o N (StoredHit.moduli σ B)) ≤
        routing n (Arena.entries N) + requests B * (MomentLocal.quota n (Arena.entries N) r p *
          StoredPivot.rate (depth o) * (StoredHead.rate H n+rate A b+readRate n)) := by
  have hl := congrArg List.length (StoredHit.moduli_eq σ B)
  rw [List.length_map,PrimeTape.Shift.supplied σ 2 B odd_pos] at hl
  obtain ⟨he,hm',hs',hc⟩ := many_spec o hr hp hk (StoredHit.moduli σ B) hd hm hs
  rw [hl] at hc
  exact ⟨he,hm',hs',Nat.add_le_add (StoredStream.routing_le o N) hc⟩

end DyadicRank.StoredBank
