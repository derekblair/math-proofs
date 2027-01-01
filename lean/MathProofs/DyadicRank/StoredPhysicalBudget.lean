import MathProofs.DyadicRank.StoredPhysicalGood

/-! A source can be numbered and written once, or at each prime.
Keep that choice outside the fixed price of both register passes. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open Radix
open StoredFile (site)
open StoredBatch.Packed (surcharge)
open StoredTraffic (opening cost)
open StoredFast (oddBits oddWide)
open Sieve.Pinned (conversion)
open WordSieve (bound)
open Batch (bits)
variable {n p M Q L : ℕ}

def save (n p L : ℕ) := StoredOnce.first n p L+writing n p L

def overhead (l n M p b L f : ℕ) := reserve n p b L+reset n p L+opening l n M p b+f

def extra (l n M p b L t f : ℕ) :=
  t*StoredOnce.eachRead n p L + cost l n M p b t + calls n p L t + t*f

theorem split_cost (l n M p b k L t f : ℕ) :
    Joint.limit b k t (overhead l n M p b L f) (query l n M p b L) ((2+p)*n) =
      Joint.limit b k t (StoredRam.common n p b L+surcharge n p b L+StoredFile.extra n p b L)
        (conversion b M+StoredRam.each n p b L+site n p b L) ((2+p)*n) +
      extra l n M p b L t f := by
  unfold Joint.limit overhead query reserve opening extra cost calls
  ring

theorem budget (M p l j C f : ℕ) (hQ : n ≤ Q) :
    let L := Q*C
    let B := bound n M p
    let t := requests B
    let b := oddBits 2 B
    (PrimeTable.direct.run 2 t).2 +
      Joint.limit b (oddWide 2 B) t (overhead l n M p b L f) (query l n M p b L) ((2+p)*n) +
      bits B + (2+p)*n*StoredBias.price j n p (bits B) ≤
        StoredBias.fixed n M p L + Q*StoredBias.rate n M p Q C j + extra l n M p b L t f := by
  let B := bound n M p
  have hp := StoredFile.price_bound M p C hQ
  have hr := Nat.mul_le_mul_right (StoredBias.price j n p (bits B)) (Nat.mul_le_mul_left (2+p) hQ)
  dsimp only
  rw [split_cost,← Nat.add_assoc _ _ (extra _ _ _ _ _ _ _ _)]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hp _) _) hr).trans_eq ?_
  dsimp only [StoredBias.fixed,StoredBias.rate,B]
  ring

end DyadicRank.StoredPhysical
