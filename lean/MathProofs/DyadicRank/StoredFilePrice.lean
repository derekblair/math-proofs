import MathProofs.DyadicRank.StoredFileSpace
import MathProofs.DyadicRank.StoredFastDirect

/-! At the common widths the file surcharge has fifteen fixed
ports per round, eleven per instruction and three per site.
The original screening, record and logical terms stay in force. -/
noncomputable section
namespace DyadicRank.StoredFile
open Radix
open WordSieve (bound)
open StoredFast (oddBits oddWide oddLimit directFixed oddRate)
open StoredRam (common each)
open StoredBatch.Packed (surcharge)
open Sieve.Pinned (conversion)
variable {n Q : ℕ}

def fixed (n M p L : ℕ) :=
  let B := bound n M p
  directFixed n M p L + 15*requests B*site n p (oddBits 2 B) L

def rate (n M p Q C : ℕ) :=
  let B := bound n M p
  oddRate 2 n M p Q C + (11*C+3*(2+p))*requests B*site n p (oddBits 2 B) (Q*C)

set_option maxHeartbeats 1000000 in
theorem add_ports (σ : PrimeTable.Screening) (n M p L : ℕ) :
    let B := bound n M p
    let b := oddBits 2 B
    let t := requests B
    (σ.run 2 t).2 + Joint.limit b (oddWide 2 B) t
        (common n p b L+surcharge n p b L+extra n p b L)
        (conversion b M+each n p b L+site n p b L) ((2+p)*n) =
      oddLimit σ 2 n M p L + (15+11*L+3*(2+p)*n)*t*site n p b L := by
  dsimp only [oddLimit,Joint.limit,extra,cost,site,StoredRam.registers]
  ring

theorem price_bound (M p C : ℕ) (hQ : n ≤ Q) :
    let L := Q*C
    let B := bound n M p
    let b := oddBits 2 B
    let t := requests B
    (PrimeTable.direct.run 2 t).2 + Joint.limit b (oddWide 2 B) t
        (common n p b L+surcharge n p b L+extra n p b L)
        (conversion b M+each n p b L+site n p b L) ((2+p)*n) ≤
      fixed n M p L + Q*rate n M p Q C := by
  have h := (StoredFast.price_bound PrimeTable.direct 2 n M p Q C hQ).trans
    (Nat.add_le_add_right (StoredFast.directFixed_le _ _ _ _) _)
  have hs := Nat.add_le_add_left (Nat.mul_le_mul_left (3*(2+p)) hQ) (15+11*(Q*C))
  dsimp only
  rw [add_ports]
  refine (Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))).trans_eq ?_
  dsimp only [fixed,rate]
  ring

end DyadicRank.StoredFile
