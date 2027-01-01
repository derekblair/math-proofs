import MathProofs.DyadicRank.StoredFastRank
import MathProofs.DyadicRank.PanelBound

/-! Use the marking sieve and division by each candidate on a
two-bit exclusion integer. All prime-search parameters now depend
only on the answer radius. -/
noncomputable section
namespace DyadicRank.StoredFast
open Radix
open StoredRam (address width setup)
open StoredBatch.Packed (perRecord lastAccess space)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open MomentLocal (quota)
open WordSieve (bound)
variable {n M r p : ℕ} {N : Fin n → List (Fin n)}

def directFixed (n M p L : ℕ) :=
  let B := bound n M p
  let b := oddBits 2 B
  let k := oddWide 2 B
  let t := requests B
  (t+2)*Bits.oddSearchRate t + t*setup b (address n p L) (width L) +
    t*Joint.commonFee b k + PrimeTape.Shift.units b 0 t + k + t*(2*k) +
    t*(perRecord n p b L + lastAccess n p b L)

theorem directFixed_le (n M p L : ℕ) :
    oddFixed PrimeTable.direct 2 n M p L ≤ directFixed n M p L := by
  let t := requests (bound n M p)
  have h : (PrimeTable.direct.run 2 t).2 ≤ (t+2)*Bits.oddSearchRate t :=
    (PrimeTable.find_spec 2 t).2.trans (Bits.oddSearch_le t)
  dsimp only [oddFixed,StoredBatch.fixed,directFixed]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h _) _) _) _) _) _

theorem direct (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (d : Bank) (hd : space n p (oddBits 2 (bound n M p)) (oddLength o N M r p) ≤ d.size)
    (old : OddBank 2 (bound n M p)) :
    let Q := quota n (Arena.entries N) r p
    let C := coefficient (depth o) p (oddBits 2 (bound n M p))
    let y := profile PrimeTable.direct N M (Q*C) w d old
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 ≤ directFixed n M p (Q*C) + Q*oddRate 2 n M p Q C := by
  obtain ⟨he,hc⟩ := ranked PrimeTable.direct o hn w hm hw hr hp ha d hd old
  exact ⟨he,hc.trans (Nat.add_le_add_right (directFixed_le _ _ _ _) _)⟩

end DyadicRank.StoredFast
