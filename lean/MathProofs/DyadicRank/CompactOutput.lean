import MathProofs.DyadicRank.CompactClaim
import MathProofs.DyadicRank.PageOutput

/-! Send a signed profile after arbitrary intervening edits. The
release pays for moving the current suffix, whose length can differ
from the suffix moved on admission. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap
open Sieve.Pinned.Discovery.Bitmap.Compaction (Pool)
open Sieve.Pinned.Discovery.Reservation (pay)
variable {n m c p : ℕ} {a : Pool m c}

def sendCompact (b : Pool m c) (i : ℕ) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (bill : ℕ × ℕ) (fee : ℕ) :=
  let v := b.reader i (pageWidth n)
  let d := b.retire i
  let y := v.1.bind fun x => resume (decodePage n x) 0 σ M w (Arena.narrow _ 0) bill
  ((y.map (pay (fee+v.2+d.2))).map (sendProfile M),d.1.2)

theorem sendCompact_spec (h : a.Fits) (hr : a.Room (pageWidth n))
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Compaction.Op) (hi : Compaction.Op.drop a.gap ∉ ops) :
    let q := Compaction.claim a N p
    let b := Compaction.run q.1.2 ops
    let extra := a.claimCost n + Compaction.readCost c a.gap (pageWidth n) + b.retireCost a.gap
    q.1.1 = some (a.gap,fees N p) ∧ q.2 = a.claimCost n ∧
      ∃ z d, sendCompact b a.gap σ M w (fees N p) q.2 = (some z,d) ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          extra + sendFee (outputBits n M p+1) ((2+p)*n) ∧
        d.Fits ∧ d.pos m + pageWidth n = b.pos m ∧ (∀ v, d.read a.gap v = none) ∧
        ∀ j, j ≠ a.gap → ∀ v, d.read j v = b.read j v := by
  let q := Compaction.claim a N p
  let b := Compaction.run q.1.2 ops
  let extra := a.claimCost n + Compaction.readCost c a.gap (pageWidth n) + b.retireCost a.gap
  let old : InitialBank (WordSieve.bound n M p) := Arena.narrow _ 0
  obtain ⟨hq,hc,hf,_,_,u,t,he,hu,ht,hl,hd⟩ := Compaction.claim_spec h hr N p
  obtain ⟨hb,hx⟩ := Compaction.held hf he ops hi
  obtain ⟨hv,hd',hs,hp,hz,ha⟩ := Compaction.session hb hx
  obtain ⟨y,hy,hy'⟩ := ht.balance σ M w old
  obtain ⟨hr',hu'⟩ := reservation_bound σ o N hn M w hm hw old hy'
  rw [page_charge hu ht hl hd] at hu'
  have hc' : (pay extra y).2 + reservationSaving N p ≤
      reservationLimit σ N M p + pageFee N p + extra := by
    change y.2 + extra + _ ≤ _
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right hu' _
  obtain ⟨hv',hs',hf'⟩ := sendProfile_spec o N hn w hm hw (pay extra y) _ _ ⟨hr',hc'⟩
  refine ⟨hq,hc,sendProfile M (pay extra y),b.close a.gap,?_,hv',hs',hf',hs,hp,hz,ha⟩
  change sendCompact b a.gap σ M w (fees N p) q.2 = _
  change q.2 = a.claimCost n at hc
  change b.reader a.gap (pageWidth n) = _ at hv
  change b.retire a.gap = _ at hd'
  simp only [sendCompact,hc,hv,hd']
  change (((resume (decodePage n (encodePage u)) 0 σ M w old (fees N p)).map
    (pay extra)).map (sendProfile M),b.close a.gap) = _
  simp only [decodePage_encode hu,hy,Option.map_some]

end DyadicRank.Cache.Slots.Deferred.Direct
