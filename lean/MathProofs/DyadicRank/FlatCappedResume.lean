import MathProofs.DyadicRank.FlatCappedRead
import MathProofs.DyadicRank.FlatSpoolResume

/-! A failed intervening put ends the command stream. It does not
prevent the signed reader from using its protected page. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (narrow)
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
open Sieve.Pinned.Discovery.Reservation (pay)
variable {n p A B : ℕ} {N : Input n} {u : Heap n} {t : Ticket n}
variable {front rest : List Op} {r : (Bool × Deck) × ℕ}

def Returned (front : List Op) (w : ℕ) (d : Deck) (out : Strip) : Prop :=
  ∃ q : Pool d.slots d.bits, Matches q (front.foldl Demand.next start) ∧
    Image 0 q d.tape.toArray ∧ Changed 0 d.tape.toArray out.toArray (q.close 0) ∧
    (q.close 0).pos d.slots+w = q.pos d.slots ∧
    (∀ j, (q.close 0).read 0 j = none) ∧
    ∀ j, j ≠ 0 → ∀ v, (q.close 0).read j v = q.read j v

set_option maxHeartbeats 1200000 in
theorem Receipt.send_protected (f : Receipt A B front rest r (encodePage u))
    (hu : PageReady u) (ht : Resident u 0 t N p) (h₀ : t.h0.val = 0) (h₁ : t.d0.val = 0)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (fee : ℕ) :
    let d := r.1.2
    let v := sendTape d.slots d.bits d.tape 0 σ M w (fees N p) (fee+r.2)
    ∃ z, v.1 = some z ∧ v.2.length = footprint front ∧
      Returned front (pageWidth n) d v.2 ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
        (fee+cappedPrice A (pageWidth n) front rest) + sendFee (outputBits n M p+1) ((2+p)*n) := by
  let d := r.1.2
  let extra := fee + r.2 + (checkout d.slots d.bits d.tape 0 (pageWidth n)).2
  let old : InitialBank (WordSieve.bound n M p) := narrow _ 0
  obtain ⟨hv,hl,hp,hg⟩ := f.release_first
  have hq : extra ≤ fee + cappedPrice A (pageWidth n) front rest :=
    (Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left hp _)
  obtain ⟨y,hy,hy'⟩ := ht.balance σ M w old
  obtain ⟨hr,hc⟩ := reservation_bound σ o N hn M w hm hw old hy'
  rw [page_charge hu ht h₀ h₁] at hc
  have hc' : (pay extra y).2 + reservationSaving N p ≤ reservationLimit σ N M p +
      pageFee N p + (fee+cappedPrice A (pageWidth n) front rest) := by
    change y.2 + extra + _ ≤ _
    rw [Nat.add_right_comm]
    exact Nat.add_le_add hc hq
  obtain ⟨he,hs,hf⟩ := sendProfile_spec o N hn w hm hw (pay extra y) _ _ ⟨hr,hc'⟩
  refine ⟨sendProfile M (pay extra y),?_,hl,hg,he,hs,hf⟩
  simp only [sendTape,hv]
  change (((resume (decodePage n (encodePage u)) 0 σ M w old (fees N p)).map
    (pay extra)).map (sendProfile M)) = _
  simp only [decodePage_encode hu,hy,Option.map_some]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
