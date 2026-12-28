import MathProofs.DyadicRank.FlatSpoolClose
import MathProofs.DyadicRank.FlatSupplyResume

/-! Charge the actual tape steps of the read and release to
the signed run, replacing the two array charges for these operations. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
open Sieve.Pinned.Discovery.Reservation (pay)
variable {m c n p i : ℕ} {b : Bank} {a : Pool m c} {N : Input n}

def sendTape (m c : ℕ) (s : Strip) (i : ℕ) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (bill : ℕ × ℕ) (fee : ℕ) :=
  let t := checkout m c s i (pageWidth n)
  let y := t.1.1.bind fun x => resume (decodePage n x) 0 σ M w (narrow _ 0) bill
  ((y.map (pay (fee+t.2))).map (sendProfile M),t.1.2)

set_option maxHeartbeats 1000000 in
theorem sendTape_spec (f : Suspended a i N p) (h : Image 0 a b)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (fee : ℕ) :
    let v := sendTape m c b.toList i σ M w (fees N p) fee
    ∃ z, v.1 = some z ∧ Changed 0 b v.2.toArray (a.close i) ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
        (fee+price b.size*(2*editLimit m c)) + sendFee (outputBits n M p+1) ((2+p)*n) ∧
      (∀ j, (a.close i).read i j = none) ∧
      ∀ j, j ≠ i → ∀ r, (a.close i).read j r = a.read j r := by
  let extra := fee + (checkout m c b.toList i (pageWidth n)).2
  let old : InitialBank (WordSieve.bound n M p) := narrow _ 0
  have hl := f.read_le h.fits
  obtain ⟨u,t,hx,hu,ht,h₀,h₁⟩ := f
  obtain ⟨hv,g,hp,hz,ha⟩ := checkout_spec h hx
  have hq : extra ≤ fee + price b.size*(2*editLimit m c) :=
    Nat.add_le_add_left (hp.trans (Nat.mul_le_mul_left _ hl)) _
  obtain ⟨y,hy,hy'⟩ := ht.balance σ M w old
  obtain ⟨hr,hc⟩ := reservation_bound σ o N hn M w hm hw old hy'
  rw [page_charge hu ht h₀ h₁] at hc
  have hc' : (pay extra y).2 + reservationSaving N p ≤ reservationLimit σ N M p +
      pageFee N p + (fee+price b.size*(2*editLimit m c)) := by
    change y.2 + extra + _ ≤ _
    rw [Nat.add_right_comm]
    exact Nat.add_le_add hc hq
  obtain ⟨he,hs,hf⟩ := sendProfile_spec o N hn w hm hw (pay extra y) _ _ ⟨hr,hc'⟩
  refine ⟨sendProfile M (pay extra y),?_,g,he,hs,hf,hz,ha⟩
  simp only [sendTape,hv]
  change (((resume (decodePage n (encodePage u)) 0 σ M w old (fees N p)).map
    (pay extra)).map (sendProfile M)) = _
  simp only [decodePage_encode hu,hy,Option.map_some]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
