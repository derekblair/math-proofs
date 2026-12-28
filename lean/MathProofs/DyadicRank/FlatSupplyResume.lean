import MathProofs.DyadicRank.FlatSupplyHold

/-! Resume on any current layout carrying the original page. Charge
the current field width, payload movements and release rather than
reusing the corresponding costs at the time of admission. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
open Sieve.Pinned.Discovery.Reservation (pay)
variable {k m c n p i : ℕ} {a : Pool m c} {b : Bank} {N : Input n}

set_option maxHeartbeats 800000 in
theorem Suspended.resume_here (f : Suspended a i N p) (h : Image k a b)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (fee : ℕ) :
    let v := sendHere k m c b i σ M w (fees N p) fee
    ∃ z, v.1 = some z ∧ Changed k b v.2 (a.close i) ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
        (fee+2*editLimit m c) + sendFee (outputBits n M p+1) ((2+p)*n) ∧
      (a.close i).pos m + pageWidth n = a.pos m ∧ (∀ j, (a.close i).read i j = none) ∧
      ∀ j, j ≠ i → ∀ v, (a.close i).read j v = a.read j v := by
  let extra := fee + readCost c i (pageWidth n) + a.retireCost i
  let old : InitialBank (WordSieve.bound n M p) := narrow _ 0
  have hl := f.read_le h.fits
  obtain ⟨u,t,hx,hu,ht,h₀,h₁⟩ := f
  obtain ⟨hv,hd,_,hp,hz,ha⟩ := session h.fits hx
  obtain ⟨y,hy,hy'⟩ := ht.balance σ M w old
  obtain ⟨hr,hc⟩ := reservation_bound σ o N hn M w hm hw old hy'
  rw [page_charge hu ht h₀ h₁] at hc
  have hc' : (pay extra y).2 + reservationSaving N p ≤ reservationLimit σ N M p +
      pageFee N p + (fee+2*editLimit m c) := by
    change y.2 + extra + _ ≤ _
    unfold extra
    omega
  obtain ⟨he,hs,hf⟩ := sendProfile_spec o N hn w hm hw (pay extra y) _ _ ⟨hr,hc'⟩
  obtain ⟨hv',g⟩ := h.send_eq i σ M w (fees N p) fee
  simp only [sendCompact,hv,hd] at hv' g
  refine ⟨sendProfile M (pay extra y),hv'.trans ?_,g,he,hs,hf,hp,hz,ha⟩
  change (((resume (decodePage n (encodePage u)) 0 σ M w old (fees N p)).map
    (pay extra)).map (sendProfile M)) = _
  simp only [decodePage_encode hu,hy,Option.map_some]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
