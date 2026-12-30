import MathProofs.DyadicRank.FlatSend

/-! The probe charge for the intervening operations is returned
separately. The profile charge includes both scans on admission. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
open Slab (Bank)
variable {k m c n p : ℕ} {a : Pool m c} {b : Bank}

theorem Image.profile (h : Image k a b) (hr : a.Room (pageWidth n))
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (hi : Op.drop a.gap ∉ ops) :
    let t := claimHere k m c b N p
    let u := play k m c t.1.2 ops
    let v := sendHere k m c u.1.2 a.gap σ M w (fees N p) t.2
    let q := (claim a N p).1.2
    let s := run q ops
    let extra := a.claimCost n + readCost c a.gap (pageWidth n) + s.retireCost a.gap
    t.1.1 = some (a.gap,fees N p) ∧ t.2 = a.claimCost n ∧ u.2 = probes q ops ∧
      ∃ z, ∃ d : Pool m c, v.1 = some z ∧ Changed k b v.2 d ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          extra + sendFee (outputBits n M p+1) ((2+p)*n) ∧
        d.pos m + pageWidth n = s.pos m ∧ (∀ j, d.read a.gap j = none) ∧
        ∀ j, j ≠ a.gap → ∀ r, d.read j r = s.read j r := by
  obtain ⟨hq,hf,z,d,hz,hy,hl,hc,_,hd,he,ha⟩ :=
    sendCompact_spec h.fits hr σ o N hn M w hm hw ops hi
  obtain ⟨ht,hp,e⟩ := h.claim_eq hr N p
  obtain ⟨_,hu,f⟩ := e.image.play_spec ops
  obtain ⟨hv,g⟩ := f.image.send_eq a.gap σ M w (fees N p) (claim a N p).2
  rw [hz] at hv g
  dsimp only
  rw [hp]
  exact ⟨ht.trans hq,hf,hu,z,d,hv,⟨g.image,(e.frame.trans f.frame).trans g.frame⟩,
    hy,hl,hc,hd,he,ha⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
