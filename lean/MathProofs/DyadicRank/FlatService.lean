import MathProofs.DyadicRank.FlatFresh

/-! Complete charge from a dirty bank to dense signed output.
The bound includes failed intervening edits. Setup adder columns
are returned separately from the profile and physical probe fees. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred (cursorWidth)
open Cache.Slots.Deferred.Direct
open Slab (Bank Window)
variable {A k m c n p : ℕ} {b : Bank}

set_option maxHeartbeats 800000 in
theorem fresh_profile (hb : b.size+1 = 2^A) (hs : stop k m c < 2^A)
    (hm : 0 < m) (hc : pageWidth n ≤ c)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hM : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (hi : Op.drop 0 ∉ ops) :
    let r := prepare A k m c b
    let t := claimHere k m c r.1.2 N p
    let u := play k m c t.1.2 ops
    let v := sendHere k m c u.1.2 0 σ M w (fees N p) t.2
    let span := m*cursorWidth c+c
    r.2 = (span,reserveFee A k m c+span*A) ∧ t.1.1 = some (0,fees N p) ∧
      ∃ z, ∃ d : Pool m c, v.1 = some z ∧ Changed k b v.2 d ∧ (∀ j, d.read 0 j = none) ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p + u.2 + r.2.1 ≤
          reservationLimit σ N M p + pageFee N p + setupFee n (universal n) +
          (ops.length+3)*editLimit m c + sendFee (outputBits n M p+1) ((2+p)*n) + span := by
  obtain ⟨_,h,f,hp⟩ := init_spec hb hs
  obtain ⟨hg,hr⟩ := first_page hm hc
  have hi' : Op.drop (boot m c).1.gap ∉ ops := by rw [hg]; exact hi
  have hl := history_le h.fits hr N p ops hi'
  obtain ⟨ht,_,hu,z,d,hz,e,hy,he,hv,_,hd,_⟩ := h.profile hr σ o N hn M w hM hw ops hi'
  rw [hg] at ht hz e hd
  simp only [prepare_eq,hp]
  refine ⟨trivial,ht,z,d,hz,⟨e.image,f.trans e.frame⟩,hd,hy,he,?_⟩
  rw [hu]
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
