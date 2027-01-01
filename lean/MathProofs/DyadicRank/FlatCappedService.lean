import MathProofs.DyadicRank.FlatCappedResume

/-! Two different tests govern service. The initial page determines
whether there is an answer. The full history determines the flag. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred (cursorWidth)
open Cache.Slots.Deferred.Direct
variable {n p A B : ℕ}

theorem page_refused (ha : B+1 = 2^A) (hs : B < cursorWidth (pageWidth n)+pageWidth n)
    (u : Heap n) (ops : List Op) (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (bill : ℕ × ℕ) (fee : ℕ) :
    let r := finiteRun A blank (.put (pageWidth n) (encodePage u) :: ops)
    let d := r.1.2
    r = ((false,blank),reserveFee A 0 1 (pageWidth n)) ∧
      sendTape d.slots d.bits d.tape 0 σ M w bill (fee+r.2) = (none,[]) := by
  rw [first_refused ha (encodePage u) ops hs]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem capped_profile (ha : B+1 = 2^A) (hs : cursorWidth (pageWidth n)+pageWidth n ≤ B)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hM : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := finiteRun A blank cmds
      let d := r.1.2
      let v := sendTape d.slots d.bits d.tape 0 σ M w (fees N p) (f+r.2)
      (r.1.1 = true ↔ footprint cmds ≤ B) ∧
      ∃ front rest z, ops = front ++ rest ∧ (r.1.1 = true ↔ rest = []) ∧
        let admitted := Op.put (pageWidth n) (encodePage u) :: front
        footprint admitted ≤ B ∧ Beyond B admitted rest ∧
        v.1 = some z ∧ v.2.length = footprint admitted ∧ Returned admitted (pageWidth n) d v.2 ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (f+cappedPrice A (pageWidth n) admitted rest) + sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,hq,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  have hh : positive (.put (pageWidth n) (encodePage u) :: ops) := ⟨hp,ho⟩
  obtain ⟨front,rest,hsplit,g⟩ := capped_word ha hp (encodePage u) hs ho hi
  obtain ⟨z,hz'⟩ := g.send_protected hu hr h₀ h₁ σ o hn M w hM hw (setupFee n (universal n))
  exact ⟨b,_,u,he,hq,run_fits hh ha,front,rest,z,hsplit,g.complete,g.fits,g.beyond,hz'⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
