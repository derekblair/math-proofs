import MathProofs.DyadicRank.FlatGaugeRun
import MathProofs.DyadicRank.FlatCappedService

/-! The signed reader uses only the metered run. Either shortage
before admission leaves the deck blank. After admission the bill
includes one gauge pass even if a later put fails. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred (cursorWidth)
open Cache.Slots.Deferred.Direct
variable {n p : ℕ} {a s : List Unit}

theorem measured_refusal
    (hs : ¬ (s.length < 2^a.length ∧ cursorWidth (pageWidth n)+pageWidth n ≤ s.length))
    (u : Heap n) (ops : List Op) (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (bill : ℕ × ℕ) (f : ℕ) :
    let r := runMeasured a s f (.put (pageWidth n) (encodePage u) :: ops)
    let d := r.1.2
    r.1 = (false,blank) ∧
      r.2 = f+(measure a s).2 +
        (if s.length < 2^a.length then reserveFee (cursorWidth s.length) 0 1 (pageWidth n) else 0) ∧
      sendTape d.slots d.bits d.tape 0 σ M w bill r.2 = (none,[]) := by
  by_cases ha : s.length < 2^a.length
  · have hb := Nat.lt_of_not_ge (fun h => hs ⟨ha,h⟩)
    rw [runMeasured_ok ha,limited_refused (Packed.vertex_fit s.length) (encodePage u) ops hb,
      measure_ok a s ha,ite_eq_left ha]
    exact ⟨rfl,rfl,rfl⟩
  · rw [runMeasured_full (le_of_not_gt ha),ite_eq_right ha,Nat.add_zero]
    exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem measured_profile (ha : s.length < 2^a.length)
    (hs : cursorWidth (pageWidth n)+pageWidth n ≤ s.length)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hM : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := runMeasured a s f cmds
      let d := r.1.2
      let v := sendTape d.slots d.bits d.tape 0 σ M w (fees N p) r.2
      (r.1.1 = true ↔ footprint cmds ≤ s.length) ∧
      ∃ front rest z, ops = front ++ rest ∧ (r.1.1 = true ↔ rest = []) ∧
        let admitted := Op.put (pageWidth n) (encodePage u) :: front
        footprint admitted ≤ s.length ∧ Beyond s.length admitted rest ∧
        v.1 = some z ∧ v.2.length = footprint admitted ∧ Returned admitted (pageWidth n) d v.2 ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (f+(sweep s).2+cappedPrice (cursorWidth s.length) (pageWidth n) admitted rest) +
          sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,hq,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  have hh : positive (.put (pageWidth n) (encodePage u) :: ops) := ⟨hp,ho⟩
  have hl := Packed.vertex_fit s.length
  obtain ⟨front,rest,hsplit,g⟩ := limited_word hl hp (encodePage u) hs ho hi
  obtain ⟨z,hz'⟩ := g.send_protected hu hr h₀ h₁ σ o hn M w hM hw
    (setupFee n (universal n)+(sweep s).2)
  refine ⟨b,_,u,he,hq,?_⟩
  dsimp only
  rw [runMeasured_ok ha]
  exact ⟨limited_iff hl hh,front,rest,z,hsplit,g.complete,g.fits,g.beyond,hz'⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
