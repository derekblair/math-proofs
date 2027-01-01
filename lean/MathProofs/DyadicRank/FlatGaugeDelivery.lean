import MathProofs.DyadicRank.FlatGaugeWindow
import MathProofs.DyadicRank.FlatCappedService

/-! Even a failed attempt to measure the full tape can supply
the signed answer. The dimensions in the receipt are those of
the admitted commands on the addressable prefix. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred (cursorWidth)
open Cache.Slots.Deferred.Direct
variable {n p : ℕ} {a s : List Unit}

theorem prefix_refusal (hs : usable a s < cursorWidth (pageWidth n)+pageWidth n)
    (u : Heap n) (ops : List Op) (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (bill : ℕ × ℕ) (f : ℕ) :
    let r := runPrefix a s f (.put (pageWidth n) (encodePage u) :: ops)
    let d := r.1.2
    r = ((false,blank),f+(scout a s []).2+reserveFee (cursorWidth (usable a s)) 0 1 (pageWidth n)) ∧
      sendTape d.slots d.bits d.tape 0 σ M w bill r.2 = (none,[]) := by
  rw [runPrefix_eq,limited_refused (Packed.vertex_fit (usable a s)) (encodePage u) ops hs]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem prefix_profile (hs : cursorWidth (pageWidth n)+pageWidth n ≤ usable a s)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hM : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := runPrefix a s f cmds
      let d := r.1.2
      let v := sendTape d.slots d.bits d.tape 0 σ M w (fees N p) r.2
      (r.1.1 = true ↔ footprint cmds ≤ s.length ∧ cursorWidth (footprint cmds) ≤ a.length) ∧
      ∃ front rest z, ops = front ++ rest ∧ (r.1.1 = true ↔ rest = []) ∧
        let admitted := Op.put (pageWidth n) (encodePage u) :: front
        footprint admitted ≤ usable a s ∧ Beyond (usable a s) admitted rest ∧
        v.1 = some z ∧ v.2.length = footprint admitted ∧ Returned admitted (pageWidth n) d v.2 ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (f+(scout a s []).2+cappedPrice (cursorWidth (usable a s)) (pageWidth n) admitted rest) +
          sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,hq,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  have hh : positive (.put (pageWidth n) (encodePage u) :: ops) := ⟨hp,ho⟩
  have hl := Packed.vertex_fit (usable a s)
  obtain ⟨front,rest,hsplit,g⟩ := limited_word hl hp (encodePage u) hs ho hi
  obtain ⟨z,hz'⟩ := g.send_protected hu hr h₀ h₁ σ o hn M w hM hw
    (setupFee n (universal n)+(scout a s []).2)
  refine ⟨b,_,u,he,hq,?_⟩
  dsimp only
  refine ⟨runPrefix_iff a s _ hh,?_⟩
  rw [runPrefix_eq]
  exact ⟨front,rest,z,hsplit,g.complete,g.fits,g.beyond,hz'⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
