import MathProofs.DyadicRank.FlatSurveyRun
import MathProofs.DyadicRank.FlatCappedService

/-! A single marked tape supplies both the guard digits and the
compact pool. All other storage assumptions of the signed page
solver remain. On refusal only the payload region stays blank. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred (cursorWidth)
open Cache.Slots.Deferred.Direct
variable {n p : ℕ} {s : List Unit}

def pageSpace (n : ℕ) := cursorWidth (pageWidth n)+pageWidth n

theorem serve_refusal (hs : s.length < pageSpace n + cursorWidth (pageSpace n))
    (u : Heap n) (ops : List Op) (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (bill : ℕ × ℕ) (f : ℕ) :
    let r := serve s f (.put (pageWidth n) (encodePage u) :: ops)
    let d := r.1.2
    r = ((false,blank),f+setup s+reserveFee (cursorWidth (capacity s)) 0 1 (pageWidth n)) ∧
      sendTape d.slots d.bits d.tape 0 σ M w bill r.2 = (none,[]) := by
  have ht : capacity s < pageSpace n :=
    Nat.lt_of_not_ge (mt (capacity_iff s _).mp (Nat.not_le_of_lt hs))
  rw [serve_eq,limited_refused (Packed.vertex_fit (capacity s)) (encodePage u) ops ht]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem serve_profile (hs : pageSpace n + cursorWidth (pageSpace n) ≤ s.length)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hM : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := serve s f cmds
      let d := r.1.2
      let v := sendTape d.slots d.bits d.tape 0 σ M w (fees N p) r.2
      (r.1.1 = true ↔ footprint cmds + cursorWidth (footprint cmds) ≤ s.length) ∧
      ∃ front rest z, ops = front ++ rest ∧ (r.1.1 = true ↔ rest = []) ∧
        let admitted := Op.put (pageWidth n) (encodePage u) :: front
        footprint admitted ≤ capacity s ∧ Beyond (capacity s) admitted rest ∧
        v.1 = some z ∧ v.2.length = footprint admitted ∧ Returned admitted (pageWidth n) d v.2 ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (f+setup s+cappedPrice (cursorWidth (capacity s)) (pageWidth n) admitted rest) +
          sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,hq,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  have hh : positive (.put (pageWidth n) (encodePage u) :: ops) := ⟨hp,ho⟩
  have ht := (capacity_iff s _).mpr hs
  have hl := Packed.vertex_fit (capacity s)
  obtain ⟨front,rest,hsplit,g⟩ := limited_word hl hp (encodePage u) ht ho hi
  obtain ⟨z,hz'⟩ := g.send_protected hu hr h₀ h₁ σ o hn M w hM hw
    (setupFee n (universal n)+setup s)
  refine ⟨b,_,u,he,hq,?_⟩
  dsimp only
  refine ⟨serve_iff s _ hh,?_⟩
  rw [serve_eq]
  exact ⟨front,rest,z,hsplit,g.complete,g.fits,g.beyond,hz'⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
