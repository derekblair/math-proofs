import MathProofs.DyadicRank.FlatBiasReceipt
import MathProofs.DyadicRank.FlatCappedService

/-! Provision for a caller-specified number of usable cells, using
the shortest port representing that capacity. Both admission tests
still apply even when B is far below the largest code. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred (cursorWidth)
open Cache.Slots.Deferred.Direct
variable {n p B : ℕ}

def provisioned (B : ℕ) := limited (cursorWidth B) B

theorem provisioned_refusal (hs : B < cursorWidth (pageWidth n)+pageWidth n)
    (u : Heap n) (ops : List Op) (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (bill : ℕ × ℕ) (fee : ℕ) :
    let r := provisioned B (.put (pageWidth n) (encodePage u) :: ops)
    let d := r.1.2
    r = ((false,blank),reserveFee (cursorWidth B) 0 1 (pageWidth n)) ∧
      sendTape d.slots d.bits d.tape 0 σ M w bill (fee+r.2) = (none,[]) := by
  rw [provisioned,limited_refused (Packed.vertex_fit B) (encodePage u) ops hs]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem provisioned_profile (hs : cursorWidth (pageWidth n)+pageWidth n ≤ B)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hM : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := provisioned B cmds
      let d := r.1.2
      let v := sendTape d.slots d.bits d.tape 0 σ M w (fees N p) (f+r.2)
      (r.1.1 = true ↔ footprint cmds ≤ B) ∧
      ∃ front rest z, ops = front ++ rest ∧ (r.1.1 = true ↔ rest = []) ∧
        let admitted := Op.put (pageWidth n) (encodePage u) :: front
        footprint admitted ≤ B ∧ Beyond B admitted rest ∧
        v.1 = some z ∧ v.2.length = footprint admitted ∧ Returned admitted (pageWidth n) d v.2 ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (f+cappedPrice (cursorWidth B) (pageWidth n) admitted rest) +
          sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,hq,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  have hh : positive (.put (pageWidth n) (encodePage u) :: ops) := ⟨hp,ho⟩
  have ha := Packed.vertex_fit B
  obtain ⟨front,rest,hsplit,g⟩ := limited_word ha hp (encodePage u) hs ho hi
  obtain ⟨z,hz'⟩ := g.send_protected hu hr h₀ h₁ σ o hn M w hM hw (setupFee n (universal n))
  exact ⟨b,_,u,he,hq,limited_iff ha hh,front,rest,z,hsplit,g.complete,g.fits,g.beyond,hz'⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
