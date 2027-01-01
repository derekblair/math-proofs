import MathProofs.DyadicRank.FlatSpoolRun
import MathProofs.DyadicRank.FlatSpoolResume
import MathProofs.DyadicRank.FlatInPlaceFirst

/-! Start the compact pool on a completely blank tape. Protect
handle zero during the intervening history. The temporary graph page
and the solver still use their own storage models. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
variable {n p : ℕ}

def serviceLimit (ops : List Op) :=
  tapeLimit ops + price (footprint ops)*(2*editLimit (need start ops).1 (need start ops).2)

set_option maxHeartbeats 1400000 in
theorem tape_profile (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hM : 1 ≤ M) (hw : ∀ j, small M (w j)) (ops : List Op)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := runTape cmds
      let v := sendTape r.1.slots r.1.bits r.1.tape 0 σ M w (fees N p) (f+r.2)
      ∃ z, ∃ q : Pool r.1.slots r.1.bits, v.1 = some z ∧ Image 0 q v.2.toArray ∧
        v.2.length = footprint cmds ∧ (∀ j, q.read 0 j = none) ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (setupFee n (universal n)+serviceLimit cmds) + sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,ha,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  let cmds := Op.put (pageWidth n) (encodePage u) :: ops
  have hh : positive cmds := ⟨hp,ho⟩
  obtain ⟨hview,_,ht⟩ := runTape_spec hh
  obtain ⟨a,g,_,hx⟩ := first_word #[] hp (encodePage u) ho hi
  have f : Suspended a 0 N p := ⟨u,t,hx,hu,hr,h₀,h₁⟩
  obtain ⟨z,hy,e,hd,hs,hc,hj,_⟩ :=
    sendTape_spec f g σ o hn M w hM hw (setupFee n (universal n)+(runTape cmds).2)
  obtain ⟨_,hm,hw',_⟩ := history #[] hh
  have hl := (from_zero hh).1
  refine ⟨b,_,u,he,ha,?_⟩
  dsimp only
  rw [hview]
  refine ⟨z,a.close 0,hy,e.image,?_,hj,hd,hs,hc.trans ?_⟩
  · exact e.frame.size.trans hl
  · rw [hl,hm,hw',Nat.add_assoc (setupFee n (universal n)) _ _,serviceLimit]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_right ht _) _) _) _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
