import MathProofs.DyadicRank.FlatOnlineFirst
import MathProofs.DyadicRank.FlatSupplyResume

/-! An online signed call from empty storage. The caller supplies
neither capacities nor a cursor width. The bound includes each move,
the first page setup and the dense output fee of the signed solver. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
variable {n p : ℕ}

set_option maxHeartbeats 1000000 in
theorem online_profile (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hM : 1 ≤ M) (hw : ∀ j, small M (w j)) (ops : List Op)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := drive initialState cmds
      let v := sendHere 0 r.1.slots r.1.bits r.1.data 0 σ M w (fees N p) (f+r.2.1)
      ∃ z, ∃ q : Pool r.1.slots r.1.bits, v.1 = some z ∧ Image 0 q v.2 ∧
        (∀ j, q.read 0 j = none) ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (setupFee n (universal n)+historyLimit cmds) + sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,ha,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  let cmds := Op.put (pageWidth n) (encodePage u) :: ops
  let r := drive initialState cmds
  obtain ⟨a,g,hx⟩ := first_word hp (encodePage u) ops ho hi
  have f : Suspended a 0 N p := ⟨u,t,hx,hu,hr,h₀,h₁⟩
  obtain ⟨z,hy,e,hd,hs,hc,_,hj,_⟩ :=
    f.resume_here g.image σ o hn M w hM hw (setupFee n (universal n)+r.2.1)
  have hl := history_charge cmds ⟨hp,ho⟩
  refine ⟨b,_,u,he,ha,z,a.close 0,hy,e.image,hj,hd,hs,hc.trans ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left
    ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left hl _)) _) _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
