import MathProofs.DyadicRank.FlatInPlaceFirst
import MathProofs.DyadicRank.FlatSupplyResume

/-! Resume a signed graph calculation on the very same port.
Only the shortfall beyond the initial bank is charged as pushes.
The close preserves the other words and the old unused suffix. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
variable {n p : ℕ}

set_option maxHeartbeats 1200000 in
theorem inplace_profile (mem : Bank) (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hM : 1 ≤ M) (hw : ∀ j, small M (w j)) (ops : List Op)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ b f u, provision n (universal n) = some (b,f) ∧
      acquire b 0 N p = (some (fees N p),u) ∧
      let cmds := Op.put (pageWidth n) (encodePage u) :: ops
      let r := drive (beginAt mem) cmds
      let v := sendHere 0 r.1.slots r.1.bits r.1.data 0 σ M w (fees N p) (f+(r.2.1+r.2.2))
      ∃ z, ∃ q : Pool r.1.slots r.1.bits, v.1 = some z ∧ Image 0 q v.2 ∧
        Extent (footprint cmds) mem v.2 ∧ (∀ j, q.read 0 j = none) ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          (setupFee n (universal n)+limit mem cmds) + sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,ha,hu,hr,h₀,h₁⟩ := page_acquire hb hz N p
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  let cmds := Op.put (pageWidth n) (encodePage u) :: ops
  let r := drive (beginAt mem) cmds
  have hh : positive cmds := ⟨hp,ho⟩
  obtain ⟨a,g,_,hx⟩ := first_word mem hp (encodePage u) ho hi
  have f : Suspended a 0 N p := ⟨u,t,hx,hu,hr,h₀,h₁⟩
  obtain ⟨z,hy,e,hd,hs,hc,_,hj,_⟩ :=
    f.resume_here g σ o hn M w hM hw (setupFee n (universal n)+(r.2.1+r.2.2))
  obtain ⟨_,hm,hw',k,_⟩ := history mem hh
  have ht : stop 0 r.1.slots r.1.bits = footprint cmds := by
    exact congrArg₂ (stop 0) hm hw'
  have hl := history_charge mem hh
  refine ⟨b,_,u,he,ha,z,a.close 0,hy,e.image,?_,hj,hd,hs,hc.trans ?_⟩
  · refine ⟨e.frame.size.trans k.size,?_⟩
    intro i h hi'
    exact (e.frame.same i (Or.inr (ht.trans_le h))).trans (k.same i h hi')
  · exact Nat.add_le_add_right (Nat.add_le_add_left
      ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left hl _)) _) _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
