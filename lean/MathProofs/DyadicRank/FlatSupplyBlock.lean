import MathProofs.DyadicRank.GrowthBlock
import MathProofs.DyadicRank.FlatImage

/-! Grow a bit memory by one physical block. Copy all old bits,
including dirty slack, with a bounded retreating address. The fill
of the replacement also supplies every new bit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
abbrev Memory (A : ℕ) := Growth.Block (Word 1) A

variable {A : ℕ} {b u v : Memory A}

structure Ready (b : Memory A) : Prop where
  size : b.data.size = b.cap.val
  stats : Growth.Exact b.meter b.cap.val

structure Extension (b u : Memory A) : Prop where
  space : b.data.size ≤ u.data.size
  old : ∀ i < b.data.size, u.data[i]? = b.data[i]?
  fresh : ∀ i, b.data.size ≤ i → i < u.data.size → u.data[i]? = some (narrow 1 0)

theorem Extension.refl (b : Memory A) : Extension b b :=
  ⟨le_rfl,fun _ _ => rfl,fun _ hl hh => (Nat.not_lt_of_ge hl hh).elim⟩

theorem Extension.trans (h : Extension b u) (g : Extension u v) : Extension b v := by
  refine ⟨h.space.trans g.space,fun i hi => (g.old i (hi.trans_le h.space)).trans
    (h.old i hi),?_⟩
  intro i hl hh
  rcases lt_or_ge i u.data.size with hi | hi
  · exact (g.old i hi).trans (h.fresh i hl hi)
  · exact g.fresh i hi hh

def expand (b : Memory A) : Memory A :=
  let v := Growth.enlarge b.cap
  let dst := fill (narrow 1 0) A 1 v.val
  let u := Growth.relocate b.data b.cap dst.1 b.meter.copies
  ⟨u.1,v,Growth.record b.meter b.cap.val v.val u.2⟩

theorem expand_eq (b : Memory A) : expand b = Growth.replace b (narrow 1 0) := by
  simp only [expand,Growth.replace,fill_eq _ _ _ _ (Growth.enlarge b.cap).isLt]

theorem Ready.expand_spec (h : Ready b) (hf : b.cap.val+1 < 2^A) :
    let u := expand b
    Ready u ∧ Extension b u ∧ u.cap.val = b.cap.val+b.cap.val+1 ∧
      u.meter.requests = b.meter.requests+1 := by
  rw [expand_eq]
  let d := Growth.enlarge b.cap
  let dst := Array.replicate d.val (narrow 1 0)
  have hd : dst.size = d.val := by simp [dst]
  have he : d.val = b.cap.val+b.cap.val+1 := Growth.enlarge_spec b.cap h.stats hf
  obtain ⟨hs,hm,hr⟩ := Growth.relocate_spec b.data b.cap.val b.cap dst b.meter.copies
    rfl h.size.ge (by rw [hd,he]; omega)
  have hu : (Growth.replace b (narrow 1 0)).data.size = d.val := hs.trans hd
  refine ⟨⟨hu,?_⟩,⟨by rw [h.size,hu,he]; omega,?_,?_⟩,he,rfl⟩
  · change Growth.Exact (Growth.record b.meter b.cap.val d.val
      (Growth.relocate b.data b.cap dst b.meter.copies).2) d.val
    rw [hm,he]
    exact h.stats.next
  · intro i hi
    exact (hr i).trans (ite_eq_left (hi.trans_eq h.size))
  · intro i hl hh
    rw [h.size] at hl
    have hi : i < d.val := hh.trans_eq hu
    exact (hr i).trans ((ite_eq_right (not_lt.mpr hl)).trans (by
      simp [dst,Array.getElem?_replicate,hi]))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
