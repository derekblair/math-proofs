import MathProofs.DyadicRank.FlatSupplyLease
import MathProofs.DyadicRank.FlatTrace
import MathProofs.DyadicRank.FlatReserveWalk
import MathProofs.DyadicRank.FlatReserveNest

/-! Keep a lower image across a successful upper allocation and a
whole history in the upper pool, even when the lower bank moves. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A k m c s d y : ℕ} {a : Pool m c} {b : Memory A}

theorem nested_play (hb : Sized b y) (h : Image k a b.data)
    (hz : stop (stop k m c) s d < 2^A) (ops : List Op) :
    let l := stop k m c
    let z := stop l s d
    let r := lease b l s d
    let v := play l s d r.1.2.data ops
    Sized {r.1.2 with data := v.1.2} (max y z) ∧ Image k a v.1.2 ∧
      Image l (run (boot s d).1 ops) v.1.2 ∧
      (v.1.1 = true ↔ accepts (boot s d).1 ops) ∧ v.2 = probes (boot s d).1 ops := by
  obtain ⟨_,hu,g,_,_,hp⟩ := hb.lease_spec hz
  obtain ⟨ha,hv,e⟩ := g.play_spec ops
  have hs : stop k m c ≤ stop (stop k m c) s d :=
    (Nat.le_add_right _ (s*cursorWidth d)).trans (Nat.le_add_right _ d)
  have hl := hs.trans g.space
  have keep {i : ℕ} {v : Bank} (hi : Slice i v b.data) (he : i+v.size ≤ stop k m c) :
      Slice i v (lease b (stop k m c) s d).1.2.data := by
    refine ⟨he.trans hl,?_⟩
    intro j hj
    have ht := (Nat.add_lt_add_left hj i).trans_le he
    exact (hp _ ht (ht.trans_le h.space)).trans (hi.bits j hj)
  have g' : Image k a (lease b (stop k m c) s d).1.2.data := by
    refine ⟨h.fits,keep h.table ?_,keep h.data ?_⟩
    · rw [h.fits.table]
      exact Nat.le_add_right _ _
    · rw [h.fits.data]
      exact le_rfl
  exact ⟨hu.update _ e.frame.size,g'.keep e.frame (Or.inl le_rfl),e.image,ha,hv⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
