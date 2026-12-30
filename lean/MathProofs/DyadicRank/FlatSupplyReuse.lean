import MathProofs.DyadicRank.FlatSupplyOpen
import MathProofs.DyadicRank.FlatErase

/-! On reuse, wipe the intersection of the allocation with the old
block. New cells have already been filled. Computing the intersection
is separate from the returned erase charges. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A k z t : ℕ} {b u : Memory A} {a v : Bank}

theorem blank_slice {l n : ℕ} (hl : k ≤ l) (hn : l+n ≤ z) (hs : z ≤ v.size)
    (hz : ∀ i, k ≤ i → i < z → v[i]? = some (narrow 1 0)) :
    Slice l (Slab.blank n).1 v := by
  rw [Slab.blank_eq]
  refine ⟨by simpa only [Array.size_replicate] using hn.trans hs,?_⟩
  intro j hj
  rw [Array.size_replicate] at hj
  simp [hz (l+j) (by omega) (by omega),hj]

theorem Extension.slice (g : Extension b u) (h : Slice k a b.data) : Slice k a u.data :=
  ⟨h.space.trans g.space,fun i hi =>
    (g.old (k+i) ((Nat.add_lt_add_left hi k).trans_le h.space)).trans (h.bits i hi)⟩

def dirty (k z old : ℕ) := min z old - k

theorem Reached.clean (r : Reached b z u t) (h : Ready b) (hk : k ≤ z) (hz : z < 2^A) :
    let n := dirty k z b.cap.val
    let v := erase A k u.data n
    Window k z u.data v.1.1 ∧ v.2 = (n,n*A) ∧
      ∀ i, k ≤ i → i < z → v.1.1[i]? = some (narrow 1 0) := by
  let n := dirty k z b.cap.val
  have he : k+n ≤ z := by unfold n dirty; omega
  have hs := r.fits.trans_eq r.ready.size.symm
  obtain ⟨e,hp,hw⟩ := clear_spec (he.trans hs)
  dsimp only
  rw [erase_eq u.data (he.trans_lt hz)]
  dsimp only
  rw [hp]
  refine ⟨e.widen le_rfl he,rfl,?_⟩
  intro i hi hj
  by_cases ho : i < k+n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact hw j (by omega)
  · rw [e.same i (by omega)]
    exact r.ext.fresh i (by rw [h.size]; unfold n dirty at ho; omega) (hj.trans_le hs)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
