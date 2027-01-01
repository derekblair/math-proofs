import MathProofs.DyadicRank.FlatInPlaceMove
import MathProofs.DyadicRank.ElasticGrow

/-! Only push single zero bits past the end of the supplied bank.
A sufficient dirty bank is reused with no pushes or full-bank wipe. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {b u v : Bank} {m c z y : ℕ} {a : Pool m c}

def extend (z : ℕ) (b : Bank) := Elastic.pad b (z-b.size)

theorem extend_size (z : ℕ) (b : Bank) : (extend z b).size = max b.size z := by
  rw [extend,Elastic.pad_size]
  omega

theorem extend_slice {k : ℕ} (h : Slice k u b) (z : ℕ) : Slice k u (extend z b) := by
  have he := h.space
  refine ⟨by rw [extend_size]; exact he.trans (le_max_left _ _),?_⟩
  intro j hj
  exact (Elastic.pad_old _ (by omega : k+j < b.size)).trans (h.bits j hj)

theorem extend_image (h : Image 0 a b) (z : ℕ) : Image 0 a (extend z b) :=
  ⟨h.fits,extend_slice h.table z,extend_slice h.data z⟩

structure Extent (z : ℕ) (b u : Bank) : Prop where
  size : u.size = max b.size z
  same : ∀ i, z ≤ i → i < b.size → u[i]? = b[i]?

theorem extent_of (e : Window 0 z (extend z b) u) : Extent z b u :=
  ⟨e.size.trans (extend_size _ _),fun i hi hj =>
    (e.same i (Or.inr hi)).trans (Elastic.pad_old _ hj)⟩

theorem Extent.trans (e : Extent y b u) (f : Extent z u v) (h : y ≤ z) : Extent z b v := by
  have hu := e.size
  refine ⟨by rw [f.size,hu,max_assoc,max_eq_right h],?_⟩
  intro i hi hj
  exact (f.same i hi (by omega)).trans (e.same i (h.trans hi) hj)

theorem Extent.fixed (e : Extent z b u) (h : z ≤ b.size) : Window 0 z b u := by
  refine ⟨e.size.trans (max_eq_left h),?_⟩
  intro i hi
  by_cases hj : i < b.size
  · exact e.same i (by omega) hj
  · have hu := e.size
    have hk : ¬ i < u.size := by omega
    rw [Array.getElem?_eq_none (not_lt.mp hk),Array.getElem?_eq_none (not_lt.mp hj)]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
