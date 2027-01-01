import MathProofs.DyadicRank.CompactEdit

/-! One rule for both making room and closing a gap. Higher slots
retain their handle even when every one of their bits has moved. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
variable {m c i j w : ℕ} {a b : Pool m c}

def Pool.tailSize (a : Pool m c) (i : ℕ) := a.pos m - (a.pos i + a.len i)

structure Splice (a b : Pool m c) (i w : ℕ) : Prop where
  edit : Edit a b i w
  size : b.data.size = a.data.size
  low : ∀ k v, k+v ≤ a.pos i → Slab.load v k b.data = Slab.load v k a.data
  high : ∀ u v, u+v ≤ a.tailSize i →
    Slab.load v (a.pos i+w+u) b.data = Slab.load v (a.pos i+a.len i+u) a.data

theorem Splice.fits (e : Splice a b i w) (h : a.Fits) (hi : i < m)
    (hc : a.pos m+w ≤ c+a.len i) : b.Fits := by
  have hp := e.edit.after hi
  exact ⟨e.edit.size.trans h.table,e.size.trans h.data,by omega⟩

theorem Splice.read (e : Splice a b i w) (hj : j ≠ i) (v : ℕ) :
    b.read j v = a.read j v := by
  rw [Pool.read,Pool.read,e.edit.away j hj]
  by_cases hv : j < m ∧ 0 < v ∧ a.len j = v
  · rw [ite_eq_left hv,ite_eq_left hv]
    apply congrArg some
    have hl := hv.2.2
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [e.edit.before hlt.le]
      have hs := pos_sep a hlt
      exact e.low _ _ (by omega)
    · let u := a.pos j - (a.pos i+a.len i)
      have hs := pos_sep a hgt
      have ht := pos_sep a hv.1
      have he := e.edit.after hgt
      have h₁ : a.pos i+w+u = b.pos j := by unfold u; omega
      have h₂ : a.pos i+a.len i+u = a.pos j := by unfold u; omega
      have hz := e.high u v (by unfold u Pool.tailSize; omega)
      rw [h₁,h₂] at hz
      exact hz
  · rw [ite_eq_right hv,ite_eq_right hv]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
