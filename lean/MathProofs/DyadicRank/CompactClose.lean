import MathProofs.DyadicRank.CompactSplice

/-! Closing a gap uses the low-to-high loop. Bits at and beyond the
new end of the payload are left alone, including any stale copies. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
variable {m c i : ℕ} {a : Pool m c}

def Pool.close (a : Pool m c) (i : ℕ) : Pool m c :=
  let t := left (a.pos i+a.len i) (a.pos i) a.data (a.tailSize i)
  a.replace i 0 t.1

theorem close_spec (h : a.Fits) (hi : i < m) :
    Splice a (a.close i) i 0 ∧ (a.close i).pos m + a.len i = a.pos m ∧
      (left (a.pos i+a.len i) (a.pos i) a.data (a.tailSize i)).2 = 2*a.tailSize i := by
  have hp := pos_sep a hi
  have hc := h.bound
  obtain ⟨mv,hm⟩ := left_spec (a := a.data) (s := a.pos i+a.len i) (d := a.pos i)
    (n := a.tailSize i) (Nat.le_add_right _ _) (by rw [h.data]; unfold Pool.tailSize; omega)
  have e : Edit a (a.close i) i 0 := replace_spec h hi (Nat.zero_le _) _
  exact ⟨⟨e,mv.frame.size,fun _ _ hk => mv.frame.read (Or.inl hk),
    fun u v hu => mv.read v u hu⟩,e.after hi,hm⟩

theorem close_fits (h : a.Fits) (hi : i < m) : (a.close i).Fits :=
  (close_spec h hi).1.fits h hi (h.bound.trans (Nat.le_add_right _ _))

theorem close_empty (h : a.Fits) (hi : i < m) (v : ℕ) : (a.close i).read i v = none := by
  have hz := (close_spec h hi).1.edit.here
  rw [Pool.read,hz,ite_eq_right (by omega : ¬ (i < m ∧ 0 < v ∧ 0 = v))]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
