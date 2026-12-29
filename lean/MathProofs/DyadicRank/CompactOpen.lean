import MathProofs.DyadicRank.CompactSplice

/-! Insert at a vacant slot of sufficient capacity. The suffix is
moved first, then the new payload is written, then its length. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Slab (store_spec)
open Arena (Word)
variable {m c i w : ℕ} {a : Pool m c}

def Pool.place (a : Pool m c) (i : ℕ) (x : Word w) : Pool m c :=
  let t := right (a.pos i) (a.pos i+w) a.data (a.pos m-a.pos i)
  a.replace i w (Slab.store (a.pos i) x t.1)

theorem place_spec (h : a.Fits) (hi : i < m) (hg : a.len i = 0)
    (x : Word w) (hw : 0 < w) (hc : a.pos m+w ≤ c) :
    Splice a (a.place i x) i w ∧ (a.place i x).read i w = some x ∧
      (right (a.pos i) (a.pos i+w) a.data (a.pos m-a.pos i)).2 = 2*a.tailSize i := by
  have hp := pos_mono a hi.le
  let t := right (a.pos i) (a.pos i+w) a.data (a.pos m-a.pos i)
  obtain ⟨mv,hm⟩ := right_spec (a := a.data) (s := a.pos i) (d := a.pos i+w)
    (n := a.pos m-a.pos i) (by omega) (by rw [h.data]; omega)
  have ht : t.1.size = c := mv.frame.size.trans h.data
  obtain ⟨f,r⟩ := store_spec (a := t.1) (k := a.pos i) x (by omega)
  have e : Edit a (a.place i x) i w :=
    replace_spec h hi (by omega) (Slab.store (a.pos i) x t.1)
  refine ⟨⟨e,f.size.trans mv.frame.size,?_,?_⟩,?_,?_⟩
  · intro k v hk
    exact (f.read (Or.inl hk)).trans (mv.frame.read (Or.inl (by omega)))
  · intro u v hu
    rw [Pool.tailSize,hg,add_zero] at hu
    rw [hg,add_zero]
    exact (f.read (Or.inr (Nat.le_add_right _ _))).trans (mv.read v u hu)
  · have hit : i < m ∧ 0 < w ∧ (a.place i x).len i = w := ⟨hi,hw,e.here⟩
    rw [Pool.read,ite_eq_left hit,e.before le_rfl]
    exact congrArg some r
  · rw [Pool.tailSize,hg,add_zero]
    exact hm

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
