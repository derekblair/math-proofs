import MathProofs.DyadicRank.FlatOnlineHistory

/-! Read one old length before widening it over its own source.
A newly admitted handle needs only the write. Widths are in bits. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {b : Bank} {i m u v : ℕ}

def lengthAt (m u : ℕ) (b : Bank) (i : ℕ) :=
  if i < m then (Slab.load u (i*u) b).val else 0

def rewriteCell (m u v : ℕ) (b : Bank) (i : ℕ) :=
  let x := if i < m then Slab.fetch u (i*u) b else (narrow u 0,0)
  let t := Slab.put v (i*v) (narrow v x.1.val) b
  (t.1,x.2+t.2)

theorem cell_spec (hu : u ≤ v) (hs : i*v+v ≤ b.size) (m : ℕ) :
    let t := rewriteCell m u v b i
    Window (i*v) (i*v+v) b t.1 ∧
      (Slab.load v (i*v) t.1).val = lengthAt m u b i ∧ t.2 = (if i < m then u else 0)+v := by
  let x := if i < m then Slab.fetch u (i*u) b else (narrow u 0,0)
  have hx : x.1.val < 2^v := x.1.isLt.trans_le (Nat.pow_le_pow_right (by decide) hu)
  obtain ⟨e,r⟩ := Slab.store_spec (narrow v x.1.val) hs
  have he : x.1.val = lengthAt m u b i := by
    by_cases hi : i < m
    · simp only [x,lengthAt,ite_eq_left hi,Slab.load]
    · simp only [x,lengthAt,ite_eq_right hi,narrow_ok u 0 (by positivity)]
  have hp : x.2 = if i < m then u else 0 := by
    by_cases hi : i < m
    · simp only [x,ite_eq_left hi,Slab.fetch_probes]
    · simp only [x,ite_eq_right hi]
  refine ⟨e,?_,?_⟩
  · change (Slab.load v (i*v) (Slab.store (i*v) (narrow v x.1.val) b)).val = _
    rw [r,narrow_ok _ _ hx,he]
  · change x.2+(Slab.put v (i*v) (narrow v x.1.val) b).2 = _
    rw [hp,Slab.put_probes]

theorem lengthAt_keep {l r : ℕ} {a : Bank} (e : Window l r a b)
    (h : i*u+u ≤ l) (m : ℕ) : lengthAt m u b i = lengthAt m u a i := by
  unfold lengthAt
  rw [e.read (Or.inl h)]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
