import MathProofs.DyadicRank.FlatRelocate
import MathProofs.DyadicRank.FlatBill

/-! Retry a positive request after copying the pool. If all handles
were occupied, the first additional handle has index m. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Arena (Word)
open Slab (Bank)
variable {k m c l s d w : ℕ} {a : Pool m c} {b u : Bank}

def retry (k m c l s d : ℕ) (b u : Bank) (x : Word w) :=
  let t := relocate k m c l s d b u
  let z := insert l s d t.1 x
  (z.1,t.2+z.2)

theorem Image.retry_spec (h : Image k a b) (g : Image l (boot s d).1 u)
    (hm : m ≤ s) (hg : a.gap < s) (hd : a.pos m+w ≤ d) (hw : 0 < w) (x : Word w) :
    let t := retry k m c l s d b u x
    t.1.1 = some a.gap ∧
      t.2 ≤ m*(cursorWidth c+cursorWidth d)+2*a.pos m+editLimit s d ∧
      ∃ r : Pool s d, Changed l u t.1.2 r ∧ r.pos s = a.pos m+w ∧
        r.read a.gap w = some x ∧ ∀ j, j ≠ a.gap → ∀ v, r.read j v = a.read j v := by
  obtain ⟨q,f,e,hr,hp⟩ := h.relocated g hm (by omega)
  have he := e.gap_eq hm
  have hv : q.Room w := ⟨hw,he.trans_lt hg,by rw [e.total]; exact hd⟩
  obtain ⟨hi,hz,t⟩ := f.image.insert_eq x
  obtain ⟨ha,_,_,hu,hx,hy⟩ := insert_spec f.image.fits hv x
  rw [he] at ha hx hy
  rw [e.total] at hu
  have hl := hz.trans_le (insert_le f.image.fits x)
  refine ⟨hi.trans ha,Nat.add_le_add hp.le hl,_,⟨t.image,f.frame.trans t.frame⟩,hu,hx,?_⟩
  intro j hj v
  exact (hy j hj v).trans (hr j v)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
