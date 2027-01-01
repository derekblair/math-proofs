import MathProofs.DyadicRank.FlatRelocateTable
import MathProofs.DyadicRank.FlatRelocateSlice
import MathProofs.DyadicRank.FlatRelocateRead

/-! Relocate a live compact pool into a freshly initialized bank.
The old bank stays intact until the two passes have finished. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {k m c l s d : ℕ} {a : Pool m c} {q : Pool s d} {b u v : Bank}

def relocate (k m c l s d : ℕ) (b u : Bank) : Bank × ℕ :=
  let t := retable k c l d b u m
  let z := pump (base k m c) (base l s d) b t.1.1 t.1.2
  (z.1,t.2+z.2)

theorem Image.payload (h : Image k a b) (g : Changed l u v q)
    (e : Retabled a q m) (hd : a.pos m ≤ d) :
    let z := pump (base k m c) (base l s d) b v (a.pos m)
    z.2 = 2*a.pos m ∧ ∃ r : Pool s d, Changed l u z.1 r ∧ Retabled a r m ∧
      ∀ j < a.pos m, r.data[j]? = a.data[j]? := by
  have hs := h.fits.bound.trans_eq h.fits.data.symm
  have ht := hd.trans_eq g.image.fits.data.symm
  obtain ⟨f,hp,x,hx,he,hb⟩ := h.data.pump_spec g.image.data hs ht
  have hr := e.withData x
  have hf : (⟨q.table,x⟩ : Pool s d).Fits :=
    ⟨g.image.fits.table,he.trans g.image.fits.data,hr.total.trans_le hd⟩
  have hv := g.image.table.keep f (Or.inl (by rw [g.image.fits.table]; exact le_rfl))
  rw [g.image.fits.data] at f
  have hw := g.frame.trans (f.widen (Nat.le_add_right _ _) le_rfl)
  exact ⟨hp,_,⟨⟨hf,hv,hx⟩,hw⟩,hr,hb⟩

theorem Image.relocated (h : Image k a b) (g : Image l (boot s d).1 u)
    (hm : m ≤ s) (hd : a.pos m ≤ d) :
    let t := relocate k m c l s d b u
    ∃ q : Pool s d, Changed l u t.1 q ∧ Retabled a q m ∧
      (∀ i w, q.read i w = a.read i w) ∧ t.2 = m*(cursorWidth c+cursorWidth d)+2*a.pos m := by
  obtain ⟨hp,hf,q,v,e⟩ := h.retable_spec g hm hd le_rfl
  obtain ⟨hz,r,w,f,hb⟩ := h.payload v e hd
  simp only [relocate,hp,hf,hz]
  exact ⟨r,w,f,f.read_eq hm hb,trivial⟩

theorem Image.relocate_spec (h : Image k a b) (g : Image l (boot s d).1 u)
    (hm : m ≤ s) (hd : a.pos m ≤ d) :
    let t := relocate k m c l s d b u
    ∃ q : Pool s d, Changed l u t.1 q ∧ q.pos s = a.pos m ∧
      (∀ i w, q.read i w = a.read i w) ∧ t.2 = m*(cursorWidth c+cursorWidth d)+2*a.pos m := by
  obtain ⟨q,v,e,hr,hp⟩ := h.relocated g hm hd
  exact ⟨q,v,e.total,hr,hp⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
