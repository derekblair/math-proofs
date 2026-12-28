import MathProofs.DyadicRank.FlatScan

/-! The two data edits share one absolute directory write. A frame
records that all writes stay within the allocation. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window store store_spec)
open Arena (Word)
variable {m c k i w : ℕ} {a : Pool m c} {b : Bank}

structure Changed (k : ℕ) (b u : Bank) (a : Pool m c) : Prop where
  image : Image k a u
  frame : Window k (stop k m c) b u

theorem Image.idle (h : Image k a b) : Changed k b b a :=
  ⟨h,Window.refl _ _ _⟩

def grow (k m c i p z : ℕ) (b : Bank) (x : Word w) :=
  let q := base k m c
  let t := right (q+p) (q+(p+w)) b (z-p)
  let v := Slab.put w (q+p) x t.1
  (mark k c i w v.1,t.2+v.2+cursorWidth c)

theorem Image.grow (h : Image k a b) (hr : a.Room w) (x : Word w) :
    let t := grow k m c a.gap (a.pos a.gap) (a.pos m) b x
    Changed k b t.1 (a.place a.gap x) ∧ t.2 = 2*a.tailSize a.gap+w+cursorWidth c := by
  let q := base k m c
  let p := a.pos a.gap
  let n := a.pos m-p
  have hi := hr.2.1
  have hg := (gap_spec a).2.1 hi
  have hc := hr.2.2
  have hp : p ≤ a.pos m := pos_mono a hi.le
  have hs : p+w+n ≤ a.data.size := by rw [h.fits.data]; unfold n; omega
  obtain ⟨hd,e,hright⟩ := h.data.up (Nat.le_add_right p w) hs
  rw [h.fits.data] at e
  let t := right p (p+w) a.data n
  have ht : p+w ≤ t.1.size := by
    rw [show t.1.size = a.data.size from (right_spec (Nat.le_add_right p w) hs).1.frame.size]
    omega
  have hu := hd.write ht x
  have hb := hd.space
  have hv : q+p+w ≤ (right (q+p) (q+(p+w)) b n).1.size :=
    (Nat.add_assoc q p w).le.trans ((Nat.add_le_add_left ht q).trans hb)
  have f := (store_spec x hv).1
  have he : Window q (stop k m c) b (store (q+p) x (right (q+p) (q+(p+w)) b n).1) :=
    e.trans (f.widen (Nat.le_add_right _ _) (by change q+p+w ≤ q+c; omega))
  have hf := (place_spec h.fits hi hg x hr.1 hc).1.fits h.fits hi
    (hc.trans (Nat.le_add_right _ _))
  obtain ⟨hi',hw⟩ := h.finish (w := w) hi hu he hf
  refine ⟨⟨hi',hw⟩,?_⟩
  dsimp only [n,p] at hright
  simp only [Flat.grow,Slab.put_probes,hright,Pool.tailSize,hg,add_zero]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
