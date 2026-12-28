import MathProofs.DyadicRank.FlatMove
import MathProofs.DyadicRank.CompactTrace
import MathProofs.DyadicRank.CompactBoot

/-! Two adjacent slices starting at the frontier. Agreement concerns
the entire payload, including bits above the live prefix. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window store store_spec)
open Arena (narrow)
variable {m c k i w : ℕ} {a : Pool m c} {b u v : Bank}

def base (k m c : ℕ) := k + m*cursorWidth c
def stop (k m c : ℕ) := base k m c + c

structure Image (k : ℕ) (a : Pool m c) (b : Bank) : Prop where
  fits : a.Fits
  table : Slice k a.table b
  data : Slice (base k m c) a.data b

theorem Image.space (h : Image k a b) : stop k m c ≤ b.size := by
  have hd := h.data.space
  rw [h.fits.data] at hd
  exact hd

theorem Image.keep (h : Image k a b) {l r : ℕ} (e : Window l r b u)
    (hd : stop k m c ≤ l ∨ r ≤ k) : Image k a u := by
  unfold stop base at hd
  refine ⟨h.fits,h.table.keep e ?_,h.data.keep e ?_⟩
  · rw [h.fits.table]
    omega
  · rw [h.fits.data,base]
    omega

def mark (k c i w : ℕ) (u : Bank) :=
  store (k+i*cursorWidth c) (narrow (cursorWidth c) w) u

theorem Image.finish (h : Image k a b) (hi : i < m)
    (hd : Slice (base k m c) v u) (e : Window (base k m c) (stop k m c) b u)
    (hf : (a.replace i w v).Fits) :
    Image k (a.replace i w v) (mark k c i w u) ∧
      Window k (stop k m c) b (mark k c i w u) := by
  let d := cursorWidth c
  let x := narrow d w
  have ht := h.table.keep e (Or.inl (by rw [h.fits.table]; exact le_rfl))
  have hs := ht.space
  have he := (h.fits.addresses hi).1
  have hm : k+i*d+d ≤ base k m c := by
    rw [h.fits.table] at he
    rw [base,Nat.add_assoc]
    exact Nat.add_le_add_left he _
  have hb : base k m c ≤ stop k m c := Nat.le_add_right _ _
  have hu : k+i*d+d ≤ u.size := by rw [Nat.add_assoc]; exact (Nat.add_le_add_left he _).trans hs
  have f := (store_spec x hu).1
  exact ⟨⟨hf,ht.write he x,hd.keep f (Or.inr hm)⟩,
    (e.widen (Nat.le_add_right _ _) le_rfl).trans
      (f.widen (Nat.le_add_right _ _) (hm.trans hb))⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
