import MathProofs.DyadicRank.FlatRelocateBits

/-! Run the stream directly on the two absolute payload addresses.
The relative stream is used only to describe the result. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Slab (Bank Window)
open Arena (narrow)
variable {a b q u : Bank} {k l n : ℕ}

theorem Slice.pump_eq (h : Slice k a b) (g : Slice l q u)
    (ha : n ≤ a.size) (hq : n ≤ q.size) :
    Slice l (pump 0 0 a q n).1 (pump k l b u n).1 := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have hs := ih (by omega) (by omega)
    have ht := (pump_spec (b := a) (u := q) (k := 0) (l := 0) (n := n)
      (by omega) (by omega)).1.size
    have hi : n < (pump 0 0 a q n).1.size := by rw [ht]; omega
    simp only [pump,Nat.zero_add,h.bits n ha]
    exact hs.writeBit hi (a[n]?.getD (narrow 1 0))

theorem Slice.pump_spec (h : Slice k a b) (g : Slice l q u)
    (ha : n ≤ a.size) (hq : n ≤ q.size) :
    let t := pump k l b u n
    Window l (l+q.size) u t.1 ∧ t.2 = 2*n ∧
      ∃ v : Bank, Slice l v t.1 ∧ v.size = q.size ∧ ∀ j < n, v[j]? = a[j]? := by
  have he := h.space
  have hf := g.space
  obtain ⟨e,hp,_⟩ := Flat.pump_spec (b := b) (u := u) (k := k) (l := l)
    (n := n) (by omega) (by omega)
  obtain ⟨f,_,hz⟩ := Flat.pump_spec (b := a) (u := q) (k := 0) (l := 0)
    (n := n) (by omega) (by omega)
  refine ⟨e.widen le_rfl (by omega),hp,_,h.pump_eq g ha hq,f.size,?_⟩
  simpa only [Nat.zero_add] using hz

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
