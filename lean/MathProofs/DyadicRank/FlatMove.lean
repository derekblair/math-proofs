import MathProofs.DyadicRank.FlatSlice

/-! An overlapping move at physical addresses implements the same
move in a payload slice. Bits beyond the moved interval stay in sync. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Slab (Bank Window)
variable {a b u v : Bank} {k s d n : ℕ}

theorem Slice.move (h : Slice k a b) (hs : s+n ≤ a.size)
    (f : Moved s d n a u) (g : Moved (k+s) (k+d) n b v) :
    Slice k u v := by
  refine ⟨by rw [f.frame.size,g.frame.size]; exact h.space,?_⟩
  intro j hj
  rw [f.frame.size] at hj
  by_cases ho : j < d ∨ d+n ≤ j
  · rw [g.frame.same (k+j) (by omega),f.frame.same j ho,h.bits j hj]
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ j by omega)
    have hi : i < n := by omega
    rw [← Nat.add_assoc,g.bits i hi,Nat.add_assoc,h.bits (s+i) (by omega),f.bits i hi]

theorem Slice.down (h : Slice k a b) (hd : d ≤ s) (hs : s+n ≤ a.size) :
    let t := left (k+s) (k+d) b n
    Slice k (left s d a n).1 t.1 ∧ Window k (k+a.size) b t.1 ∧ t.2 = 2*n := by
  have hb := h.space
  obtain ⟨f,_⟩ := left_spec hd hs
  obtain ⟨g,r⟩ := left_spec (a := b) (s := k+s) (d := k+d) (n := n) (by omega) (by omega)
  exact ⟨h.move hs f g,g.frame.widen (by omega) (by omega),r⟩

theorem Slice.up (h : Slice k a b) (hs : s ≤ d) (hd : d+n ≤ a.size) :
    let t := right (k+s) (k+d) b n
    Slice k (right s d a n).1 t.1 ∧ Window k (k+a.size) b t.1 ∧ t.2 = 2*n := by
  have hb := h.space
  obtain ⟨f,_⟩ := right_spec hs hd
  obtain ⟨g,r⟩ := right_spec (a := b) (s := k+s) (d := k+d) (n := n) (by omega) (by omega)
  exact ⟨h.move (by omega) f g,g.frame.widen (by omega) (by omega),r⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
