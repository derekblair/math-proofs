import MathProofs.DyadicRank.CompactShift

/-! Agreement with a logical array at a fixed offset in a larger bank.
Only the right-hand bank is used by the absolute-address operations. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Arena (Word narrow)
open Radix.PrimeTape (concatWord splitWord)
open Slab (Bank Window load store)
variable {a b u : Bank} {k i w l r : ℕ}

structure Slice (k : ℕ) (a b : Bank) : Prop where
  space : k+a.size ≤ b.size
  bits : ∀ i < a.size, b[k+i]? = a[i]?

theorem Slice.keep (h : Slice k a b) (e : Window l r b u)
    (hd : k+a.size ≤ l ∨ r ≤ k) : Slice k a u := by
  refine ⟨by rw [e.size]; exact h.space,?_⟩
  intro j hj
  exact (e.same (k+j) (by omega)).trans (h.bits j hj)

theorem Slice.read (h : Slice k a b) (hi : i+w ≤ a.size) :
    load w (k+i) b = load w i a := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    change concatWord (load w (k+i+1) b) (b[k+i]?.getD (narrow 1 0)) =
      concatWord (load w (i+1) a) (a[i]?.getD (narrow 1 0))
    rw [Nat.add_assoc k i 1,ih (i := i+1) (by omega),h.bits i (by omega)]

theorem Slice.writeBit (h : Slice k a b) (hi : i < a.size) (x : Word 1) :
    Slice k (a.setIfInBounds i x) (b.setIfInBounds (k+i) x) := by
  have hs := h.space
  have hb : k+i < b.size := by omega
  refine ⟨by simpa only [Array.size_setIfInBounds] using hs,?_⟩
  intro j hj
  rw [Array.size_setIfInBounds] at hj
  by_cases he : j = i
  · subst j
    simp [Array.getElem?_setIfInBounds,hi,hb]
  · simp only [Array.getElem?_setIfInBounds,ite_eq_left hi,ite_eq_left hb,h.bits j hj]
    split_ifs <;> first | rfl | omega

theorem Slice.write (h : Slice k a b) (hi : i+w ≤ a.size) (x : Word w) :
    Slice k (store i x a) (store (k+i) x b) := by
  induction w generalizing i a b with
  | zero => exact h
  | succ w ih =>
    let p := splitWord w 1 x
    change Slice k (store (i+1) p.1 (a.setIfInBounds i p.2))
      (store (k+i+1) p.1 (b.setIfInBounds (k+i) p.2))
    rw [Nat.add_assoc k i 1]
    exact ih (h.writeBit (by omega : i < a.size) p.2)
      (by rw [Array.size_setIfInBounds]; omega) p.1

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
