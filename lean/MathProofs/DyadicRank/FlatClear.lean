import MathProofs.DyadicRank.FlatImage

/-! The initializer overwrites the two slices in order, even in a
dirty bank. It reads no old bits and uses no temporary zero array. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window blank)
open Arena (narrow)
variable {k n : ℕ} {b : Bank}

def clear (k : ℕ) (b : Bank) : ℕ → Bank × ℕ
  | 0 => (b,0)
  | j+1 =>
    let t := clear k b j
    (t.1.setIfInBounds (k+j) (narrow 1 0),t.2+1)

theorem clear_spec (hs : k+n ≤ b.size) :
    let t := clear k b n
    Window k (k+n) b t.1 ∧ t.2 = n ∧ ∀ j < n, t.1[k+j]? = some (narrow 1 0) := by
  induction n with
  | zero => exact ⟨Window.refl _ _ _,rfl,fun _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨e,hp,hz⟩ := ih (by omega)
    have hi : k+n < (clear k b n).1.size := by rw [e.size]; omega
    rw [clear]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simp only [Array.size_setIfInBounds,e.size]
    · intro j hj
      simp only [Array.getElem?_setIfInBounds,ite_eq_left hi,e.same j (by omega)]
      split_ifs <;> first | rfl | omega
    · exact congrArg Nat.succ hp
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · simp [Array.getElem?_setIfInBounds,hi]
      · simp only [Array.getElem?_setIfInBounds,ite_eq_left hi,hz j hlt,ite_self]

theorem clear_slice (hs : k+n ≤ b.size) :
    Slice k (blank n).1 (clear k b n).1 := by
  obtain ⟨e,_,hz⟩ := clear_spec hs
  rw [Slab.blank_eq]
  refine ⟨by simpa only [Array.size_replicate,e.size] using hs,?_⟩
  intro j hj
  rw [Array.size_replicate] at hj
  simp [hz j hj,Array.getElem?_replicate,hj]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
