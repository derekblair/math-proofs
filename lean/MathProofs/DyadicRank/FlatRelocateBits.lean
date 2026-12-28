import MathProofs.DyadicRank.FlatSlice

/-! Stream exactly n live bits between two banks. Each step has
a single source bit, even when a live word spans the whole bank. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Slab (Bank Window load)
open Arena (narrow)
open Radix.PrimeTape (concatWord)
variable {b u v : Bank} {k l n : ℕ}

def pump (k l : ℕ) (b u : Bank) : ℕ → Bank × ℕ
  | 0 => (u,0)
  | j+1 =>
    let t := pump k l b u j
    (t.1.setIfInBounds (l+j) (b[k+j]?.getD (narrow 1 0)),t.2+2)

theorem pump_spec (hk : k+n ≤ b.size) (hl : l+n ≤ u.size) :
    let t := pump k l b u n
    Window l (l+n) u t.1 ∧ t.2 = 2*n ∧ ∀ j < n, t.1[l+j]? = b[k+j]? := by
  induction n with
  | zero => exact ⟨Window.refl _ _ _,rfl,fun _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨e,hp,hz⟩ := ih (by omega) (by omega)
    have hi : l+n < (pump k l b u n).1.size := by rw [e.size]; omega
    have hj : k+n < b.size := by omega
    rw [pump]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simp only [Array.size_setIfInBounds,e.size]
    · intro i ht
      simp only [Array.getElem?_setIfInBounds,ite_eq_left hi,e.same i (by omega)]
      split_ifs <;> first | rfl | omega
    · change (pump k l b u n).2 + 2 = _
      rw [hp,Nat.mul_succ]
    · intro j ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
      · simp [Array.getElem?_setIfInBounds,hi,Array.getElem?_eq_getElem hj]
      · simp only [Array.getElem?_setIfInBounds,ite_eq_left hi,hz j hlt]
        split_ifs <;> first | rfl | omega

theorem prefix_load (h : ∀ j < n, v[j]? = b[j]?) (w i : ℕ) (hi : i+w ≤ n) :
    load w i v = load w i b := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    change concatWord (load w (i+1) v) (v[i]?.getD (narrow 1 0)) =
      concatWord (load w (i+1) b) (b[i]?.getD (narrow 1 0))
    rw [ih (i+1) (by omega),h i (by omega)]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
