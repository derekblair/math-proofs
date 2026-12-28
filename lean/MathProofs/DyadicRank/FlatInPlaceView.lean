import MathProofs.DyadicRank.FlatInPlaceTable

/-! Logical slices used only in proofs. The moving code never
constructs a copy of the directory or a second payload. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {b : Bank} {k n m c s d : ℕ} {a : Pool m c} {q : Pool s d}

theorem view_exists (h : k+n ≤ b.size) : ∃ u : Bank, u.size = n ∧ Slice k u b := by
  let u := Array.ofFn fun i : Fin n => b[k+i.val]?.getD (narrow 1 0)
  have hu : u.size = n := by simp only [u,Array.size_ofFn]
  refine ⟨u,hu,⟨by rw [hu]; exact h,?_⟩⟩
  intro j hj
  rw [hu] at hj
  have hb : k+j < b.size := by omega
  simp only [u,Array.getElem?_ofFn,dite_eq_left hj,Array.getElem?_eq_getElem hb,Option.getD_some]

theorem retabled_of (hm : m ≤ s) (h : ∀ j < s, q.len j = if j < m then a.len j else 0) :
    Retabled a q m := by
  have ho (j : ℕ) (hj : j < m) : q.len j = a.len j :=
    (h j (hj.trans_le hm)).trans (ite_eq_left hj)
  have hf (j : ℕ) (hj : j < s) (ht : m ≤ j) : q.len j = 0 :=
    (h j hj).trans (ite_eq_right (not_lt.mpr ht))
  have he (j : ℕ) (hj : j ≤ s) : q.pos j = a.pos (min j m) := by
    induction j with
    | zero => exact congrArg a.pos (min_eq_left (Nat.zero_le m)).symm
    | succ j ih =>
      rw [Pool.pos,ih (by omega)]
      by_cases ht : j < m
      · rw [ho j ht,min_eq_left ht.le,min_eq_left (show j+1 ≤ m from ht),Pool.pos]
      · rw [hf j hj (by omega),Nat.add_zero,min_eq_right (by omega : m ≤ j),
          min_eq_right (by omega : m ≤ j+1)]
  exact ⟨(he s le_rfl).trans (congrArg a.pos (min_eq_right hm)),ho,hf⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
