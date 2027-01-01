import MathProofs.DyadicRank.ElasticBits

/-! Retire a slot by clearing just its flag. In particular, the
caller may pass any natural number, including a repeated release. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Arena (narrow)
open Slab (Window store store_spec)
variable {w : ℕ} {s : Store w}

def Store.retire (s : Store w) (i : ℕ) : Bool × Store w :=
  if i < s.count then
    if flag w s.bits i = 1 then
      (true,⟨s.count,store (start w i) (narrow 1 0) s.bits⟩)
    else (false,s)
  else (false,s)

theorem retire_idle (s : Store w) (i : ℕ) : s.retire i = (false,s) ↔ s.read i = none := by
  by_cases hi : i < s.count <;> by_cases hf : flag w s.bits i = 1 <;>
    simp [Store.retire,Store.read,view,hi,hf]

theorem retire_spec (h : s.Fits) (i : ℕ) :
    let t := s.retire i
    t.2.Fits ∧ t.2.count = s.count ∧ t.2.read i = none ∧
      (∀ j, j ≠ i → t.2.read j = s.read j) ∧ (t.1 = true ↔ s.read i ≠ none) := by
  by_cases hr : s.read i = none
  · rw [(retire_idle s i).mpr hr]
    exact ⟨h,rfl,hr,fun _ _ => rfl,by simp [hr]⟩
  obtain ⟨hi,hf⟩ := (read_live s i).mp hr
  have hs : s.bits.size = start w s.count := h
  have hu := (separated w hi).trans_eq hs.symm
  have hl : start w i+1 ≤ s.bits.size := by omega
  obtain ⟨e,r⟩ := store_spec (narrow 1 0) hl
  let a := store (start w i) (narrow 1 0) s.bits
  have he : Window (start w i) (start w i+1+w) s.bits a :=
    e.widen le_rfl (Nat.le_add_right _ _)
  have hz : flag w a i = 0 := congrArg Fin.val r
  simp only [Store.retire,ite_eq_left hi,ite_eq_left hf]
  refine ⟨e.size.trans hs,trivial,?_,?_,iff_of_true trivial hr⟩
  · change (if i < s.count then view w a i else none) = none
    rw [ite_eq_left hi,view,hz,ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
  · intro j hn
    change (if j < s.count then view w a j else none) = s.read j
    rw [view_away he hn,Store.read]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
