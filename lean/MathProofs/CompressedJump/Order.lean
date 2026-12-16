import MathProofs.CompressedJump.Priority

/-! # A legal ordering of a finite type list -/
namespace CompressedJump
variable {α : Type*} [PartialOrder α]

theorem insert_legal (x : α) {w : List α} (h : Legal w) :
    ∃ v, v.Perm (x :: w) ∧ Legal v := by
  classical
  induction w with
  | nil => exact ⟨[x],.rfl,by simp⟩
  | cons a w ih =>
    by_cases xa : x < a
    · refine ⟨x :: a :: w,.rfl,legal_cons.mpr ⟨?_,h⟩⟩
      intro y hy lt
      exact (Priority.available_head h).2 y hy (lt.trans xa)
    obtain ⟨v,ev,hv⟩ := ih (legal_cons.mp h).2
    refine ⟨a :: v,(ev.cons a).trans (.swap _ _ _),legal_cons.mpr ⟨?_,hv⟩⟩
    intro y hy
    rcases List.mem_cons.mp (ev.subset hy) with rfl | hy
    · exact xa
    · exact (legal_cons.mp h).1 _ hy

theorem legal_order (types : List α) : ∃ u, u.Perm types ∧ Legal u := by
  induction types with
  | nil => exact ⟨[],.rfl,legal_nil⟩
  | cons x types ih =>
    obtain ⟨w,e,h⟩ := ih
    obtain ⟨u,eu,hu⟩ := insert_legal x h
    exact ⟨u,eu.trans (e.cons x),hu⟩

end CompressedJump
