import MathProofs.HasseJump.BagSelectLayout

/-! # A cover of the crossing edges separates the open sides

The first test of the guide search colours the marks at a covered cut into
deleted names and two sides, and looks for a vertex cut between the two
remaining classes that avoids their members. The cover itself is such a cut:
no route through the complement of the cover joins a name of one open side to
a name of the other. Indeed the first crossing edge of such a route has both
ends off the cover.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {L X : Area n}

/-- A route from a name inside the region to a name outside it, with both ends
and the whole interior off the cover, contradicts the cover. -/
theorem Route.covered (g : Guards G L X) {t v : Fin n} {xs : List (Fin n)} (r : Route G t v xs) :
    (∀ z ∈ xs, z ∉ X) → v ∉ X → t ∉ X → v ∈ L → t ∉ L → False := by
  induction r with
  | edge e =>
    intro _ hv ht hvL htL
    rcases g _ hvL _ htL e with h | h
    · exact hv h
    · exact ht h
  | @step v x xs e _ ih =>
    intro ok hv ht hvL htL
    have hx : x ∉ X := ok x (by simp)
    by_cases hxL : x ∈ L
    · exact ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) hx ht hxL htL
    · rcases g _ hvL _ hxL e with h | h
      · exact hv h
      · exact hx h

/-- The complement of the cover separates the two open sides. -/
theorem Guards.separate (g : Guards G L X) {a b : Fin n} (ha : a ∈ L) (hb : b ∉ L)
    (haX : a ∉ X) (hbX : b ∉ X) : ¬ Link G (univ \ X) a b := by
  rintro ⟨l, r, ok⟩
  exact Route.covered g r (fun z hz => (mem_sdiff.mp (ok z hz)).2) haX hbX ha hb

/-- The two classes of the first test: marks on one open side and marks on the
other, both off the cover. -/
theorem Guards.classes (g : Guards G L X) {W : Area n} {a b : Fin n}
    (ha : a ∈ (W ∩ L) \ X) (hb : b ∈ W \ (L ∪ X)) : ¬ Link G (univ \ X) a b :=
  Guards.separate g (mem_inter.mp (mem_sdiff.mp ha).1).2 (fun h => (mem_sdiff.mp hb).2 (mem_union_left _ h))
    (mem_sdiff.mp ha).2 (fun h => (mem_sdiff.mp hb).2 (mem_union_right _ h))

/-- The classes avoid the cover, as the vertex cut must avoid their members. -/
theorem Guards.classes_off (W : Area n) : ∀ a ∈ (W ∩ L) \ X, a ∉ X := by
  intro a ha
  exact (mem_sdiff.mp ha).2

end HasseJump.Frontier.Detour.Guide
