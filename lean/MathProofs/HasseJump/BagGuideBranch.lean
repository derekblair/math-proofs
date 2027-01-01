import MathProofs.HasseJump.BagDetourCuts

/-! # The branching of the second guide test

The second test of the guide search seeks a set `S` of at most `t` names,
disjoint from `2t+1` protected marks, such that every component of the
remaining graph meeting a protected mark has at most `p` vertices. If a
component meeting a mark violates this, the search grows a connected set of
`p+1` vertices starting at that mark and branches on which of its unprotected
members to delete. Any solution deletes one of them: a connected set avoiding
`S` lies in the component of its mark, which then has at least `p+1` vertices.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n p : ℕ} {G : Fin n → Fin n → Bool} {Y S Z : Area n} {y : Fin n}

/-- A set grown from one of its members: every member is reachable from it
through the set. -/
def Spread (G : Fin n → Fin n → Bool) (Z : Area n) (y : Fin n) : Prop :=
  y ∈ Z ∧ ∀ z ∈ Z, Link G Z y z

/-- A solution of the second test: no protected mark is deleted, and the
component of the remaining graph at every protected mark has at most `p`
vertices. -/
def Solution (G : Fin n → Fin n → Bool) (Y S : Area n) (p : ℕ) : Prop :=
  (∀ v ∈ Y, v ∉ S) ∧ ∀ v ∈ Y, (sideOf G univ S v).card ≤ p

/-- A vertex of the residual graph reachable from `a` lies in the component of `a`. -/
theorem mem_sideOf {a v : Fin n} (h : Link G (univ \ S) a v) (hv : v ∈ univ \ S) :
    v ∈ sideOf G univ S a := by
  rw [sideOf, mem_filter, linkBit_iff]
  exact ⟨hv, Or.inr h⟩

/-- Every solution deletes an unprotected member of a set of `p+1` vertices
grown from a protected mark. -/
theorem Spread.must_delete (spread : Spread G Z y) (size : p+1 ≤ Z.card)
    (sol : Solution G Y S p) (yz : y ∈ Y) : ∃ w ∈ Z, w ∉ Y ∧ w ∈ S := by
  by_contra none
  have off : Z ⊆ univ \ S := by
    intro w hw
    have both : ¬ (w ∉ Y ∧ w ∈ S) := fun hit => not_exists.mp none w ⟨hw, hit⟩
    rw [not_and_or, not_not] at both
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rcases both with h | h
    · exact sol.1 w h
    · exact h
  have inside : Z ⊆ sideOf G univ S y := by
    intro z hz
    exact mem_sideOf ((spread.2 z hz).mono off) (off hz)
  have le := (card_le_card inside).trans (sol.2 y yz)
  omega

end HasseJump.Frontier.Detour.Guide
