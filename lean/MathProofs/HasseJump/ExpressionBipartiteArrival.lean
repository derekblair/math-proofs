import MathProofs.HasseJump.ExpressionBipartiteCopies

/-! # From colour pressure to a common arrival step

This file works at a given union. The sets W and Z below stand
for the surviving w vertices and an arriving item's z vertices.
The bounds are on their distinct colours at that union.
-/

namespace HasseJump.Clique.Bipartite
open Finset Term

variable {k : ℕ} {A : Finset (Fin k)}

theorem extras (small : k ≤ 151) (base : A.card = 138) : (univ \ A).card ≤ 13 := by
  rw [card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,base]
  omega

theorem capacity (small : k ≤ 151) (base : A.card = 138)
    (X Y : Finset (Fin k)) (freeX : Disjoint X A) (freeY : Disjoint Y A)
    (apart : Disjoint X Y) : X.card + Y.card ≤ 13 := by
  have sub : X ∪ Y ⊆ univ \ A := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with left | right
    · exact disjoint_left.mp freeX left
    · exact disjoint_left.mp freeY right
  rw [← card_union_of_disjoint apart]
  exact (card_le_card sub).trans (extras small base)

/-- If every lost w colour requires a distinct further y colour,
at most one of the five can be lost. A marker leaves no room. -/
theorem retained (small : k ≤ 151) (base : A.card = 138)
    (paid losses : Finset (Fin k)) (freeP : Disjoint paid A) (freeL : Disjoint losses A)
    (apart : Disjoint paid losses) (cost : 12 ≤ paid.card) :
    4 ≤ 5 - losses.card ∧ (13 ≤ paid.card → losses = ∅) := by
  have lim := capacity small base paid losses freeP freeL apart
  refine ⟨by omega,fun marker => card_eq_zero.mp ?_⟩
  omega

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  {l r : Term V (Fin k)} {d : Bool}

/-- Ten distinct arriving colours and four waiting ones force a
collision. A vertex seeing the former but missing the latter must
arrive now. A tag such as parity agrees across the collision. -/
theorem appointment {α : Type} (h : (fork l r).Context d G)
    (small : k ≤ 151) (base : A.card = 138) (Z W : Finset V)
    (newZ : Z ⊆ r.verts) (hereW : W ⊆ (fork l r).verts)
    (ten : 10 ≤ (Z.image (fork l r).color).card)
    (four : 4 ≤ (W.image (fork l r).color).card)
    (freeZ : Disjoint (Z.image (fork l r).color) A)
    (freeW : Disjoint (W.image (fork l r).color) A)
    (p q : α) (tags : ∀ z ∈ Z, ∀ w ∈ W,
      (fork l r).color z = (fork l r).color w → p = q)
    (y : V) (yes : ∀ z ∈ Z, G z y) (no : ∀ w ∈ W, ¬ G w y) :
    p = q ∧ y ∈ r.verts := by
  have clash : ∃ c ∈ Z.image (fork l r).color, c ∈ W.image (fork l r).color := by
    by_contra none
    have dis : Disjoint (Z.image (fork l r).color) (W.image (fork l r).color) :=
      disjoint_left.mpr fun c hz hw => none ⟨c,hz,hw⟩
    have lim := capacity small base _ _ freeZ freeW dis
    omega
  obtain ⟨c,hz,hw⟩ := clash
  obtain ⟨z,mz,ez⟩ := mem_image.mp hz
  obtain ⟨w,mw,ew⟩ := mem_image.mp hw
  have eq := ez.trans ew.symm
  exact ⟨tags z mz w mw eq,arrives h (newZ mz) (hereW mw) eq (yes z mz) (no w mw)⟩

end HasseJump.Clique.Bipartite
