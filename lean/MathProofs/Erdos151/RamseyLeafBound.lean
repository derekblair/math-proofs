import MathProofs.Erdos151.RamseyLeafRows

/-! A condition for every residual graph, independent of the labels.
A vertex retaining just four neighbors after both deletions has
ambient degree eight and two contacts on each exclusive side. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks

variable {A : SimpleGraph Point} {x y z : Point}

def LeafBound (A : SimpleGraph Point) : Prop :=
  ∀ y z : Point, z ∈ dual A univ y →
    (neighborsIn A univ y).card = 6 → (neighborsIn A univ z).card = 6 →
    (label A univ y z).card = 2 →
    ∀ x ∈ dual A (dual A univ y) z,
      5 ≤ (neighborsIn A (dual A (dual A univ y) z) x).card ∨
      ((neighborsIn A (dual A (dual A univ y) z) x).card = 4 ∧
       (neighborsIn A univ x).card = 8 ∧
       (neighborsIn A (exclusiveNeighbors A y z) x).card = 2 ∧
       (neighborsIn A (exclusiveNeighbors A z y) x).card = 2)

theorem NoLeafRows.bound (no : NoLeafRows) (h : Thin A univ 8) : LeafBound A := by
  intro y z i dy dz two x m
  let H := dual A (dual A univ y) z
  by_cases high : 5 ≤ (neighborsIn A H x).card
  · exact .inl high
  have n : H.card = 22 := by
    have first := dual_size (G := A) (mem_univ y)
    rw [card_univ,Fintype.card_fin] at first
    have := degree_split i
    have := dual_size (G := A) i
    unfold H
    omega
  have four : (neighborsIn A H x).card = 4 := by
    have thin : Thin A H 6 := (h.away (mem_univ y)).away i
    have lim := (edge_bounds 5 (by decide) (thin.away m)).1
    change (dual A H x).card < 18 at lim
    have := dual_size (G := A) (show x ∈ H from m)
    omega
  have left : 2 ≤ (neighborsIn A (exclusiveNeighbors A y z) x).card := by
    by_contra! bad
    exact no (leaf_rows h i dy dz two m four (by omega))
  have j : y ∈ dual A univ z :=
    mem_dual.mpr ⟨mem_univ _,(mem_dual.mp i).2.1.symm,fun e => (mem_dual.mp i).2.2 e.symm⟩
  have swap : dual A (dual A univ z) y = H := by
    ext w
    simp only [H,mem_dual]
    tauto
  have right : 2 ≤ (neighborsIn A (exclusiveNeighbors A z y) x).card := by
    by_contra! bad
    exact no (leaf_rows (x := x) h j dz dy (by rw [label_symm A univ z y,two])
      (by rw [swap]; exact m) (by rw [swap]; exact four) (by omega))
  have inc : neighborsIn A (exclusiveNeighbors A y z) x ⊆ label A univ y x :=
    filter_subset_filter _ (filter_subset_filter _ (subset_univ _))
  have := card_le_card inc
  have := degree_split (mem_dual.mp m).1
  have last := degree_split m
  change (neighborsIn A H x).card + (neighborsIn A (exclusiveNeighbors A z y) x).card =
    (neighborsIn A (dual A univ y) x).card at last
  have := h.deg (mem_univ x)
  exact .inr ⟨four,by omega,by omega,by omega⟩

end Erdos151.MarkSums.TripleBlocks
