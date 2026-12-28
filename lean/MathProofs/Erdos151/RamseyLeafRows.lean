import MathProofs.Erdos151.RamseyTwinCut

/-! In the cut of order 22 retain the four rows from one leaf.
Any independent six can miss at most one row. The obstruction
at a distinguished vertex of degree four remains a hypothesis. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks

variable {A : SimpleGraph Point} {x y z : Point}

/-- Count row indices, so that equal rows still count separately. -/
structure LeafRows (A : SimpleGraph Point) (H : Finset Point) (x : Point) : Prop where
  order : H.card = 22
  thin : Thin A H 6
  center : x ∈ H
  degree : (neighborsIn A H x).card = 4
  rows : ∃ (D : Finset Point) (R : Point → Finset Point), D.card = 4 ∧
    (∀ d ∈ D, R d ⊆ H ∧ Independent A (R d)) ∧
    (D.filter fun d => x ∈ R d).card ≤ 1 ∧
    ∀ I ⊆ H, Independent A I → I.card = 6 →
      (D.filter fun d => Disjoint I (R d)).card ≤ 1

def NoLeafRows : Prop :=
  ∀ {A : SimpleGraph Point} {H : Finset Point} {x : Point}, LeafRows A H x → False

private theorem leaf_rows_at (h : Thin A univ 8) (j : y ∈ dual A univ z)
    (four : (exclusiveNeighbors A y z).card = 4)
    (n : (dual A (dual A univ z) y).card = 22)
    (mem : x ∈ dual A (dual A univ z) y)
    (deg : (neighborsIn A (dual A (dual A univ z) y) x).card = 4)
    (few : (neighborsIn A (exclusiveNeighbors A y z) x).card ≤ 1) :
    LeafRows A (dual A (dual A univ z) y) x := by
  let H := dual A (dual A univ z) y
  let D := exclusiveNeighbors A y z
  let R := fun d => neighborsIn A H d
  have first := h.away (mem_univ z)
  refine ⟨n,first.away j,mem,deg,D,R,four,?_,?_,?_⟩
  · intro d _
    exact ⟨filter_subset _ _,(neighbors_independent h.tf (mem_univ d)).subset
      (filter_subset_filter _ (subset_univ H))⟩
  · have sub : (D.filter fun d => x ∈ R d) ⊆ neighborsIn A D x := by
      intro d i
      obtain ⟨u,w⟩ := mem_filter.mp i
      exact mem_neighbors.mpr ⟨u,(mem_neighbors.mp w).2.symm⟩
    exact (card_le_card sub).trans few
  intro I sub ind size
  let W := D.filter fun d => Disjoint I (R d)
  have inc : W ⊆ neighborsIn A (dual A univ z) y := filter_subset _ _
  have bound := ActiveCuts.RowMasks.CutSearch.missed first j sub ind inc
    (fun _ i => (mem_filter.mp i).2)
  change W.card ≤ 1
  omega

theorem leaf_rows (h : Thin A univ 8) (i : z ∈ dual A univ y)
    (dy : (neighborsIn A univ y).card = 6) (dz : (neighborsIn A univ z).card = 6)
    (two : (label A univ y z).card = 2) (mem : x ∈ dual A (dual A univ y) z)
    (deg : (neighborsIn A (dual A (dual A univ y) z) x).card = 4)
    (few : (neighborsIn A (exclusiveNeighbors A y z) x).card ≤ 1) :
    LeafRows A (dual A (dual A univ y) z) x := by
  have j : y ∈ dual A univ z :=
    mem_dual.mpr ⟨mem_univ _,(mem_dual.mp i).2.1.symm,fun e => (mem_dual.mp i).2.2 e.symm⟩
  have eq : dual A (dual A univ y) z = dual A (dual A univ z) y := by
    ext w
    simp only [mem_dual]
    tauto
  rw [eq] at mem deg ⊢
  have d := degree_split j
  rw [label_symm A univ z y,two,dy] at d
  have a := dual_size (G := A) (mem_univ z)
  rw [card_univ,Fintype.card_fin] at a
  have b := dual_size (G := A) j
  exact leaf_rows_at h j (by unfold exclusiveNeighbors; omega) (by omega) mem deg few

end Erdos151.MarkSums.TripleBlocks
