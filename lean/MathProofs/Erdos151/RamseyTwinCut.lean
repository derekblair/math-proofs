import MathProofs.Erdos151.RamseyLowPairs
import MathProofs.Erdos151.RamseyTwentyTwo

/-! Delete two nonadjacent vertices of degree six with two common
neighbors. If the first cut has 83 edges and the second vertex has
four exclusive neighbors of degree eight, the two exclusive sets
must have at least nine edges between them. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {u v : Point}

def exclusiveNeighbors (A : SimpleGraph Point) (u v : Point) :=
  neighborsIn A (dual A univ v) u

structure TwinCut (A : SimpleGraph Point) (u v : Point) : Prop where
  first_order : (dual A univ u).card = 27
  first_mass : mass A (dual A univ u) = 166
  common : (label A univ u v).card = 2
  left : (exclusiveNeighbors A u v).card = 4
  right : (exclusiveNeighbors A v u).card = 4
  second_order : (dual A (dual A univ u) v).card = 22
  second_mass : mass A (dual A (dual A univ u) v) =
    102 + 2 * links A (exclusiveNeighbors A v u) (exclusiveNeighbors A u v)
  cross : 9 ≤ links A (exclusiveNeighbors A v u) (exclusiveNeighbors A u v)

private theorem lost (h : Thin A univ 8) (j : v ∈ dual A univ u)
    {w : Point} (i : w ∈ exclusiveNeighbors A v u) :
    label A univ u w = neighborsIn A (exclusiveNeighbors A u v) w := by
  have e := (mem_neighbors.mp i).2
  ext z
  constructor
  · intro m
    obtain ⟨a,b,c⟩ := mem_label.mp m
    have no := h.tf (mem_univ v) (mem_univ w) a e
    have ne : z ≠ v := by rintro rfl; exact (mem_dual.mp j).2.2 b
    exact mem_neighbors.mpr ⟨mem_neighbors.mpr
      ⟨mem_dual.mpr ⟨a,ne,fun d => no d c⟩,b⟩,c⟩
  intro m
  obtain ⟨a,b⟩ := mem_neighbors.mp m
  exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp a).2,b⟩

theorem twin_cut (h : Thin A univ 8) (i : v ∈ dual A univ u)
    (du : (neighborsIn A univ u).card = 6) (dv : (neighborsIn A univ v).card = 6)
    (two : (label A univ u v).card = 2) (first : mass A (dual A univ u) = 166)
    (full : ∀ z ∈ exclusiveNeighbors A v u, (neighborsIn A univ z).card = 8) :
    TwinCut A u v := by
  have j : u ∈ dual A univ v :=
    mem_dual.mpr ⟨mem_univ _,(mem_dual.mp i).2.1.symm,fun e => (mem_dual.mp i).2.2 e.symm⟩
  have l := degree_split j
  rw [label_symm A univ v u,two,du] at l
  have r := degree_split i
  rw [two,dv] at r
  have a := dual_size (G := A) (mem_univ u)
  rw [card_univ,Fintype.card_fin] at a
  have b := dual_size (G := A) i
  have n : (dual A (dual A univ u) v).card = 22 := by omega
  have floor := ActiveCuts.RowMasks.CutSearch.floor22 ((h.away (mem_univ u)).away i) n
  have each (z) (m : z ∈ exclusiveNeighbors A v u) :
      (neighborsIn A (dual A univ u) z).card +
        (neighborsIn A (exclusiveNeighbors A u v) z).card = 8 := by
    rw [← lost h i m,degree_split (mem_neighbors.mp m).1,full z m]
  have cost := sum_congr rfl each
  have four : (exclusiveNeighbors A v u).card = 4 := by unfold exclusiveNeighbors; omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,four] at cost
  change rowsum A (dual A univ u) v +
    links A (exclusiveNeighbors A v u) (exclusiveNeighbors A u v) = 4*8 at cost
  have := (h.away (mem_univ u)).mass_split i
  exact ⟨by omega,first,two,by unfold exclusiveNeighbors; omega,four,n,by omega,by omega⟩

end Erdos151.MarkSums.TripleBlocks
