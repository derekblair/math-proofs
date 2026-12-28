import MathProofs.Erdos151.RamseySixReachJoinedEdges

/-! When there are only two distant doubles, four of the neighbors
of the other triple meet the center's neighborhood just once. This
limits the number of edges to the opposite side. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D Z : Finset Point} {x y u : Point}

theorem Reach.single (r : Reach A D x y) (e : A.Adj x y)
    (out : x ∉ D) (out' : y ∉ D) (two : r.far.card = 2)
    (dy : (neighborsIn A univ y).card = 6) (m : u ∈ neighborsIn A D x) :
    (neighborsIn A (neighborsIn A D y) u).card ≤ 1 := by
  let W := neighborsIn A (singles A univ x) y
  let T := neighborsIn A (neighborsIn A D y) u
  obtain ⟨d,a⟩ := mem_neighbors.mp m
  have ne : y ≠ u := fun eq => out' (eq.symm ▸ d)
  have dis : Disjoint W T := by
    refine disjoint_left.mpr fun z i j => ?_
    obtain ⟨w,b⟩ := mem_neighbors.mp i
    have one : (label A univ x z).card = 1 := (mem_filter.mp w).2
    have big : 1 < (label A univ x z).card := one_lt_card.mpr
      ⟨y,mem_label.mpr ⟨mem_univ _,e,b.symm⟩,u,
        mem_label.mpr ⟨mem_univ _,a,(mem_neighbors.mp j).2.symm⟩,ne⟩
    omega
  have sub : insert x (W ∪ T) ⊆ neighborsIn A univ y := by
    intro z i
    rcases mem_insert.mp i with rfl|j
    · exact mem_neighbors.mpr ⟨mem_univ _,e.symm⟩
    refine mem_neighbors.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp j with w|t
    · exact (mem_neighbors.mp w).2
    exact (mem_neighbors.mp (mem_neighbors.mp t).1).2
  have no : x ∉ W ∪ T := by
    intro i
    rcases mem_union.mp i with w|t
    · have j : x ∈ dual A univ x := (mem_filter.mp (mem_neighbors.mp w).1).1
      exact (mem_dual.mp j).2.1 rfl
    exact out (mem_neighbors.mp (mem_neighbors.mp t).1).1
  have cap := card_le_card sub
  rw [card_insert_of_notMem no,card_union_of_disjoint dis,dy] at cap
  have low : 4 ≤ W.card := r.full two e
  change T.card ≤ 1
  omega

theorem joined_deletion (tf : TriangleFreeOn A univ) (size : D.card = 6)
    (e : A.Adj x y) (out : x ∉ D) (out' : y ∉ D) (r : Reach A D x y)
    (dy : (neighborsIn A univ y).card = 6)
    (many : 3 ≤ (neighborsIn A D x).card + (neighborsIn A D y).card) :
    mass A D ≤ 16 ∧ (16 ≤ mass A D →
      (neighborsIn A D x).card = 1 ∧ (neighborsIn A D y).card = 2) := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let Z := D \ (B ∪ C)
  have sub : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have part : Z.card + (B.card + C.card) = 6 := by
    rw [← card_union_of_disjoint (show Disjoint B C from Eight128.apart tf e D)]
    exact (card_sdiff_add_card_eq_card sub).trans size
  have pos : 0 < B.card := r.hit e dy
  obtain ⟨u,i⟩ := card_pos.mp pos
  have inc : neighborsIn A D u ⊆ neighborsIn A (Z ∪ C) u := by
    intro v j
    obtain ⟨d,a⟩ := mem_neighbors.mp j
    refine mem_neighbors.mpr ⟨?_,a⟩
    by_cases m : v ∈ C
    · exact mem_union_right _ m
    refine mem_union_left _ (mem_sdiff.mpr ⟨d,fun k => ?_⟩)
    exact side_ind tf D x i ((mem_union.mp k).resolve_right m) a
  have sides := (card_le_card inc).trans (union_degree A Z C u)
  have cut := six_delete tf size (mem_neighbors.mp i).1
  have far : r.far ⊆ Z := r.misses_sides e
  have missed := r.outside_degree far (mem_neighbors.mp i).2
  have := r.two
  change 3 ≤ B.card + C.card at many
  change mass A D ≤ 16 ∧ (16 ≤ mass A D → B.card = 1 ∧ C.card = 2)
  by_cases two : r.far.card = 2
  · have one : (neighborsIn A C u).card ≤ 1 := r.single e out out' two dy i
    have := r.mild two e
    change B.card + (8 - (neighborsIn A univ y).card) ≤ 3 at this
    omega
  have := card_le_card (show neighborsIn A C u ⊆ C from filter_subset _ _)
  omega

end Erdos151.MarkSums.SixPairs
