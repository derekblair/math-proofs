import MathProofs.Erdos151.RamseySixSeparate

/-! A nonedge of a triangle-free six-set with at least eight edges.
If its ends have fewer than two common neighbors, their two sides
are disjoint pairs with every crossing edge present. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.PairSquare

variable {A : SimpleGraph Point} {D W B C : Finset Point} {x y : Point}

private theorem separate (tf : TriangleFreeOn A univ) (size : W.card = 4)
    (sb : B ⊆ W) (sc : C ⊆ W) (ib : Independent A B) (ic : Independent A C)
    (small : (B ∩ C).card ≤ 1) (many : 16 ≤ mass A W + 2*(B.card+C.card)) :
    Disjoint B C := by
  by_contra hit
  obtain ⟨z,i,j⟩ := not_disjoint_iff.mp hit
  have sub : ({z} : Finset Point) ⊆ W := singleton_subset_iff.mpr (sb i)
  have parts := links_join (G := A) (show Disjoint (W \ {z}) {z} from sdiff_disjoint)
  have zero : mass A {z} = 0 := links_independent (ActiveCuts.one_independent A z)
  rw [sdiff_union_of_subset sub,zero,links_flip A (W \ {z}) {z},links,sum_singleton] at parts
  have cap := LowPairs.mass_bound tf (W \ {z})
  rw [card_sdiff_of_subset sub,size,card_singleton] at cap
  have inc : neighborsIn A (W \ {z}) z ⊆ W \ (B ∪ C) := by
    intro w m
    obtain ⟨d,e⟩ := mem_neighbors.mp m
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp d).1,fun t =>
      (mem_union.mp t).elim (fun a => ib i a e) (fun b => ic j b e)⟩
  have count := card_le_card inc
  rw [card_sdiff_of_subset (union_subset sb sc)] at count
  have := card_union_add_card_inter B C
  have := card_le_card (union_subset sb sc)
  omega

private theorem complete (size : W.card = 4) (sb : B ⊆ W) (sc : C ⊆ W)
    (ib : Independent A B) (ic : Independent A C) (dis : Disjoint B C)
    (lb : 2 ≤ B.card) (lc : 2 ≤ C.card) (many : 16 ≤ mass A W + 2*(B.card+C.card)) :
    B.card = 2 ∧ C.card = 2 ∧ ∀ b ∈ B, ∀ c ∈ C, A.Adj b c := by
  have sub := union_subset sb sc
  have := card_le_card sub
  have := card_union_of_disjoint dis
  have twoB : B.card = 2 := by omega
  have twoC : C.card = 2 := by omega
  have full := eq_of_subset_of_card_le sub (by omega)
  have split := links_join (G := A) dis
  rw [full,← links_self A B,← links_self A C,links_independent ib,links_independent ic] at split
  refine ⟨twoB,twoC,?_⟩
  intro b i c j
  have cap (u) (_ : u ∈ B) : (neighborsIn A C u).card ≤ C.card :=
    card_le_card (filter_subset _ _)
  have eq : neighborsIn A C b = C := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    by_contra! low
    have t := sum_lt_sum cap ⟨b,i,low⟩
    rw [sum_const,smul_eq_mul,twoB,twoC] at t
    unfold links at split
    omega
  exact (mem_neighbors.mp (eq.symm.subset j)).2

theorem square (tf : TriangleFreeOn A univ) (size : D.card = 6) (m : 16 ≤ mass A D)
    (u : x ∈ D) (v : y ∈ D) (ne : x ≠ y) (no : ¬ A.Adj x y)
    (few : (label A D x y).card < 2) :
    (neighborsIn A D x).card = 2 ∧ (neighborsIn A D y).card = 2 ∧
    ∀ b ∈ neighborsIn A D x, ∀ c ∈ neighborsIn A D y, A.Adj b c := by
  let W := D \ {x,y}
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  have pair : ({x,y} : Finset Point) ⊆ D := insert_subset u (singleton_subset_iff.mpr v)
  have four : W.card = 4 := by
    unfold W
    rw [card_sdiff_of_subset pair,size,card_pair_eq_two_iff.mpr ne]
  have sb : B ⊆ W := by
    intro z j
    obtain ⟨d,e⟩ := mem_neighbors.mp j
    refine mem_sdiff.mpr ⟨d,?_⟩
    rw [mem_insert,mem_singleton]
    exact fun t => t.elim e.ne.symm (fun a => no (a ▸ e))
  have sc : C ⊆ W := by
    intro z j
    obtain ⟨d,e⟩ := mem_neighbors.mp j
    refine mem_sdiff.mpr ⟨d,?_⟩
    rw [mem_insert,mem_singleton]
    exact fun t => t.elim (fun a => no (a ▸ e.symm)) e.ne.symm
  have bx : neighborsIn A W x = B :=
    Subset.antisymm (filter_subset_filter _ sdiff_subset)
      (fun _ j => mem_neighbors.mpr ⟨sb j,(mem_neighbors.mp j).2⟩)
  have cy : neighborsIn A W y = C :=
    Subset.antisymm (filter_subset_filter _ sdiff_subset)
      (fun _ j => mem_neighbors.mpr ⟨sc j,(mem_neighbors.mp j).2⟩)
  have split := links_join (G := A) (show Disjoint W {x,y} from sdiff_disjoint)
  rw [show W ∪ {x,y} = D from sdiff_union_of_subset pair,DoubleSides.nonedge_mass no,
    links_flip A W {x,y},links,sum_pair ne,bx,cy,add_zero] at split
  have many := m.trans split.le
  have both : B ∩ C ⊆ label A D x y := by
    intro z j
    obtain ⟨a,b⟩ := mem_inter.mp j
    exact mem_label.mpr ⟨(mem_neighbors.mp a).1,(mem_neighbors.mp a).2,(mem_neighbors.mp b).2⟩
  have small := (card_le_card both).trans (show (label A D x y).card ≤ 1 by omega)
  have ib := DoubleSides.side_ind tf D x
  have ic := DoubleSides.side_ind tf D y
  have dis := separate tf four sb sc ib ic small many
  have := DoubleSides.six_delete tf size u
  have := DoubleSides.six_delete tf size v
  exact complete four sb sc ib ic dis (by omega) (by omega) many

end Erdos151.MarkSums.PairSquare
