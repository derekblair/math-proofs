import MathProofs.Erdos151.RamseyParity104

/-! At 129 edges the neighbors of a six cannot each have only
one possible contact with two disjoint sets of sevens. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Fans105
open Parity104 Parity103

variable {A : SimpleGraph V}

private def sevens (A : SimpleGraph V) := univ.filter fun w => deg A w = 7

private def missed (A : SimpleGraph V) (x y : V) :=
  (neighborsIn A univ x).filter fun v => ∀ u ∈ neighborsIn A (sevens A) y, ¬ A.Adj v u

private theorem join {S T : Finset V} (s : Independent A S) (t : Independent A T)
    (cross : ∀ v ∈ S, ∀ u ∈ T, ¬ A.Adj v u) : Independent A (S ∪ T) := by
  intro v u i j e
  rcases mem_union.mp i with i|i <;> rcases mem_union.mp j with j|j
  · exact s i j e
  · exact cross v i u j e
  · exact cross u j v i e.symm
  · exact t i j e

private theorem at_most_two (h : Thin A univ 8) (size : (sixes A).card = 4)
    (clean : ∀ x ∈ sixes A, ∀ y ∈ neighborsIn A univ x, deg A y = 8)
    {x : V} (i : x ∈ sixes A)
    (only : ∀ v ∈ neighborsIn A univ x, ∀ z ∈ sixes A, A.Adj v z → z = x)
    (y : V) (hy : deg A y = 7) (cy : 3 ≤ (neighborsIn A (sevens A) y).card) :
    (missed A x y).card ≤ 2 := by
  let S := (sixes A).erase x
  let U := neighborsIn A (sevens A) y
  let M := missed A x y
  have six (v) (j : v ∈ S) : deg A v = 6 := (mem_filter.mp (mem_erase.mp j).2).2
  have seven (v) (j : v ∈ U) : deg A v = 7 := (mem_filter.mp (mem_neighbors.mp j).1).2
  have eight (v) (j : v ∈ M) := clean x i v (mem_filter.mp j).1
  have out (v) (j : v ∈ S) (w) (e : A.Adj v w) : deg A w = 8 :=
    clean v (mem_erase.mp j).2 w (mem_neighbors.mpr ⟨mem_univ _,e⟩)
  have left : Independent A S := by
    intro v w j k e
    exact (by decide : (8 : ℕ) ≠ 6) ((out v j w e).symm.trans (six w k))
  have middle : Independent A U :=
    neighbors_independent (h.restrict (subset_univ (sevens A))).tf
      (mem_filter.mpr ⟨mem_univ y,hy⟩)
  have both := join left middle (by
    intro v j w k e
    exact (by decide : (8 : ℕ) ≠ 7) ((out v j w e).symm.trans (seven w k)))
  have right : Independent A M :=
    (neighbors_independent h.tf (mem_univ x)).subset (filter_subset _ _)
  have all := join right both (by
    intro v j w k e
    rcases mem_union.mp k with u|u
    · exact (mem_erase.mp u).1 (only v (mem_filter.mp j).1 w (mem_erase.mp u).2 e)
    exact (mem_filter.mp j).2 w u e)
  have dis : Disjoint S U := disjoint_left.mpr fun v j k => by
    have := six v j
    have := seven v k
    omega
  have apart : Disjoint M (S ∪ U) := by
    apply disjoint_left.mpr
    intro v j k
    have := eight v j
    rcases mem_union.mp k with u|u
    · have := six v u
      omega
    have := seven v u
    omega
  have bound := h.cap _ (subset_univ _) all
  have n : S.card = 3 := by
    unfold S
    rw [card_erase_of_mem i,size]
  rw [card_union_of_disjoint apart,card_union_of_disjoint dis,n] at bound
  change 3 ≤ U.card at cy
  change M.card ≤ 2
  omega

theorem impossible (h : Thin A univ 8) (size : (sixes A).card = 4)
    (clean : ∀ x ∈ sixes A, ∀ y ∈ neighborsIn A univ x, deg A y = 8)
    (unique : ∀ x ∈ sixes A, ∀ y ∈ neighborsIn A univ x,
      (∀ z ∈ sixes A, A.Adj y z → z = x) ∧
      (neighborsIn A (univ.filter fun w => deg A w = 7) y).card ≤ 1)
    (y z : V) (hy : deg A y = 7) (hz : deg A z = 7) (edge : A.Adj y z)
    (cy : 3 ≤ (neighborsIn A (univ.filter fun w => deg A w = 7) y).card)
    (cz : 3 ≤ (neighborsIn A (univ.filter fun w => deg A w = 7) z).card) : False := by
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (sixes A).card by omega)
  have only (v) (j : v ∈ neighborsIn A univ x) := (unique x i v j).1
  have left := at_most_two h size clean i only y hy cy
  have right := at_most_two h size clean i only z hz cz
  have cover : neighborsIn A univ x ⊆ missed A x y ∪ missed A x z := by
    intro v j
    by_cases hit : ∃ w ∈ neighborsIn A (sevens A) y, A.Adj v w
    · obtain ⟨w,k,e⟩ := hit
      refine mem_union_right _ (mem_filter.mpr ⟨j,?_⟩)
      intro u l f
      have eq : w = u := card_le_one_iff.mp (unique x i v j).2
        (mem_neighbors.mpr ⟨(mem_neighbors.mp k).1,e⟩)
        (mem_neighbors.mpr ⟨(mem_neighbors.mp l).1,f⟩)
      subst u
      exact h.tf (mem_univ y) (mem_univ z) (mem_univ w) edge
        (mem_neighbors.mp k).2 (mem_neighbors.mp l).2
    exact mem_union_left _ (mem_filter.mpr ⟨j,fun w k e => hit ⟨w,k,e⟩⟩)
  have six : (neighborsIn A univ x).card = 6 := (mem_filter.mp i).2
  have := (card_le_card cover).trans (card_union_le _ _)
  omega

end Erdos151.Fans105
