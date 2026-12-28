import MathProofs.Erdos151.RamseySixReach

/-! The closed neighborhoods of two nonadjacent vertices of degree
five are disjoint. The other 22 vertices must all have degree eight,
so every double lies on one of the two sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point}
  {x y : Point}

theorem Data.five_cover (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (ne : x ≠ y) (no : ¬ A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (dy : (neighborsIn A univ y).card = 5) :
    Disjoint (neighborsIn A D x) (neighborsIn A D y) ∧
      neighborsIn A D x ∪ neighborsIn A D y = D := by
  let X := neighborsIn A univ x
  let Y := neighborsIn A univ y
  have sep : Disjoint X Y := by
    refine disjoint_left.mpr fun v i j => ?_
    have pos := card_pos.mpr (show (label A univ x y).Nonempty from
      ⟨v,mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp i).2,(mem_neighbors.mp j).2⟩⟩)
    have := LowPairs.common p.rows.thin ne dx.le dy.le (by omega)
    omega
  have out : Disjoint (X ∪ Y) ({x,y} : Finset Point) := by
    refine disjoint_left.mpr fun v i j => ?_
    rw [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl <;> rcases mem_union.mp i with k|k
    · exact (mem_neighbors.mp k).2.ne rfl
    · exact no (mem_neighbors.mp k).2.symm
    · exact no (mem_neighbors.mp k).2
    exact (mem_neighbors.mp k).2.ne rfl
  refine ⟨sep.mono (filter_subset_filter _ (subset_univ D))
    (filter_subset_filter _ (subset_univ D)),?_⟩
  apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
  intro z i
  by_contra miss
  let S := (X ∪ Y) ∪ {x,y}
  have size : S.card = 12 := by
    unfold S
    rw [card_union_of_disjoint out,card_union_of_disjoint sep,card_pair_eq_two_iff.mpr ne,
      show X.card = 5 from dx,show Y.card = 5 from dy]
  have inside : z ∈ univ \ S := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun j => ?_⟩
    rcases mem_union.mp j with u|u
    · apply miss
      rcases mem_union.mp u with k|k
      · exact mem_union_left _ (mem_neighbors.mpr ⟨i,(mem_neighbors.mp k).2⟩)
      exact mem_union_right _ (mem_neighbors.mpr ⟨i,(mem_neighbors.mp k).2⟩)
    rw [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl
    · exact p.out a i
    exact p.out b i
  have cap (v) (_ : v ∈ univ \ S) : (neighborsIn A univ v).card ≤ 8 :=
    p.rows.thin.deg (mem_univ v)
  have strict := sum_lt_sum cap ⟨z,inside,by have := p.low z i; omega⟩
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ S),card_univ,
    Fintype.card_fin,size] at strict
  have total : (∑ v ∈ univ \ S, (neighborsIn A univ v).card) +
      (∑ v ∈ (X ∪ Y) ∪ {x,y}, (neighborsIn A univ v).card) = mass A univ :=
    sum_sdiff (f := fun v => (neighborsIn A univ v).card) (subset_univ S)
  rw [sum_union out,sum_union sep,sum_pair ne,dx,dy] at total
  change (∑ v ∈ univ \ S, (neighborsIn A univ v).card) +
    (rowsum A univ x + rowsum A univ y + (5 + 5)) = mass A univ at total
  have left := (distant_five p.rows.thin dx).2
  have right := (distant_five p.rows.thin dy).2
  omega

theorem Data.five_miss (p : Data A L D) (hi : mass A univ ≤ 260)
    (dx : (neighborsIn A univ x).card = 5)
    (outside : ∀ v, v ∉ D → v ≠ x → v ≠ y → (neighborsIn A univ v).card = 8)
    (cover : neighborsIn A D x ∪ neighborsIn A D y = D) :
    ∃ z ∈ neighborsIn A D y, (neighborsIn A (neighborsIn A D x) z).card = 0 := by
  have many := (far_count p.rows.thin hi dx).1
  obtain ⟨z,m,diff⟩ := exists_mem_ne (show 1 < (distant A univ x).card from many) y
  obtain ⟨_,out,miss⟩ := mem_dual.mp (mem_filter.mp m).1
  have inD : z ∈ D := by
    by_contra k
    have := distant_degree p.rows.thin m
    have := outside z k out diff
    omega
  refine ⟨z,(mem_union.mp (cover.symm.subset inD)).resolve_left
    (fun k => miss (mem_neighbors.mp k).2),?_⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w l
  obtain ⟨s,e⟩ := mem_neighbors.mp l
  exact distant_apart m w (mem_neighbors.mp s).2 e

end Erdos151.MarkSums.SixPairs
