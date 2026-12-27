import MathProofs.Erdos151.RamseyRepeatPath

/-! A repeat at a and b leaves the other endpoint c uncharged.
But with all doubles covered, its common neighbors with the
repeated double force degree six at c. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.ThreeCharges
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {T D : Finset Point}
  {a b c d : Point}

theorem repeat_cost (p : ThreeCharges A L T D) (i : a ∈ T) (k : c ∈ T)
    (ac : A.Adj a c) (da : A.Adj a d) (db : A.Adj b d) (v : d ∈ D)
    (full : D ⊆ (neighborsIn A D a ∪ neighborsIn A D b) ∪ neighborsIn A D c)
    (edges : mass A D = 8) : 1 ≤ extraCost A L c := by
  have tf := p.rows.thin.tf
  have sub : insert a (neighborsIn A D d) ⊆ label A univ c d := by
    intro z m
    rcases mem_insert.mp m with rfl|u
    · exact mem_label.mpr ⟨mem_univ _,ac.symm,da.symm⟩
    obtain ⟨j,e⟩ := mem_neighbors.mp u
    rcases mem_union.mp (full j) with l|r
    · rcases mem_union.mp l with q|q
      · exact (tf (mem_univ _) (mem_univ _) (mem_univ _) da (mem_neighbors.mp q).2 e).elim
      exact (tf (mem_univ _) (mem_univ _) (mem_univ _) db (mem_neighbors.mp q).2 e).elim
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp r).2,e⟩
  have count := card_le_card sub
  rw [card_insert_of_notMem (show a ∉ neighborsIn A D d from
    fun m => disjoint_left.mp p.sep i (mem_neighbors.mp m).1)] at count
  have rest := LowPairs.mass_bound tf (D.erase d)
  rw [card_erase_of_mem v,p.four] at rest
  have low : (neighborsIn A univ d).card ≤ 7 := by
    have := p.rows.degree d
    have := p.pair d v
    omega
  have ne : c ≠ d := fun eq => disjoint_left.mp p.sep k (eq.symm ▸ v)
  have := LowPairs.common p.rows.thin ne (p.degree c k) low (by omega)
  have := mass_erase A v
  omega

theorem one_edge (p : ThreeCharges A L T D) (i : a ∈ T) (j : b ∈ T) (k : c ∈ T)
    (ab : a ≠ b) (bc : b ≠ c) (ac : A.Adj a c) (few : mass A T ≤ 2)
    (side : Disjoint (neighborsIn A D b) (neighborsIn A D c)) : False := by
  let X := neighborsIn A D a
  let Y := neighborsIn A D b
  let Z := neighborsIn A D c
  have dis : Disjoint X Z := disjoint_left.mpr fun z m n =>
    p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ z) ac
      (mem_neighbors.mp m).2 (mem_neighbors.mp n).2
  have sep := disjoint_union_left.mpr ⟨dis,side⟩
  have cover : (X ∪ Y) ∪ Z ⊆ D := union_subset
    (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have cap := card_le_card cover
  have eq := card_union_of_disjoint sep
  have sum := card_union_add_card_inter X Y
  have cost := (card_le_card (show X ∩ Y ⊆ label A univ a b from fun _ m =>
    mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,
      (mem_neighbors.mp (mem_inter.mp m).2).2⟩)).trans (p.overlap i j ab)
  have bound := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.four] at bound
  obtain ⟨need,paid⟩ := p.account i j k ab ac.ne bc
  have := p.four
  have full := eq_of_subset_of_card_le cover (by omega)
  obtain ⟨d,m⟩ := card_pos.mp (show 0 < (X ∩ Y).card by omega)
  obtain ⟨v,da⟩ := mem_neighbors.mp (mem_inter.mp m).1
  have db := (mem_neighbors.mp (mem_inter.mp m).2).2
  have := p.repeat_cost i k ac da db v full.symm.subset (by omega)
  omega

end Erdos151.MarkSums.ThreeCharges
