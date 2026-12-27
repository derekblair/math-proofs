import MathProofs.Erdos151.RamseyThreeWalks
import MathProofs.Erdos151.RamseySevenCenters

/-! A path puts all touched doubles on a single partition.
The two ends already share its center. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.ThreeCharges
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {T D : Finset Point}
  {a b c : Point}

theorem path_places (p : ThreeCharges A L T D) (i : a ∈ T) (j : b ∈ T) (k : c ∈ T)
    (ab : a ≠ b) (ac : A.Adj a c) (bc : A.Adj b c) :
    ((neighborsIn A D a ∪ neighborsIn A D b) ∪ neighborsIn A D c).card ≤ 2 := by
  let S := (neighborsIn A D a ∪ neighborsIn A D b) ∪ neighborsIn A D c
  have sub : S ⊆ D := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)
  have key := p.triple c k
  have all : T ⊆ block L (L c) := by
    have inc : ({a,b,c} : Finset Point) ⊆ T :=
      insert_subset i (insert_subset j (singleton_subset_iff.mpr k))
    have eq := eq_of_subset_of_card_le inc (by
      rw [p.three,card_insert_of_notMem (show a ∉ ({b,c} : Finset Point) by simp [ab,ac.ne]),
        card_pair_eq_two_iff.mpr bc.ne])
    rw [← eq]
    exact insert_subset (on_block key (mem_triple.mpr (p.triple a i))
      (side_opposite p.rows ac (self_block _ _)))
      (insert_subset (on_block key (mem_triple.mpr (p.triple b j))
        (side_opposite p.rows bc (self_block _ _))) (singleton_subset_iff.mpr (self_block _ _)))
  have side (z) (out : z ∉ D \ S) : OnSide (L z) (L c) := by
    by_cases t : z ∈ T
    · exact side_of_block (all t)
    by_cases d : z ∈ D
    · have m : z ∈ S := by by_contra no; exact out (mem_sdiff.mpr ⟨d,no⟩)
      rcases mem_union.mp m with u|v
      · rcases mem_union.mp u with w|w
        · exact side_opposite p.rows (mem_neighbors.mp w).2.symm (all i)
        exact side_opposite p.rows (mem_neighbors.mp w).2.symm (all j)
      exact side_opposite p.rows (mem_neighbors.mp v).2.symm (all k)
    exact side_small _ (p.outside z t d)
  have bound := one_partition p.rows key (D \ S) side
  rw [p.total,sum_congr rfl (fun z u => p.pair z (mem_sdiff.mp u).1),
    sum_const,smul_eq_mul,card_sdiff_of_subset sub,p.four] at bound
  change S.card ≤ 2
  omega

theorem no_path (p : ThreeCharges A L T D) (i : a ∈ T) (j : b ∈ T) (k : c ∈ T)
    (ab : a ≠ b) (ac : A.Adj a c) (bc : A.Adj b c) : False := by
  let X := neighborsIn A D a
  let Y := neighborsIn A D b
  let Z := neighborsIn A D c
  have sep : Disjoint (X ∪ Y) Z := by
    apply disjoint_left.mpr
    intro z m n
    have e := (mem_neighbors.mp n).2
    rcases mem_union.mp m with l|r
    · exact p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) ac (mem_neighbors.mp l).2 e
    exact p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) bc (mem_neighbors.mp r).2 e
  have sub : insert c (X ∩ Y) ⊆ label A univ a b := by
    intro z m
    rcases mem_insert.mp m with rfl|u
    · exact mem_label.mpr ⟨mem_univ _,ac,bc⟩
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp u).1).2,
      (mem_neighbors.mp (mem_inter.mp u).2).2⟩
  have out : c ∉ X ∩ Y :=
    fun u => disjoint_left.mp p.sep k (mem_neighbors.mp (mem_inter.mp u).1).1
  have count := (card_le_card sub).trans (p.overlap i j ab)
  rw [card_insert_of_notMem out] at count
  have places := p.path_places i j k ab ac bc
  rw [card_union_of_disjoint sep] at places
  have mt := LowPairs.mass_bound p.rows.thin.tf T
  have md := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.three] at mt
  rw [p.four] at md
  have := (p.account i j k ab ac.ne bc.ne).1
  have := card_union_add_card_inter X Y
  omega

end Erdos151.MarkSums.ThreeCharges
