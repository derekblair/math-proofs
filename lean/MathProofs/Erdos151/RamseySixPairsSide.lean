import MathProofs.Erdos151.RamseySixPairsCosts

/-! A triple on a side with at least eleven private vertices cannot meet a blank cheaply. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C Z : Finset Point}
  {x y z : Point} {K : Label}

theorem Data.full_hit (p : Data A L D) (k : (L x).card = 3)
    (hit : 1 ≤ (neighborsIn A (blank L) x).card) {a : Fin 6}
    (i : a ∈ L x) (full : (group L a).card = 4) :
    7 ≤ links A (blank L) (row L a) := by
  have sub : insert x (group L a) ⊆ row L a := by
    intro y m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp m with rfl|j
    · exact i
    rw [(mem_filter.mp j).2]
    simp
  have out : x ∉ group L a := by
    intro j
    rw [(mem_filter.mp j).2,card_singleton] at k
    omega
  have cap := links_mono (G := A) (U := blank L) sub
  have eq : links A (insert x (group L a)) (blank L) =
      (neighborsIn A (blank L) x).card + links A (group L a) (blank L) := by
    simp only [links,sum_insert out]
  rw [eq,links_flip A (group L a),links_flip A (row L a)] at cap
  have := p.rows.full_contacts full
  have := p.five
  omega

theorem Data.hit_cost (p : Data A L D) (k : (L x).card = 3)
    (many : 11 ≤ privateSum L (L x)) (hit : 1 ≤ (neighborsIn A (blank L) x).card) :
    37 ≤ bill A L := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      (group L a).card + 2 + (if a ∈ L x then (group L a).card else 0) ≤
      links A (blank L) (row L a) + (if a ∈ L x then 3 else 0) := by
    have := p.rows.private_cap a
    have := p.five
    have floor := row_contact_floor p.rows p.covers a
    by_cases i : a ∈ L x
    · rw [if_pos i,if_pos i]
      split at floor
      next full => have := p.full_hit k hit i full; omega
      omega
    rw [if_neg i,if_neg i]
    split at floor <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,← Frozen.private_total,p.count,k] at total
  have spent := single_le_sum
    (f := fun w => (neighborsIn A (blank L) w).card * extra (L w).card)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [k,show extra 3 = 2 by rfl] at spent
  change _ ≤ blankLoad A L at spent
  unfold privateSum at many
  unfold bill
  omega

theorem Data.side_cost (p : Data A L D) (cheap : bill A L ≤ 36) (k : (L x).card = 3) :
    privateSum L (L x) + (insidePairs L D (L x)).card ≤ 12 := by
  by_contra! big
  have slots := side_slots p.rows p.two k
  let S := (L x).biUnion (group L)
  let T := insidePairs L D (L x)
  have sg (z) (m : z ∈ S) : (L z).card = 1 ∧ L z ⊆ L x := by
    obtain ⟨a,i,j⟩ := mem_biUnion.mp m
    rw [(mem_filter.mp j).2]
    exact ⟨card_singleton _,singleton_subset_iff.mpr i⟩
  have tg (z) (m : z ∈ T) : (L z).card = 2 := p.two z (mem_filter.mp m).1
  have thin : Thin A (blank L ∪ (S ∪ T)) 5 := by
    have pos := card_pos.mpr (show (cls L (L x)).Nonempty from ⟨x,mem_cls.mpr rfl⟩)
    apply adjoin_class (n := 5) p.rows k (by omega)
    intro z m
    rcases mem_union.mp m with i|j
    · have zero : (L z).card = 0 := (mem_filter.mp i).2
      refine ⟨by omega,by rw [card_eq_zero.mp zero]; exact empty_subset _,?_⟩
      intro y l e
      have hit := card_pos.mpr (show (neighborsIn A (blank L) y).Nonempty from
        ⟨z,mem_neighbors.mpr ⟨i,e.symm⟩⟩)
      have eq := mem_cls.mp l
      have cost := p.hit_cost (x := y) (by rw [eq,k]) (by rw [eq]; omega) hit
      omega
    rcases mem_union.mp j with i|i
    · obtain ⟨u,v⟩ := sg z i
      exact (mem_filter.mp (kept_nonblank (x := z) p.rows (by omega) (by omega) v)).2
    have u := tg z i
    exact (mem_filter.mp (kept_nonblank (x := z) (K := L x) p.rows (by omega)
      (by omega) (mem_filter.mp i).2)).2
  have dis : Disjoint S T := disjoint_left.mpr fun z i j => by
    have := (sg z i).1
    have := tg z j
    omega
  have away : Disjoint (blank L) (S ∪ T) := by
    refine disjoint_left.mpr fun z i j => ?_
    have zero : (L z).card = 0 := (mem_filter.mp i).2
    rcases mem_union.mp j with u|u
    · have := (sg z u).1; omega
    have := tg z u
    omega
  have cuts : (L x : Set (Fin 6)).PairwiseDisjoint (group L) :=
    fun _ _ _ _ ne => groups_disjoint ne
  have size : S.card = privateSum L (L x) := card_biUnion cuts
  have bound := thin.excludes (ramsey_six _)
  rw [card_union_of_disjoint away,card_union_of_disjoint dis,size,p.five] at bound
  unfold T at bound
  omega

end Erdos151.MarkSums.SixPairs
