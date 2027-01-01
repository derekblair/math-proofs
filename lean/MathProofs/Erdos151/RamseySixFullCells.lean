import MathProofs.Erdos151.RamseySixOverlap

/-! Equality in the two-partition row count after setting aside one double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Tight

theorem orient (j : J.card = 3) (miss : ¬ OnSide J K) :
    (K ∩ J).card = 2 ∨ (other K ∩ J).card = 2 := by
  have small {H : Label} (out : ¬ J ⊆ H) : (J ∩ H).card ≤ 2 := by
    by_contra! big
    have same := eq_of_subset_of_card_le (show J ∩ H ⊆ J from inter_subset_left) (by omega)
    exact out (by rw [← same]; exact inter_subset_right)
  have := small (H := K) (fun u => miss (.inl u))
  have := small (H := other K) (fun u => miss (.inr u))
  have := cell_partition J K
  rw [inter_comm K J,inter_comm (other K) J]
  omega

theorem grid_limit (p : Tight A L) (k : K.card = 3) (j : J.card = 3) (miss : ¬ OnSide J K)
    (cover : block L K ∪ block L J = triples L) : (fit L K).card + (fit L J).card ≤ 9 := by
  rcases orient j miss with h|h
  · exact (Grid.bound ⟨k,j,h,cover⟩ p).1
  have g : Grid L (other K) J := ⟨other_three k,j,h,by rw [block_other,cover]⟩
  have t := (g.bound p).1
  rw [pool_split,other_other,add_comm (pool L (other K)).card,← pool_split] at t
  exact t

set_option maxHeartbeats 800000 in
theorem Grid.saturation (g : Grid L K J) (p : Tight A L)
    (one : (outerD L K J).card = 1) {a : Fin 6} (i : a ∈ K ∩ J)
    (emptyJ : ∀ z ∈ triples L, ¬ OnSide (L z) K → a ∈ L z → False) :
    ∃ z ∈ fit L J, z ∉ fit L K ∧ a ∈ L z := by
  let S := univ \ outerD L K J
  let B := (K ∩ J) ∪ (other K ∩ other J)
  let r := fun b => (S.filter fun x => b ∈ L x).card
  have dis : Disjoint (K ∩ J) (other K ∩ other J) := disjoint_left.mpr fun b l h =>
    mem_other.mp (mem_inter.mp h).1 (mem_inter.mp l).1
  have size : B.card = 4 := by unfold B; rw [card_union_of_disjoint dis,g.size,g.flip.size]
  have sides (x) (m : x ∈ S) : OnSide (L x) K ∨ OnSide (L x) J := by
    by_cases l : OnSide (L x) K
    · exact .inl l
    right
    by_contra h
    have d := (off_double p.toProfile g.k g.j g.cover l h).1
    exact (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨d,fun n => (mem_union.mp n).elim
      (fun f => l (mem_filter.mp f).2) (fun f => h (mem_filter.mp f).2)⟩)
  have bound (b : Fin 6) (_ : b ∈ univ) : r b + (if b ∈ B then 1 else 0) ≤ 8 := by
    split
    next j =>
      rcases mem_union.mp j with u|u
      · have h := cell_row_on p.rows g.k g.j sides b u
        rw [g.size] at h
        unfold r
        omega
      have h := cell_row_on (S := S) p.rows g.flip.k g.flip.j
        (fun z m => (sides z m).imp OnSide.flip OnSide.flip) b u
      rw [g.flip.size] at h
      unfold r
      omega
    exact (card_le_card (filter_subset_filter (fun z => b ∈ L z) (subset_univ S))).trans (p.row_le b)
  have full : 7 ≤ r a := by
    by_contra! small
    have t := sum_lt_sum bound
      ⟨a,mem_univ _,by rw [if_pos (show a ∈ B from mem_union_left _ i)]; omega⟩
    have eq : (∑ b, r b) = ∑ z ∈ S, (L z).card := by
      simp only [r,card_filter]
      rw [sum_comm]
      simp
    rw [sum_add_distrib,eq,← card_filter,filter_mem_eq_inter,univ_inter,size,
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at t
    have total : (∑ z ∈ S, (L z).card) + (∑ z ∈ outerD L K J, (L z).card) =
        ∑ z, (L z).card := sum_sdiff (f := fun z => (L z).card) (subset_univ _)
    have two (z) (m : z ∈ outerD L K J) : (L z).card = 2 := mem_two.mp (mem_sdiff.mp m).1
    rw [sum_congr rfl two,sum_const,smul_eq_mul,one] at total
    have := p.low_sum
    omega
  have sub : (S.filter fun z => a ∈ L z) ⊆ row L a := filter_subset_filter _ (subset_univ S)
  have marks := p.rows.marks _ ((p.rows.row_ind a).subset sub)
  unfold r at full
  obtain ⟨b,m,out⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < ((S.filter fun z => a ∈ L z).biUnion L).card by rw [g.k]; omega)
  obtain ⟨z,u,v⟩ := mem_biUnion.mp m
  obtain ⟨s,h⟩ := mem_filter.mp u
  have no : ¬ OnSide (L z) K := fun f => Or.elim f (fun l => out (l v))
    (fun l => mem_other.mp (l h) (mem_inter.mp i).1)
  have j := (sides z s).resolve_left no
  by_cases d : z ∈ twice L
  · exact ⟨z,mem_filter.mpr ⟨d,j⟩,fun q => no (mem_filter.mp q).2,h⟩
  have low : 1 < (L z).card := lt_of_not_ge fun t => no (side_small _ t)
  have t : z ∈ triples L := mem_triple.mpr (by rw [mem_two] at d; have := p.small z; omega)
  exact (emptyJ z t no h).elim

end Tight

end Erdos151.MarkSums.HighSix
