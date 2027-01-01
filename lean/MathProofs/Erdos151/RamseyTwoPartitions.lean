import MathProofs.Erdos151.RamseySideCharge
import MathProofs.Erdos151.RamseySideBudget

/-! Two partitions with eight triples have at most 52 places on their
four sides after charging for the copies. A double uses at least one,
a singleton two, and a blank four less its contacts to triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

theorem cost_one {S : Label} (small : S.card ≤ 2) (side : OnSide S K) :
    1 ≤ partitionCost S K := by
  unfold partitionCost entryCost
  rcases side with l|r
  · rw [if_pos (show S.card ≤ 2 ∧ S ⊆ K from ⟨small,l⟩)]
    omega
  rw [if_pos (show S.card ≤ 2 ∧ S ⊆ other K from ⟨small,r⟩)]
  omega

private theorem cost_two (cover : SideCover L K J) (x : Point) (small : (L x).card ≤ 3) :
    1 + 3*zeroWt (L x).card + (if x ∈ once L then 1 else 0) ≤
      (if x ∈ triples L then 1 else 0) + partitionCost (L x) K + partitionCost (L x) J := by
  simp only [zeroWt,mem_once,mem_triple]
  by_cases empty : (L x).card = 0
  · rw [card_eq_zero.mp empty]
    simp [partitionCost,entryCost]
  by_cases one : (L x).card ≤ 1
  · have := cost_one (show (L x).card ≤ 2 by omega) (side_small K one)
    have := cost_one (show (L x).card ≤ 2 by omega) (side_small J one)
    split_ifs <;> omega
  by_cases two : (L x).card ≤ 2
  · rcases cover x with l|r
    · have := cost_one two l
      split_ifs <;> omega
    have := cost_one two r
    split_ifs <;> omega
  split_ifs <;> omega

theorem partition_contacts (h : Rows A L) (small : ∀ x, (L x).card ≤ 3)
    (cover : SideCover L K J) (k : BothSides L K) (j : BothSides L J)
    (dis : Disjoint (block L K) (block L J)) (full : block L K ∪ block L J = triples L) :
    3*(blank L).card + (once L).card + 3*(triples L).card ≤
      50 + links A (blank L) (triples L) := by
  have total := sum_le_sum (s := univ) fun x _ => cost_two cover x (small x)
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have a := partition_charge h k
  have b := partition_charge h j
  have eq := card_union_of_disjoint dis
  have edges := links_split (G := A) (U := blank L) dis
  rw [full] at eq edges
  omega

theorem triple_space (L : Point → Label) :
    (triples L).card + (blank L).card + (once L).card ≤ 34 := by
  have := card_le_card (show triples L ⊆ univ \ (blank L ∪ once L) from by
    intro x i
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    have three := mem_triple.mp i
    simp [blank,mem_once,three])
  have sep : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  have eq := card_sdiff_add_card_eq_card (subset_univ (blank L ∪ once L))
  rw [card_univ,Fintype.card_fin,card_union_of_disjoint sep] at eq
  omega

theorem no_eight127 (h : Rows A L) (m : mass A univ = 254) (floor : 39 ≤ ∑ x, (L x).card)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 76) : False := by
  have p := paired127 h m excess
  obtain ⟨K,J,k,j,dis,full⟩ := p.partitions floor
  have := (side_cover h full p.hit).bound h k.three j.three
  have := partition_contacts h p.small (side_cover h full p.hit) k j dis full
  have := p.size
  have := triple_space L
  have := side_budget h (T := triples L)
    (fun _ i => by rw [mem_triple.mp i] <;> decide) (by omega) (by omega)
  omega

end Erdos151.MarkSums.TripleBlocks
