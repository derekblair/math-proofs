import MathProofs.Erdos151.RamseyPairedBlocks
import MathProofs.Erdos151.RamseyTripleExterior

/-! Count a nontriple on every side containing its label. The vertices
missed by the copies satisfy a Ramsey bound. Only blanks can be charged
to an edge instead. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

def entryCost (S K : Label) := if S.card ≤ 2 ∧ S ⊆ K then 1 else 0

private theorem kept_cost (h : Rows A L) (k : K.card = 3)
    (size : 1 ≤ (cls L K).card ∧ (cls L K).card ≤ 4) :
    (kept A L K).card + 4*(cls L K).card ≤ 21 := by
  have cap := adjoin_class (U := kept A L K) (n := 6 - (cls L K).card) h k
    (by omega) (fun _ i => (mem_filter.mp i).2)
  have order := (edge_bounds (6 - (cls L K).card) (by omega) cap).1
  have bound (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ 4) : cutoff (6-r) + 4*r ≤ 22 := by
    interval_cases r <;> decide
  have := bound _ size.1 size.2
  omega

theorem side_charge (h : Rows A L) (k : K.card = 3)
    (size : 1 ≤ (cls L K).card ∧ (cls L K).card ≤ 4) :
    (∑ x, entryCost (L x) K) + 4*(cls L K).card ≤ 21 + links A (blank L) (cls L K) := by
  have each (x : Point) (_ : x ∈ univ) :
      entryCost (L x) K ≤ (if x ∈ kept A L K then 1 else 0) +
        (if x ∈ blank L then (neighborsIn A (cls L K) x).card else 0) := by
    unfold entryCost
    split
    next ok =>
      by_cases yes : x ∈ kept A L K
      · rw [if_pos yes]
        omega
      have z : x ∈ blank L := mem_filter.mpr ⟨mem_univ _,by
        by_contra! pos
        exact yes (kept_nonblank h ok.1 (by omega) ok.2)⟩
      have pos : (neighborsIn A (cls L K) x).Nonempty := by
        by_contra no
        exact yes (mem_filter.mpr ⟨mem_univ _,ok.1,ok.2,fun y j e =>
          no ⟨y,mem_neighbors.mpr ⟨j,e⟩⟩⟩)
      rw [if_pos z]
      have := card_pos.mpr pos
      omega
    exact Nat.zero_le _
  have total := sum_le_sum each
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,
    ← sum_filter,filter_mem_eq_inter,univ_inter] at total
  have := kept_cost h k size
  unfold links
  omega

def partitionCost (S K : Label) := entryCost S K + entryCost S (other K)

theorem partition_charge (h : Rows A L) (s : BothSides L K) :
    (∑ x, partitionCost (L x) K) + 4*(block L K).card ≤ 42 + links A (blank L) (block L K) := by
  have left := side_charge h s.three s.left
  have right := side_charge h (other_three s.three) s.right
  have ne : K ≠ other K := by
    intro e
    have u : (0 : Fin 6) ∈ K ↔ (0 : Fin 6) ∈ other K := by rw [← e]
    rw [mem_other] at u
    tauto
  unfold partitionCost
  rw [sum_add_distrib,block_size,block,links_split (cls_disjoint ne)]
  omega

end Erdos151.MarkSums.TripleBlocks
