import MathProofs.Erdos151.RamseyOppositeFive

/-! Outside a square block the fifth triple needs an extra unit
of loss in addition to the four charged to crossing labels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

theorem no_square (p : Five A L) (k : K.card = 3)
    (four : (block L K).card = 4) (eight : mass A (block L K) = 8) :
    False := by
  let B := block L K
  have sub : B ⊆ triples L := block_sub k
  have inside (y) (i : y ∈ B) : 2 ≤ (neighborsIn A B y).card := by
    have cap := LowPairs.mass_bound p.rows.thin.tf (B.erase y)
    rw [card_erase_of_mem i,show B.card = 4 from four] at cap
    have cut := mass_erase A i
    have same : @Finset.erase Point (fun u v => Classical.propDecidable (u = v))
        B y = B.erase y := by ext; simp only [mem_erase]
    rw [same,show mass A B = 8 from eight] at cut
    omega
  have low (y) (i : y ∈ B) := (mem_sixes.mp (p.sub (sub i))).le
  have each (y : Point) (_ : y ∈ univ) :
      (neighborsIn A B y).card * loss A y + (if y ∈ outside L K then 1 else 0) +
        (if y ∈ triples L then 1 else 0) ≤
        loss A y + 3*(if y ∈ B then 1 else 0) := by
    by_cases i : y ∈ outside L K
    · obtain ⟨out,n,d⟩ := p.off i
      change (neighborsIn A B y).card = 0 at n
      rw [if_pos i,if_neg out,n,zero_mul]
      have := p.rows.degree y
      simp only [mem_triple,loss]
      split_ifs <;> omega
    rw [if_neg i]
    by_cases j : y ∈ B
    · rw [if_pos j,if_pos (sub j),(square_opposite p.rows.thin four inside j).1,loss,
        mem_sixes.mp (p.sub (sub j))] <;> decide
    by_cases t : y ∈ triples L
    · have none : (neighborsIn A B y).card = 0 := by
        by_contra pos
        obtain ⟨z,m⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
        have side := side_opposite (K := K) p.rows (mem_neighbors.mp m).2 (mem_neighbors.mp m).1
        apply j
        rw [mem_block]
        have := mem_triple.mp t
        have := other_three k
        exact side.imp (fun u => eq_of_subset_of_card_le u (by omega))
          (fun u => eq_of_subset_of_card_le u (by omega))
      rw [none,zero_mul,loss,mem_sixes.mp (p.sub t)]
      omega
    have lim := Nat.mul_le_mul_right (loss A y) (four_exterior p.rows.thin four low inside j)
    rw [if_neg j,if_neg t]
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,mul_one,p.size,show B.card = 4 from four] at total
  have need := sum_le_sum (s := B) fun _ i => p.triple (sub i)
  rw [sum_const,smul_eq_mul,show B.card = 4 from four,TripleWalks.by_middle] at need
  have eq := sum_congr (s₁ := univ) rfl fun z j => Nat.sub_add_cancel (p.rows.thin.deg j)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at eq
  have := p.edges
  unfold mass at this
  have bound := outside_cost p.rows k (.inl four) (by omega)
  unfold loss at total need
  omega

end Erdos151.MarkSums.WalkDeficit.Five
