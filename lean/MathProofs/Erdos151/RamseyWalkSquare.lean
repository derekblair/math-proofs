import MathProofs.Erdos151.RamseyWalkBlocks
import MathProofs.Erdos151.RamseyCutSquares

/-! In a square of triples the four vertices require at least
24 units. Outside the square no vertex can pay twice. Thus
at most four units remain for labels crossing the partition. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label} {x : Point}

def outside (L : Point → Label) (K : Label) := univ.filter fun y => ¬ OnSide (L y) K

theorem off (p : Five A L) (i : x ∈ outside L K) :
    x ∉ block L K ∧ (neighborsIn A (block L K) x).card = 0 ∧ 2 ≤ (L x).card := by
  have n := (mem_filter.mp i).2
  refine ⟨fun j => n (side_of_block j),?_,
    show 1 < (L x).card from lt_of_not_ge fun u => n (side_small K u)⟩
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro y j
  obtain ⟨m,e⟩ := mem_neighbors.mp j
  exact n (side_opposite p.rows e m)

theorem one (p : Five A L) (k : K.card = 3) :
    (∑ y, (L y).card) ≤ 36 + ∑ y ∈ outside L K, (L y).card := by
  apply one_partition p.rows k
  intro y i
  by_contra n
  exact i (mem_filter.mpr ⟨mem_univ _,n⟩)

theorem square (p : Five A L) (k : K.card = 3)
    (four : (block L K).card = 4) (eight : mass A (block L K) = 8) :
    (∑ y, (L y).card) ≤ 44 := by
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
      2*((neighborsIn A B y).card * loss A y) + (if y ∈ outside L K then (L y).card else 0) ≤
        2*loss A y + 4*(if y ∈ B then 1 else 0) := by
    by_cases i : y ∈ outside L K
    · obtain ⟨out,n,d⟩ := p.off i
      change (neighborsIn A B y).card = 0 at n
      rw [if_pos i,if_neg out,n,zero_mul]
      have := p.rows.degree y
      unfold loss
      omega
    rw [if_neg i]
    by_cases j : y ∈ B
    · rw [if_pos j,(square_opposite p.rows.thin four inside j).1,loss,
        mem_sixes.mp (p.sub (sub j))] <;> decide
    have lim := Nat.mul_le_mul_right (loss A y) (four_exterior p.rows.thin four low inside j)
    rw [if_neg j]
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,mul_one,show B.card = 4 from four] at total
  have need := sum_le_sum (s := B) fun _ i => p.triple (sub i)
  rw [sum_const,smul_eq_mul,show B.card = 4 from four,TripleWalks.by_middle] at need
  have eq := sum_congr (s₁ := univ) rfl fun z j => Nat.sub_add_cancel (p.rows.thin.deg j)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at eq
  have := p.edges
  unfold mass at this
  have := p.one k
  unfold loss at total need
  omega

end Erdos151.MarkSums.WalkDeficit.Five
