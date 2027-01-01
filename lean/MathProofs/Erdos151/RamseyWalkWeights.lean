import MathProofs.Erdos151.RamseyWalkFive
import MathProofs.Erdos151.RamseyWalkMass

/-! At five units of excess, remove the two units at each of
the five triples. Ten units remain, possibly including a sixth
vertex of degree six. Keep the weight of that vertex equal to two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

structure Five (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  edges : mass A univ = 252
  size : (triples L).card = 5
  floor : ∀ y, 6 ≤ (neighborsIn A univ y).card
  distribution : (sixes A).card = 5 ∨ Balance A

set_option maxHeartbeats 800000 in
theorem excess_low (h : Rows A L) (m : mass A univ = 252) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≤ 68 + (low A).card := by
  have each (y : Point) (_ : y ∈ univ) :
      2*((L y).card + 2*zeroWt (L y).card + (if y ∈ once L then 1 else 0)) +
        smallDeficit 7 (L y).card (neighborsIn A univ y).card ≤
      4 + 2*(if y ∈ low A then 1 else 0) + 2*(if (L y).card = 4 then 1 else 0) := by
    have := h.degree y
    have := min_five h.thin y
    simp only [zeroWt,mem_once,mem_low,smallDeficit]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have packed := quad_deficit h 7
  rw [m] at packed
  unfold quads at packed
  omega

theorem five (h : Rows A L) (m : mass A univ = 252)
    (e : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 73) : Five A L := by
  have := excess_low h m
  obtain ⟨lo,c⟩ := five_or_six h.thin m (by omega)
  have small (y) : (L y).card ≤ 3 := by
    have := h.degree y
    have := lo y
    omega
  have size : (triples L).card = 5 := by have := count_triples small; omega
  exact ⟨h,m,size,lo,c.imp_left And.left⟩

def weight (A : SimpleGraph Point) (L : Point → Label) (y : Point) :=
  if y ∈ triples L then 0 else loss A y

def rest (A : SimpleGraph Point) (L : Point → Label) (y : Point) :=
  ∑ z ∈ neighborsIn A univ y, weight A L z

namespace Five

theorem sub (p : Five A L) : triples L ⊆ sixes A := by
  intro y i
  have := p.rows.degree y
  have := mem_triple.mp i
  exact mem_sixes.mpr (le_antisymm (by omega) (p.floor y))

theorem split_loss (p : Five A L) (y : Point) :
    loss A y = 2*(if y ∈ triples L then 1 else 0) + weight A L y := by
  unfold weight
  by_cases i : y ∈ triples L
  · rw [if_pos i,if_pos i,loss,mem_sixes.mp (p.sub i)]
  simp only [if_neg i,mul_zero,zero_add]

theorem ten (p : Five A L) : ∑ y, weight A L y = 10 := by
  have eq (y : Point) (_ : y ∈ univ) :
      2*(if y ∈ triples L then 1 else 0) + weight A L y + (neighborsIn A univ y).card = 8 := by
    rw [← p.split_loss,loss,Nat.sub_add_cancel (p.rows.thin.deg (mem_univ y))]
  have t := sum_congr rfl eq
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin,p.size] at t
  have := p.edges
  unfold mass at this
  omega

theorem distribute (p : Five A L) (y : Point) :
    (∑ z ∈ neighborsIn A univ y, loss A z) =
      2*(neighborsIn A (triples L) y).card + rest A L y := by
  rw [sum_congr (s₁ := neighborsIn A univ y) rfl (fun z _ => p.split_loss z),
    sum_add_distrib,← mul_sum,restrict_count,rest]

theorem row (p : Five A L) (y : Point) :
    11 + (if y ∈ low A then 1 else 0) ≤
      (neighborsIn A univ y).card + ∑ z ∈ neighborsIn A univ y, loss A z := by
  have sub : sixes A ⊆ low A := fun _ j => mem_low.mpr (mem_sixes.mp j).le
  have m := p.size.ge.trans (card_le_card (p.sub.trans sub))
  exact demand p.rows.thin p.edges (no_tight p.rows.thin p.edges m) y (mem_univ _)

theorem triple (p : Five A L) (i : x ∈ triples L) :
    6 ≤ ∑ z ∈ neighborsIn A univ x, loss A z := by
  have t := p.row x
  have d := mem_sixes.mp (p.sub i)
  rw [if_pos (mem_low.mpr d.le)] at t
  omega

end Five
end Erdos151.MarkSums.WalkDeficit
