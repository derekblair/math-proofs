import MathProofs.Erdos151.RamseyFive127Spare
import MathProofs.Erdos151.RamseyDoubleBlocks

/-! Five blanks and 23 private vertices leave at most three contacts
from the blanks to triples. One center spends them all in its block. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five128
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

private theorem contacts (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 23) :
    links A (blank L) (triples L) ≤ 3 := by
  have := five_side_budget (T := triples L) h
    (fun z i => by rw [mem_triple.mp i]; decide) t
  omega

private theorem cost (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 23)
    (a : Center A L x) :
    (cls L (L x)).card = 1 ∧ (cls L (other (L x))).card = 2 ∧
    3 ≤ links A (blank L) (block L (L x)) := by
  have k := mem_triple.mp a.mem
  have i : x ∈ cls L (L x) := mem_cls.mpr rfl
  have lo := card_pos.mpr (show (cls L (L x)).Nonempty from ⟨x,i⟩)
  have hi := a.deg.trans (card_le_card (opposite_class h k i))
  have side : BothSides L (L x) :=
    ⟨k,⟨lo,class_four h k (by omega)⟩,⟨by omega,class_four h (other_three k) (by omega)⟩⟩
  have each (z : Point) (_ : z ∈ univ) :
      2*zeroWt (L z).card + (if z ∈ once L then 1 else 0) ≤ partitionCost (L z) (L x) := by
    by_cases empty : (L z).card = 0
    · simp [mem_once,card_eq_zero.mp empty,zeroWt,partitionCost,entryCost]
    by_cases one : (L z).card ≤ 1
    · have := cost_one (show (L z).card ≤ 2 by omega) (side_small (L x) one)
      simp only [zeroWt,mem_once]
      split_ifs <;> omega
    simp only [zeroWt,mem_once]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter] at total
  have bound := partition_charge h side
  rw [block_size] at bound
  have sub := links_mono (G := A) (U := blank L) (block_sub (L := L) k)
  rw [links_flip A (block L (L x)),links_flip A (triples L)] at sub
  have := contacts h t p
  omega

theorem unique_center (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 23)
    (a : Center A L x) (b : Center A L y) : x = y := by
  obtain ⟨one,two,first⟩ := cost h t p a
  obtain ⟨one',_,second⟩ := cost h t p b
  by_cases inside : y ∈ block L (L x)
  · rcases mem_block.mp inside with eq|eq
    · exact card_le_one_iff.mp one.le (mem_cls.mpr rfl) (mem_cls.mpr eq)
    rw [eq] at one'
    omega
  have join := links_split (G := A) (U := blank L) (block_disjoint inside)
  have inc : block L (L x) ∪ block L (L y) ⊆ triples L :=
    union_subset (block_sub (mem_triple.mp a.mem)) (block_sub (mem_triple.mp b.mem))
  have le := links_mono (G := A) (U := blank L) inc
  rw [links_flip A _ (blank L),links_flip A (triples L),join] at le
  have := contacts h t p
  omega

theorem triple_cap (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 23)
    (size : (triples L).card = 6) : mass A (triples L) ≤ 6 := by
  let B := (triples L).filter fun x => 2 ≤ (neighborsIn A (triples L) x).card
  have one : B.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y i j
    exact unique_center h t p ⟨(mem_filter.mp i).1,(mem_filter.mp i).2⟩
      ⟨(mem_filter.mp j).1,(mem_filter.mp j).2⟩
  have line (x) (i : x ∈ triples L) : (neighborsIn A (triples L) x).card ≤
      1 + if 2 ≤ (neighborsIn A (triples L) x).card then 1 else 0 := by
    split
    next big =>
      have := (cost h t p (x := x) ⟨i,big⟩).2.1
      have := card_le_card (opposite_class h (mem_triple.mp i) (x := x) (mem_cls.mpr rfl))
      omega
    omega
  have bound := sum_le_sum line
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at bound
  change mass A (triples L) ≤ (triples L).card * 1 + B.card at bound
  obtain ⟨_,even⟩ := mass_even A (triples L)
  omega

end Erdos151.MarkSums.Five128
