import MathProofs.Erdos151.RamseySixMisses

/-! With at most four edges, no blank is isolated. This leaves at
most two blanks of internal degree at least two. In the matching
case two edges on the same three blanks have identical ends. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y z w : Point}

def high (A : SimpleGraph Point) (L : Point → Label) :=
  (blank L).filter fun z => 2 ≤ (neighborsIn A (blank L) z).card

theorem high_bound (p : SixBudget A L) (few : mass A (blank L) ≤ 8) :
    6 + (high A L).card ≤ mass A (blank L) := by
  have line (x) (m : x ∈ blank L) :
      1 + (if 2 ≤ (neighborsIn A (blank L) x).card then 1 else 0) ≤
        (neighborsIn A (blank L) x).card := by
    suffices 1 ≤ (neighborsIn A (blank L) x).card by split <;> omega
    by_contra! bad
    have size := dual_size (G := A) m
    have lo := (edge_bounds 2 (by decide) (p.blanks.away m)).2
    rw [show (dual A (blank L) x).card = 5 by have := p.six; omega] at lo
    change 10 ≤ mass A (dual A (blank L) x) at lo
    have sub : dual A (blank L) x ⊆ blank L := sdiff_subset
    have le := links_mono (G := A) (U := dual A (blank L) x) sub
    rw [links_self,links_flip] at le
    exact (by omega : ¬ 10 ≤ mass A (blank L))
      ((lo.trans le).trans (links_mono (G := A) (U := blank L) sub))
  have total := sum_le_sum line
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,p.six,← card_filter] at total
  exact total

theorem pair_inside {S : Finset Point} (i : x ∈ S) (j : y ∈ S) :
    ({x,y} : Finset Point) ⊆ S := insert_subset i (singleton_subset_iff.mpr j)

theorem overlap {S : Finset Point} (few : S.card ≤ 3)
    (i : x ∈ S) (j : y ∈ S) (ne : x ≠ y) (u : z ∈ S) (v : w ∈ S) (diff : z ≠ w) :
    z = x ∨ z = y ∨ w = x ∨ w = y := by
  by_contra! no
  have dis : Disjoint ({z,w} : Finset Point) {x,y} := by
    apply disjoint_left.mpr
    intro a b c
    simp only [mem_insert,mem_singleton] at b c
    rcases b with rfl|rfl <;> rcases c with rfl|rfl <;> simp at no
  have le := card_le_card (union_subset (pair_inside u v) (pair_inside i j))
  rw [card_union_of_disjoint dis,card_pair_eq_two_iff.mpr diff,card_pair_eq_two_iff.mpr ne] at le
  omega

theorem matching_miss (p : SixBudget A L) (eq : mass A (blank L) = 6)
    (few : (freeBlanks A L).card ≤ 3) (i : x ∈ freeBlanks A L)
    (j : y ∈ freeBlanks A L) (e : A.Adj x y)
    {a : Fin 6} (m : a ∈ smallMarks L) (c : cost A L a ≤ 5) :
    (neighborsIn A (group L a) x).card = 0 := by
  have leaf (z) (u : z ∈ freeBlanks A L) : (neighborsIn A (blank L) z).card ≤ 1 := by
    by_contra! many
    have := card_pos.mpr (show (high A L).Nonempty from
      ⟨z,mem_filter.mpr ⟨(mem_filter.mp u).1,many⟩⟩)
    have := high_bound p (by omega)
    omega
  obtain ⟨z,u,b,hz⟩ := five_miss p m c
  rcases hz with d|⟨w,v,f,r⟩
  · have := leaf z u
    omega
  rcases overlap few i j e.ne u v f.ne with rfl|rfl|rfl|rfl
  · exact b
  · exact missed_leaf p m c (mem_filter.mp u).1 b (leaf _ u) (mem_filter.mp i).1 e.symm
  · exact r
  exact missed_leaf p m c (mem_filter.mp v).1 r (leaf _ v) (mem_filter.mp i).1 e.symm

end Erdos151.MarkSums.SixBlanks
