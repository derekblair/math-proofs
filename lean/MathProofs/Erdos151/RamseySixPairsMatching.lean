import MathProofs.Erdos151.RamseySixPairsCosts
import MathProofs.Erdos151.RamseyEight128Pairs
import MathProofs.Erdos151.RamseyFiveTripleSides
import MathProofs.Erdos151.RamseyNeutralDouble

/-! The four doubles touching adjacent degree-five triples span a matching. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C Z : Finset Point}
  {x y z : Point} {K : Label}

theorem cross_degree (h : Thin A univ 8) (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D) (deg : (neighborsIn A univ x).card ≤ 5)
    (e : A.Adj x y) (m : z ∈ neighborsIn A D y) :
    (neighborsIn A (neighborsIn A D x) z).card ≤ 1 := by
  obtain ⟨d,a⟩ := mem_neighbors.mp m
  have sub : insert y (neighborsIn A (neighborsIn A D x) z) ⊆ label A univ x z := by
    intro w u
    rcases mem_insert.mp u with rfl|b
    · exact mem_label.mpr ⟨mem_univ _,e,a.symm⟩
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_neighbors.mp b).1).2,
      (mem_neighbors.mp b).2⟩
  have no : y ∉ neighborsIn A (neighborsIn A D x) z :=
    fun u => out' (mem_neighbors.mp (mem_neighbors.mp u).1).1
  have := LowPairs.common h (show x ≠ z from fun eq => out (eq.symm ▸ d)) deg (low z d) (by omega)
  have le := card_le_card sub
  rw [card_insert_of_notMem no] at le
  omega

theorem Data.matching (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (dx : (neighborsIn A univ x).card ≤ 5) (dy : (neighborsIn A univ y).card ≤ 5)
    (e : A.Adj x y) :
    let S := neighborsIn A D x ∪ neighborsIn A D y
    ∀ z ∈ S, (neighborsIn A S z).card ≤ 1 := by
  intro S z m
  have zero (w) (i : z ∈ neighborsIn A D w) :
      (neighborsIn A (neighborsIn A D w) z).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    exact fun _ j => side_ind p.rows.thin.tf D w i (mem_neighbors.mp j).1 (mem_neighbors.mp j).2
  apply (union_degree A (neighborsIn A D x) (neighborsIn A D y) z).trans
  rcases mem_union.mp m with i|j
  · rw [zero x i,zero_add]
    exact cross_degree p.rows.thin p.low (p.out b) (p.out a) dy e.symm i
  rw [zero y j,add_zero]
  exact cross_degree p.rows.thin p.low (p.out a) (p.out b) dx e j

theorem four_cap (tf : TriangleFreeOn A univ) {S : Finset Point} (sub : S ⊆ D)
    (size : D.card = 6) (four : S.card = 4)
    (deg : ∀ z ∈ S, (neighborsIn A S z).card ≤ 1)
    (low : ∀ z ∈ D \ S, (neighborsIn A S z).card ≤ 3) : mass A D ≤ 14 := by
  let T := D \ S
  have two : T.card = 2 := by unfold T; rw [card_sdiff_of_subset sub,size,four]
  have split := links_join (G := A) (show Disjoint (D \ S) S from sdiff_disjoint)
  rw [sdiff_union_of_subset sub] at split
  obtain ⟨u,v,ne,pair⟩ := card_eq_two.mp two
  change mass A D = mass A T + mass A S + 2*links A T S at split
  rw [pair,links,sum_pair ne] at split
  by_cases e : A.Adj u v
  · have := Eight128.adjacent tf e S
    have cap := LowPairs.mass_bound tf T
    rw [two,pair] at cap
    have sum := sum_le_sum deg
    rw [sum_const,smul_eq_mul,mul_one,four] at sum
    change mass A S ≤ 4 at sum
    omega
  rw [nonedge_mass e] at split
  have line (z) (i : z ∈ T) : mass A S + 4*(neighborsIn A S z).card ≤ 14 := by
    have := TripleWalks.missed_ends tf deg z
    have := low z i
    omega
  have := line u (by rw [pair]; simp)
  have := line v (by rw [pair]; simp)
  omega

end Erdos151.MarkSums.SixPairs
