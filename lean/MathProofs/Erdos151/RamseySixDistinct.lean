import MathProofs.Erdos151.RamseySixFree
import MathProofs.Erdos151.RamseySharedPair

/-! Two blanks with room must be adjacent. Consequently a vertex
with at least two marks sees at most one blank, and the double
labels are distinct regardless of their number. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem free_edge (p : SixBudget A L) (i : x ∈ freeBlanks A L)
    (j : y ∈ freeBlanks A L) (ne : x ≠ y) : A.Adj x y := by
  have eq := eq_of_subset_of_card_le (pair_inside i j)
    (by rw [card_pair_eq_two_iff.mpr ne]; exact free_limit p)
  have pair {z w} (u : z ∈ freeBlanks A L) (v : w ∈ freeBlanks A L) (e : A.Adj z w) :
      A.Adj x y := by
    rw [← eq,mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · exact (e.ne rfl).elim
    · exact e
    · exact e.symm
    exact (e.ne rfl).elim
  have many := one_lt_card.mpr ⟨x,i,y,j,ne⟩
  have := places p
  have := small_cost p
  have size := three_small p
  have lo := (edge_bounds 3 (by decide) p.blanks).2
  rw [p.six] at lo
  change 6 ≤ mass A (blank L) at lo
  by_cases six : mass A (blank L) = 6
  · obtain ⟨a,m,c⟩ : ∃ a ∈ smallMarks L, cost A L a ≤ 5 := by
      by_contra! no
      have t := sum_le_sum (s := smallMarks L) fun b n => (show 6 ≤ cost A L b from no b n)
      rw [sum_const,smul_eq_mul,size] at t
      omega
    obtain ⟨z,u,_,hz⟩ := five_miss p m c
    rcases hz with h|⟨w,v,e,_⟩
    · have := card_pos.mpr (show (high A L).Nonempty from
        ⟨z,mem_filter.mpr ⟨(mem_filter.mp u).1,h⟩⟩)
      have := high_bound p (by omega)
      omega
    exact pair u v e
  obtain ⟨a,m,c⟩ : ∃ a ∈ smallMarks L, cost A L a ≤ 4 := by
    by_contra! no
    have t := sum_le_sum (s := smallMarks L) fun b n => (show 5 ≤ cost A L b from no b n)
    rw [sum_const,smul_eq_mul,size] at t
    obtain ⟨_,even⟩ := mass_even A (blank L)
    omega
  obtain ⟨z,u,w,v,e,_⟩ := four_misses p m c
  exact pair u v e

theorem single_hit (p : SixBudget A L) (big : 2 ≤ (L x).card) :
    (neighborsIn A (blank L) x).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro z w i j
  by_contra ne
  obtain ⟨u,e⟩ := mem_neighbors.mp i
  obtain ⟨v,f⟩ := mem_neighbors.mp j
  exact p.thin.tf (mem_univ x) (mem_univ z) (mem_univ w) e f
    (free_edge p (positive_free p u big e.symm) (positive_free p v big f.symm) ne)

theorem distinct (p : SixBudget A L) (i : x ∈ twice L) (j : y ∈ twice L)
    (ne : x ≠ y) : L x ≠ L y := by
  intro same
  obtain ⟨a,b,diff,lab⟩ := card_eq_two.mp (mem_filter.mp i).2
  have paid := p.toRows.repeated_pair diff ne lab (same.symm.trans lab)
  have := p.six
  have := p.low a
  have := p.low b
  have := single_hit p (x := x) (le_of_eq (mem_filter.mp i).2.symm)
  have := single_hit p (x := y) (le_of_eq (mem_filter.mp j).2.symm)
  omega

end Erdos151.MarkSums.SixBlanks
