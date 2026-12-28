import MathProofs.Erdos151.RamseySix41Cut

/-! The blanks form a matching or a matching with one extra edge.
We keep the two possible centers separate from their leaves. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

theorem leaf_pos (p : SixBudget A L) (few : mass A (blank L) ≤ 8)
    (m : x ∈ blank L) : 1 ≤ deg A L x := by
  unfold deg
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

theorem limit (p : SixBudget A L) (someFree : (freeBlanks A L).Nonempty) :
    ∃ x ∈ freeBlanks A L, ∃ y ∈ freeBlanks A L, A.Adj x y ∧
      (mass A (blank L) = 6 ∨ (mass A (blank L) = 8 ∧ 2 ≤ deg A L x ∧ 2 ≤ deg A L y)) := by
  have budget := places p
  have small := small_cost p
  have size := three_small p
  have many := card_pos.mpr someFree
  have lo := (edge_bounds 3 (by decide) p.blanks).2
  rw [p.six] at lo
  change 6 ≤ mass A (blank L) at lo
  by_cases six : mass A (blank L) = 6
  · obtain ⟨a,m,c⟩ : ∃ a ∈ smallMarks L, cost A L a ≤ 5 := by
      by_contra! no
      have t := sum_le_sum (s := smallMarks L) fun b n => (show 6 ≤ cost A L b from no b n)
      rw [sum_const,smul_eq_mul,size] at t
      omega
    obtain ⟨z,i,_,hz⟩ := five_miss p m c
    rcases hz with h|⟨w,j,e,_⟩
    · have := card_pos.mpr (show (high A L).Nonempty from
        ⟨z,mem_filter.mpr ⟨(mem_filter.mp i).1,h⟩⟩)
      have := high_bound p (by omega)
      omega
    exact ⟨z,i,w,j,e,.inl six⟩
  obtain ⟨_,even⟩ := mass_even A (blank L)
  obtain ⟨a,m,c⟩ : ∃ a ∈ smallMarks L, cost A L a ≤ 4 := by
    by_contra! no
    have t := sum_le_sum (s := smallMarks L) fun b n => (show 5 ≤ cost A L b from no b n)
    rw [sum_const,smul_eq_mul,size] at t
    omega
  have line (b) (j : b ∈ smallMarks L) : 4 ≤ cost A L b := by
    have t := p.line b
    rw [(mem_filter.mp j).2] at t
    unfold cost
    omega
  have t := sum_le_sum line
  rw [sum_const,smul_eq_mul,size] at t
  obtain ⟨z,i,w,j,e,h,k,_⟩ := four_misses p m c
  have := one_lt_card.mpr ⟨z,i,w,j,e.ne⟩
  exact ⟨z,i,w,j,e,.inr ⟨by omega,h,k⟩⟩

theorem leaf_degrees (p : SixBudget A L)
    (q : mass A (blank L) = 8) (m : x ∈ blank L) (n : y ∈ blank L)
    (e : A.Adj x y) (i : 2 ≤ deg A L x) (j : 2 ≤ deg A L y) :
    ∀ z ∈ blank L, deg A L z = 1 + if z ∈ ({x,y} : Finset Point) then 1 else 0 := by
  have line (z) (k : z ∈ blank L) :
      1 + (if z ∈ ({x,y} : Finset Point) then 1 else 0) ≤ deg A L z := by
    split
    · rename_i h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> assumption
    exact leaf_pos p q.le k
  intro z k
  by_contra ne
  have s := sum_lt_sum line ⟨z,k,lt_of_le_of_ne (line z k) (Ne.symm ne)⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,p.six,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (pair_inside m n),card_pair_eq_two_iff.mpr e.ne] at s
  change 6 * 1 + 2 < mass A (blank L) at s
  omega

theorem all_leaves (p : SixBudget A L) (q : mass A (blank L) = 6)
    (m : x ∈ blank L) : deg A L x = 1 := by
  have := leaf_pos p (by omega) m
  by_contra ne
  have high := card_pos.mpr (show (high A L).Nonempty from
    ⟨x,mem_filter.mpr ⟨m,show 2 ≤ deg A L x by omega⟩⟩)
  have := high_bound p (by omega)
  omega

end Erdos151.MarkSums.SixBlanks.PairCut
