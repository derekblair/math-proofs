import MathProofs.Erdos151.RamseyTwinCut
import MathProofs.Erdos151.RamseySevenDense

/-! At seven triples with no spare beyond the doubles, read each
degree from its label. For a repeated triple it suffices to find
the two common neighbors and account for their degrees. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {u v : Point}

theorem seven_degree (h : Rows A L) (seven : (triples L).card = 7)
    (tight : mass A univ + (twice L).card = 258) (z : Point) :
    (neighborsIn A univ z).card + 2 * (if z ∈ triples L then 1 else 0) +
      (if z ∈ twice L then 1 else 0) = 8 := by
  have low (y : Point) (_ : y ∈ univ) :
      (if y ∈ twice L then 1 else 0) ≤ spare A L y := by
    split
    next m => exact double_spare h (mem_filter.mp m).2
    exact Nat.zero_le _
  have eq : (if z ∈ twice L then 1 else 0) = spare A L z := by
    by_contra ne
    have strict := sum_lt_sum low ⟨z,mem_univ _,lt_of_le_of_ne (low z (mem_univ _)) ne⟩
    rw [← card_filter,filter_mem_eq_inter,univ_inter] at strict
    have := spare_total h
    omega
  rw [eq,spare]
  have := h.degree z
  have := h.thin.deg (mem_univ z)
  simp only [mem_triple]
  split_ifs <;> omega

theorem twin_pair (h : Thin A univ 8) (ne : u ≠ v)
    (du : (neighborsIn A univ u).card = 6) (dv : (neighborsIn A univ v).card = 6)
    {C : Finset Point} (size : C.card = 2)
    (shared : C ⊆ label A univ u v)
    (cost : 230 + 2 * links A C univ = mass A univ)
    (full : ∀ z ∉ C, A.Adj u z ∨ A.Adj v z → (neighborsIn A univ z).card = 8) :
    TwinCut A u v := by
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨i,e,f⟩ := mem_label.mp (shared m)
  have j : v ∈ dual A univ u := mem_dual.mpr ⟨mem_univ _,ne.symm,
    fun a => h.tf (mem_univ _) (mem_univ _) i a e f⟩
  have := LowPairs.common h ne du.le dv.le (by decide)
  have := card_le_card shared
  refine twin_cut h j du dv (by omega) ?_ ?_
  · let N := neighborsIn A univ u
    have sub : C ⊆ N := fun _ k => (mem_neighbors.mp (shared k)).1
    have each (z) (k : z ∈ N \ C) : (neighborsIn A univ z).card = 8 :=
      full z (mem_sdiff.mp k).2 (.inl (mem_neighbors.mp (mem_sdiff.mp k).1).2)
    have sum := sum_sdiff (f := fun z => (neighborsIn A univ z).card) sub
    rw [sum_congr (s₁ := N \ C) rfl each,sum_const,smul_eq_mul,card_sdiff_of_subset sub,
      size,show N.card = 6 from du] at sum
    change (6-2)*8 + links A C univ = rowsum A univ u at sum
    have := h.mass_split (mem_univ u)
    omega
  intro z k
  obtain ⟨d,a⟩ := mem_neighbors.mp k
  exact full z (fun l => (mem_dual.mp d).2.2 (mem_label.mp (shared l)).2.1) (.inr a)

end Erdos151.MarkSums.TripleBlocks
