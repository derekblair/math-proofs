import MathProofs.Erdos151.RamseySixFullCells
import MathProofs.Erdos151.RamseySixSizes

/-! The five doubles needed by a lone triple force the exact two pools in the other block. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Tight

theorem Grid.small_cell (g : Grid L K J) : (other K ∩ J).card ≤ 1 := by
  have t := cell_partition J K
  rw [inter_comm J K,inter_comm J (other K),g.size,g.j] at t
  omega

theorem Grid.common_pool (g : Grid L K J) (all : pool L J = fit L J)
    (i : z ∈ fit L J) (u : L z ⊆ other K) : False := by
  rw [← all] at i
  obtain ⟨d,v⟩ := mem_filter.mp i
  have sub : L z ⊆ other K ∩ J := fun _ m => mem_inter.mpr ⟨u m,v m⟩
  have := (card_le_card sub).trans g.small_cell
  have := mem_two.mp d
  omega

set_option maxHeartbeats 800000 in
theorem Grid.lone_pools (g : Grid L K J) (p : Tight A L)
    (b : (block L K).card = 5) (eq : L x = other J)
    (rest : triples L \ block L K = {x}) :
    (fit L J).card = 5 ∧ pool L J = fit L J ∧ (outerD L K J).card = 1 ∧
    (∃ d ∈ pool L (other K), ¬ L d ⊆ other J) ∧
    ∃ t ∈ pool L K, t ∉ fit L J := by
  have c : x ∈ cls L (other J) := mem_cls.mpr eq
  have five := (end_need (x := x) (y := x) p.toProfile g.k (by rw [rest]; ext w; simp)).2
    (fun e => e.ne rfl)
  have many := five.trans (card_le_card (pool_sub p.toProfile c))
  rw [other_other] at many
  have sub : pool L J ⊆ fit L J := fun _ m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,.inl (mem_filter.mp m).2⟩
  have := card_le_card sub
  obtain ⟨four,shape⟩ := p.size_five g.k b
  obtain ⟨cap,last⟩ := g.bound p
  obtain ⟨low,one,both⟩ := last (by omega)
  have all := eq_of_subset_of_card_le sub (by omega)
  have inc : fit L K ∩ fit L J ⊆ pool L K := by
    intro z i
    obtain ⟨m,n⟩ := mem_inter.mp i
    obtain ⟨d,s⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨d,Or.resolve_right s (g.common_pool all n)⟩
  obtain ⟨_,three,u,v⟩ := shape (by omega) (by have := card_le_card inc; omega)
  refine ⟨by omega,all,one,?_,?_⟩
  · obtain ⟨d,m⟩ := card_pos.mp (show 0 < (pool L (other K)).card by omega)
    refine ⟨d,m,fun h => ?_⟩
    have joint : d ∈ pool L (other K ∩ other J) := mem_filter.mpr
      ⟨(mem_filter.mp m).1,fun _ i => mem_inter.mpr ⟨(mem_filter.mp m).2 i,h i⟩⟩
    have := card_pos.mpr (show (pool L (other K ∩ other J)).Nonempty from ⟨d,joint⟩)
    have := card_pos.mpr (show (cls L (other J)).Nonempty from ⟨x,c⟩)
    have := g.flip.shared_bound p low.le
    omega
  obtain ⟨t,m,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (fit L K ∩ fit L J).card < (pool L K).card by omega)
  exact ⟨t,m,fun n => out (mem_inter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp m).1,.inl (mem_filter.mp m).2⟩,n⟩)⟩

end Tight

end Erdos151.MarkSums.HighSix
