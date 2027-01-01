import MathProofs.Erdos151.RamseyRareSevenFork
import MathProofs.Erdos151.RamseyRareSevenMiss

/-! Seven triples require forty incidences already by the blank
bound. Exclude both kinds of missed vertex at 127 edges, then
rule out the fork throughout the remaining edge range. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

private theorem seven_floor {A : SimpleGraph Point} (h : Rows A L)
    (size : (triples L).card = 7) : 40 ≤ ∑ z, (L z).card := by
  have each (z) (_ : z ∈ (univ : Finset Point)) :
      1 + 2*(if z ∈ triples L then 1 else 0) ≤
        (L z).card + (if z ∈ blank L then 1 else 0) := by
    simp only [mem_triple,blank,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,size] at total
  have := h.blanks.excludes (ramsey_four _)
  omega

set_option synthInstance.maxSize 2048 in
theorem rare_seven (ok : layerTest 9 6 30 118 134 X L false = true)
    (g : ResidualGraph 118 134 X)
    (lo : 254 ≤ mass g.graph univ) (hi : mass g.graph univ ≤ 260)
    (floor : 39 ≤ ∑ z, (L z).card)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75) : False := by
  by_cases edge : mass g.graph univ = 254
  · have h := of_layer g ok
    obtain ⟨size,small⟩ := seven_triples h lo hi excess
    have p : Seven127 g.graph L := ⟨h,edge,size,small⟩
    have forty := seven_floor h size
    have hit (z) (big : 2 ≤ (L z).card) : (neighborsIn g.graph (triples L) z).Nonempty := by
      by_contra miss
      by_cases two : (L z).card = 2
      · exact RareSeven.no_double (x := z) ⟨p,two,miss⟩ forty
      exact RareSeven.no_triple p forty (mem_triple.mpr (by have := small z; omega)) miss
    obtain ⟨_,f⟩ := (split_seven ok g size floor hit).fork
    exact RareSeven.no_fork f
  obtain ⟨_,even⟩ := mass_even g.graph univ
  obtain ⟨_,f⟩ := dense_fork ok g floor (by omega) hi excess
  exact RareSeven.no_fork f

end Erdos151.MarkSums
