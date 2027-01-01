import MathProofs.Erdos151.RamseySilent

/-! Six blanks and 21 singletons force three full and three smaller
groups. Any missed double has both marks small. Putting aside the
third small row accounts for all available contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

structure Frozen.SixBudget (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) :
    Prop extends Rows A L where
  covers : CoversBlanks A L
  six : (blank L).card = 6
  count : (once L).card = 21

variable (h : SixBudget A L)
include h

theorem Frozen.SixBudget.low (i) : 3 ≤ (group L i).card := by
  have := h.six_reserve h.covers h.six i
  have := h.count
  omega

theorem Frozen.SixBudget.line (i) :
    4 * (group L i).card ≤ links A (blank L) (group L i) + 8 := by
  have := h.six
  have := h.low i
  have := h.private_cap i
  by_cases big : (group L i).card = 4
  · have := h.full_contacts big
    omega
  have := h.miss_three (show (group L i).card = 3 by omega)
  omega

theorem Frozen.SixBudget.third (ne : a ≠ b) :
    ∃ w, a ≠ w ∧ b ≠ w ∧ (group L w).card = 3 := by
  by_contra! no
  have m : b ∈ univ.erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have each (i) (v : i ∈ (univ.erase a).erase b) : 4 ≤ (group L i).card := by
    have := no i (mem_erase.mp (mem_erase.mp v).2).1.symm (mem_erase.mp v).1.symm
    have := h.low i
    omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin] at t
  have eq := h.count
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ m] at eq
  have := h.low a
  have := h.low b
  omega

theorem Frozen.SixBudget.miss (ne : a ≠ b) (lab : L z = {a,b}) (no : Silent A L z) :
    (group L a).card = 3 ∧ (group L b).card = 3 ∧ links A (blank L) (twice L) ≤ 2 ∧
      ∃ w, (group L w).card = 3 ∧ links A (offRow L w) (blank L) = 0 := by
  obtain ⟨w,aw,bw,size⟩ := h.third ne
  have cost := (h.silent_cost ne lab no).2
  have t := h.other_rows h.covers ne aw bw 4 8 h.line
  have p := h.other_groups ne 4 8 h.line
  rw [h.six] at cost
  rw [h.six,h.count] at t p
  have := h.low a
  have := h.low b
  exact ⟨by omega,by omega,by omega,w,size,by omega⟩

theorem Frozen.SixBudget.five : links A (blank L) (twice L) ≤ 5 := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [h.six] at low
  change 6 ≤ mass A (blank L) at low
  have bd := h.blank_space
  rw [h.six] at bd
  by_cases eq : mass A (blank L) = 6
  · have line (i) (_ : i ∈ (univ : Finset (Fin 6))) :
        3 * (group L i).card ≤ links A (blank L) (group L i) + 4 := by
      have := h.low i
      have := h.private_cap i
      have := h.six
      by_cases big : (group L i).card = 4
      · have := h.full_contacts big
        omega
      rcases h.three_contacts (show (group L i).card = 3 by omega) with c|⟨x,m,k⟩
      · omega
      have t := mass_erase A m
      have same : @Finset.erase (Fin 34) (fun a b => Classical.propDecidable (a = b))
          (blank L) x = (blank L).erase x := by ext; simp only [mem_erase]
      rw [same] at t
      have y := (edge_bounds 3 (by decide) (h.blanks.restrict (erase_subset x _))).2
      rw [card_erase_of_mem m,h.six] at y
      change 4 ≤ mass A ((blank L).erase x) at y
      omega
    have t := sum_le_sum line
    rw [← mul_sum,← Frozen.private_total,h.count,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
      Fintype.card_fin] at t
    omega
  · have t := sum_le_sum (s := univ) fun i _ => h.line i
    rw [← mul_sum,← Frozen.private_total,h.count,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
      Fintype.card_fin] at t
    omega

end Erdos151
