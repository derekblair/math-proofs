import MathProofs.Erdos151.RamseyBlankPair
import MathProofs.Erdos151.RamseySilent

/-! A group of three with only five contacts to seven blanks
misses at least two. Deleting both gives a lower bound on the
internal mass, even when the two are adjacent. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a : Fin 6}

theorem Frozen.Rows.two_misses (h : Rows A L) (seven : (blank L).card = 7)
    (three : (group L a).card = 3) (few : links A (blank L) (group L a) ≤ 5) :
    16 ≤ mass A (blank L) := by
  let D := (blank L).filter fun x => (neighborsIn A (group L a) x).card < 1
  have each (x) (_ : x ∈ blank L) :
      1 ≤ (neighborsIn A (group L a) x).card +
        if (neighborsIn A (group L a) x).card < 1 then 1 else 0 := by split <;> omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,seven,sum_add_distrib,← card_filter] at t
  change 7 ≤ links A (blank L) (group L a) + D.card at t
  obtain ⟨x,p,y,q,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have dx := h.missing_degree three (mem_filter.mp p).1 (mem_filter.mp p).2
  have dy := h.missing_degree three (mem_filter.mp q).1 (mem_filter.mp q).2
  exact h.blanks.seven_pair seven (mem_filter.mp p).1 (mem_filter.mp q).1 ne
    (by omega) (by omega)

theorem Frozen.Rows.seven_private (h : Rows A L) (c : CoversBlanks A L)
    (seven : (blank L).card = 7) : (once L).card ≤ 19 := by
  by_contra! many
  obtain ⟨a,small⟩ := small_group (L := L) (by have := h.blank_many (by omega); omega)
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [seven] at low
  change 12 ≤ mass A (blank L) at low
  have high := h.affine_budget c a 5 10 (fun i _ => h.seven_line seven i)
  have line (i) (_ : i ≠ a) :
      4 * (group L i).card ≤ links A (blank L) (group L i) + 6 := by
    have := h.private_cap i
    have := h.seven_reserve c seven i
    by_cases g : (group L i).card = 4
    · have := h.full_contacts g
      omega
    by_contra! few
    have := h.two_misses seven (show (group L i).card = 3 by omega) (by omega)
    omega
  have := h.affine_budget c a 4 6 line
  omega

/-- Retain the previous inventory interface. -/
theorem Frozen.Rows.seven_hits (h : Rows A L) (c : CoversBlanks A L)
    (seven : (blank L).card = 7) (p : (once L).card = 20) :
    (twice L).card ≤ 2 ∧ mass A univ ≤ 260 := by
  have := h.seven_private c seven
  omega

end Erdos151
