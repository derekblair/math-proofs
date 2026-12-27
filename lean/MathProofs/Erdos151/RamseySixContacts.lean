import MathProofs.Erdos151.RamseySideBudget

/-! Six blanks and 21 private vertices leave at most four contacts
to all labels of size at least two. A silent double lowers this to
two by charging its two private groups together. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {U : Finset Point} {d : Point}

private theorem six_private_room (p : SixBudget A L) (big : ∀ z ∈ U, 2 ≤ (L z).card) :
    mass A (blank L) + (∑ a, links A (blank L) (group L a)) +
      links A (blank L) U ≤ 48 := by
  have cap := blank_contact_budget p.toRows big
  rw [p.six,once,links_groups (group_partition L)] at cap
  have flip (a : Fin 6) : links A (group L a) (blank L) = links A (blank L) (group L a) :=
    links_flip _ _ _
  simp_rw [flip] at cap
  exact cap

theorem six_room (p : SixBudget A L) (big : ∀ z ∈ U, 2 ≤ (L z).card) :
    links A (blank L) U ≤ 4 := by
  have cap := six_private_room p big
  have low := (edge_bounds 3 (by omega) p.toRows.blanks).2
  rw [p.six] at low
  change 6 ≤ mass A (blank L) at low
  by_cases eq : mass A (blank L) = 6
  · have cost := sum_le_sum (s := univ) fun a _ => p.toRows.matching_line p.six eq a
    rw [← mul_sum,← Frozen.private_total,p.count,sum_add_distrib,sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin] at cost
    omega
  obtain ⟨_,even⟩ := mass_even A (blank L)
  have cost := sum_le_sum (s := univ) fun a _ => p.line a
  rw [← mul_sum,← Frozen.private_total,p.count,sum_add_distrib,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at cost
  omega

theorem six_silent_room (p : SixBudget A L) (big : ∀ z ∈ U, 2 ≤ (L z).card)
    (i : d ∈ twice L) (no : Silent A L d) : links A (blank L) U ≤ 2 := by
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp i).2
  have charge := (p.toRows.silent_cost ne lab no).2
  rw [p.six] at charge
  have bm : b ∈ univ.erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have rest := sum_le_sum (s := (univ.erase a).erase b) fun j _ => p.line j
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem bm,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at rest
  have total := p.count
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at total
  have cap := six_private_room p big
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at cap
  have := p.low a
  have := p.low b
  omega

end Erdos151.MarkSums.TripleBlocks
