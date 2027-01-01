import MathProofs.Erdos151.RamseySevenLimit

/-! At seven blanks and eighteen private vertices, ten contacts to
triples exhaust the available degrees. Each private group must have
size three and cost five. A silent double then needs two more contacts
than its groups and the blanks can supply. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

/-- Spread the internal degree sum over the six groups. Equality in
the resulting line determines both the group and the internal sum. -/
private theorem seven_payment (h : Rows A L) (t : (blank L).card = 7) (i : Fin 6) :
    24 * (group L i).card ≤ 6 * links A (group L i) (blank L) + (mass A (blank L) + 26) ∧
    (24 * (group L i).card = 6 * links A (group L i) (blank L) + (mass A (blank L) + 26) →
      (group L i).card = 3 ∧ links A (blank L) (group L i) = 5 ∧ mass A (blank L) = 16) := by
  rw [links_flip A (group L i) (blank L)]
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [t] at low
  change 12 ≤ mass A (blank L) at low
  have := h.seven_line t i
  by_cases two : (group L i).card = 2
  · have := h.miss_two two
    omega
  by_cases three : (group L i).card = 3
  · by_cases cheap : links A (blank L) (group L i) ≤ 5
    · have := h.two_misses t three cheap
      omega
    omega
  omega

private theorem tight_group (h : Rows A L) (t : (blank L).card = 7)
    (p : (once L).card = 18) (budget : mass A (blank L) + links A (once L) (blank L) ≤ 46)
    (i : Fin 6) :
    (group L i).card = 3 ∧ links A (blank L) (group L i) = 5 ∧ mass A (blank L) = 16 := by
  have line (a : Fin 6) (_ : a ∈ univ) := (seven_payment h t a).1
  apply (seven_payment h t i).2
  by_contra ne
  have strict := sum_lt_sum line ⟨i,mem_univ _,lt_of_le_of_ne (line i (mem_univ _)) ne⟩
  rw [← mul_sum,← Frozen.private_total,sum_add_distrib,← mul_sum,
    ← links_groups (group_partition L),sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at strict
  change 24 * (once L).card < 6 * links A (once L) (blank L) + 6 * (mass A (blank L) + 26) at strict
  omega

theorem no_tight_seven (h : Rows A L) (m : mass A univ = 252) (t : (blank L).card = 7)
    (p : (once L).card = 18) (s : (∑ x, (L x).card) = 43) : False := by
  have prof := seven_excess h m (by omega)
  have high : 32 ≤ 2*(blank L).card + (once L).card := by omega
  have big (x) (i : x ∈ triples L ∪ twice L) : 2 ≤ (L x).card := by
    rcases mem_union.mp i with u|v
    · have := mem_triple.mp u
      omega
    have two : (L x).card = 2 := (mem_filter.mp v).2
    omega
  have sep : Disjoint (triples L) (twice L) := by
    apply disjoint_left.mpr
    intro x i j
    have := mem_triple.mp i
    have two : (L x).card = 2 := (mem_filter.mp j).2
    omega
  have few := (tight_side_budget h big (by omega) high).1
  have cap := blank_contact_budget h big
  rw [links_split sep] at few cap
  have := prof.contacts h high (by omega)
  have exact_cost := tight_group h t p (by omega)
  have silent : ∃ z ∈ twice L, Silent A L z := by
    by_contra! all
    have := all_hits all
    have := double_count L
    omega
  obtain ⟨z,i,no⟩ := silent
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp i).2
  have need := (h.silent_cost ne lab no).2
  rw [t,(exact_cost a).1,(exact_cost b).1,(exact_cost a).2.2,
    (exact_cost a).2.1,(exact_cost b).2.1] at need
  omega

end Erdos151.MarkSums.TripleBlocks
