import MathProofs.Erdos151.RamseySideCopies
import MathProofs.Erdos151.RamseySilent
import MathProofs.Erdos151.RamseyQuadShortfall

/-! At five blanks and 23 private vertices, a double costs at least
one of the three available contacts even if it misses every blank.
Thus no triple can have two triple neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem silent (h : Rows A L) (t : (blank L).card = 5)
    (p : (once L).card = 23) {z : Point} (i : z ∈ twice L) (no : Silent A L z) :
    links A (blank L) (triples L) ≤ 1 := by
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp i).2
  have cost := (h.silent_cost ne lab no).2
  rw [t] at cost
  have bm : b ∈ univ.erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have line (j) (_ : j ∈ (univ.erase a).erase b) :
      3 * (group L j).card ≤ links A (group L j) (blank L) + 6 := by
    rw [links_flip]
    have := h.private_cap j
    by_cases full : (group L j).card = 4
    · have := h.full_contacts full
      omega
    by_cases three : (group L j).card = 3
    · have := h.miss_three three
      omega
    omega
  have total := sum_le_sum line
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem bm,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at total
  have cap := blank_contact_budget (T := triples L) h
    (fun y m => by rw [mem_triple.mp m]; decide)
  rw [once,links_groups (group_partition L),← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ bm,links_flip A (group L a),links_flip A (group L b)] at cap
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at p
  have size := sum_le_sum (s := (univ.erase a).erase b) fun j _ => h.private_cap j
  rw [sum_const,smul_eq_mul,card_erase_of_mem bm,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at size
  omega

theorem contacts (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 23)
    (d : (twice L).Nonempty) : links A (blank L) (triples L) ≤ 2 := by
  obtain ⟨z,i⟩ := d
  by_cases no : Silent A L z
  · exact (silent h t p i no).trans (by decide)
  have two : (L z).card = 2 := (mem_filter.mp i).2
  have out : z ∉ triples L := by simp [mem_triple,two]
  have big (y) (j : y ∈ insert z (triples L)) : 2 ≤ (L y).card := by
    rcases mem_insert.mp j with rfl|m
    · exact two.ge
    rw [mem_triple.mp m]
    decide
  have cap := five_side_budget h big t
  rw [links_flip,links,sum_insert out] at cap
  rw [links_flip,links]
  unfold Silent at no
  omega

theorem matching (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 23)
    (d : (twice L).Nonempty) (x) (i : x ∈ triples L) :
    (neighborsIn A (triples L) x).card ≤ 1 := by
  by_contra! high
  obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by omega)
  have := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨i,(mem_neighbors.mp j).2.symm⟩⟩)
  have := edge_charge h (by omega) i (mem_neighbors.mp j).1 (mem_neighbors.mp j).2
  have := contacts h t p d
  omega

end Erdos151.MarkSums.Five129
