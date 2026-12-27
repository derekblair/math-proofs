import MathProofs.Erdos151.RamseySixContacts
import MathProofs.Erdos151.RamseySharedPair
import MathProofs.Erdos151.RamseyShortBlocks

/-! A repeated pair uses all four available contacts. Two doubles
also leave at most two contacts for triples, too few to support
a triple with two triple neighbors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {d f : Point}

theorem six_pair_limit (p : SixBudget A L) (many : 3 ≤ (twice L).card)
    (i : d ∈ twice L) (j : f ∈ twice L) (ne : d ≠ f) : L d ≠ L f := by
  intro same
  obtain ⟨a,b,diff,lab⟩ := card_eq_two.mp (mem_filter.mp i).2
  have paid := p.toRows.repeated_pair diff ne lab (same.symm.trans lab)
  rw [p.six] at paid
  have := p.low a
  have := p.low b
  have outside : ¬ twice L ⊆ {d,f} := by
    intro sub
    have size := card_le_card sub
    rw [card_pair_eq_two_iff.mpr ne] at size
    omega
  obtain ⟨z,m,out⟩ := not_subset.mp outside
  have sub : insert z {d,f} ⊆ twice L :=
    insert_subset m (insert_subset i (singleton_subset_iff.mpr j))
  have big (y) (v : y ∈ twice L) : 2 ≤ (L y).card := le_of_eq (mem_filter.mp v).2.symm
  have cost := links_mono (G := A) (U := blank L) sub
  rw [links_flip A (twice L),links,sum_insert out,sum_pair ne] at cost
  have room := six_room p big
  have no : Silent A L z := by
    unfold Silent
    omega
  have := six_silent_room p big m no
  omega

theorem six_matching (p : SixBudget A L) (many : 2 ≤ (twice L).card)
    (x : Point) (i : x ∈ triples L) : (neighborsIn A (triples L) x).card ≤ 1 := by
  have big (z) (v : z ∈ triples L ∪ twice L) : 2 ≤ (L z).card := by
    rcases mem_union.mp v with t|u
    · rw [mem_triple.mp t]
      omega
    exact le_of_eq (mem_filter.mp u).2.symm
  have sep : Disjoint (triples L) (twice L) := by
    apply disjoint_left.mpr
    intro z t u
    have two : (L z).card = 2 := (mem_filter.mp u).2
    have := mem_triple.mp t
    omega
  have few : links A (blank L) (triples L) ≤ 2 := by
    by_cases hit : ∀ z ∈ twice L, ¬ Silent A L z
    · have room := six_room p big
      rw [links_split sep] at room
      have := all_hits hit
      omega
    push Not at hit
    obtain ⟨z,m,no⟩ := hit
    have room := six_silent_room p big m no
    rw [links_split sep] at room
    omega
  by_contra! high
  obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by omega)
  obtain ⟨t,e⟩ := mem_neighbors.mp j
  have pos := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨i,e.symm⟩⟩)
  have charge := edge_charge p.toRows (by rw [p.count]; omega) i t e
  rw [p.six,p.count] at charge
  omega

end Erdos151.MarkSums.TripleBlocks
