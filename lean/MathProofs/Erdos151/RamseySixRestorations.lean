import MathProofs.Erdos151.RamseySixEquality
import MathProofs.Erdos151.RamseyShortDual

/-! In the equality case each row contains at most three triples.
The double uses only marks with three private vertices. Every pair
therefore admits the lossless order of the two deletions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

private theorem half (p : SixBudget A L) (size : (triples L).card = 6)
    (full : mass A (triples L) = 6) (a : Fin 6) :
    (triples L ∩ row L a).card ≤ 3 := by
  let T := triples L
  let B := triples L ∩ row L a
  have sub : B ⊆ T := inter_subset_left
  have ind : Independent A B := (p.toRows.row_ind a).subset inter_subset_right
  have dis : Disjoint (T \ B) B := sdiff_disjoint
  have pay := sum_le_sum (s := T \ B) fun x i => triple_limit p x (mem_sdiff.mp i).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,size,mul_one] at pay
  change links A (T \ B) T ≤ 6 - B.card at pay
  have j := links_join (G := A) dis
  have k := links_split (G := A) (U := T \ B) dis
  rw [sdiff_union_of_subset sub] at j
  rw [sdiff_union_of_subset sub,links_self] at k
  have zero : mass A B = 0 := links_independent ind
  change B.card ≤ 3
  change mass A T = 6 at full
  omega

theorem short_rows (p : SixBudget A L) (none : (quads L).card = 0)
    (one : (twice L).card = 1) (size : (triples L).card = 6)
    (full : mass A (triples L) = 6) (no : blankLoad A L = 0)
    (a : Fin 6) : (row L a).card ≤ 7 := by
  let B := twice L ∩ row L a
  have cap : (group L a).card + B.card ≤ 4 := by
    have sub : B ⊆ twice L := inter_subset_left
    have := card_le_card sub
    by_cases pos : 0 < B.card
    · obtain ⟨z,i⟩ := card_pos.mp pos
      obtain ⟨u,v⟩ := mem_inter.mp i
      have small := quiet_marks p no u (mem_filter.mp v).2
      have three : (group L a).card = 3 := (mem_filter.mp small).2
      omega
    have := p.private_cap a
    omega
  have inc : row L a ⊆ group L a ∪ B ∪ (triples L ∩ row L a) := by
    intro z i
    have u : a ∈ L z := (mem_filter.mp i).2
    have pos := card_pos.mpr (show (L z).Nonempty from ⟨a,u⟩)
    have ne : (L z).card ≠ 4 := by
      intro f
      have := card_pos.mpr (show (quads L).Nonempty from ⟨z,mem_filter.mpr ⟨mem_univ _,f⟩⟩)
      omega
    by_cases single : (L z).card = 1
    · have eq : {a} = L z := eq_of_subset_of_card_le (singleton_subset_iff.mpr u)
        (by rw [single,card_singleton])
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
    by_cases two : (L z).card = 2
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,two⟩,i⟩))
    have := p.degree z
    have := min_five p.thin z
    exact mem_union_right _ (mem_inter.mpr ⟨mem_triple.mpr (by omega),i⟩)
  have le := (card_le_card inc).trans (card_union_le _ _)
  have := card_union_le (group L a) B
  have := half p size full a
  omega

set_option synthInstance.maxSize 2048 in
theorem exclude41 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (p : SixBudget g.graph L) (m : mass g.graph univ = 254)
    (s : (∑ z, (L z).card) = 41) : False := by
  have gain := gain_min p m s
  have first := gain41 long ok g s (by rw [p.six]; decide)
  rw [p.six,p.count] at first
  obtain ⟨q,d,t,full,no,bound⟩ := equality41 p m s (by omega)
  have rows := short_rows p q d t full no
  have lines := sum_nine_with g L (fun _ => 0) (by
    intro K i
    obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_powersetCard.mp i).2
    exact ordered_floor ok g ⟨a,b,ne,lab,rows b⟩)
  simp only [sum_const_zero,add_zero] at lines
  have fee := gain_fee p.toRows
  have ledger := loaded_ledger p.toRows
  rw [row_contacts] at ledger
  have contacts := full_group_contacts p.toRows p.covers (by rw [p.six]; decide)
  rw [p.six,p.count] at contacts
  rw [p.six,s] at fee
  rw [p.six] at ledger
  omega

end Erdos151.MarkSums.SixBlanks
