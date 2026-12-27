import MathProofs.Erdos151.RamseyBlockContacts

/-! If twice the number of blanks plus the private count is 33,
five or six blanks leave fewer than seven contacts to triples.
A complementary block containing an edge then has order at most three. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem few_contacts (h : Rows A L)
    (counts : ((blank L).card = 5 ∧ (once L).card = 23) ∨
      ((blank L).card = 6 ∧ (once L).card = 21)) :
    links A (blank L) (triples L) ≤ 6 := by
  have big (z) (i : z ∈ triples L) : 2 ≤ (L z).card := by
    have := mem_triple.mp i
    omega
  rcases counts with ⟨t,p⟩|⟨t,p⟩
  · have := five_side_budget h big t
    omega
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [t] at low
  change 6 ≤ mass A (blank L) at low
  have := private_cost_six h t
  have := blank_contact_budget h big
  omega

theorem edge_charge (h : Rows A L) (many : 16 ≤ (once L).card)
    (i : x ∈ triples L) (j : y ∈ triples L) (e : A.Adj x y) :
    2*(blank L).card + (once L).card +
      4*((neighborsIn A (triples L) x).card + (neighborsIn A (triples L) y).card) ≤
      42 + links A (blank L) (triples L) := by
  have k := mem_triple.mp i
  have left : x ∈ cls L (L x) := mem_cls.mpr rfl
  have sub := opposite_class h k left
  have right := sub (mem_neighbors.mpr ⟨j,e⟩)
  have back := opposite_class h (other_three k) right
  rw [other_other] at back
  have side : BothSides L (L x) :=
    ⟨k,⟨card_pos.mpr ⟨x,left⟩,class_four h k many⟩,
      ⟨card_pos.mpr ⟨y,right⟩,class_four h (other_three k) many⟩⟩
  have cost := one_charge h side
  rw [block_size] at cost
  have := card_le_card sub
  have := card_le_card back
  omega

theorem edge_degrees (h : Rows A L) (many : 16 ≤ (once L).card)
    (room : 27 + links A (blank L) (triples L) ≤ 2*(blank L).card + (once L).card)
    (i : x ∈ triples L) (j : y ∈ triples L) (e : A.Adj x y) :
    (neighborsIn A (triples L) x).card + (neighborsIn A (triples L) y).card ≤ 3 := by
  have := edge_charge h many i j e
  omega

end Erdos151.MarkSums.TripleBlocks
