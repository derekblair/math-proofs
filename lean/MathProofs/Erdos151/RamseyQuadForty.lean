import MathProofs.Erdos151.RamseyQuadSlots
import MathProofs.Erdos151.RamseyFiveExtraGain

/-! Two positive neighbors of a quad both carry the complementary
pair. At six blanks their repetition increases the contact cost. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem quad_forty (h : Rows A L) (c : CoversBlanks A L)
    (m : mass A univ = 254) (s : (∑ x, (L x).card) = 40)
    (counts : ((blank L).card = 5 ∧ (once L).card = 23) ∨
      ((blank L).card = 6 ∧ (once L).card = 21))
    (need : 10*(blank L).card + (∑ a, links A (blank L) (row L a)) +
      blankLoad A L + 2*gains A L ≤ 82 + weighted A (fun y => extra (L y).card)) :
    ∀ x, (L x).card ≤ 3 := by
  intro x
  by_contra! many
  have four : (L x).card = 4 := by
    have := min_five h.thin x
    have := h.degree x
    omega
  have quad : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
  have pos := card_pos.mpr (show (quads L).Nonempty from ⟨x,quad⟩)
  have gain := five_extra_gain h m s (by omega)
  have cap := private_bound h (L x)
  rw [four] at cap
  obtain ⟨slots,weight⟩ := quad_weight_count h four
  have paid := full_group_contacts h c (by omega)
  rw [← row_contacts] at paid
  rw [extra_weight,s] at weight
  rcases counts with ⟨t,p⟩|⟨t,p⟩
  · rw [t,p] at paid
    rw [t] at weight
    omega
  rw [t,p] at paid
  rw [t] at weight
  let U := supportOf fun y => extra (L y).card
  have label (y) (i : y ∈ neighborsIn A (U.erase x) x) : L y = other (L x) := by
    obtain ⟨j,e⟩ := mem_neighbors.mp i
    have low : 0 < (L y).card - 1 := (mem_filter.mp (mem_erase.mp j).2).2
    have size : (other (L x)).card = 2 := by
      rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,four]
    exact eq_of_subset_of_card_le (fun _ u => mem_other.mpr fun v =>
      disjoint_left.mp (h.apart _ _ e) v u) (by omega)
  have high : 1 < (neighborsIn A (U.erase x) x).card := by omega
  obtain ⟨y,i,z,j,ne⟩ := one_lt_card.mp high
  have two : (L y).card = 2 := by
    rw [label y i,other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,four]
  have := repeat_cost h c t ne two ((label y i).trans (label z j).symm)
  omega

end Erdos151.MarkSums
