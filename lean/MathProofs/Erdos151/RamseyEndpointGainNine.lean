import MathProofs.Erdos151.RamseyEndpointGainSeven
import MathProofs.Erdos151.RamseyDistinctDoubles

/-! Nine doubles have at most eighteen internal edges. Equality
cannot meet the restoration budget because it leaves no contact
with blanks, forcing nine different double labels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point}

private theorem nine_low (h : Thin A univ 8) (size : D.card = 9)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7) : mass A D ≤ 36 := by
  obtain ⟨x,m,mx⟩ := exists_max_image D (fun x => (neighborsIn A D x).card)
    (card_pos.mp (by omega))
  let B := neighborsIn A D x
  let C := D \ B
  have sub : B ⊆ D := filter_subset _ _
  have n : C.card = 9-B.card := by unfold C; rw [card_sdiff_of_subset sub,size]
  have ix : x ∈ C := mem_sdiff.mpr ⟨m,fun u => (mem_neighbors.mp u).2.ne rfl⟩
  have cap : B.card ≤ 7 :=
    (card_le_card (filter_subset_filter (A.Adj x) (subset_univ D))).trans (low x m)
  by_cases small : B.card ≤ 4
  · have top := sum_le_sum (s := D) fun i a => mx i a
    rw [sum_const,smul_eq_mul,size] at top
    change mass A D ≤ 9 * B.card at top
    omega
  have left : links A C D ≤ C.card * B.card := by
    have u := sum_le_sum (s := C) fun i a => mx i (mem_sdiff.mp a).1
    rw [sum_const,smul_eq_mul] at u
    exact u
  have each (z) (j : z ∈ C.erase x) : (neighborsIn A B z).card ≤ 4 := by
    obtain ⟨ne,k⟩ := mem_erase.mp j
    have contain : neighborsIn A B z ⊆ label A univ x z :=
      fun _ u => mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_neighbors.mp u).1).2,
        (mem_neighbors.mp u).2⟩
    have := LowPairs.common h ne.symm (low x m) (low z (mem_sdiff.mp k).1) (by decide)
    have := card_le_card contain
    omega
  have cross : links A C B ≤ B.card + (C.card - 1) * 4 := by
    have u := sum_le_sum each
    rw [sum_const,smul_eq_mul,card_erase_of_mem ix] at u
    rw [links,← add_sum_erase _ _ ix]
    exact Nat.add_le_add (card_le_card (filter_subset _ _)) u
  have dis : Disjoint C B := sdiff_disjoint
  have eq : C ∪ B = D := sdiff_union_of_subset sub
  have split := links_add (G := A) (U := D) dis
  have right := links_split (G := A) (U := B) dis
  have independent : links A B B = 0 := links_independent (DoubleSides.side_ind h.tf D x)
  rw [eq,independent,add_zero,links_flip A B C] at right
  rw [eq,links_self,right] at split
  obtain ⟨_,even⟩ := mass_even A D
  rw [n] at left cross
  have choices : B.card = 5 ∨ B.card = 6 ∨ B.card = 7 := by omega
  rcases choices with d|d|d <;> rw [d] at left cross <;> omega

private theorem different (h : Rows A L) (t : (blank L).card = 4)
    (p : (once L).card = 21) (two : ∀ x ∈ D, (L x).card = 2)
    (no : blankLoad A L = 0) : Set.InjOn L ↑D := by
  intro x i y _ same
  by_contra diff
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (two x i)
  have paid := h.repeated_pair ne diff eq (same.symm.trans eq)
  have rest := private_bound h (TripleBlocks.other {a,b})
  have n : (TripleBlocks.other {a,b}).card = 4 := by
    rw [TripleBlocks.other,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  rw [n] at rest
  have split := private_split L {a,b}
  rw [show privateSum L {a,b} = (group L a).card + (group L b).card by
    rw [privateSum,sum_pair ne]] at split
  have le := sum_le_sum_of_subset
    (f := fun z => (neighborsIn A (blank L) z).card * extra (L z).card)
    (subset_univ ({x,y} : Finset Point))
  rw [sum_pair diff,← same,two x i,show extra 2 = 1 by rfl,mul_one,mul_one] at le
  unfold blankLoad at no
  omega

theorem nine_doubles_weight (h : Rows A L) (t : (blank L).card = 4)
    (p : (once L).card = 21) (s : (∑ x, (L x).card) = 39) :
    weighted A (fun x => extra (L x).card) < 36 + blankLoad A L := by
  let D := supportOf fun x => extra (L x).card
  have size : D.card = 9 := by unfold D; rw [LowPairs.extra_support,t,p]
  have two (x) (i : x ∈ D) : (L x).card = 2 := by
    have : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have := label_limit L x
    omega
  have low (x) (i : x ∈ D) : (neighborsIn A univ x).card ≤ 7 := by
    have := h.degree x
    have := two x i
    omega
  have one (x) (i : x ∈ D) : extra (L x).card = 1 := by rw [two x i,show extra 2 = 1 by rfl]
  rw [← Heavy.restrict_total,LowPairs.unit_total (D := D) (w := fun x => extra (L x).card) one]
  by_contra! need
  have := nine_low h.thin size low
  have inj := different h t p two (by omega)
  have bound := DoubleLabels.distinct_mass h two inj
  rw [size] at bound
  omega

end Erdos151.MarkSums
