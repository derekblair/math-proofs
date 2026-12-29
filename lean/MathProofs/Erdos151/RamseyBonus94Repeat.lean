import MathProofs.Erdos151.RamseyEnd132
import MathProofs.Erdos151.RamseyEnd132Twelve

/-! At three blanks and 39 incidences a repeated pair must be
carried by the unique triple and a double supported on that triple.
There is room for at most one such double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Bonus94
open Frozen TripleBlocks SixPairs

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

def Repeated (L : Point → Label) (K : Label) : Prop :=
  ∃ x y, x ≠ y ∧ K ⊆ L x ∧ K ⊆ L y

private theorem witness (h : Rows A L) (high : 23 ≤ (once L).card)
    (small : ∀ x, (L x).card ≤ 3) (few : (triples L).card ≤ 1)
    (k : K.card = 2) (rep : Repeated L K) :
    ∃ x ∈ triples L, ∃ d ∈ insidePairs L (twice L) (L x), K = L d := by
  obtain ⟨x,y,ne,l,r⟩ := rep
  have left := card_le_card l
  have right := card_le_card r
  have dx := small x
  have dy := small y
  by_cases tx : (L x).card = 3
  · have pair : (L y).card = 2 := by
      by_contra bad
      exact ne (card_le_one_iff.mp few (mem_triple.mpr tx) (mem_triple.mpr (by omega)))
    have eq : K = L y := eq_of_subset_of_card_le r (by omega)
    exact ⟨x,mem_triple.mpr tx,y,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,pair⟩,eq.symm.subset.trans l⟩,eq⟩
  have i : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have eq : K = L x := eq_of_subset_of_card_le l (by omega)
  have ty : (L y).card = 3 := by
    by_contra bad
    have j : y ∈ twice L := mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact distinct_pairs h high i j ne (eq.symm.trans (eq_of_subset_of_card_le r (by omega)))
  exact ⟨y,mem_triple.mpr ty,x,mem_filter.mpr ⟨i,eq.symm.subset.trans r⟩,eq⟩

theorem repeated_bound (h : Rows A L) (t : (blank L).card = 3)
    (s : (∑ x, (L x).card) = 39) (U : Finset Label) (sub : U ⊆ pairs) :
    (U.filter (Repeated L)).card ≤ 1 := by
  obtain ⟨lo,hi⟩ := h.singleton_count
  have small (x) : (L x).card ≤ 3 := by have := label_limit L x; omega
  have count := count_triples small
  have few : (triples L).card ≤ 1 := by omega
  apply card_le_one_iff.mpr
  intro K J i j
  obtain ⟨ki,r⟩ := mem_filter.mp i
  obtain ⟨ji,q⟩ := mem_filter.mp j
  obtain ⟨x,ix,d,id,eq⟩ := witness h (by omega) small few (mem_powersetCard.mp (sub ki)).2 r
  obtain ⟨y,iy,f,jf,same⟩ := witness h (by omega) small few (mem_powersetCard.mp (sub ji)).2 q
  have xy := card_le_one_iff.mp few ix iy
  subst y
  have three := mem_triple.mp ix
  have one : (insidePairs L (twice L) (L x)).card ≤ 1 := by
    have := card_pos.mpr (show (triples L).Nonempty from ⟨x,ix⟩)
    have := private_split L (L x)
    have cap := private_bound h (other (L x))
    rw [other_three three] at cap
    have two (z) (m : z ∈ twice L) : (L z).card = 2 := (mem_filter.mp m).2
    have := side_slots h two three
    omega
  rw [eq,same,card_le_one_iff.mp one id jf]

end Erdos151.MarkSums.Bonus94
