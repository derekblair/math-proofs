import MathProofs.Erdos151.RamseyFive129QuadGain
import MathProofs.Erdos151.RamseySixEquality
import MathProofs.Erdos151.RamseyFiveTripleSides
import MathProofs.Erdos151.RamseySideCopies

/-! At five blanks, 23 private vertices and forty incidences, deleting
a quad leaves three triples and two doubles. Each double misses an end
of every matching edge, so the ordered weight left is at most 26. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen TripleBlocks Heavy

variable {A : SimpleGraph Point} {L : Point → Label} {V T : Finset Point}

private theorem after_deletion (tf : TriangleFreeOn A univ)
    (sub : T ⊆ V) (three : T.card = 3) (two : (V \ T).card = 2)
    (deg : ∀ y ∈ T, (neighborsIn A T y).card ≤ 1) :
    4 * links A T V + mass A (V \ T) ≤ 26 := by
  have each (z) (_ : z ∈ V \ T) :
      2*(neighborsIn A T z).card + mass A T ≤ 6 := by
    have := TripleWalks.missed_ends tf deg z
    have := card_le_card (show neighborsIn A T z ⊆ T from filter_subset _ _)
    omega
  have contacts := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,two] at contacts
  change 2*links A (V \ T) T + 2*mass A T ≤ 2*6 at contacts
  have part := links_split (G := A) (U := T) (show Disjoint (V \ T) T from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self,links_flip A T (V \ T)] at part
  have bound := LowPairs.mass_bound tf (V \ T)
  rw [two] at bound
  omega

set_option maxHeartbeats 800000 in
theorem no_quad (h : Rows A L) (m : mass A univ = 258)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 40)
    (deg : ∀ y ∈ triples L, (neighborsIn A (triples L) y).card ≤ 1)
    (need : 4 + 2*(blankLoad A L + gains A L) ≤ weighted A (fun z => extra (L z).card)) :
    ∀ z, (L z).card ≤ 3 := by
  intro x
  by_contra! big
  have four : (L x).card = 4 := by
    have := h.degree x
    have := min_five h.thin x
    omega
  have i : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
  have one : (quads L).card = 1 := by
    have charge := quad_charge h (by omega)
    rw [m] at charge
    have := card_pos.mpr (show (quads L).Nonempty from ⟨x,i⟩)
    omega
  have three : (triples L).card = 3 := by have := SixBlanks.count_large h; omega
  let w := fun z => extra (L z).card
  let U := supportOf w
  let B := U.erase x
  have val : w x = 3 := by simp [w,extra,four]
  have u : x ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w x by omega⟩
  have sub : triples L ⊆ B := by
    intro z j
    have ne : z ≠ x := by
      intro eq
      have := mem_triple.mp j
      rw [eq,four] at this
      omega
    exact mem_erase.mpr ⟨ne,triple_support L j⟩
  have two : (B \ triples L).card = 2 := by
    have size : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    rw [card_sdiff_of_subset sub,show B.card = U.card - 1 from card_erase_of_mem u]
    omega
  have few : (neighborsIn A B x).card ≤ 1 := by
    have cap := private_bound h (L x)
    rw [four] at cap
    have slots := (quad_weight_count h four).1
    change (once L).card + 2*(neighborsIn A B x).card ≤ privateSum L (L x) + 10 at slots
    omega
  have gain := quad_gain h m i three few
  have shape (z) (j : z ∈ B) : w z = 1 + if z ∈ triples L then 1 else 0 := by
    obtain ⟨ne,a⟩ := mem_erase.mp j
    have pos : 0 < (L z).card - 1 := (mem_filter.mp a).2
    have small : (L z).card ≠ 4 := by
      intro eq
      have j' : z ∈ quads L := mem_filter.mpr ⟨mem_univ _,eq⟩
      exact ne (card_le_one_iff.mp one.le j' i)
    have := h.degree z
    have := min_five h.thin z
    simp only [w,extra,mem_triple]
    split <;> omega
  have unit (z) (j : z ∈ neighborsIn A B x) : w z = 1 := by
    obtain ⟨a,e⟩ := mem_neighbors.mp j
    have := quad_neighbor h i (y := z) (mem_neighbors.mpr ⟨mem_univ _,e⟩)
    rw [shape z a,if_neg (show z ∉ triples L by rw [mem_triple]; omega)]
  have erase := LowPairs.total_add (A := A) (w := w) (notMem_erase x U)
  rw [insert_erase u,val] at erase
  change total A w U U = total A w B B + 2 * (3 * load A w B x) at erase
  rw [TripleWalks.split_weight A sub shape,load,sum_congr rfl unit,
    sum_const,smul_eq_mul,mul_one] at erase
  have := after_deletion h.thin.tf sub three two deg
  rw [← restrict_total] at need
  change 4 + 2*(blankLoad A L + gains A L) ≤ total A w U U at need
  omega

end Erdos151.MarkSums.Five129
