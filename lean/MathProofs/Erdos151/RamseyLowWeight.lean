import MathProofs.Erdos151.RamseyTwoTriples
import MathProofs.Erdos151.RamseyQuadSlots

/-! Four blanks, 23 private vertices and 39 incidences. When both
triples see three of the five doubles, removing their common neighbors
leaves room for at most four edges on the doubles in total. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Low127
open Frozen TripleBlocks TripleWalks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {U T D : Finset Point} {x y : Point}

private theorem shared (h : Thin A univ 8) (five : D.card = 5) (ne : x ≠ y)
    (dx : (neighborsIn A univ x).card ≤ 6) (dy : (neighborsIn A univ y).card ≤ 6)
    (six : (neighborsIn A D x).card + (neighborsIn A D y).card = 6) :
    mass A D ≤ 8 := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  change B.card + C.card = 6 at six
  have sub : B ∩ C ⊆ D := inter_subset_left.trans (filter_subset _ _)
  have inc : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have size := card_union_add_card_inter B C
  have both : B ∩ C ⊆ label A univ x y := fun v m =>
    mem_label.mpr ⟨mem_univ v,(mem_neighbors.mp (mem_inter.mp m).1).2,
      (mem_neighbors.mp (mem_inter.mp m).2).2⟩
  have cases : (B ∩ C).card = 1 ∨ (B ∩ C).card = 2 := by
    have := LowPairs.common h ne dx dy (by decide)
    have := card_le_card both
    have := card_le_card inc
    omega
  have inside (v) (m : v ∈ B ∩ C) : (neighborsIn A D v).card ≤ (D \ (B ∪ C)).card := by
    apply card_le_card
    intro w i
    obtain ⟨d,e⟩ := mem_neighbors.mp i
    exact mem_sdiff.mpr ⟨d,fun t => (mem_union.mp t).elim
      (fun j => side_ind h.tf D x (mem_inter.mp m).1 j e)
      (fun j => side_ind h.tf D y (mem_inter.mp m).2 j e)⟩
  have total := sum_le_sum inside
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset inc,five] at total
  change links A (B ∩ C) D ≤ (B ∩ C).card * (5 - (B ∪ C).card) at total
  have cap := LowPairs.mass_bound h.tf (D \ (B ∩ C))
  rw [card_sdiff_of_subset sub,five] at cap
  have part := links_join (G := A) (show Disjoint (D \ (B ∩ C)) (B ∩ C) from sdiff_disjoint)
  have zero : mass A (B ∩ C) = 0 := links_independent
    ((side_ind h.tf D x).subset inter_subset_left)
  rw [sdiff_union_of_subset sub,zero] at part
  have bound := links_mono (G := A) (U := B ∩ C) (show D \ (B ∩ C) ⊆ D from sdiff_subset)
  rw [links_flip A D] at bound
  rcases cases with eq | eq <;> rw [eq] at total cap <;> omega

private theorem two_triples (h : Rows A L) (p : (once L).card = 23)
    (sub : T ⊆ U) (shape : ∀ z ∈ U, extra (L z).card = 1 + if z ∈ T then 1 else 0)
    (five : (U \ T).card = 5) (a : (L x).card = 3) (b : (L y).card = 3)
    (ne : x ≠ y) (pair : T = {x,y}) : 4 * links A T U + mass A (U \ T) ≤ 32 := by
  have cap := LowPairs.mass_bound h.thin.tf (U \ T)
  rw [five] at cap
  by_cases few : links A T U ≤ 5
  · omega
  have left := triple_slots h sub shape a
  have right := triple_slots h sub shape b
  have part := private_split L (L x)
  have split (S : Finset Point) : links A T S =
      (neighborsIn A S x).card + (neighborsIn A S y).card := by rw [pair,links,sum_pair ne]
  have sum := split U
  by_cases e : A.Adj x y
  · have mx : x ∈ T := by rw [pair]; simp
    have my : y ∈ T := by rw [pair]; simp
    have first := card_pos.mpr (show (neighborsIn A T x).Nonempty from
      ⟨y,mem_neighbors.mpr ⟨my,e⟩⟩)
    have second := card_pos.mpr (show (neighborsIn A T y).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨mx,e.symm⟩⟩)
    rw [complementary h a b e,other_other] at right
    omega
  have px := private_bound h (L x)
  have py := private_bound h (L y)
  rw [a] at px
  rw [b] at py
  have := private_split L (L y)
  have total := links_split (G := A) (U := T) (show Disjoint (U \ T) T from sdiff_disjoint)
  have zero : mass A T = 0 := by rw [pair,nonedge_mass e]
  rw [sdiff_union_of_subset sub,links_self,zero,split (U \ T)] at total
  have dx := h.degree x
  have dy := h.degree y
  have := shared h.thin five ne (by omega) (by omega) (by omega)
  omega

set_option maxHeartbeats 800000 in
theorem upper (h : Rows A L) (t : (blank L).card = 4) (p : (once L).card = 23)
    (s : (∑ x, (L x).card) = 39) : weighted A (fun x => extra (L x).card) ≤ 32 := by
  have weight : (∑ x, extra (L x).card) = 9 := by rw [extra_weight,s,t]
  by_cases small : ∀ z, (L z).card ≤ 3
  · let U := supportOf fun v => extra (L v).card
    have size : U.card = 7 := by unfold U; rw [LowPairs.extra_support,t,p]
    obtain ⟨T,sub,shape,count,_,_,_,three⟩ := support_profile h small weight
    change U.card + T.card = 9 at count
    obtain ⟨x,y,ne,pair⟩ := card_eq_two.mp (show T.card = 2 by omega)
    have mx : x ∈ T := by rw [pair]; simp
    have my : y ∈ T := by rw [pair]; simp
    have five : (U \ T).card = 5 := by rw [card_sdiff_of_subset sub]; omega
    rw [← Heavy.restrict_total,split_weight A sub shape]
    exact two_triples h p sub shape five (three x mx) (three y my) ne pair
  obtain ⟨z,big⟩ := not_forall.mp small
  have four : (L z).card = 4 := by
    have := h.degree z
    have := min_five h.thin z
    omega
  obtain ⟨c,slots,cap⟩ := quad_weight h four
  have bound := private_bound h (L z)
  rw [four] at bound
  rw [weight] at cap
  omega

end Erdos151.MarkSums.Low127
