import MathProofs.Erdos151.RamseyGoodSixPrices

/-! The doubles on a good six are independent. Their two contacts
among the doubles therefore give at least four ordered edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem GoodSix.incident (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (degree : DegreeBudget A L 132) (p : PairFloors A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (n : (once L).card = 24) (s : (∑ x, (L x).card) = 40)
    {a : Fin 6} (g : a ∈ GoodSix.good L) : 2 ≤ links A (through L a) (twice L) := by
  have total : 2*132 + (∑ z, (L z).card) + (blank L).card = 306 := by omega
  have small (z) : (L z).card ≤ 2 := by have := label_limit L z; omega
  apply GoodSix.two_contacts h small t n (GoodSix.six long g)
  intro b ne
  have := GoodSix.restored_lower h long (degree.2.2 total) p m g ne
  omega

private theorem cut_mass {D U : Finset Point} (sub : U ⊆ D) (ind : Independent A U) :
    2*links A U D ≤ mass A D := by
  have dis : Disjoint (D \ U) U := sdiff_disjoint
  have split := links_split (G := A) (U := U) dis
  rw [sdiff_union_of_subset sub,links_independent ind,links_flip A U (D \ U)] at split
  have count := links_join (G := A) dis
  rw [sdiff_union_of_subset sub] at count
  omega

theorem two_double_edges132 (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (degree : DegreeBudget A L 132) (p : PairFloors A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (n : (once L).card = 24) (s : (∑ x, (L x).card) = 40) :
    4 ≤ weighted A (fun x => extra (L x).card) := by
  obtain ⟨a,g,_,_,_⟩ := one_lt_card.mp (GoodSix.many h long s.le)
  have need := GoodSix.incident h long degree p m t n s g
  have sub : through L a ⊆ row L a :=
    fun _ i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2⟩
  have bound := cut_mass (show through L a ⊆ twice L from filter_subset _ _)
    ((h.row_ind a).subset sub)
  have support : supportOf (fun x => extra (L x).card) = twice L := by
    ext x
    have := label_limit L x
    simp only [supportOf,extra,twice,mem_filter,mem_univ,true_and]
    omega
  have one (x) (i : x ∈ twice L) : extra (L x).card = 1 := by
    rw [(mem_filter.mp i).2,show extra 2 = 1 by rfl]
  rw [← Heavy.restrict_total,support,
    LowPairs.unit_total (D := twice L) (w := fun x => extra (L x).card) one]
  omega

end Erdos151.MarkSums
