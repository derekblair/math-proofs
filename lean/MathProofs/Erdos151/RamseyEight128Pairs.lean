import MathProofs.Erdos151.RamseyEightDoubleSides

/-! In the nonneighbors of a degree-five vertex, a pair with two
common neighbors needs an extra unit of degree beyond its contacts
with the side. A four-cycle gives two such pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Eight128

variable {A : SimpleGraph Point} {B Z H I : Finset Point} {x u v : Point}

theorem apart (tf : TriangleFreeOn A univ) (edge : A.Adj u v) (S : Finset Point) :
    Disjoint (neighborsIn A S u) (neighborsIn A S v) :=
  disjoint_left.mpr fun z i j => tf (mem_univ _) (mem_univ _) (mem_univ z)
    edge (mem_neighbors.mp i).2 (mem_neighbors.mp j).2

theorem adjacent (tf : TriangleFreeOn A univ) (edge : A.Adj u v) (S : Finset Point) :
    (neighborsIn A S u).card + (neighborsIn A S v).card ≤ S.card := by
  rw [← card_union_of_disjoint (apart tf edge S)]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

private theorem pair_cost (h : Thin A univ 8) (dx : (neighborsIn A univ x).card ≤ 5)
    (side : ∀ y ∈ B, A.Adj x y) (hz : H ⊆ dual A univ x) (iz : I ⊆ dual A univ x)
    (two : H.card = 2) (many : 2 ≤ I.card) (allEdges : ∀ y ∈ H, ∀ z ∈ I, A.Adj y z) :
    links A H B + I.card ≤ 1 + ∑ y ∈ H, SixJoined.charge A y := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have ha : a ∈ dual A univ x := hz (by simp)
  have hb : b ∈ dual A univ x := hz (by simp)
  obtain ⟨c,mc⟩ := card_pos.mp (show 0 < I.card by omega)
  have no : ¬ A.Adj a b := fun e => h.tf (mem_univ _) (mem_univ _) (mem_univ c)
    e (allEdges a (by simp) c mc) (allEdges b (by simp) c mc)
  have pair := (h.away (k := 7) (mem_univ x)).second_bound (k := 5) ha
    (mem_dual.mpr ⟨hb,ne.symm,no⟩) ramsey_six
  have both : I ⊆ label A (dual A univ x) a b := fun z j =>
    mem_label.mpr ⟨iz j,allEdges a (by simp) z j,allEdges b (by simp) z j⟩
  have part (y : Point) (m : y ∈ dual A univ x) :
      (neighborsIn A (dual A univ x) y).card + (neighborsIn A B y).card ≤
        5 + SixJoined.charge A y := by
    have inc : neighborsIn A B y ⊆ label A univ x y := fun z j =>
      mem_label.mpr ⟨mem_univ _,side z (mem_neighbors.mp j).1,(mem_neighbors.mp j).2⟩
    have := card_le_card inc
    have := degree_split m
    have := SixJoined.degree A y
    omega
  have size := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at size
  have := card_le_card both
  have := part a ha
  have := part b hb
  rw [links,sum_pair ne,sum_pair ne]
  omega

theorem cycle_cost (h : Thin A univ 8) (dx : (neighborsIn A univ x).card ≤ 5)
    (side : ∀ y ∈ B, A.Adj x y) (away : Z ⊆ dual A univ x) (sub : H ⊆ Z)
    (two : H.card = 2) (inc : I ⊆ Z \ H) (many : 2 ≤ I.card)
    (allEdges : ∀ y ∈ H, ∀ z ∈ I, A.Adj y z) :
    links A Z B + I.card ≤ ∑ y ∈ Z, SixJoined.charge A y := by
  obtain ⟨J,ji,pair⟩ := exists_subset_card_eq many
  have js : J ⊆ Z \ H := ji.trans inc
  have first := pair_cost h dx side (sub.trans away)
    ((inc.trans sdiff_subset).trans away) two many allEdges
  have second := pair_cost h dx side ((js.trans sdiff_subset).trans away)
    (sub.trans away) pair two.ge (fun y m z j => (allEdges z j y (ji m)).symm)
  have each (y) (m : y ∈ (Z \ H) \ J) :
      (neighborsIn A B y).card ≤ SixJoined.charge A y := by
    have cap : neighborsIn A B y ⊆ label A univ x y := fun z j =>
      mem_label.mpr ⟨mem_univ _,side z (mem_neighbors.mp j).1,(mem_neighbors.mp j).2⟩
    have n := (mem_dual.mp (away (mem_sdiff.mp (mem_sdiff.mp m).1).1)).2.1
    have := LowPairs.common h n.symm dx (SixJoined.degree A y) (by omega)
    have := card_le_card cap
    omega
  have rest := sum_le_sum each
  have := sum_sdiff (f := SixJoined.charge A) sub
  have := sum_sdiff (f := SixJoined.charge A) js
  have := sum_sdiff (f := fun y => (neighborsIn A B y).card) sub
  have := sum_sdiff (f := fun y => (neighborsIn A B y).card) js
  unfold links at first second ⊢
  omega

end Erdos151.MarkSums.Eight128
