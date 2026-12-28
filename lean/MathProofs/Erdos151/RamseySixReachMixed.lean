import MathProofs.Erdos151.RamseySixReachMixedCubic
import MathProofs.Erdos151.RamseySixReachDense

/-! Nonadjacent triples of degrees five and six with two and three
double neighbors. At eight edges in the doubles, the smaller side
must fit inside the other triple, forcing complementary labels. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y v : Point}

private theorem mixed_distinct (p : Data A L D) (inj : Set.InjOn L ↑D)
    (a : (L x).card = 3) (b : (L y).card = 3)
    (left : (neighborsIn A D x).card = 2) (right : (neighborsIn A D y).card = 3)
    (i : v ∈ neighborsIn A D x) (j : v ∉ neighborsIn A D y) (m : 16 ≤ mass A D) :
    False := by
  let B := neighborsIn A D x
  have sub : B ⊆ D := filter_subset _ _
  have fit := p.dense_side inj b right m
  have inc (u) (k : u ∈ B) : L u ⊆ L y := by
    apply fit u
    refine mem_sdiff.mpr ⟨sub k,fun h => ?_⟩
    have dis : Disjoint (L u) (L v) := by
      refine disjoint_left.mpr fun z r s => ?_
      have opp := near_triple p.rows (mem_neighbors.mp h).2
      exact mem_other.mp (opp r) (fit v (mem_sdiff.mpr ⟨sub i,j⟩) s)
    have bound := card_le_card (union_subset (near_triple p.rows (mem_neighbors.mp k).2)
      (near_triple p.rows (mem_neighbors.mp i).2))
    rw [card_union_of_disjoint dis,p.two u (sub k),p.two v (sub i),other_three a] at bound
    omega
  have hit : neighborsIn A B x = B :=
    Subset.antisymm (filter_subset _ _)
      (fun _ k => mem_neighbors.mpr ⟨k,(mem_neighbors.mp k).2⟩)
  have distinct : Set.InjOn L ↑B := fun _ l _ r => inj (sub l) (sub r)
  have opp : L x = other (L y) := eq_of_subset_of_card_le
    (split_pairs (z := x) p.rows p.two sub inc b distinct (by rw [hit]; exact left.ge))
    ((other_three b).le.trans a.ge)
  have first := side_slots p.rows p.two a
  have second := side_slots p.rows p.two b
  rw [opp] at first
  have bx : B ⊆ insidePairs L D (L y) := fun u k => mem_filter.mpr ⟨sub k,inc u k⟩
  have cy : neighborsIn A D y ⊆ insidePairs L D (other (L y)) := fits p.rows
  have := card_le_card bx
  have := card_le_card cy
  have := private_split L (L y)
  have := p.count
  change B.card = 2 at left
  omega

theorem Data.reach_mixed (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (no : ¬ A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (dy : (neighborsIn A univ y).card = 6) (hi : mass A univ ≤ 260)
    (out : Outside A D x y) (left : (neighborsIn A D x).card = 2)
    (right : (neighborsIn A D y).card = 3) (many : 16 ≤ mass A D)
    (need : bill A L + 4 ≤ 4*(2+3) + mass A D + 2) : False := by
  have ne : x ≠ y := by rintro rfl; omega
  obtain ⟨z,i,j⟩ : ∃ z ∈ neighborsIn A D x, z ∉ neighborsIn A D y := by
    by_contra! all
    have inc : neighborsIn A D x ⊆ label A univ x y := fun u k =>
      mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp k).2,(mem_neighbors.mp (all u k)).2⟩
    have := LowPairs.common p.rows.thin ne dx.le dy.le (by omega)
    have := card_le_card inc
    omega
  by_cases nine : mass A D = 18
  · exact p.mixed_cubic b no dx dy hi out left right i j nine
  have cap := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.size] at cap
  obtain ⟨_,even⟩ := mass_even A D
  exact mixed_distinct p (p.distinct (by omega)) a b left right i j many

end Erdos151.MarkSums.SixPairs
