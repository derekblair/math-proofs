import MathProofs.Erdos151.RamseySixPairsFour
import MathProofs.Erdos151.RamseySixPairsSide
import MathProofs.Erdos151.RamseySixPairsCubic
import MathProofs.Erdos151.RamseySixApart
import MathProofs.Erdos151.RamseyPairSquare

/-! Separate the four contacts from the tight three-contact case for adjacent triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C Z : Finset Point}
  {x y z : Point} {K : Label}

theorem Data.square (p : Data A L D) (inj : Set.InjOn L ↑D)
    (a : (L x).card = 3) (b : (L y).card = 3) (e : A.Adj x y)
    (big : 2 ≤ (neighborsIn A D x).card) (m : 16 ≤ mass A D) :
    2 ≤ (insidePairs L D (L x)).card := by
  obtain ⟨u,i,v,j,ne⟩ := one_lt_card.mp (show 1 < (neighborsIn A D x).card from big)
  have l := (mem_neighbors.mp i).1
  have r := (mem_neighbors.mp j).1
  have touch : ¬ Disjoint (L u) (L v) := by
    intro dis
    have t := card_le_card (union_subset (mem_filter.mp (p.near a b e i)).2
      (mem_filter.mp (p.near a b e j)).2)
    rw [card_union_of_disjoint dis,p.two u l,p.two v r,b] at t
    omega
  apply (PairSquare.overlap p.rows p.size p.two inj m l r ne touch).trans
  apply card_le_card
  intro z hit
  obtain ⟨d,f,g⟩ := mem_label.mp hit
  refine mem_filter.mpr ⟨d,back_pair p.rows p.two inj a ?_⟩
  exact one_lt_card.mpr ⟨u,mem_neighbors.mpr ⟨i,f.symm⟩,v,mem_neighbors.mpr ⟨j,g.symm⟩,ne⟩

theorem Data.three (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (dx : (neighborsIn A univ x).card ≤ 5) (e : A.Adj x y)
    (big : 2 ≤ (neighborsIn A D x).card)
    (sum : (neighborsIn A D x).card + (neighborsIn A D y).card = 3)
    (need : bill A L + 2 ≤ 20 + mass A D) : False := by
  have := basic p.rows p.covers p.five p.count
  have cap := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.size] at cap
  obtain ⟨_,even⟩ := mass_even A D
  by_cases full : mass A D = 18
  · exact cubic_impossible p.rows p.size p.two p.count a b dx e big sum full
  have i := p.square (p.distinct (by omega)) a b e big (by omega)
  have j := card_le_card (p.near a b e)
  have := p.side_cost (by omega) a
  have := p.side_cost (by omega) b
  have := p.split a b e
  omega

theorem Data.joined {i j : ℕ} (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j)
    (e : A.Adj x y) (need : bill A L + 2 + 4*(i+j) ≤
      4*((neighborsIn A D x).card + (neighborsIn A D y).card + 2) + mass A D) : False := by
  have := basic p.rows p.covers p.five p.count
  have cap := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.size] at cap
  have left := card_le_card (p.near a b e)
  have right := card_le_card (p.near b a e.symm)
  have split := p.split a b e
  have := side_slots p.rows p.two a
  have := side_slots p.rows p.two b
  by_cases four : (neighborsIn A D x).card + (neighborsIn A D y).card = 4
  · have high : 37 ≤ bill A L := by
      by_contra! low
      have := p.side_cost (by omega) a
      have := p.side_cost (by omega) b
      omega
    have t : mass A D ≤ 14 := by
      by_cases many : 11 ≤ privateSum L (L y)
      · exact p.four a b (by omega) (by omega) e four many
      exact p.four b a (by omega) (by omega) e.symm (by omega) (by omega)
    omega
  by_cases big : 2 ≤ (neighborsIn A D x).card
  · exact p.three a b (by omega) e big (by omega) (by omega)
  exact p.three b a (by omega) e.symm (by omega) (by omega) (by omega)

end Erdos151.MarkSums.SixPairs
