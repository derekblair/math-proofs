import MathProofs.Erdos151.RamseySixReachCubic
import MathProofs.Erdos151.RamseySixReachLow
import MathProofs.Erdos151.RamseySixReachSides

/-! Two degree-six triples need weight forty. With overlap the
weight is exactly forty and the double labels are distinct. Without
overlap the two sides must cover all six doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

theorem Data.common_bound {i j : ℕ} (p : Data A L D) (ne : x ≠ y)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j) :
    (neighborsIn A D x ∩ neighborsIn A D y).card ≤ i+j := by
  have inc : neighborsIn A D x ∩ neighborsIn A D y ⊆ label A univ x y :=
    fun _ m => mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,
      (mem_neighbors.mp (mem_inter.mp m).2).2⟩
  have := LowPairs.common p.rows.thin ne dx dy (by omega)
  have := card_le_card inc
  omega

theorem Data.reach_six (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (ne : x ≠ y) (need : bill A L + 8 ≤
      4*((neighborsIn A D x).card+(neighborsIn A D y).card) + mass A D + 2) : False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  have dx := p.rows.degree x
  have dy := p.rows.degree y
  have common : (B ∩ C).card ≤ 2 :=
    p.common_bound (i := 1) (j := 1) ne (by omega) (by omega)
  have sub : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have count := card_sdiff_add_card_eq_card sub
  have size := card_union_add_card_inter B C
  have le := basic p.rows p.covers p.five p.count
  have cap := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.size] at cap count
  obtain ⟨_,even⟩ := mass_even A D
  change bill A L + 8 ≤ 4*(B.card+C.card) + mass A D + 2 at need
  have lower : 40 ≤ 4*(B.card+C.card) + mass A D := by omega
  obtain ⟨one,two⟩ := shared_delete p.rows.thin.tf p.size x y
  change (B ∩ C).card = 1 → mass A D ≤ 12 + 2*(D \ (B ∪ C)).card at one
  change (B ∩ C).card = 2 → mass A D ≤ 8 + 4*(D \ (B ∪ C)).card at two
  by_cases big : 2 ≤ (B ∩ C).card
  · have := two (by omega)
    have := p.overlap_small (p.distinct (by omega)) a b big
    change (B ∪ C).card ≤ 3 at this
    omega
  by_cases hit : (B ∩ C).card = 1
  · have := one hit
    have cheap : bill A L ≤ 34 := by omega
    have l : B.card ≤ 3 := (p.side_size a).2 cheap
    have r : C.card ≤ 3 := (p.side_size b).2 cheap
    omega
  have cover : B ∪ C = D := eq_of_subset_of_card_le sub (by rw [p.size]; omega)
  by_cases full : mass A D = 18
  · exact p.cubic_cover a b cover full
  exact covered p.rows p.size p.two (p.distinct (by omega)) p.count a b cover (by omega)

end Erdos151.MarkSums.SixPairs
