import MathProofs.Erdos151.RamseySixReachJoinedSingle

/-! Adjacent triples. At least four contacts require a larger bill.
With three contacts and eight edges on the doubles, two distinct
pairs force at least four doubles to fit the two sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D Z : Finset Point} {x y u : Point}

private theorem cost_four (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) : (neighborsIn A D x).card + (neighborsIn A D y).card ≤ 4 ∧
      (4 ≤ (neighborsIn A D x).card + (neighborsIn A D y).card → 37 ≤ bill A L) := by
  have := card_le_card (p.near a b e)
  have := card_le_card (p.near b a e.symm)
  have := p.split a b e
  have := side_slots p.rows p.two a
  have := side_slots p.rows p.two b
  refine ⟨by omega,?_⟩
  intro many
  by_contra! cheap
  have := p.side_cost (by omega) a
  have := p.side_cost (by omega) b
  omega

theorem Data.reach_joined_six (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) (need : bill A L + 4*2 ≤
      4*((neighborsIn A D x).card + (neighborsIn A D y).card + 2) + mass A D + 2) :
    False := by
  have := basic p.rows p.covers p.five p.count
  have cap := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.size] at cap
  obtain ⟨bound,cost⟩ := cost_four p a b e
  have := cost (by omega)
  omega

theorem Data.reach_joined {j : ℕ} (p : Data A L D) (a : (L x).card = 3)
    (b : (L y).card = 3) (e : A.Adj x y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 5+j)
    (jy : j ≤ 1) (rx : Reach A D x y) (ry : j = 0 → Reach A D y x)
    (need : bill A L + 4*j ≤
      4*((neighborsIn A D x).card + (neighborsIn A D y).card + 2) + mass A D + 2) :
    False := by
  have := basic p.rows p.covers p.five p.count
  have cap := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.size] at cap
  by_cases zero : j = 0
  · have := joined_fives p.rows.thin.tf p.size e dx (by omega) rx (ry zero) (by omega)
    omega
  obtain ⟨bound,cost⟩ := cost_four p a b e
  have many : 16 ≤ mass A D := by
    obtain ⟨_,even⟩ := mass_even A D
    by_cases four : 4 ≤ (neighborsIn A D x).card + (neighborsIn A D y).card
    · have := cost four
      omega
    omega
  obtain ⟨upper,shape⟩ := joined_deletion p.rows.thin.tf p.size e (p.out a) (p.out b)
    rx (by omega) (by omega)
  obtain ⟨one,two⟩ := shape many
  have cheap : bill A L ≤ 34 := by omega
  have := p.square (p.distinct cheap) b a e.symm two.ge many
  have := card_le_card (p.near b a e.symm)
  have := p.side_cost (by omega) a
  have := p.side_cost (by omega) b
  have := p.split a b e
  omega

end Erdos151.MarkSums.SixPairs
