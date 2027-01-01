import MathProofs.Erdos151.RamseySixReachSeparate
import MathProofs.Erdos151.RamseySixReachMixed

/-! With one triple of each degree, only two contacts at the five
and three at the six can reach the lower bound on weight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D : Finset Point} {x y : Point}

private theorem contacts {a b c u m k : ℕ}
    (ax : a ≤ 4) (by' : b ≤ 4) (small : c ≤ 1) (eq : a+b = u+c) (sub : u ≤ 6)
    (cap : m ≤ 18) (need : 36 ≤ 4*(a+b) + m) (cost : k + 4 ≤ 4*(a+b) + m + 2)
    (distinct : k ≤ 34 → b ≤ 3) (four : b = 4 → m ≤ 12)
    (low : a = 4 → m ≤ 6)
    (three : a = 3 → m ≤ 12 ∧ (0 < c → m ≤ 8))
    (cover : u = 6 → 12 ≤ m → 34 < k) :
    a = 2 ∧ b = 3 ∧ 16 ≤ m := by
  have lt : a ≤ 3 := by
    by_contra! big
    have := low (by omega)
    omega
  have le : b ≤ 3 := by
    by_contra! big
    have := four (by omega)
    apply not_le.mpr big
    apply distinct
    by_cases high : a = 3
    · have := (three high).2 (by omega)
      omega
    omega
  by_cases high : a = 3
  · obtain ⟨bound,hit⟩ := three high
    have zero : c = 0 := by
      by_contra! pos
      have := hit (by omega)
      omega
    have := cover (by omega) (by omega)
    omega
  omega

theorem Data.reach_cases (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (no : ¬ A.Adj x y) (dx : (neighborsIn A univ x).card = 5)
    (dy : (neighborsIn A univ y).card = 6) (hi : mass A univ ≤ 260)
    (out : Outside A D x y)
    (need : bill A L + 4 ≤ 4*((neighborsIn A D x).card+(neighborsIn A D y).card) +
      mass A D + 2) : False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  have ne : x ≠ y := by rintro rfl; omega
  have common := p.common_bound (i := 0) (j := 1) ne dx.le dy.le
  have sub : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have cap := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.size] at cap
  have cover (full : (B ∪ C).card = 6) (many : 12 ≤ mass A D) : 34 < bill A L := by
    by_contra! low
    exact covered p.rows p.size p.two (p.distinct low) p.count a b
      (eq_of_subset_of_card_le sub (p.size.le.trans full.ge)) many
  obtain ⟨low,three⟩ := p.low_side a out dx hi
  obtain ⟨right,distinct⟩ := p.side_size b
  have base := basic p.rows p.covers p.five p.count
  obtain ⟨_,even⟩ := mass_even A D
  have weight : 36 ≤ 4*((neighborsIn A D x).card+(neighborsIn A D y).card) + mass A D := by omega
  obtain ⟨i,j,m⟩ := contacts (p.side_size a).1 right common (card_union_add_card_inter B C).symm
    ((card_le_card sub).trans p.size.le) (by omega) weight need distinct (p.four_side b) low three cover
  rw [i,j] at need
  exact p.reach_mixed a b no dx dy hi out i j m need

end Erdos151.MarkSums.SixPairs
