import MathProofs.Erdos151.RamseySixPairsMatching

/-! At four contacts one of the two sides has distinct labels. An untouched double misses one of the three potential contacts with that side and its opposite. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C Z : Finset Point}
  {x y z : Point} {K : Label}

theorem Data.near (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) : neighborsIn A D x ⊆ insidePairs L D (L y) := by
  rw [complementary p.rows a b e]
  exact fits p.rows

theorem Data.split (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) : privateSum L (L y) + privateSum L (L x) = 21 := by
  rw [complementary p.rows a b e,private_split,p.count]

theorem Data.four (p : Data A L D) (a : (L x).card = 3) (b : (L y).card = 3)
    (dx : (neighborsIn A univ x).card ≤ 5) (dy : (neighborsIn A univ y).card ≤ 5)
    (e : A.Adj x y) (sum : (neighborsIn A D x).card + (neighborsIn A D y).card = 4)
    (many : 11 ≤ privateSum L (L y)) : mass A D ≤ 14 := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  have left : B ⊆ insidePairs L D (L y) := p.near a b e
  have right : C ⊆ insidePairs L D (L x) := p.near b a e.symm
  have tight : C = insidePairs L D (L x) := by
    apply eq_of_subset_of_card_le right
    have := side_slots p.rows p.two a
    have := side_slots p.rows p.two b
    have := p.split a b e
    have := card_le_card left
    change B.card + C.card = 4 at sum
    omega
  have inj : Set.InjOn L ↑B := by
    intro u i v j eq
    exact side_injective p.rows p.two b many (left i) (left j) eq
  have sub : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have four : (B ∪ C).card = 4 :=
    (card_union_of_disjoint (Eight128.apart p.rows.thin.tf e D)).trans sum
  apply four_cap p.rows.thin.tf sub p.size four (p.matching a b dx dy e)
  intro z m
  obtain ⟨d,no⟩ := mem_sdiff.mp m
  have low : (neighborsIn A B z).card ≤ 1 := by
    by_contra! hit
    have inc (v) (i : v ∈ B) : L v ⊆ L y := (mem_filter.mp (left i)).2
    have t := split_pairs p.rows p.two (show B ⊆ D from filter_subset _ _) inc b inj hit
    rw [← complementary p.rows b a e.symm] at t
    apply no
    apply mem_union_right
    rw [tight]
    exact mem_filter.mpr ⟨d,t⟩
  have second : (neighborsIn A C z).card ≤ 2 :=
    side_common (i := 0) p.rows.thin p.low (p.out b) dy z d
  exact (union_degree A B C z).trans (by omega)

end Erdos151.MarkSums.SixPairs
