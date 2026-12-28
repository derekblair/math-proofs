import MathProofs.Erdos151.RamseySixPairsLabels

/-! Six doubles covered by the two triple neighborhoods. Six crossing
edges require two vertices on the second side with at least two
neighbors on the first. Their labels determine the partition. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C : Finset Point}
  {x y z : Point}

theorem back_pair (h : Rows A L) (two : ∀ v ∈ D, (L v).card = 2)
    (inj : Set.InjOn L ↑D) (a : (L x).card = 3)
    (hit : 2 ≤ (neighborsIn A (neighborsIn A D x) z).card) : L z ⊆ L x := by
  have sub : neighborsIn A D x ⊆ D := filter_subset _ _
  have inc (v) (m : v ∈ neighborsIn A D x) : L v ⊆ other (L x) :=
    near_triple h (mem_neighbors.mp m).2
  have distinct : Set.InjOn L ↑(neighborsIn A D x) := by
    intro u i v j eq
    exact inj (sub i) (sub j) eq
  have := split_pairs h two sub inc (other_three a) distinct hit
  rwa [other_other] at this

private theorem two_rows (size : B.card + C.card = 6) (cross : 6 ≤ links A C B) :
    2 ≤ (C.filter fun z => 2 ≤ (neighborsIn A B z).card).card := by
  let H := C.filter fun z => 2 ≤ (neighborsIn A B z).card
  have sub : H ⊆ C := filter_subset _ _
  change 2 ≤ H.card
  by_contra! few
  have each (z) (m : z ∈ C \ H) : (neighborsIn A B z).card ≤ 1 := by
    by_contra! big
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,big⟩)
  have cost := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub] at cost
  change links A (C \ H) B ≤ C.card - H.card at cost
  have split := links_add (G := A) (U := B) (show Disjoint (C \ H) H from sdiff_disjoint)
  rw [sdiff_union_of_subset sub] at split
  have cap := links_le_card A H B
  have := card_le_card sub
  have casesH : H.card = 0 ∨ H.card = 1 := by omega
  rcases casesH with n|n <;> rw [n] at cap <;> omega

theorem covered (h : Rows A L) (size : D.card = 6) (two : ∀ z ∈ D, (L z).card = 2)
    (inj : Set.InjOn L ↑D) (count : (once L).card = 21)
    (a : (L x).card = 3) (b : (L y).card = 3)
    (allD : neighborsIn A D x ∪ neighborsIn A D y = D) (many : 12 ≤ mass A D) :
    False := by
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let R := D \ B
  have sub : B ⊆ D := filter_subset _ _
  have rem : R ⊆ C := by
    intro z m
    obtain ⟨d,no⟩ := mem_sdiff.mp m
    exact (mem_union.mp (allD.symm.subset d)).resolve_left no
  have total := links_join (G := A) (show Disjoint R B from sdiff_disjoint)
  have zero : mass A R = 0 := links_independent ((side_ind h.thin.tf D y).subset rem)
  have none : mass A B = 0 := links_independent (side_ind h.thin.tf D x)
  rw [show R ∪ B = D from sdiff_union_of_subset sub,zero,none] at total
  let H := R.filter fun z => 2 ≤ (neighborsIn A B z).card
  have part : R.card + B.card = 6 := (card_sdiff_add_card_eq_card sub).trans size
  have num : 2 ≤ H.card := two_rows (A := A) (B := B) (C := R) (by omega) (by omega)
  have hs : H ⊆ R := filter_subset _ _
  have hd : H ⊆ D := hs.trans sdiff_subset
  have hit : neighborsIn A H y = H :=
    Subset.antisymm (filter_subset _ _)
      (fun _ m => mem_neighbors.mpr ⟨m,(mem_neighbors.mp (rem (hs m))).2⟩)
  have distinct : Set.InjOn L ↑H := by
    intro u i v j eq
    exact inj (hd i) (hd j) eq
  have inc (z) (m : z ∈ H) : L z ⊆ L x := back_pair h two inj a (mem_filter.mp m).2
  have opp : L y = other (L x) :=
    eq_of_subset_of_card_le (split_pairs (z := y) h two hd inc a distinct (by rwa [hit]))
      ((other_three a).le.trans b.ge)
  have first := side_slots h two a
  have second := side_slots h two b
  have bx : B ⊆ insidePairs L D (other (L x)) := fits h
  have cy : C ⊆ insidePairs L D (other (L y)) := fits h
  rw [opp,other_other] at cy
  rw [opp] at second
  have := card_le_card bx
  have := card_le_card (rem.trans cy)
  have := private_split L (L x)
  omega

end Erdos151.MarkSums.SixPairs
