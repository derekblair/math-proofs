import MathProofs.Erdos151.RamseySixDeficit
import MathProofs.Erdos151.RamseySixTripleLimit
import MathProofs.Erdos151.RamseySpareMiss

/-! At 127 edges with six blanks, 21 private vertices and 42 incidences,
four units of degree deficit lie outside the seven triples. A vertex
carrying any of these units must see at least four triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.Spare42
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

def closedSet (A : SimpleGraph Point) (L : Point → Label) :=
  blank L \ freeBlanks A L

structure Data (A : SimpleGraph Point) (L : Point → Label) : Prop where
  base : SixBudget A L
  seven : Seven127 A L

theorem Data.four (p : Data A L) : 4 ≤ (closedSet A L).card := by
  unfold closedSet
  rw [card_sdiff_of_subset (show freeBlanks A L ⊆ blank L from filter_subset _ _),p.base.six]
  have := free_limit p.base
  omega

theorem Data.low (p : Data A L) (pay : 0 < spare A L y) :
    (L y).card ≤ 1 ∧ (neighborsIn A univ y).card + spare A L y = 8 := by
  have small : (L y).card ≤ 1 := by
    by_contra! big
    have line (w : Point) (_ : w ∈ univ) :
        outside (L w).card (neighborsIn A univ w).card ≤ spare A L w := by
      simp only [outside,spare,mem_triple]
      split_ifs <;> omega
    have lt := sum_lt_sum line ⟨y,mem_univ _,by rw [outside,if_neg (by omega)]; exact pay⟩
    have := outside_min p.base p.seven.edge
    have := p.seven.budget
    omega
  have := p.base.thin.deg (mem_univ y)
  refine ⟨small,?_⟩
  rw [spare,if_neg (show y ∉ triples L from fun i => by have := mem_triple.mp i; omega)]
  omega

theorem Data.need (p : Data A L) (i : x ∈ closedSet A L) :
    2 ≤ ∑ y ∈ neighborsIn A univ x, spare A L y := by
  obtain ⟨m,no⟩ := mem_sdiff.mp i
  have line (z) (j : z ∈ neighborsIn A univ x) :
      8 ≤ (neighborsIn A univ z).card + spare A L z := by
    have out : z ∉ triples L := fun k =>
      no (positive_free p.base m (y := z) (by rw [mem_triple.mp k]; decide) (mem_neighbors.mp j).2)
    rw [spare,if_neg out]
    omega
  have total := sum_le_sum line
  rw [sum_const,smul_eq_mul,sum_add_distrib] at total
  have r := deficit_line p.base.thin x
  rw [p.seven.edge] at r
  unfold rowsum at r
  have := p.base.thin.deg (mem_univ x)
  omega

/-- A missed triple spends the entire budget on its neighborhood.
Any triple adjacent to another triple spends exactly two units. -/
theorem Data.partner (p : Data A L) (pay : 0 < spare A L y)
    (i : x ∈ triples L) (no : ¬ A.Adj y x) :
    ∃ z ∈ neighborsIn A (triples L) y, A.Adj x z ∧
      (∑ w ∈ neighborsIn A univ z, spare A L w) = 2 := by
  have out : y ∉ neighborsIn A univ x := fun m => no (mem_neighbors.mp m).2.symm
  have b := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert y (neighborsIn A univ x)))
  rw [sum_insert out,p.seven.budget] at b
  have a := spare_row p.seven.rows p.seven.edge x
  rw [mem_triple.mp i] at a
  obtain ⟨z,u⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by omega)
  obtain ⟨j,e⟩ := mem_neighbors.mp u
  have c := spare_row p.seven.rows p.seven.edge z
  rw [mem_triple.mp j] at c
  have := triple_limit p.base x i
  have := triple_limit p.base z j
  have dis : Disjoint (neighborsIn A univ x) (neighborsIn A univ z) :=
    disjoint_left.mpr fun w l r => p.base.thin.tf (mem_univ _) (mem_univ _) (mem_univ w)
      e (mem_neighbors.mp l).2 (mem_neighbors.mp r).2
  let U := neighborsIn A univ x ∪ neighborsIn A univ z
  have bound := sum_le_sum_of_subset (f := spare A L) (subset_univ U)
  unfold U at bound
  rw [sum_union dis,p.seven.budget] at bound
  refine ⟨z,mem_neighbors.mpr ⟨j,?_⟩,e,by omega⟩
  by_contra miss
  have absent : y ∉ U := fun m => miss (mem_neighbors.mp ((mem_union.mp m).resolve_left out)).2.symm
  have total := sum_le_sum_of_subset (f := spare A L) (subset_univ (insert y U))
  rw [sum_insert absent,p.seven.budget] at total
  unfold U at total
  rw [sum_union dis] at total
  omega

theorem Data.sees_four (p : Data A L) (pay : 0 < spare A L y) :
    4 ≤ (neighborsIn A (triples L) y).card := by
  let B := neighborsIn A (triples L) y
  have sub : B ⊆ triples L := filter_subset _ _
  have lo (w) (m : w ∈ triples L \ B) : 1 ≤ (neighborsIn A B w).card := by
    obtain ⟨i,out⟩ := mem_sdiff.mp m
    obtain ⟨z,u,e,_⟩ := p.partner pay i (fun a => out (mem_neighbors.mpr ⟨i,a⟩))
    exact card_pos.mpr ⟨z,mem_neighbors.mpr ⟨u,e⟩⟩
  have l := sum_le_sum lo
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub,p.seven.size] at l
  change 7 - B.card ≤ links A (triples L \ B) B at l
  have r := sum_le_sum (s := B) fun z i => triple_limit p.base z (sub i)
  rw [sum_const,smul_eq_mul,mul_one] at r
  have cap := links_mono (G := A) (U := B) (show triples L \ B ⊆ triples L from sdiff_subset)
  rw [links_flip A (triples L) B] at cap
  change links A B (triples L) ≤ B.card at r
  change 4 ≤ B.card
  omega

end Erdos151.MarkSums.SixBlanks.Spare42
