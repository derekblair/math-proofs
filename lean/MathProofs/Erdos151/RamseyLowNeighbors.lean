import MathProofs.Erdos151.RamseySixReach
import MathProofs.Erdos151.RamseyFivePacking
import MathProofs.Erdos151.RamseyTripleNeighbors

/-! At 127 edges the total degree deficit is eighteen. Each five
needs six units among its neighbors and at least four vertices at
distance greater than two. A six must see two low vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Low127
open SixPairs

def low (A : SimpleGraph Point) := univ.filter fun x => (neighborsIn A univ x).card < 8
def debt (A : SimpleGraph Point) (x : Point) := 8 - (neighborsIn A univ x).card
def side (A : SimpleGraph Point) (x : Point) := neighborsIn A (low A) x

variable {A : SimpleGraph Point} {x y : Point}

theorem balance (h : Thin A univ 8) (S : Finset Point) :
    (∑ v ∈ S, (neighborsIn A univ v).card) + (∑ v ∈ S, debt A v) = S.card * 8 := by
  have each (v) (_ : v ∈ S) : (neighborsIn A univ v).card + debt A v = 8 := by
    have := h.deg (mem_univ v)
    unfold debt
    omega
  have total := sum_congr rfl each
  rwa [sum_add_distrib,sum_const,smul_eq_mul] at total

theorem five_needs (h : Thin A univ 8) (m : mass A univ = 254)
    (dx : (neighborsIn A univ x).card = 5) :
    6 ≤ (∑ v ∈ side A x, debt A v) ∧ 4 ≤ (distant A univ x).card := by
  have eq : ∑ v ∈ side A x, debt A v = ∑ v ∈ neighborsIn A univ x, debt A v := by
    apply sum_subset (show side A x ⊆ neighborsIn A univ x from
      filter_subset_filter _ (subset_univ (low A)))
    intro v i miss
    unfold debt
    by_contra! big
    have small : (neighborsIn A univ v).card < 8 := by omega
    exact miss (mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,small⟩,(mem_neighbors.mp i).2⟩)
  obtain ⟨need,cap⟩ := distant_five h dx
  have limit := h.private_total (mem_univ x)
  rw [dx] at limit
  have total := balance h (neighborsIn A univ x)
  rw [dx] at total
  unfold rowsum at cap need
  omega

theorem other_low (h : Thin A univ 8) (m : mass A univ = 254)
    (e : A.Adj x y) (dy : (neighborsIn A univ y).card ≤ 6) :
    ∃ u ∈ low A, u ≠ x ∧ A.Adj y u := by
  by_contra! alone
  have each (v) (i : v ∈ neighborsIn A univ y) : debt A v ≤ if v = x then 3 else 0 := by
    unfold debt
    split
    · have := min_five h v
      omega
    next ne =>
      have big : 8 ≤ (neighborsIn A univ v).card := by
        by_contra! small
        exact alone v (mem_filter.mpr ⟨mem_univ _,small⟩) ne (mem_neighbors.mp i).2
      omega
  have cap := sum_le_sum each
  have inside : x ∈ neighborsIn A univ y := mem_neighbors.mpr ⟨mem_univ _,e.symm⟩
  rw [sum_ite_eq',if_pos inside] at cap
  have total := balance h (neighborsIn A univ y)
  have line := TripleBlocks.deficit_line h y
  unfold rowsum at line
  omega

theorem separate (h : Thin A univ 8) (ne : x ≠ y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 5) :
    Disjoint (side A x) (side A y) := by
  refine disjoint_left.mpr fun v i j => ?_
  have pos := card_pos.mpr (show (label A univ x y).Nonempty from
    ⟨v,mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp i).2,(mem_neighbors.mp j).2⟩⟩)
  have := LowPairs.common h ne dx.le dy.le (by decide)
  omega

theorem third (h : Thin A univ 8) (m : mass A univ = 254) (ne : x ≠ y)
    (dx : (neighborsIn A univ x).card = 5) (dy : (neighborsIn A univ y).card = 5)
    {z : Point} (a : z ≠ x) (b : z ≠ y) : 6 ≤ (neighborsIn A univ z).card := by
  by_contra! small
  have := min_five h z
  have all (v) (i : v ∈ ({z,x,y} : Finset Point)) : (neighborsIn A univ v).card = 5 := by
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl <;> omega
  have cap := FivePacking.at_most_two h (by omega) all
  rw [card_insert_of_notMem (by simp [a,b]),card_pair_eq_two_iff.mpr ne] at cap
  omega

end Erdos151.MarkSums.Low127
