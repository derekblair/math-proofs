import MathProofs.Erdos151.RamseyLoss129Rows
import MathProofs.Erdos151.RamseyForkContacts

/-! At 129 edges a vertex below degree eight requires at least
three units of loss on its neighbors. At excess six only two units
remain after reserving two at each triple. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Excess93
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem low_need (h : Thin A univ 8) (m : mass A univ = 258) (x : Point)
    (hi : (neighborsIn A univ x).card ≤ 7) :
    3 ≤ ∑ y ∈ neighborsIn A univ x, loss A y := by
  have i := mem_univ x
  have size := dual_size (G := A) i
  rw [card_univ,Fintype.card_fin] at size
  have := around h x
  have := h.mass_split i
  have := min_five h x
  rcases (show (neighborsIn A univ x).card = 5 ∨ (neighborsIn A univ x).card = 6 ∨
      (neighborsIn A univ x).card = 7 by omega) with d|d|d
  · have := (active_inputs (V := Point)).at28 (h.away i) (by omega)
    omega
  · have := (h.away i).floor84 (by omega)
    omega
  have := h.seven76 (by simp) i d
  omega

structure Data (A : SimpleGraph Point) (L : Point → Label) : Prop where
  rows : Rows A L
  size : (triples L).card = 6
  small : ∀ x, (L x).card ≤ 3
  total : (∑ x, spare A L x) = 2
  need : ∀ x, 2 ≤ (L x).card → 3 ≤ 2*(neighborsIn A (triples L) x).card +
    ∑ y ∈ neighborsIn A univ x, spare A L y

theorem data (h : Rows A L) (m : mass A univ = 258)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74) :
    Data A L := by
  have bound := quad_charge h (by omega)
  rw [m,show 264 - 258 = 6 by decide] at bound
  have small (x) : (L x).card ≤ 3 := by
    by_contra! many
    have := min_five h.thin x
    have := h.degree x
    have := card_pos.mpr (show (quads L).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    omega
  have size : (triples L).card = 6 := by have := count_triples small; omega
  refine ⟨h,size,small,by have := spare_total h; omega,?_⟩
  intro x big
  have le := low_need h.thin m x (by have := h.degree x; omega)
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      loss A y ≤ 2*(if y ∈ triples L then 1 else 0) + spare A L y := by
    unfold loss spare
    omega
  have high := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,neighbor_sum] at high
  exact le.trans high

theorem Data.hit (p : Data A L) (x : Point) (big : 2 ≤ (L x).card) :
    (neighborsIn A (triples L) x).Nonempty := by
  have := p.need x big
  have := sum_le_sum_of_subset (f := spare A L) (subset_univ (neighborsIn A univ x))
  have := p.total
  exact card_pos.mp (by omega)

theorem Data.leaf (p : Data A L) {d f x : Point} (ne : d ≠ f)
    (first : (L d).card = 2) (second : (L f).card = 2)
    (i : x ∈ triples L) (one : (neighborsIn A (triples L) x).card = 1) :
    A.Adj x d ∨ A.Adj x f := by
  by_contra! miss
  have sep : Disjoint ({d,f} : Finset Point) (neighborsIn A univ x) := by
    apply disjoint_left.mpr
    intro z j k
    have e := (mem_neighbors.mp k).2
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl
    · exact miss.1 e
    exact miss.2 e
  have budget := sum_le_sum_of_subset (f := spare A L)
    (subset_univ ({d,f} ∪ neighborsIn A univ x))
  rw [sum_union sep,sum_pair ne,p.total] at budget
  have := double_spare p.rows first
  have := double_spare p.rows second
  have := p.need x (by rw [mem_triple.mp i]; decide)
  omega

end Erdos151.MarkSums.Excess93
