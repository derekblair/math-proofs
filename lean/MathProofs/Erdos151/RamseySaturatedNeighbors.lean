import MathProofs.Erdos151.RamseyEndpointDegrees
import MathProofs.Erdos151.RamseyFloor84
import MathProofs.Erdos151.RamseyQuadShortfall

/-! At 131 edges and zero degree slack, every positive label
must meet another positive label along an edge. A four-mark
vertex needs two doubles and leaves at most 22 singletons. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {e : ℕ}

private theorem low_neighbor (h : Thin A univ 8) (m : mass A univ ≤ 262)
    (cuts : ∀ x, (neighborsIn A univ x).card = 7 → 152 ≤ mass A (dual A univ x))
    (x : Point) (low : (neighborsIn A univ x).card ≤ 7) :
    ∃ y ∈ neighborsIn A univ x, (neighborsIn A univ y).card < 8 := by
  by_contra! high
  have total := sum_le_sum high
  rw [sum_const,smul_eq_mul,← rowsum] at total
  have size := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at size
  have split := h.mass_split (mem_univ x)
  have := min_five h x
  rcases (show (neighborsIn A univ x).card = 5 ∨ (neighborsIn A univ x).card = 6 ∨
      (neighborsIn A univ x).card = 7 by omega) with d|d|d
  · have := (active_inputs (V := Point)).at28 (h.away (mem_univ x)) (by omega)
    omega
  · have := (h.away (mem_univ x)).floor84 (by omega)
    omega
  have := cuts x d
  omega

private theorem four_slots (h : Rows A L) (x : Point) (four : (L x).card = 4) :
    (once L).card + 2*(neighborsIn A (twice L) x).card ≤ 26 := by
  have sub (y) (i : y ∈ neighborsIn A (twice L) x) : L y ⊆ other (L x) :=
    fun _ j => mem_other.mpr fun k => disjoint_left.mp (h.apart _ _ (mem_neighbors.mp i).2) k j
  have two (y) (i : y ∈ neighborsIn A (twice L) x) : (L y).card = 2 :=
    (mem_filter.mp (mem_neighbors.mp i).1).2
  have slots := inside_slots h sub (fun y i => (two y i).ge)
  have size : (other (L x)).card = 2 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,four]
  rw [sum_congr rfl two,sum_const,smul_eq_mul,size] at slots
  have bound := private_bound h (L x)
  rw [four] at bound
  have := private_split L (L x)
  omega

def SaturatedNeighbors (A : SimpleGraph Point) (L : Point → Label) (e : ℕ) : Prop :=
  2*e + (∑ x, (L x).card) + (blank L).card = 306 → e ≤ 131 →
    (∀ x, 2 ≤ (L x).card → ∃ y ∈ neighborsIn A univ x, 2 ≤ (L y).card) ∧
    (∀ x, (L x).card = 4 →
      2 ≤ (neighborsIn A (twice L) x).card ∧ (once L).card ≤ 22)

theorem saturated_neighbors (h : Rows A L) (m : mass A univ = 2*e)
    (budget : DegreeBudget A L e)
    (cuts : ∀ x, (neighborsIn A univ x).card = 7 → 152 ≤ mass A (dual A univ x)) :
    SaturatedNeighbors A L e := by
  intro full cap
  constructor
  · intro x many
    obtain ⟨y,i,small⟩ := low_neighbor h.thin (by omega) cuts x (by
      have := h.degree x
      omega)
    have eq : (neighborsIn A univ y).card + max 1 (L y).card = 9 :=
      budget.2.2 full y
    exact ⟨y,i,by omega⟩
  intro x four
  have := quad_shortfall h (show x ∈ quads L from mem_filter.mpr ⟨mem_univ _,four⟩)
  have := four_slots h x four
  omega

end Erdos151.MarkSums
