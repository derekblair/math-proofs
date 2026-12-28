import MathProofs.Erdos151.RamseySixPairs

/-! Count private vertices again with a degree-five center in the
residual. At most 130 edges force at least two distant vertices.
When all exterior degrees are eight, only vertices of the support
can accommodate them. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs

variable {A : SimpleGraph Point} {D : Finset Point} {x y : Point}

theorem distant_five (h : Thin A univ 8) (dx : (neighborsIn A univ x).card = 5) :
    61 ≤ rowsum A univ x + (singles A univ x).card + 2 * (distant A univ x).card ∧
    186 + 2 * rowsum A univ x ≤ mass A univ := by
  have size : (dual A univ x).card = 28 := by
    have t := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin,dx] at t
    omega
  have each (v) (_ : v ∈ dual A univ x) : 2 ≤ (label A univ x v).card +
      (if (label A univ x v).card = 1 then 1 else 0) +
      if (label A univ x v).card = 0 then 2 else 0 := by
    split_ifs <;> omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,
    ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at total
  have cross := h.cross (mem_univ x)
  rw [dx] at cross
  have := (active_inputs (V := Point)).at28 (h.away (mem_univ x)) size
  have := h.mass_split (mem_univ x)
  unfold singles
  unfold distant
  constructor <;> omega

/-- Doubles beyond distance two from a triple adjacent to the other
triple. If there are just two, the neighbor deficit is exactly three. -/
structure Reach (A : SimpleGraph Point) (D : Finset Point) (x y : Point) where
  far : Finset Point
  sub : far ⊆ D
  two : 2 ≤ far.card
  mild : far.card = 2 → A.Adj x y →
    (neighborsIn A D x).card + (8 - (neighborsIn A univ y).card) ≤ 3
  full : far.card = 2 → A.Adj x y → 4 ≤ (neighborsIn A (singles A univ x) y).card
  miss : ∀ v ∈ far, ¬ A.Adj x v
  apart : ∀ v ∈ far, ∀ u, A.Adj x u → ¬ A.Adj v u
  hit : A.Adj x y → (neighborsIn A univ y).card = 6 → 0 < (neighborsIn A D x).card

theorem distant_degree (h : Thin A univ 8) {v : Point} (i : v ∈ distant A univ x) :
    (neighborsIn A univ v).card ≤ 7 := by
  obtain ⟨u,zero⟩ := mem_filter.mp i
  rw [← degree_split u,zero,add_zero]
  exact (h.away (mem_univ x)).deg u

theorem distant_apart {v : Point} (i : v ∈ distant A univ x) :
    ∀ u, A.Adj x u → ¬ A.Adj v u := by
  intro u e f
  have pos := card_pos.mpr (show (label A univ x v).Nonempty from
    ⟨u,mem_label.mpr ⟨mem_univ _,e,f⟩⟩)
  exact pos.ne' (mem_filter.mp i).2

theorem far_count (h : Thin A univ 8) (hi : mass A univ ≤ 260)
    (dx : (neighborsIn A univ x).card = 5) :
    2 ≤ (distant A univ x).card ∧
    ((distant A univ x).card = 2 → rowsum A univ x = 37 ∧
      ∀ v, A.Adj x v → 4 ≤ (neighborsIn A (singles A univ x) v).card) := by
  have mx := mem_univ x
  obtain ⟨need,cap⟩ := distant_five h dx
  have limit := h.private_total mx
  rw [dx] at limit
  refine ⟨by omega,?_⟩
  intro two
  refine ⟨by omega,?_⟩
  intro v e
  have each (z) (m : z ∈ neighborsIn A univ x) :
      (neighborsIn A (singles A univ x) z).card ≤ 4 := by
    have := h.private_capacity mx m
    omega
  by_contra! few
  have bad := sum_lt_sum each ⟨v,mem_neighbors.mpr ⟨mem_univ _,e⟩,few⟩
  have one (z) (m : z ∈ singles A univ x) :
      (neighborsIn A (neighborsIn A univ x) z).card = 1 := (mem_filter.mp m).2
  rw [incidence_flip,sum_congr rfl one,sum_const,sum_const,smul_eq_mul,smul_eq_mul,dx] at bad
  omega

end Erdos151.MarkSums.SixPairs
