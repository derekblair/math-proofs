import MathProofs.Erdos151.RamseyDescent
import MathProofs.Erdos151.RamseyDegreeTwo

/-! Degree constraints at the tight intermediate orders of the
118-edge descent. A low vertex at order fifteen would have a low
neighbor whose second edge cannot survive the deletion bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v w : V} {k a d : ℕ}

variable [Fintype V]

theorem Thin.min15 (h : Thin G S 5) (n : S.card = 15) (massS : mass G S = 50)
    (m : v ∈ S) : 3 ≤ (neighborsIn G S v).card := by
  have low (x) (u : x ∈ S) : 2 ≤ (neighborsIn G S x).card := by
    have l := (edge_bounds 4 (by decide) (h.away u)).1
    change (dual G S x).card < 14 at l
    have s := dual_size (G := G) u
    by_contra! small
    have f := h.deletion_bound (by decide) u (show (neighborsIn G S x).card = 1 by omega)
    rw [n] at f
    change 52 + _ ≤ _ at f
    omega
  have cap (x) (u : x ∈ S) (two : (neighborsIn G S x).card = 2) : rowsum G S x ≤ 5 := by
    have t := h.deletion_bound (by decide) u two
    rw [n] at t
    change 40 + _ ≤ _ at t
    omega
  apply h.exclude_degree_two low cap _ m
  intro x u two z q
  have lim := (edge_bounds 3 (by decide) ((h.away u).away q)).1
  change (dual G (dual G S x) z).card < 9 at lim
  have outer := dual_size (G := G) u
  have inner := dual_size (G := G) q
  omega

theorem Thin.range15 (h : Thin G S 5) (n : S.card = 15) (massS : mass G S = 50)
    (m : v ∈ S) : 3 ≤ (neighborsIn G S v).card ∧ (neighborsIn G S v).card ≤ 4 := by
  have low (x) (u : x ∈ S) := h.min15 n massS u
  refine ⟨low v m,?_⟩
  by_contra! big
  have five : (neighborsIn G S v).card = 5 := by have := h.deg m; omega
  have l := h.deletion_bound (by decide) m five
  rw [n] at l
  change 14 + _ ≤ _ at l
  have each (x) (u : x ∈ neighborsIn G S v) : 4 ≤ (neighborsIn G S x).card := by
    obtain ⟨mx,e⟩ := mem_neighbors.mp u
    by_contra! small
    have d : (neighborsIn G S x).card = 3 := by have := low x mx; omega
    have t := h.deletion_bound (by decide) mx d
    rw [n] at t
    change 30 + _ ≤ _ at t
    have := rowsum_edge low (mem_neighbors.mpr ⟨m,e.symm⟩)
    omega
  have := rowsum_minimum each
  omega

end Erdos151
