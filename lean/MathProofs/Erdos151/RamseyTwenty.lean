import MathProofs.Erdos151.RamseyMinimum

/-! At order twenty and 42 edges the only degrees are four and five.
A vertex of degree four reaching one of degree five realizes equality
in the deletion estimate. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v w : V}

theorem Thin.min20 (h : Thin G S 6) (n : S.card = 20) (massS : mass G S = 84)
    (m : v ∈ S) : 4 ≤ (neighborsIn G S v).card := by
  have low (x) (u : x ∈ S) : 2 ≤ (neighborsIn G S x).card := by
    have t := (edge_bounds 5 (by decide) (h.away u)).1
    change (dual G S x).card < 18 at t
    have s := dual_size (G := G) u
    omega
  have each (x) (u : x ∈ S) :
      8 * (neighborsIn G S x).card + 50 +
        (if (neighborsIn G S x).card ≤ 3 then 6 else 0) ≤
      mass G (dual G S x) + 2 * ((neighborsIn G S x).card * (neighborsIn G S x).card) := by
    have bound := (edge_bounds 5 (by decide) (h.away u)).2
    have size := dual_size (G := G) u
    have l := low x u
    have r := h.deg u
    rw [show (dual G S x).card = 20 - ((neighborsIn G S x).card + 1) by omega] at bound
    generalize (neighborsIn G S x).card = d at *
    interval_cases d <;>
      norm_num [edgeFloor,entry,coefficients,List.getD] at bound ⊢ <;> omega
  have p := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
    ← mul_sum,← rowsum_total,← sum_filter,sum_const,smul_eq_mul] at p
  have eq := sum_congr (s₁ := S) rfl (fun _ u => h.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,massS] at eq
  rw [n,← mass,massS] at p
  have few : (S.filter fun z => (neighborsIn G S z).card ≤ 3).card ≤ 1 := by omega
  by_contra! small
  have high (z) (u : z ∈ neighborsIn G S v) : 4 ≤ (neighborsIn G S z).card := by
    obtain ⟨mz,e⟩ := mem_neighbors.mp u
    by_contra! l
    exact e.ne (card_le_one_iff.mp few (mem_filter.mpr ⟨m,by omega⟩)
      (mem_filter.mpr ⟨mz,by omega⟩))
  have := rowsum_minimum high
  have b := low v m
  rcases (show (neighborsIn G S v).card = 2 ∨ (neighborsIn G S v).card = 3 by omega) with d|d
  · have t := h.deletion_bound (by decide) m d
    rw [n] at t
    change 76 + _ ≤ _ at t
    omega
  · have t := h.deletion_bound (by decide) m d
    rw [n] at t
    change 62 + _ ≤ _ at t
    omega

theorem Thin.range20 (h : Thin G S 6) (n : S.card = 20) (massS : mass G S = 84)
    (m : v ∈ S) : 4 ≤ (neighborsIn G S v).card ∧ (neighborsIn G S v).card ≤ 5 := by
  have low (x) (u : x ∈ S) := h.min20 n massS u
  refine ⟨low v m,?_⟩
  by_contra! big
  have six : (neighborsIn G S v).card = 6 := by have := h.deg m; omega
  have l := h.deletion_bound (by decide) m six
  rw [n] at l
  change 30 + _ ≤ _ at l
  have each (x) (u : x ∈ neighborsIn G S v) : 5 ≤ (neighborsIn G S x).card := by
    obtain ⟨mx,e⟩ := mem_neighbors.mp u
    by_contra! small
    have d : (neighborsIn G S x).card = 4 := by have := low x mx; omega
    have t := h.deletion_bound (by decide) mx d
    rw [n] at t
    change 50 + _ ≤ _ at t
    have := rowsum_edge low (mem_neighbors.mpr ⟨m,e.symm⟩)
    omega
  have := rowsum_minimum each
  omega

end Erdos151
