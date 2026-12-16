import MathProofs.Erdos151.RamseyDescent

/-! Degree constraints at the tight intermediate orders of the
118-edge descent. A low vertex at order fifteen would have a low
neighbor whose second edge cannot survive the deletion bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v w : V} {k a d : ℕ}

theorem rowsum_minimum (low : ∀ z ∈ neighborsIn G S v, a ≤ (neighborsIn G S z).card) :
    (neighborsIn G S v).card * a ≤ rowsum G S v := by
  have t := sum_le_sum low
  rw [sum_const,smul_eq_mul] at t
  exact t

theorem rowsum_edge (low : ∀ z ∈ S, a ≤ (neighborsIn G S z).card)
    (m : w ∈ neighborsIn G S v) :
    (neighborsIn G S w).card + ((neighborsIn G S v).card - 1) * a ≤ rowsum G S v := by
  have t := sum_le_sum (s := (neighborsIn G S v).erase w) fun z u =>
    low z (mem_neighbors.mp (mem_erase.mp u).2).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem m] at t
  unfold rowsum
  rw [← add_sum_erase _ _ m]
  exact Nat.add_le_add_left t _

variable [Fintype V]

theorem Thin.deletion_bound (h : Thin G S (k + 1)) (hi : k ≤ 9)
    (m : v ∈ S) (deg : (neighborsIn G S v).card = d) :
    2 * edgeFloor k (S.card - (d + 1)) + 2 * rowsum G S v ≤ mass G S := by
  have t := (edge_bounds k hi (h.away m)).2
  rw [show S.card - (d + 1) = (dual G S v).card by
    have := dual_size (G := G) m; omega]
  have := h.mass_split m
  omega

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
  by_contra! small
  have two : (neighborsIn G S v).card = 2 := by have := low v m; omega
  have near : ∃ w ∈ neighborsIn G S v, (neighborsIn G S w).card = 2 := by
    by_contra! no
    have t := rowsum_minimum (G := G) (S := S) (v := v) (a := 3)
      (fun z u => by have := no z u; have := low z (mem_neighbors.mp u).1; omega)
    have := cap v m two
    omega
  obtain ⟨w,u,dw⟩ := near
  obtain ⟨mw,e⟩ := mem_neighbors.mp u
  obtain ⟨z,t⟩ := card_pos.mp (show 0 < ((neighborsIn G S w).erase v).card by
    rw [card_erase_of_mem (mem_neighbors.mpr ⟨m,e.symm⟩),dw]; decide)
  obtain ⟨ne,adj⟩ := mem_erase.mp t
  obtain ⟨mz,ez⟩ := mem_neighbors.mp adj
  have q : z ∈ dual G S v := mem_dual.mpr ⟨mz,ne,h.tf mw m mz e.symm ez⟩
  have bound := (h.away m).away q
  have smallQ := (edge_bounds 3 (by decide) bound).1
  change (dual G (dual G S v) z).card < 9 at smallQ
  have s := dual_size (G := G) m
  have s' := dual_size (G := G) q
  have split := degree_split q
  have pos := card_pos.mpr (show (label G S v z).Nonempty from
    ⟨w,mem_label.mpr ⟨mw,e,ez.symm⟩⟩)
  have up := rowsum_edge low adj
  have := cap w mw dw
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
