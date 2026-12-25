import MathProofs.Erdos151.RamseyEdges

/-! Local deletion bounds at vertices of degree two. -/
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

/-- Two adjacent vertices of degree two force the other neighbor of one
to lose a neighbor when the closed neighborhood of the other is deleted. -/
omit [Fintype V] in
theorem Thin.exclude_degree_two (h : Thin G S k)
    (low : ∀ x ∈ S, 2 ≤ (neighborsIn G S x).card)
    (cap : ∀ x ∈ S, (neighborsIn G S x).card = 2 → rowsum G S x ≤ 5)
    (awayLow : ∀ x ∈ S, (neighborsIn G S x).card = 2 →
      ∀ z ∈ dual G S x, 3 ≤ (neighborsIn G (dual G S x) z).card)
    (m : v ∈ S) : 3 ≤ (neighborsIn G S v).card := by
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
  have surviving := awayLow v m two z q
  have split := degree_split q
  have pos := card_pos.mpr (show (label G S v z).Nonempty from
    ⟨w,mem_label.mpr ⟨mw,e,ez.symm⟩⟩)
  have up := rowsum_edge low adj
  have := cap w mw dw
  omega

/-- A potential 43-edge exception to the 20-vertex floor has minimum degree three. -/
theorem Thin.min20_at43 (h : Thin G S 6) (n : S.card = 20) (budget : mass G S ≤ 86)
    (m : v ∈ S) : 3 ≤ (neighborsIn G S v).card := by
  apply h.exclude_degree_two (m := m)
  · intro x u
    have lim := (edge_bounds 5 (by decide) (h.away u)).1
    change (dual G S x).card < 18 at lim
    have := dual_size (G := G) u
    omega
  · intro x u two
    have bound := h.deletion_bound (by decide) u two
    rw [n] at bound
    change 76 + _ ≤ _ at bound
    omega
  · intro x u two z q
    have lim := (edge_bounds 4 (by decide) ((h.away u).away q)).1
    change (dual G (dual G S x) z).card < 14 at lim
    have outer := dual_size (G := G) u
    have inner := dual_size (G := G) q
    omega

end Erdos151
