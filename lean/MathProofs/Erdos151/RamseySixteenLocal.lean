import MathProofs.Erdos151.RamseyDegreeTwo

/-! The local structure of a putative 31-edge graph on sixteen vertices
with independence number at most five. A degree-three vertex has a
unique degree-three partner. Deleting its closed neighborhood leaves a
tight twelve-vertex graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v w x y : V}

theorem Thin.min12 (h : Thin G S 4) (n : S.card = 12) (m : v ∈ S) :
    3 ≤ (neighborsIn G S v).card := by
  have := (h.away m).excludes (ramsey_four _)
  have := dual_size (G := G) m
  omega

/-- At twelve vertices and twenty edges, a vertex of degree three
sees at most one vertex of degree four. -/
theorem Thin.high12 (h : Thin G S 4) (n : S.card = 12) (e : mass G S = 40)
    (m : v ∈ S) (d : (neighborsIn G S v).card = 3) :
    ((neighborsIn G S v).filter fun z => 4 ≤ (neighborsIn G S z).card).card ≤ 1 := by
  have bound := h.deletion_bound (by decide) m d
  rw [n,e] at bound
  change 20 + 2 * rowsum G S v ≤ 40 at bound
  have each (z) (i : z ∈ neighborsIn G S v) :
      3 + (if 4 ≤ (neighborsIn G S z).card then 1 else 0) ≤ (neighborsIn G S z).card := by
    have := h.min12 n (mem_neighbors.mp i).1
    split <;> omega
  have t := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,d,← card_filter] at t
  unfold rowsum at bound
  omega

structure Tight16 (G : SimpleGraph V) (S : Finset V) : Prop where
  thin : Thin G S 5
  size : S.card = 16
  edges : mass G S = 62

namespace Tight16

theorem minimum (h : Tight16 G S) (m : v ∈ S) : 3 ≤ (neighborsIn G S v).card := by
  apply h.thin.exclude_degree_two (m := m)
  · intro z i
    have lim := (edge_bounds 4 (by decide) (h.thin.away i)).1
    change (dual G S z).card < 14 at lim
    have := dual_size (G := G) i
    have := h.size
    omega
  · intro z i two
    have bound := h.thin.deletion_bound (by decide) i two
    rw [h.size,h.edges] at bound
    change 52 + _ ≤ _ at bound
    omega
  · intro z i two a j
    have lim := ((h.thin.away i).away j).excludes (ramsey_four _)
    have := dual_size (G := G) i
    have := dual_size (G := G) j
    have := h.size
    omega

theorem low (h : Tight16 G S) : ∃ v ∈ S, (neighborsIn G S v).card = 3 := by
  by_contra! no
  have t := sum_le_sum (s := S) fun z i =>
    show 4 ≤ (neighborsIn G S z).card by have := h.minimum i; have := no z i; omega
  rw [sum_const,smul_eq_mul,h.size,← mass,h.edges] at t
  omega

/-- Two degree-three vertices cannot have a common neighbor. -/
theorem separate (h : Tight16 G S) (m : v ∈ S) (i : x ∈ neighborsIn G S v)
    (j : y ∈ neighborsIn G S v) (ne : x ≠ y) (d : (neighborsIn G S x).card = 3) :
    4 ≤ (neighborsIn G S y).card := by
  obtain ⟨sx,a⟩ := mem_neighbors.mp i
  obtain ⟨sy,b⟩ := mem_neighbors.mp j
  have away : y ∈ dual G S x := mem_dual.mpr ⟨sy,ne.symm,h.thin.tf m sx sy a b⟩
  have := h.thin.second_bound (k := 3) sx away ramsey_four
  have := card_pos.mpr (show (label G S x y).Nonempty from
    ⟨v,mem_label.mpr ⟨m,a.symm,b.symm⟩⟩)
  have := h.size
  omega

theorem partner (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3) :
    ∃ w ∈ neighborsIn G S v, (neighborsIn G S w).card = 3 ∧
      rowsum G S v = 11 ∧ ∀ x ∈ (neighborsIn G S v).erase w,
        (neighborsIn G S x).card = 4 := by
  have bound := h.thin.deletion_bound (by decide) m d
  rw [h.size,h.edges] at bound
  change 40 + 2 * rowsum G S v ≤ 62 at bound
  have near : ∃ w ∈ neighborsIn G S v, (neighborsIn G S w).card = 3 := by
    by_contra! no
    have high (z) (i : z ∈ neighborsIn G S v) : 4 ≤ (neighborsIn G S z).card := by
      have := h.minimum (mem_neighbors.mp i).1
      have := no z i
      omega
    have := rowsum_minimum high
    omega
  obtain ⟨w,i,t⟩ := near
  have other (z) (j : z ∈ (neighborsIn G S v).erase w) :
      4 ≤ (neighborsIn G S z).card :=
    h.separate m i (mem_erase.mp j).2 (mem_erase.mp j).1.symm t
  have sum := sum_le_sum other
  rw [sum_const,smul_eq_mul,card_erase_of_mem i,d] at sum
  have eq : rowsum G S v =
      (neighborsIn G S w).card + ∑ z ∈ (neighborsIn G S v).erase w, (neighborsIn G S z).card :=
    (add_sum_erase _ (fun z => (neighborsIn G S z).card) i).symm
  refine ⟨w,i,t,by omega,?_⟩
  intro x j
  by_contra ne
  have strict := sum_lt_sum other ⟨x,j,lt_of_le_of_ne (other x j) (fun eq => ne eq.symm)⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem i,d] at strict
  omega

theorem cut (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3) :
    (dual G S v).card = 12 ∧ mass G (dual G S v) = 40 ∧
    (∑ z ∈ dual G S v, (label G S v z).card) = 8 := by
  obtain ⟨_,_,_,sum,_⟩ := h.partner m d
  have := dual_size (G := G) m
  have := h.thin.mass_split m
  have := h.thin.cross m
  have := h.size
  have := h.edges
  omega

end Tight16
end Erdos151
