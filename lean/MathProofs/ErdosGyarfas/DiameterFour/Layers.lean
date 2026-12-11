import MathProofs.ErdosGyarfas.DiameterFour.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Distance layers and order bounds (PR #140)

For a vertex `x` of a finite connected graph, `layer G x i` is the set of vertices at distance
`i` from `x` and `ball G x r` the set of vertices at distance at most `r`. This file proves the
counting facts behind the order bounds of `research/eg-diameter-four-hubs/`:

* `card_layer_succ_le`: a vertex at distance `i ≥ 1` has a neighbour at distance `i - 1`, so
  layer `i + 1` has at most `∑ (deg u - 1)` vertices over `u` in layer `i`;
* `card_le_moore`: if every vertex is within distance four of `x`, the vertices within distance
  two of `x` are cubic and those at distance three have degree at least three, then the order is
  at most `46` plus the degree excess `∑ (deg u - 3)` over layer three (the layers have at most
  `1, 3, 6, 12, 24 + excess` vertices);
* `card_ball_two_add_le`: a radius-two ball has at most `1 + 3 deg v` vertices plus the excess
  of the other vertices;
* `exists_far`: when the two radius-two balls around `h` and `k` are smaller than the graph,
  some vertex is at distance at least three from both;
* `sum_degree_eq`: with all degrees at least three, the degree sum is `3n` plus the total
  excess, and it is even (`even_sum_degree`, the handshake lemma);
* `sum_excess_two`, `min_degree_of_two_hubs`: with all vertices other than `h, k` cubic, the
  total excess is that of `h` and `k`, and the minimum degree is three if theirs is.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V]

/-- The vertices at distance exactly `i` from `x`. -/
noncomputable def layer (G : SimpleGraph V) (x : V) (i : ℕ) : Finset V :=
  univ.filter fun v => G.dist x v = i

/-- The vertices at distance at most `r` from `x`. -/
noncomputable def ball (G : SimpleGraph V) (x : V) (r : ℕ) : Finset V :=
  univ.filter fun v => G.dist x v ≤ r

variable {G : SimpleGraph V}

theorem mem_layer {x v : V} {i : ℕ} : v ∈ layer G x i ↔ G.dist x v = i := by
  simp [layer]

theorem mem_ball {x v : V} {r : ℕ} : v ∈ ball G x r ↔ G.dist x v ≤ r := by
  simp [ball]

/-- If every vertex is within distance `d` of `x`, the order is the sum of the sizes of the
layers `0, …, d`. -/
theorem card_eq_sum_layers {x : V} {d : ℕ} (hd : ∀ v, G.dist x v ≤ d) :
    Fintype.card V = ∑ i ∈ range (d + 1), #(layer G x i) := by
  classical
  rw [← card_univ, card_eq_sum_card_fiberwise (f := G.dist x) (t := range (d + 1))]
  · rfl
  · intro v _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (hd v)

theorem layer_zero (hconn : G.Connected) (x : V) : layer G x 0 = {x} := by
  ext v
  rw [mem_layer, mem_singleton, hconn.dist_eq_zero_iff]
  exact eq_comm

/-- The ball of radius two is the union of the first three layers. -/
theorem ball_two_subset [DecidableEq V] (x : V) :
    ball G x 2 ⊆ layer G x 0 ∪ layer G x 1 ∪ layer G x 2 := by
  intro v hv
  rw [mem_ball] at hv
  simp only [mem_union, mem_layer]
  omega

/-- If the two radius-two balls around `h` and `k` together have fewer vertices than the graph,
some vertex is at distance at least three from both `h` and `k`. -/
theorem exists_far (h k : V) (hlt : #(ball G h 2) + #(ball G k 2) < Fintype.card V) :
    ∃ x, 3 ≤ G.dist h x ∧ 3 ≤ G.dist k x := by
  classical
  have hcard : #(ball G h 2 ∪ ball G k 2) < #(univ : Finset V) :=
    (card_union_le _ _).trans_lt (by rwa [card_univ])
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hcard
  rw [mem_union, mem_ball, mem_ball] at hx
  exact ⟨x, by omega, by omega⟩

variable [DecidableRel G.Adj]

theorem layer_one (x : V) : layer G x 1 = G.neighborFinset x := by
  ext v
  rw [mem_layer, mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]

/-- **Layer growth.** In a connected graph, every vertex of layer `i + 1` (for `i ≥ 1`) has a
neighbour in layer `i`, and every vertex `u` of layer `i` has a neighbour in layer `i - 1`, so it
has at most `deg u - 1` neighbours in layer `i + 1`. -/
theorem card_layer_succ_le (hconn : G.Connected) (x : V) {i : ℕ} (hi : 1 ≤ i) :
    #(layer G x (i + 1)) ≤ ∑ u ∈ layer G x i, (G.degree u - 1) := by
  classical
  have hsub : layer G x (i + 1) ⊆ (layer G x i).biUnion fun u =>
      (G.neighborFinset u).filter fun v => G.dist x v = i + 1 := by
    intro v hv
    rw [mem_layer] at hv
    obtain ⟨u, huv, hu⟩ := exists_parent hconn x (v := v) (by omega)
    rw [mem_biUnion]
    refine ⟨u, mem_layer.mpr (by omega), mem_filter.mpr ⟨?_, hv⟩⟩
    rw [mem_neighborFinset]
    exact huv
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun u hu => ?_))
  rw [mem_layer] at hu
  obtain ⟨p, hpu, hp⟩ := exists_parent hconn x (v := u) (by omega)
  have hp' : p ∈ G.neighborFinset u := by
    rw [mem_neighborFinset]
    exact hpu.symm
  have hsub' : ((G.neighborFinset u).filter fun v => G.dist x v = i + 1) ⊆
      (G.neighborFinset u).erase p := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_erase]
    refine ⟨?_, hv.1⟩
    rintro rfl
    omega
  refine (card_le_card hsub').trans ?_
  rw [card_erase_of_mem hp', card_neighborFinset_eq_degree]

/-- Over vertices of degree at least three, `∑ (deg u - 1) = 2 · #S + ∑ (deg u - 3)`. -/
theorem sum_degree_sub_one {S : Finset V} (hS : ∀ u ∈ S, 3 ≤ G.degree u) :
    ∑ u ∈ S, (G.degree u - 1) = 2 * #S + ∑ u ∈ S, (G.degree u - 3) := by
  rw [card_eq_sum_ones, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have := hS u hu
  omega

/-- Over cubic vertices, `∑ (deg u - 1) = 2 · #S`. -/
theorem sum_degree_sub_one_of_cubic {S : Finset V} (hS : ∀ u ∈ S, G.degree u = 3) :
    ∑ u ∈ S, (G.degree u - 1) = 2 * #S := by
  rw [sum_degree_sub_one fun u hu => (hS u hu).ge]
  rw [sum_eq_zero fun u hu => by simp [hS u hu]]
  rfl

/-- **Moore-type bound.** If every vertex is within distance four of `x`, every vertex within
distance two of `x` is cubic, and every vertex at distance three has degree at least three, then
the order is at most `46` plus the degree excess on the third layer. -/
theorem card_le_moore (hconn : G.Connected) {x : V} (hrad : ∀ v, G.dist x v ≤ 4)
    (hcub : ∀ v, G.dist x v ≤ 2 → G.degree v = 3)
    (hmin : ∀ v, G.dist x v = 3 → 3 ≤ G.degree v) :
    Fintype.card V ≤ 46 + ∑ u ∈ layer G x 3, (G.degree u - 3) := by
  rw [card_eq_sum_layers hrad]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have h0 : #(layer G x 0) = 1 := by rw [layer_zero hconn]; rfl
  have h1 : #(layer G x 1) = 3 := by
    rw [layer_one, card_neighborFinset_eq_degree]
    exact hcub x (by simp)
  have h2 : #(layer G x 2) ≤ 2 * #(layer G x 1) := by
    refine (card_layer_succ_le hconn x (i := 1) le_rfl).trans (le_of_eq ?_)
    exact sum_degree_sub_one_of_cubic fun u hu => hcub u (by rw [mem_layer.mp hu]; omega)
  have h3 : #(layer G x 3) ≤ 2 * #(layer G x 2) := by
    refine (card_layer_succ_le hconn x (i := 2) (by omega)).trans (le_of_eq ?_)
    exact sum_degree_sub_one_of_cubic fun u hu => hcub u (by rw [mem_layer.mp hu])
  have h4 : #(layer G x 4) ≤ 2 * #(layer G x 3) + ∑ u ∈ layer G x 3, (G.degree u - 3) := by
    refine (card_layer_succ_le hconn x (i := 3) (by omega)).trans (le_of_eq ?_)
    exact sum_degree_sub_one fun u hu => hmin u (mem_layer.mp hu)
  omega

/-- **Radius-two balls.** In a connected graph of minimum degree at least three, the ball of
radius two around `v`, together with the excess `deg v - 3` of `v` itself, has at most
`1 + 3 deg v` vertices plus the total degree excess. -/
theorem card_ball_two_add_le (hconn : G.Connected) (hmin : ∀ w, 3 ≤ G.degree w) (v : V) :
    #(ball G v 2) + (G.degree v - 3) ≤ 1 + 3 * G.degree v + ∑ w, (G.degree w - 3) := by
  classical
  have hb : #(ball G v 2) ≤ #(layer G v 0) + #(layer G v 1) + #(layer G v 2) :=
    (card_le_card (ball_two_subset v)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h0 : #(layer G v 0) = 1 := by rw [layer_zero hconn]; rfl
  have h1 : #(layer G v 1) = G.degree v := by rw [layer_one, card_neighborFinset_eq_degree]
  have h2 : #(layer G v 2) ≤ 2 * G.degree v + ∑ u ∈ G.neighborFinset v, (G.degree u - 3) := by
    refine (card_layer_succ_le hconn v (i := 1) le_rfl).trans (le_of_eq ?_)
    rw [layer_one, sum_degree_sub_one fun u _ => hmin u, card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    rw [mem_neighborFinset] at hw
    exact mem_erase.mpr ⟨hw.ne.symm, mem_univ w⟩
  have hn : ∑ u ∈ G.neighborFinset v, (G.degree u - 3) ≤
      ∑ u ∈ univ.erase v, (G.degree u - 3) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have he := add_sum_erase (univ : Finset V) (fun u => G.degree u - 3) (mem_univ v)
  omega

/-- The degree excess over a set of vertices is at most the total degree excess. -/
theorem sum_excess_le (S : Finset V) :
    ∑ u ∈ S, (G.degree u - 3) ≤ ∑ u, (G.degree u - 3) :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => Nat.zero_le _

/-- With all vertices other than `h, k` cubic, the total degree excess is that of `h` and `k`. -/
theorem sum_excess_two {h k : V} (hk : h ≠ k) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) :
    ∑ v, (G.degree v - 3) = (G.degree h - 3) + (G.degree k - 3) :=
  sum_eq_add h k hk (fun c _ hc => by simp [hcub c hc.1 hc.2])
    (fun hh => absurd (mem_univ h) hh) (fun hk' => absurd (mem_univ k) hk')

/-- Minimum degree three, from the hub degrees. -/
theorem min_degree_of_two_hubs {h k : V} (dh : 3 ≤ G.degree h) (dk : 3 ≤ G.degree k)
    (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) (v : V) : 3 ≤ G.degree v := by
  by_cases hvh : v = h
  · rw [hvh]; exact dh
  by_cases hvk : v = k
  · rw [hvk]; exact dk
  rw [hcub v hvh hvk]

/-- With every degree at least three, the degree sum is `3n` plus the total degree excess. -/
theorem sum_degree_eq (hmin : ∀ v, 3 ≤ G.degree v) :
    ∑ v, G.degree v = 3 * Fintype.card V + ∑ v, (G.degree v - 3) := by
  rw [← card_univ, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have := hmin v
  omega

/-- **Handshake lemma.** The degree sum is even. -/
theorem even_sum_degree : Even (∑ v, G.degree v) := by
  classical
  rw [sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

end MathProofs.ErdosGyarfas.DiameterFour
