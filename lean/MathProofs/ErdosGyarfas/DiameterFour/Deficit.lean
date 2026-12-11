import MathProofs.ErdosGyarfas.DiameterFour.Layers
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The rooted deficit count (PR #140)

For a root `x` of a finite connected graph, count edges between and inside the distance layers
`L₀ = {x}, L₁, L₂, …` of `x`:

* `nbrAt G x v i`: the number of neighbours of `v` in layer `i`;
* `horiz G x i`: the sum of `nbrAt G x v i` over `v ∈ Lᵢ`, that is twice the number of edges
  inside layer `i` (the dossier's `2 aᵢ`);
* `surplus G x j`: the sum over `v ∈ Lⱼ` of the number of neighbours of `v` in layer `j - 1`,
  minus one (the dossier's `bⱼ`; every vertex of `Lⱼ`, `j ≥ 1`, has at least one such neighbour).

**Theorem** (`deficit_identity`, the dossier's "rooted cubic deficit count"). If every vertex is
within distance four of `x`, every vertex within distance two of `x` is cubic and every vertex
at distance three has degree at least three, then

`n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t`,

where `n` is the order and `t = ∑ (deg u - 3)` over layer three. In the dossier's notation this is
`n + 14 a₁ + 6 a₂ + 2 a₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t` (`single-hub/PROOF.md`,
`two-degree-four/N46-PROOF.md`, `mixed-hubs/PROOF.md`). The dossier's `Deficit.lean` checks only
the arithmetic once the layer equations are given; here the layer equations are derived from the
graph:

* `degree_eq_nbrAt`: a vertex of layer `i + 1` has all its neighbours in layers `i, i + 1, i + 2`;
* `sum_nbrAt_comm`: the edges between two layers, counted from either side (double counting);
* `card_layer_add_surplus`: `#Lⱼ + bⱼ` is the number of edges from `Lⱼ` down to `Lⱼ₋₁`.

The file ends with the consequences used by the gap proofs: a zero `horiz` means no edge inside
the layer (`not_adj_of_horiz_eq_zero`) and `horiz` is never `1` (`horiz_ne_one`); `horiz ≤ 2`
means at most one edge inside the layer (`eq_or_eq_of_horiz_le_two`); a zero `surplus` means a
unique neighbour one layer down (`eq_of_surplus_eq_zero`), a vertex of layer `j` has at most
`surplus G x j + 1` neighbours one layer down (`nbrAt_le_surplus_add_one`), and a nonzero
`surplus` gives a vertex with two (`exists_two_le_nbrAt`, `exists_two_nbrAt`, `two_le_nbrAt`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of neighbours of `v` at distance `i` from `x`. -/
noncomputable def nbrAt (G : SimpleGraph V) [DecidableRel G.Adj] (x v : V) (i : ℕ) : ℕ :=
  #((layer G x i).filter (G.Adj v))

/-- Twice the number of edges inside layer `i` of `x`: the sum over that layer of the number of
neighbours in the same layer. -/
noncomputable def horiz (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (i : ℕ) : ℕ :=
  ∑ v ∈ layer G x i, nbrAt G x v i

/-- The surplus of edges into layer `j` of `x`: the sum over that layer of the number of
neighbours in layer `j - 1`, minus one. -/
noncomputable def surplus (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (j : ℕ) : ℕ :=
  ∑ v ∈ layer G x j, (nbrAt G x v (j - 1) - 1)

theorem mem_nbrAt {x v w : V} {i : ℕ} :
    w ∈ (layer G x i).filter (G.Adj v) ↔ G.dist x w = i ∧ G.Adj v w := by
  rw [mem_filter, mem_layer]

/-! ### The layer equations -/

/-- **Degree split.** A vertex at distance `j = i + 1` from `x` has all its neighbours at
distance `i`, `j` or `k = j + 1`. -/
theorem degree_eq_nbrAt (hconn : G.Connected) {x v : V} {i j k : ℕ} (hj : j = i + 1)
    (hk : k = j + 1) (hv : G.dist x v = j) :
    G.degree v = nbrAt G x v i + nbrAt G x v j + nbrAt G x v k := by
  classical
  subst hj hk
  have hs : G.neighborFinset v = ((layer G x i).filter (G.Adj v) ∪
      (layer G x (i + 1)).filter (G.Adj v)) ∪ (layer G x (i + 2)).filter (G.Adj v) := by
    ext w
    simp only [mem_neighborFinset, mem_union, mem_nbrAt]
    constructor
    · intro hw
      have h1 := dist_le_dist_add_one_of_adj hconn x hw
      have h2 := dist_le_dist_add_one_of_adj hconn x hw.symm
      rcases (show G.dist x w = i ∨ G.dist x w = i + 1 ∨ G.dist x w = i + 2 by omega) with
        e | e | e
      · exact Or.inl (Or.inl ⟨e, hw⟩)
      · exact Or.inl (Or.inr ⟨e, hw⟩)
      · exact Or.inr ⟨e, hw⟩
    · rintro ((⟨_, hw⟩ | ⟨_, hw⟩) | ⟨_, hw⟩) <;> exact hw
  rw [← card_neighborFinset_eq_degree, hs, card_union_of_disjoint, card_union_of_disjoint]
  · rfl
  · refine disjoint_left.mpr fun w h1 h2 => ?_
    rw [mem_nbrAt] at h1 h2
    omega
  · refine disjoint_left.mpr fun w h1 h2 => ?_
    rw [mem_union, mem_nbrAt, mem_nbrAt] at h1
    rw [mem_nbrAt] at h2
    omega

omit [Fintype V] in
/-- **Double counting.** The edges between two sets of vertices, counted from either side. -/
theorem sum_card_filter_adj_comm (A B : Finset V) :
    ∑ a ∈ A, #(B.filter (G.Adj a)) = ∑ b ∈ B, #(A.filter (G.Adj b)) := by
  have hd := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := A) (t := B)
  simp only [bipartiteAbove, bipartiteBelow] at hd
  rw [hd]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ext a
  simp only [mem_filter, G.adj_comm]

/-- The edges between layers `i` and `j`, counted from either side. -/
theorem sum_nbrAt_comm (x : V) (i j : ℕ) :
    ∑ u ∈ layer G x i, nbrAt G x u j = ∑ v ∈ layer G x j, nbrAt G x v i :=
  sum_card_filter_adj_comm _ _

/-- A vertex at distance `i + 1` has a neighbour at distance `i`. -/
theorem one_le_nbrAt (hconn : G.Connected) {x v : V} {i : ℕ} (hv : G.dist x v = i + 1) :
    1 ≤ nbrAt G x v i := by
  obtain ⟨u, huv, hu⟩ := exists_parent hconn x (v := v) (by omega)
  exact card_pos.mpr ⟨u, mem_nbrAt.mpr ⟨by omega, huv.symm⟩⟩

/-- `#Lⱼ + bⱼ` is the number of edges from layer `j = i + 1` down to layer `i`. -/
theorem card_layer_add_surplus (hconn : G.Connected) (x : V) {i j : ℕ} (hj : j = i + 1) :
    #(layer G x j) + surplus G x j = ∑ v ∈ layer G x j, nbrAt G x v i := by
  subst hj
  unfold surplus
  rw [Nat.add_sub_cancel, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have := one_le_nbrAt hconn (mem_layer.mp hv)
  omega

/-- The degree sum over layer `j = i + 1` splits into the edges down to layer `i`, the edges
inside layer `j` (counted twice), and the edges up to layer `k = j + 1`. -/
theorem sum_degree_layer (hconn : G.Connected) (x : V) {i j k : ℕ} (hj : j = i + 1)
    (hk : k = j + 1) :
    ∑ v ∈ layer G x j, G.degree v =
      ∑ v ∈ layer G x j, nbrAt G x v i + horiz G x j + ∑ v ∈ layer G x j, nbrAt G x v k := by
  subst hj hk
  unfold horiz
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun v hv => degree_eq_nbrAt hconn rfl rfl (mem_layer.mp hv)

/-- The edges between the root and the first layer: one per vertex of the first layer. -/
theorem sum_nbrAt_layer_one (hconn : G.Connected) (x : V) :
    ∑ v ∈ layer G x 1, nbrAt G x v 0 = G.degree x := by
  rw [← sum_nbrAt_comm, layer_zero hconn, sum_singleton, ← card_neighborFinset_eq_degree,
    ← layer_one]
  unfold nbrAt
  congr 1
  ext v
  rw [mem_filter, mem_layer, SimpleGraph.dist_eq_one_iff_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- Over a set of cubic vertices the degree sum is three times its size. -/
theorem sum_degree_of_cubic {S : Finset V} (hS : ∀ v ∈ S, G.degree v = 3) :
    ∑ v ∈ S, G.degree v = 3 * #S := by
  rw [card_eq_sum_ones, mul_sum, mul_one]
  exact sum_congr rfl hS

/-- Over vertices of degree at least three, the degree sum is three times the size plus the
excess. -/
theorem sum_degree_of_min {S : Finset V} (hS : ∀ v ∈ S, 3 ≤ G.degree v) :
    ∑ v ∈ S, G.degree v = 3 * #S + ∑ v ∈ S, (G.degree v - 3) := by
  rw [card_eq_sum_ones, mul_sum, mul_one, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have := hS v hv
  omega

/-! ### The deficit identity -/

/-- **The rooted deficit count.** If every vertex is within distance four of `x`, every vertex
within distance two of `x` is cubic, and every vertex at distance three has degree at least
three, then `n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46 + t`, where `t` is the
degree excess on layer three. -/
theorem deficit_identity (hconn : G.Connected) {x : V} (hrad : ∀ v, G.dist x v ≤ 4)
    (hcub : ∀ v, G.dist x v ≤ 2 → G.degree v = 3)
    (hmin : ∀ v, G.dist x v = 3 → 3 ≤ G.degree v) :
    Fintype.card V + 7 * horiz G x 1 + 3 * horiz G x 2 + horiz G x 3 +
        10 * surplus G x 2 + 4 * surplus G x 3 + surplus G x 4 =
      46 + ∑ u ∈ layer G x 3, (G.degree u - 3) := by
  have hn := card_eq_sum_layers hrad
  simp only [sum_range_succ, sum_range_zero, zero_add] at hn
  have s0 : #(layer G x 0) = 1 := by rw [layer_zero hconn]; rfl
  have s1 : #(layer G x 1) = 3 := by
    rw [layer_one, card_neighborFinset_eq_degree]
    exact hcub x (by simp)
  have e1 : ∑ v ∈ layer G x 1, nbrAt G x v 0 = 3 := by
    rw [sum_nbrAt_layer_one hconn]
    exact hcub x (by simp)
  have l2 := card_layer_add_surplus hconn x (i := 1) (j := 2) rfl
  have l3 := card_layer_add_surplus hconn x (i := 2) (j := 3) rfl
  have l4 := card_layer_add_surplus hconn x (i := 3) (j := 4) rfl
  have c1 := sum_nbrAt_comm (G := G) x 1 2
  have c2 := sum_nbrAt_comm (G := G) x 2 3
  have c3 := sum_nbrAt_comm (G := G) x 3 4
  have d1 := sum_degree_layer hconn x (i := 0) (j := 1) (k := 2) rfl rfl
  have d2 := sum_degree_layer hconn x (i := 1) (j := 2) (k := 3) rfl rfl
  have d3 := sum_degree_layer hconn x (i := 2) (j := 3) (k := 4) rfl rfl
  have k1 := sum_degree_of_cubic (G := G) (S := layer G x 1)
    fun v hv => hcub v (by rw [mem_layer.mp hv]; omega)
  have k2 := sum_degree_of_cubic (G := G) (S := layer G x 2)
    fun v hv => hcub v (by rw [mem_layer.mp hv])
  have k3 := sum_degree_of_min (G := G) (S := layer G x 3) fun v hv => hmin v (mem_layer.mp hv)
  omega

/-! ### Consequences of small deficits -/

/-- If `horiz G x i = 0`, there is no edge inside layer `i`. -/
theorem not_adj_of_horiz_eq_zero {x : V} {i : ℕ} (h0 : horiz G x i = 0) {u v : V}
    (hu : G.dist x u = i) (hv : G.dist x v = i) : ¬G.Adj u v := by
  intro huv
  have hz := (sum_eq_zero_iff.mp h0) u (mem_layer.mpr hu)
  unfold nbrAt at hz
  rw [card_eq_zero] at hz
  have : v ∈ (layer G x i).filter (G.Adj u) := mem_nbrAt.mpr ⟨hv, huv⟩
  rw [hz] at this
  exact absurd this (notMem_empty v)

/-- If `surplus G x j = 0` (with `j = i + 1`), every vertex of layer `j` has a unique neighbour
in layer `i`. -/
theorem eq_of_surplus_eq_zero {x : V} {i j : ℕ} (hj : j = i + 1) (h0 : surplus G x j = 0)
    {v p q : V} (hv : G.dist x v = j) (hp : G.dist x p = i) (hq : G.dist x q = i)
    (hpv : G.Adj p v) (hqv : G.Adj q v) : p = q := by
  subst hj
  have hz := (sum_eq_zero_iff.mp h0) v (mem_layer.mpr hv)
  rw [Nat.add_sub_cancel] at hz
  have hle : nbrAt G x v i ≤ 1 := by omega
  unfold nbrAt at hle
  exact card_le_one.mp hle p (mem_nbrAt.mpr ⟨hp, hpv.symm⟩) q (mem_nbrAt.mpr ⟨hq, hqv.symm⟩)

/-- `horiz` is never one: an edge inside a layer is counted at both of its ends. -/
theorem horiz_ne_one (x : V) (i : ℕ) : horiz G x i ≠ 1 := by
  classical
  intro h1
  obtain ⟨u, hu, hpos⟩ : ∃ u ∈ layer G x i, 0 < nbrAt G x u i := by
    by_contra hno
    have : horiz G x i = 0 := sum_eq_zero fun u hu => by
      by_contra hne
      exact hno ⟨u, hu, Nat.pos_of_ne_zero hne⟩
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  rw [mem_nbrAt] at hv
  have hvpos : 0 < nbrAt G x v i := card_pos.mpr ⟨u, mem_nbrAt.mpr ⟨mem_layer.mp hu, hv.2.symm⟩⟩
  have hne : u ≠ v := hv.2.ne
  have hsub : ({u, v} : Finset V) ⊆ layer G x i := by
    intro w hw
    rw [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact mem_layer.mpr hv.1
  have := sum_le_sum_of_subset_of_nonneg (f := fun w => nbrAt G x w i) hsub
    fun _ _ _ => Nat.zero_le _
  rw [sum_pair hne] at this
  unfold horiz at h1
  omega

/-- If `horiz G x i ≤ 2`, every vertex of layer `i` with a neighbour in layer `i` is an end of
a given edge `ab` inside layer `i`: there is at most one edge inside the layer. -/
theorem eq_or_eq_of_horiz_le_two {x : V} {i : ℕ} (h2 : horiz G x i ≤ 2) {a b c d : V}
    (ha : G.dist x a = i) (hb : G.dist x b = i) (hc : G.dist x c = i) (hd : G.dist x d = i)
    (hab : G.Adj a b) (hcd : G.Adj c d) : c = a ∨ c = b := by
  classical
  by_contra hne
  rw [not_or] at hne
  have pos : ∀ {p q : V}, G.dist x q = i → G.Adj p q → 0 < nbrAt G x p i := fun hq hpq =>
    card_pos.mpr ⟨_, mem_nbrAt.mpr ⟨hq, hpq⟩⟩
  have hsub : ({a, b, c} : Finset V) ⊆ layer G x i := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact mem_layer.mpr ‹_›
  have := sum_le_sum_of_subset_of_nonneg (f := fun w => nbrAt G x w i) hsub
    fun _ _ _ => Nat.zero_le _
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, Ne.symm hne.1⟩),
    sum_pair (Ne.symm hne.2)] at this
  have p1 := pos hb hab
  have p2 := pos ha hab.symm
  have p3 := pos hd hcd
  unfold horiz at h2
  omega

/-- A vertex of layer `j = i + 1` has at most `surplus G x j + 1` neighbours in layer `i`. -/
theorem nbrAt_le_surplus_add_one {x : V} {i j : ℕ} (hj : j = i + 1) {v : V}
    (hv : G.dist x v = j) : nbrAt G x v i ≤ surplus G x j + 1 := by
  subst hj
  unfold surplus
  rw [Nat.add_sub_cancel]
  have := single_le_sum (f := fun w => nbrAt G x w i - 1) (fun _ _ => Nat.zero_le _)
    (mem_layer.mpr hv)
  omega

/-- If `surplus G x j ≥ 1` (with `j = i + 1`), some vertex of layer `j` has two neighbours in
layer `i`. -/
theorem exists_two_le_nbrAt {x : V} {i j : ℕ} (hj : j = i + 1) (h1 : 1 ≤ surplus G x j) :
    ∃ v, G.dist x v = j ∧ 2 ≤ nbrAt G x v i := by
  subst hj
  by_contra hno
  have : surplus G x (i + 1) = 0 := by
    unfold surplus
    rw [Nat.add_sub_cancel]
    refine sum_eq_zero fun v hv => ?_
    have : ¬2 ≤ nbrAt G x v i := fun h2 => hno ⟨v, mem_layer.mp hv, h2⟩
    omega
  omega

/-- Two distinct neighbours of `v` in layer `i`, from `nbrAt G x v i ≥ 2`. -/
theorem exists_two_nbrAt {x v : V} {i : ℕ} (h2 : 2 ≤ nbrAt G x v i) :
    ∃ p q, p ≠ q ∧ G.dist x p = i ∧ G.dist x q = i ∧ G.Adj v p ∧ G.Adj v q := by
  unfold nbrAt at h2
  obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_card (s := (layer G x i).filter (G.Adj v))).mp (by omega)
  rw [mem_nbrAt] at hp hq
  exact ⟨p, q, hpq, hp.1, hq.1, hp.2, hq.2⟩

/-- Two distinct neighbours of `v` in layer `i` give `nbrAt G x v i ≥ 2`. -/
theorem two_le_nbrAt {x v p q : V} {i : ℕ} (hp : G.dist x p = i) (hq : G.dist x q = i)
    (hpv : G.Adj v p) (hqv : G.Adj v q) (hpq : p ≠ q) : 2 ≤ nbrAt G x v i := by
  classical
  unfold nbrAt
  have hsub : ({p, q} : Finset V) ⊆ (layer G x i).filter (G.Adj v) := by
    intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_nbrAt.mpr ⟨hp, hpv⟩
    · exact mem_nbrAt.mpr ⟨hq, hqv⟩
  have := card_le_card hsub
  rwa [card_pair hpq] at this

end MathProofs.ErdosGyarfas.DiameterFour
