import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts

/-!
# Two degree-four hubs at order 44: the setting (PR #140, `two-degree-four/N42-N44-PROOF.md`)

The order-44 case of `TwoDegreeFourResidualGap` is proved in `TwoDegreeFour44.CaseA` and
`TwoDegreeFour44.CaseB`. This file collects what both cases use.

**Layer counts** (section `Counting`): an edge inside a layer counts twice in `horiz`, which is
therefore even (`even_horiz`); vertices with several parents give `surplus` (`two_le_surplus`,
`three_le_nbrAt`); two parents of a vertex of layer four lie in one branch of the root (`fold`);
with `horiz ≤ 4`, two disjoint edges inside a layer are all its edges (`eq_of_horiz_four`); and
the neighbourhoods of vertices of degree three and four from some known neighbours.

**Climbing the layers** (section `Climb`): at a root with no edge inside layers one and two and
unique parents in layers two and three, a vertex's other neighbours lie one layer further out
(`dist_two_of_adj`, `dist_three_of_adj`, `dist_four_of_adj`), vertices below different parents
differ (`ne_of_parent_ne`), and two vertices of layer three within distance two of different
neighbours of the root have no common neighbour in layer three (`false_of_common_flat`, a `C₈`).

**The hypotheses** (`TwoDegreeFour44.Hyp`): diameter at most four, two nonadjacent hubs `h, k` of
degree four, all other vertices cubic, no `C₄`, no `C₈`, order 44. At a vertex `w` at distance at
least three from both hubs, the deficits add up to two plus the number `t(w)` of hubs at distance
three (`Hyp.identity`). A labelling of the graph by a chart of `TwoDegreeFour44.Charts`, with the
hubs at the labels of a refuted row, is a contradiction (`Hyp.false_of_chart_labels`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Counting

/-- A positive count of edges inside layer `i` gives one. -/
theorem exists_adj_of_horiz_pos {y : V} {i : ℕ} (hpos : 0 < horiz G y i) :
    ∃ u v, G.dist y u = i ∧ G.dist y v = i ∧ G.Adj u v := by
  unfold horiz at hpos
  obtain ⟨u, hu, hne⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ w ∈ layer G y i,
    nbrAt G y w i ≠ 0)
  obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [mem_nbrAt] at hv
  exact ⟨u, v, mem_layer.mp hu, hv.1, hv.2⟩

/-- An edge inside layer `i` counts twice in `horiz`. -/
theorem two_le_horiz {y u v : V} {i : ℕ} (hu : G.dist y u = i) (hv : G.dist y v = i)
    (huv : G.Adj u v) : 2 ≤ horiz G y i := by
  classical
  have hsub : ({u, v} : Finset V) ⊆ layer G y i := by
    intro w hw
    rw [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_layer.mpr hu
    · exact mem_layer.mpr hv
  have := sum_le_sum_of_subset_of_nonneg (f := fun w => nbrAt G y w i) hsub
    fun _ _ _ => Nat.zero_le _
  rw [sum_pair huv.ne] at this
  have p1 : 0 < nbrAt G y u i := card_pos.mpr ⟨v, mem_nbrAt.mpr ⟨hv, huv⟩⟩
  have p2 : 0 < nbrAt G y v i := card_pos.mpr ⟨u, mem_nbrAt.mpr ⟨hu, huv.symm⟩⟩
  unfold horiz
  omega

/-- A vertex of layer `j = i + 1` with `m` neighbours in layer `i` adds `m - 1` to the
surplus. -/
theorem sub_one_le_surplus {y r : V} {i j : ℕ} (hj : j = i + 1) (hr : G.dist y r = j) :
    nbrAt G y r i - 1 ≤ surplus G y j := by
  subst hj
  unfold surplus
  rw [Nat.add_sub_cancel]
  exact single_le_sum (f := fun w => nbrAt G y w i - 1) (fun _ _ => Nat.zero_le _)
    (mem_layer.mpr hr)

/-- Two vertices of layer `j = i + 1`, each with two neighbours in layer `i`, give surplus two. -/
theorem two_le_surplus {y r₁ r₂ : V} {i j : ℕ} (hj : j = i + 1) (hne : r₁ ≠ r₂)
    (h₁ : G.dist y r₁ = j) (h₂ : G.dist y r₂ = j) (n₁ : 2 ≤ nbrAt G y r₁ i)
    (n₂ : 2 ≤ nbrAt G y r₂ i) : 2 ≤ surplus G y j := by
  classical
  subst hj
  unfold surplus
  rw [Nat.add_sub_cancel]
  have hsub : ({r₁, r₂} : Finset V) ⊆ layer G y (i + 1) := by
    intro w hw
    rw [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_layer.mpr h₁
    · exact mem_layer.mpr h₂
  have := sum_le_sum_of_subset_of_nonneg (f := fun w => nbrAt G y w i - 1) hsub
    fun _ _ _ => Nat.zero_le _
  rw [sum_pair hne] at this
  omega

/-- If a vertex of layer `j = i + 1` has at most two neighbours in layer `i` but the surplus is
two, another vertex of layer `j` has two neighbours in layer `i`. -/
theorem exists_second {y r₁ : V} {i j : ℕ} (hj : j = i + 1) (h₁ : G.dist y r₁ = j)
    (n₁ : nbrAt G y r₁ i ≤ 2) (hs : 2 ≤ surplus G y j) :
    ∃ r₂, r₂ ≠ r₁ ∧ G.dist y r₂ = j ∧ 2 ≤ nbrAt G y r₂ i := by
  classical
  subst hj
  by_contra hno
  unfold surplus at hs
  rw [Nat.add_sub_cancel, ← add_sum_erase _ _ (mem_layer.mpr h₁)] at hs
  have : ∑ w ∈ (layer G y (i + 1)).erase r₁, (nbrAt G y w i - 1) = 0 := sum_eq_zero fun w hw => by
    have hw' := mem_erase.mp hw
    have : ¬2 ≤ nbrAt G y w i := fun h2 => hno ⟨w, hw'.1, mem_layer.mp hw'.2, h2⟩
    omega
  omega

/-- Three neighbours in layer `i`, from `nbrAt G y v i ≥ 3`. -/
theorem exists_three_nbrAt {y v : V} {i : ℕ} (h3 : 3 ≤ nbrAt G y v i) :
    ∃ p q s, p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ G.dist y p = i ∧ G.dist y q = i ∧ G.dist y s = i ∧
      G.Adj v p ∧ G.Adj v q ∧ G.Adj v s := by
  unfold nbrAt at h3
  obtain ⟨p, hp, q, hq, s, hs, hpq, hps, hqs⟩ :=
    two_lt_card.mp (by omega : 2 < #((layer G y i).filter (G.Adj v)))
  rw [mem_nbrAt] at hp hq hs
  exact ⟨p, q, s, hpq, hps, hqs, hp.1, hq.1, hs.1, hp.2, hq.2, hs.2⟩

/-- Three distinct neighbours in layer `i` give `nbrAt G y v i ≥ 3`. -/
theorem three_le_nbrAt {y v p q s : V} {i : ℕ} (hp : G.dist y p = i) (hq : G.dist y q = i)
    (hs : G.dist y s = i) (hpv : G.Adj v p) (hqv : G.Adj v q) (hsv : G.Adj v s) (hpq : p ≠ q)
    (hps : p ≠ s) (hqs : q ≠ s) : 3 ≤ nbrAt G y v i := by
  unfold nbrAt
  have := two_lt_card.mpr ⟨p, mem_nbrAt.mpr ⟨hp, hpv⟩, q, mem_nbrAt.mpr ⟨hq, hqv⟩, s,
    mem_nbrAt.mpr ⟨hs, hsv⟩, hpq, hps, hqs⟩
  omega

/-- **Folds.** At a root `x` with unique parents in layers two and three, two neighbours
`p₁ ≠ p₂` in layer three of a vertex `r` of layer four lie below one neighbour `y` of `x` (else
`x` and the two climbs close a `C₈`): they are at distance two from `y`, and `r` at distance
three. -/
theorem fold (hconn : G.Connected) {x : V} (b2 : surplus G x 2 = 0)
    (no8 : ¬HasCycleOfLength G 8) {r p₁ p₂ : V} (hr : G.dist x r = 4) (h₁ : G.dist x p₁ = 3)
    (h₂ : G.dist x p₂ = 3) (hp : p₁ ≠ p₂) (a₁ : G.Adj p₁ r) (a₂ : G.Adj p₂ r) :
    ∃ y, G.Adj x y ∧ G.dist y r = 3 ∧ G.dist y p₁ = 2 ∧ G.dist y p₂ = 2 := by
  obtain ⟨q₁, hq₁, e₁⟩ := exists_parent hconn x (by omega : 0 < G.dist x p₁)
  obtain ⟨y₁, hy₁, f₁⟩ := exists_parent hconn x (by omega : 0 < G.dist x q₁)
  obtain ⟨q₂, hq₂, e₂⟩ := exists_parent hconn x (by omega : 0 < G.dist x p₂)
  obtain ⟨y₂, hy₂, f₂⟩ := exists_parent hconn x (by omega : 0 < G.dist x q₂)
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have hxy₁ : G.Adj x y₁ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hxy₂ : G.Adj x y₂ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hy : y₁ = y₂ := by
    by_contra hy
    have hq : q₁ ≠ q₂ := fun e => hy (eq_of_surplus_eq_zero rfl b2 (by omega : G.dist x q₁ = 2)
      (by omega) (by omega) hy₁ (by rw [e]; exact hy₂))
    exact no8 (hasCycleOfLength_eight hxy₁ hy₁ hq₁ a₁ a₂.symm hq₂.symm hy₂.symm hxy₂.symm
      (by nodup_by neq_at (G.dist x)))
  subst hy
  have dyp : ∀ {p q}, G.dist x p = 3 → G.Adj q p → G.Adj y₁ q → G.dist y₁ p = 2 := by
    intro p q hp hqp hyq
    have t1 := dist_le_dist_add hconn y₁ q p
    have t2 := dist_le_dist_add hconn x y₁ p
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hyq, SimpleGraph.dist_eq_one_iff_adj.mpr hqp] at t1
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy₁] at t2
    omega
  have d₁ := dyp h₁ hq₁ hy₁
  have d₂ := dyp h₂ hq₂ hy₂
  refine ⟨y₁, hxy₁, ?_, d₁, d₂⟩
  have t1 := dist_le_dist_add hconn y₁ p₁ r
  have t2 := dist_le_dist_add hconn x y₁ r
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr a₁] at t1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy₁] at t2
  omega

/-- The count `horiz` of edges inside a layer is even: each edge is counted from both ends. -/
theorem even_horiz (y : V) (i : ℕ) : Even (horiz G y i) := by
  classical
  let e := Fintype.equivFin V
  have key : ∀ v w : V, (if G.Adj v w then 1 else 0) =
      (if e v < e w ∧ G.Adj v w then 1 else 0) + (if e w < e v ∧ G.Adj w v then 1 else 0) := by
    intro v w
    by_cases hvw : G.Adj v w
    · have hwv : G.Adj w v := hvw.symm
      have hne : e v ≠ e w := fun h => hvw.ne (e.injective h)
      rcases lt_or_gt_of_ne hne with hl | hl
      · simp [hvw, hwv, hl, not_lt_of_gt hl]
      · simp [hvw, hwv, hl, not_lt_of_gt hl]
    · have hwv : ¬G.Adj w v := fun h => hvw h.symm
      simp [hvw, hwv]
  have h1 : horiz G y i = ∑ v ∈ layer G y i, ∑ w ∈ layer G y i, (if G.Adj v w then 1 else 0) := by
    unfold horiz nbrAt
    simp only [card_filter]
  have h2 : ∑ v ∈ layer G y i, ∑ w ∈ layer G y i,
      (if e w < e v ∧ G.Adj w v then 1 else 0) =
      ∑ v ∈ layer G y i, ∑ w ∈ layer G y i, (if e v < e w ∧ G.Adj v w then 1 else 0) :=
    sum_comm
  rw [h1]
  simp only [key, sum_add_distrib, h2]
  exact ⟨_, rfl⟩

/-- The sum of `nbrAt` over distinct vertices of layer `i` is at most `horiz`. -/
theorem sum_nbrAt_le_horiz {y : V} {i : ℕ} {l : List V} (hl : l.Nodup)
    (hL : ∀ w ∈ l, G.dist y w = i) : (l.map fun w => nbrAt G y w i).sum ≤ horiz G y i := by
  classical
  rw [← List.sum_toFinset _ hl]
  exact sum_le_sum_of_subset_of_nonneg (fun w hw => mem_layer.mpr (hL w (List.mem_toFinset.mp hw)))
    fun _ _ _ => Nat.zero_le _

/-- **Two edges inside a layer.** If `horiz ≤ 4` and `a b`, `c d` are disjoint edges inside layer
`i`, every edge `p q` inside layer `i` is one of them. -/
theorem eq_of_horiz_four {y : V} {i : ℕ} (h4 : horiz G y i ≤ 4) {a b c d : V}
    (ha : G.dist y a = i) (hb : G.dist y b = i) (hc : G.dist y c = i) (hd : G.dist y d = i)
    (hab : G.Adj a b) (hcd : G.Adj c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {p q : V} (hp : G.dist y p = i) (hq : G.dist y q = i) (hpq : G.Adj p q) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨ (p = c ∧ q = d) ∨ (p = d ∧ q = c) := by
  classical
  have pos : ∀ {u v}, G.dist y v = i → G.Adj u v → 1 ≤ nbrAt G y u i := fun hv huv =>
    card_pos.mpr ⟨_, mem_nbrAt.mpr ⟨hv, huv⟩⟩
  have pa := pos hb hab
  have pb := pos ha hab.symm
  have pc := pos hd hcd
  have pd := pos hc hcd.symm
  have L4 := sum_nbrAt_le_horiz (G := G) (y := y) (i := i) (l := [a, b, c, d])
    (by nodup_by neq_at (G.dist y))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl | rfl | rfl) <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at L4
  by_cases e1 : p = a
  · subst e1
    by_cases e : q = b
    · exact Or.inl ⟨rfl, e⟩
    · have := two_le_nbrAt hb hq hab hpq (Ne.symm e)
      omega
  by_cases e2 : p = b
  · subst e2
    by_cases e : q = a
    · exact Or.inr (Or.inl ⟨rfl, e⟩)
    · have := two_le_nbrAt ha hq hab.symm hpq (Ne.symm e)
      omega
  by_cases e3 : p = c
  · subst e3
    by_cases e : q = d
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, e⟩))
    · have := two_le_nbrAt hd hq hcd hpq (Ne.symm e)
      omega
  by_cases e4 : p = d
  · subst e4
    by_cases e : q = c
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, e⟩))
    · have := two_le_nbrAt hc hq hcd.symm hpq (Ne.symm e)
      omega
  have L5 := sum_nbrAt_le_horiz (G := G) (y := y) (i := i) (l := [a, b, c, d, p])
    (by nodup_by neq_at (G.dist y))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl | rfl | rfl | rfl) <;> assumption)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at L5
  have := pos hq hpq
  omega

/-- The two other neighbours of a vertex of degree four with two given neighbours `y ≠ z`. -/
theorem exists_two_more_nbrs {v y z : V} (hv : G.degree v = 4) (hy : G.Adj v y)
    (hz : G.Adj v z) (hyz : y ≠ z) :
    ∃ a b, a ≠ b ∧ a ≠ y ∧ a ≠ z ∧ b ≠ y ∧ b ≠ z ∧ G.Adj v a ∧ G.Adj v b ∧
      ∀ w, G.Adj v w → w = y ∨ w = z ∨ w = a ∨ w = b := by
  classical
  have hc : #(((G.neighborFinset v).erase y).erase z) = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hyz, by simpa using hz⟩),
      card_erase_of_mem (by simpa using hy), card_neighborFinset_eq_degree, hv]
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp hc
  have hm : ∀ w, w ∈ ((G.neighborFinset v).erase y).erase z ↔ w = a ∨ w = b := fun w => by
    rw [he]
    simp
  have ha := (hm a).mpr (Or.inl rfl)
  have hb := (hm b).mpr (Or.inr rfl)
  simp only [mem_erase, mem_neighborFinset] at ha hb
  refine ⟨a, b, hab, ha.2.1, ha.1, hb.2.1, hb.1, ha.2.2, hb.2.2, fun w hw => ?_⟩
  by_cases e1 : w = y
  · exact Or.inl e1
  by_cases e2 : w = z
  · exact Or.inr (Or.inl e2)
  have : w ∈ ((G.neighborFinset v).erase y).erase z := by simp [e1, e2, hw]
  rcases (hm w).mp this with e | e
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))

/-- The fourth neighbour of a vertex of degree four with three given neighbours. -/
theorem exists_fourth_nbr {v y z s : V} (hv : G.degree v = 4) (hy : G.Adj v y) (hz : G.Adj v z)
    (hs : G.Adj v s) (hyz : y ≠ z) (hys : y ≠ s) (hzs : z ≠ s) :
    ∃ a, G.Adj v a ∧ a ≠ y ∧ a ≠ z ∧ a ≠ s ∧
      ∀ w, G.Adj v w → w = y ∨ w = z ∨ w = s ∨ w = a := by
  obtain ⟨a, b, hab, hay, haz, hby, hbz, ha, hb, hall⟩ := exists_two_more_nbrs hv hy hz hyz
  rcases hall s hs with e | e | e | e
  · exact absurd e.symm hys
  · exact absurd e.symm hzs
  · subst e
    refine ⟨b, hb, hby, hbz, Ne.symm hab, fun w hw => ?_⟩
    rcases hall w hw with e | e | e | e <;> simp only [e, true_or, or_true]
  · subst e
    refine ⟨a, ha, hay, haz, hab, fun w hw => ?_⟩
    rcases hall w hw with e | e | e | e <;> simp only [e, true_or, or_true]


omit [Fintype V] [DecidableRel G.Adj] in
/-- A path `a b v` gives `dist a v ≤ 2`. -/
theorem dist_le_two_of_adj (hconn : G.Connected) {a b v : V} (hab : G.Adj a b)
    (hbv : G.Adj b v) : G.dist a v ≤ 2 := by
  have t := dist_le_dist_add hconn a b v
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab, SimpleGraph.dist_eq_one_iff_adj.mpr hbv] at t
  exact t

/-- A cubic vertex with three distinct given neighbours has no others. -/
theorem nbrs_eq_of_three {v a b c : V} (hv : G.degree v = 3) (ha : G.Adj v a) (hb : G.Adj v b)
    (hc : G.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c := by
  intro w hw
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨n1, n2, n3⟩ := hne
  exact false_of_four_nbrs hv ha hb hc hw (by nodup_by neq_at (G.dist v))

/-- **Unique parents.** If parents in layer `j = i + 1` are unique, vertices of layer `j` below
different parents differ. -/
theorem ne_of_parent_ne {x : V} {i j : ℕ} (hj : j = i + 1) (b : surplus G x j = 0)
    {p p' q q' : V} (hp : G.dist x p = j) (hq : G.dist x q = i) (hq' : G.dist x q' = i)
    (hqp : G.Adj q p) (hq'p' : G.Adj q' p') (hqq' : q ≠ q') : p ≠ p' := fun e =>
  hqq' (eq_of_surplus_eq_zero hj b hp hq hq' hqp (by rw [e]; exact hq'p'))

end Counting

section Climb

variable (hconn : G.Connected) {x : V}
include hconn

/-- **Layer two.** With no edge inside layer one, a neighbour of a vertex of layer one other
than the root is in layer two. -/
theorem dist_two_of_adj (h1 : horiz G x 1 = 0) {a w : V} (ha : G.dist x a = 1)
    (haw : G.Adj a w) (hw : w ≠ x) : G.dist x w = 2 := by
  have e := dist_adj_le hconn x haw
  have e0 : G.dist x w ≠ 0 := fun e0 => hw ((dist_eq_zero_iff_eq hconn).mp e0)
  have e1 : G.dist x w ≠ 1 := fun e1 => not_adj_of_horiz_eq_zero h1 ha e1 haw
  omega

/-- **Layer three.** With no edge inside layer two and unique parents in layer two, a neighbour
of a vertex `p` of layer two other than its parent `q` is in layer three. -/
theorem dist_three_of_adj (h2 : horiz G x 2 = 0) (b2 : surplus G x 2 = 0) {q p w : V}
    (hq : G.dist x q = 1) (hp : G.dist x p = 2) (hqp : G.Adj q p) (hpw : G.Adj p w)
    (hw : w ≠ q) : G.dist x w = 3 := by
  have e := dist_adj_le hconn x hpw
  have e1 : G.dist x w ≠ 1 := fun e1 =>
    hw (eq_of_surplus_eq_zero rfl b2 hp hq e1 hqp hpw.symm).symm
  have e2 : G.dist x w ≠ 2 := fun e2 => not_adj_of_horiz_eq_zero h2 hp e2 hpw
  omega

/-- **Layer four.** With unique parents in layer three, a neighbour of a vertex `p` of layer
three other than its parent `q` and outside layer three is in layer four. -/
theorem dist_four_of_adj (b3 : surplus G x 3 = 0) {q p w : V} (hq : G.dist x q = 2)
    (hp : G.dist x p = 3) (hqp : G.Adj q p) (hpw : G.Adj p w) (hw : w ≠ q)
    (h3 : G.dist x w ≠ 3) : G.dist x w = 4 := by
  have e := dist_adj_le hconn x hpw
  have e2 : G.dist x w ≠ 2 := fun e2 =>
    hw (eq_of_surplus_eq_zero rfl b3 hp hq e2 hqp hpw.symm).symm
  omega

/-- **No common flat neighbour.** With unique parents in layers two and three, vertices
`u₁, u₂` of layer three within distance two of different neighbours `y, z` of the root have no
common neighbour `v` in layer three: `x y · u₁ v u₂ · z` would be a `C₈`. -/
theorem false_of_common_flat (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    (no8 : ¬HasCycleOfLength G 8) {y z u₁ u₂ v : V} (hy : G.dist x y = 1)
    (hz : G.dist x z = 1) (hyz : y ≠ z) (h₁ : G.dist x u₁ = 3) (h₂ : G.dist x u₂ = 3)
    (hv : G.dist x v = 3) (hyu : G.dist y u₁ ≤ 2) (hzu : G.dist z u₂ ≤ 2) (a₁ : G.Adj u₁ v)
    (a₂ : G.Adj u₂ v) : False := by
  obtain ⟨c₁, hyc, hcu, hc₁⟩ := exists_grand_path hconn hy h₁ hyu
  obtain ⟨c₂, hzc, hcu', hc₂⟩ := exists_grand_path hconn hz h₂ hzu
  have hu : u₁ ≠ u₂ := fun e =>
    hyz (eq_of_dist_le_two hconn b2 b3 hy hz h₁ hyu (by rw [e]; exact hzu))
  have hc : c₁ ≠ c₂ := fun e =>
    hyz (eq_of_surplus_eq_zero rfl b2 hc₁ hy hz hyc (by rw [e]; exact hzc))
  have hx : G.dist x x = 0 := SimpleGraph.dist_self
  have hxy : G.Adj x y := SimpleGraph.dist_eq_one_iff_adj.mp hy
  have hxz : G.Adj x z := SimpleGraph.dist_eq_one_iff_adj.mp hz
  exact no8 (hasCycleOfLength_eight hxy hyc hcu a₁ a₂.symm hcu'.symm hzc.symm hxz.symm
    (by nodup_by neq_at (G.dist x)))

end Climb

namespace TwoDegreeFour44

/-- The hypotheses of `TwoDegreeFourResidualGap` at order `44`, with the negation of `C₄` and
`C₈`. -/
structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  ne : h ≠ k
  dh : G.degree h = 4
  dk : G.degree k = 4
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  nadj : ¬G.Adj h k
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 44

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- The hypotheses are symmetric in the two hubs. -/
theorem symm : Hyp G k h :=
  ⟨H.diam, H.ne.symm, H.dk, H.dh, fun v hv hv' => H.cubic v hv' hv, fun e => H.nadj e.symm,
    H.no4, H.no8, H.card⟩

theorem conn : G.Connected := H.diam.1

/-- The degree excess `t(w)` at distance three is at most two. -/
theorem excess_le (w : V) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 2 := by
  have hx := sum_excess_two H.ne H.cubic
  have tx := (sum_excess_le (G := G) (layer G w 3)).trans (le_of_eq hx)
  rw [H.dh, H.dk] at tx
  omega

/-- At a W-root the deficits add up to two plus the degree excess at distance three. -/
theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 = 2 + ∑ u ∈ layer G w 3, (G.degree u - 3) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  have := H.card
  omega

/-- If `h` is not at distance three from `w`, the excess at `w` is at most one. -/
theorem excess_le_one {w : V} (hw : G.dist w h ≠ 3) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 1 := by
  have := sum_excess_le_of_notMem H.ne H.cubic (S := layer G w 3) (fun hm => hw (mem_layer.mp hm))
  rw [H.dk] at this
  omega

/-- Excess two: both hubs are at distance three. -/
theorem both_of_excess {w : V} (ht : 2 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3)) :
    G.dist w h = 3 ∧ G.dist w k = 3 := by
  constructor
  · by_contra hne
    have := H.excess_le_one hne
    omega
  · by_contra hne
    have := H.symm.excess_le_one hne
    omega

/-- Seeing neither hub at distance three, the excess is zero. -/
theorem excess_eq_zero {w : V} (hw : G.dist w h = 4) (hw' : G.dist w k = 4) :
    ∑ u ∈ layer G w 3, (G.degree u - 3) = 0 :=
  sum_excess_eq_zero_of_notMem H.cubic (S := layer G w 3)
    (fun hm => by rw [mem_layer] at hm; omega) (fun hm => by rw [mem_layer] at hm; omega)

/-- A hub at distance three from `w` gives excess at least one at `w`. -/
theorem one_le_excess {w : V} (hw : G.dist w h = 3) :
    1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3) :=
  calc 1 = G.degree h - 3 := by rw [H.dh]
    _ ≤ _ := single_le_sum (f := fun u => G.degree u - 3) (fun _ _ => Nat.zero_le _)
      (mem_layer.mpr hw)

/-- **Refuting a chart row.** A labelling `g` of the graph by a chart of `Charts` (chart edges
are edges, the neighbours of closed labels are chart neighbours, labels outside `cl` are at
distance at least four from the root) with the hubs `h, k` at the labels `p, q` contradicts a
refutation of the row `(p, q)` of the chart: by `Completion.bijective_of_labelling` the
labelling is a bijection, so the graph is a completion of the chart. -/
theorem false_of_chart_labels (g : ℕ → V) {E : List (ℕ × ℕ)}
    (hErange : ∀ e ∈ E, e.1 < 44 ∧ e.2 < 44) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 44) (hq : q < 44)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 44 [(p, 4), (q, 4)] (Completion.init 44 E cl p q)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 44 → j < 44 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card hp hq
    (by rw [hgp, hgq]; exact H.nadj) (fun i hi => ?_) H.no4 H.no8 H.diam href
  rw [Completion.degOf_two]
  split_ifs with hiq
  · rcases hiq with rfl | rfl
    · rw [hgp, H.dh]
    · rw [hgq, H.dk]
  · rw [not_or] at hiq
    exact H.cubic _ (fun e => hiq.1 (inj hi hp (e.trans hgp.symm)))
      (fun e => hiq.2 (inj hi hq (e.trans hgq.symm)))

end Hyp

end TwoDegreeFour44

end MathProofs.ErdosGyarfas.DiameterFour
