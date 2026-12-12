import MathProofs.ErdosGyarfas.DiameterFour.Deficit

/-!
# Paths at a root with small deficits (PR #140)

The gap proofs of `research/eg-diameter-four-hubs/` root the deficit count of `Deficit` at a
vertex `x` and use that some deficits vanish there. This file proves the path facts they use,
each from exactly the deficits it needs:

* `dist_ne_three`: with no edge inside layers `1, 2, 3` of `x`, a vertex of layer one is not at
  distance three from a vertex of layer three (a three-step walk from layer one to layer three
  takes one step inside a layer);
* `eq_of_dist_le_two`: with unique parents in layers `2, 3`, a vertex of layer three is within
  distance two of at most one vertex of layer one (its *grandparent*);
* `no_hexagon`: with no edge inside layers `1, 2` and unique parents in layers `2, 3`, no cycle of
  length six passes through `x`;
* `exists_cone_path` and `exists_cone_nbr`: a vertex `r` of layer four at distance three from a
  vertex `y` of layer one is reached from `y` by a path climbing the layers; and if `r` is at
  distance four from `y`, it has a neighbour in layer four at distance three from `y`;
* `eq_of_cone`: with unique parents in layers `2, 3` and no `C₈`, a vertex of layer four is at
  distance three from at most one vertex of layer one (its *cone*), and it has one
  (`exists_cone`);
* `exists_flat_nbr` and `eq_of_dist_three`: with no edge inside layers `1, 2`, a vertex of layer
  three at distance three from a vertex `c` of layer one has a neighbour in layer three within
  distance two of `c`; so if layer three has at most one inner edge, `c` is at distance three
  from at most one vertex of layer three;
* `exists_nbr_four_four`: if `x` is cubic, for `u` in layer three and `v` in layer four some
  neighbour of `x` is at distance four from both;
* `false_of_same_cone`: a cubic vertex of layer four has, besides its parent, exactly one
  neighbour in the cone of each other neighbour of `x`, hence none in its own cone.

It also provides the tactics `neq_at` and `nodup_by` used to check that explicit vertices are
distinct, and the facts about a cubic vertex used throughout: it has three distinct neighbours
and no others (`exists_three_nbrs`, `exists_other_nbrs`, `exists_third_nbr`), so it has no four
distinct neighbours (`false_of_four_nbrs`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

/-- Close a goal `u ≠ v` from a hypothesis, its symmetric form, an adjacency, or a difference of
`f u` and `f v` found by `omega` (typically `f = G.dist x`); or close a goal `True`. -/
macro "neq_at " f:term:max : tactic => `(tactic| first
  | assumption
  | exact Ne.symm (by assumption)
  | exact SimpleGraph.Adj.ne (by assumption)
  | exact (SimpleGraph.Adj.ne (by assumption)).symm
  | exact ne_of_apply_ne $f (by omega)
  | trivial)

/-- Close `l.Nodup` for an explicit list by splitting it into pairwise goals `u ≠ v` and running
the given tactic on each. -/
macro "nodup_by " t:tacticSeq : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, and_true, not_false_eq_true]
  and_intros
  all_goals $t))

variable {V : Type u} {G : SimpleGraph V}

/-- A vertex at distance two from `y` is reached from `y` in two steps. -/
theorem exists_two_path (hconn : G.Connected) {y v : V} (hv : G.dist y v = 2) :
    ∃ c, G.Adj y c ∧ G.Adj c v ∧ G.dist y c = 1 := by
  obtain ⟨c, hcv, hc⟩ := exists_parent hconn y (v := v) (by omega)
  exact ⟨c, SimpleGraph.dist_eq_one_iff_adj.mp (by omega), hcv, by omega⟩

/-- A vertex at distance three from `y` is reached from `y` in three steps. -/
theorem exists_three_path (hconn : G.Connected) {y v : V} (hv : G.dist y v = 3) :
    ∃ a b, G.Adj y a ∧ G.Adj a b ∧ G.Adj b v ∧ G.dist y a = 1 ∧ G.dist y b = 2 := by
  obtain ⟨b, hbv, hb⟩ := exists_parent hconn y (v := v) (by omega)
  obtain ⟨a, hya, hab, ha⟩ := exists_two_path hconn (y := y) (v := b) (by omega)
  exact ⟨a, b, hya, hab, hbv, ha, by omega⟩

/-- The triangle inequality for distances to a root, along an edge (both directions). -/
theorem dist_adj_le (hconn : G.Connected) (x : V) {u v : V} (huv : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 ∧ G.dist x u ≤ G.dist x v + 1 :=
  ⟨dist_le_dist_add_one_of_adj hconn x huv, dist_le_dist_add_one_of_adj hconn x huv.symm⟩

/-- Distances from a root differ by at most the distance between the two vertices. -/
theorem dist_le_dist_add (hconn : G.Connected) (x : V) (y v : V) :
    G.dist x v ≤ G.dist x y + G.dist y v :=
  hconn.dist_triangle

theorem dist_eq_zero_iff_eq (hconn : G.Connected) {x v : V} : G.dist x v = 0 ↔ v = x := by
  rw [(hconn x v).dist_eq_zero_iff]
  exact eq_comm

variable [Fintype V] [DecidableRel G.Adj]

/-- A cubic vertex has three distinct neighbours. -/
theorem exists_three_nbrs {v : V} (hv : G.degree v = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
      ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c := by
  classical
  rw [← card_neighborFinset_eq_degree, card_eq_three] at hv
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := hv
  have hm : ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c := fun w => by
    rw [← mem_neighborFinset, he]
    simp
  exact ⟨a, b, c, hab, hac, hbc, (hm a).mpr (Or.inl rfl), (hm b).mpr (Or.inr (Or.inl rfl)),
    (hm c).mpr (Or.inr (Or.inr rfl)), fun w hw => (hm w).mp hw⟩

/-- A cubic vertex has no four distinct neighbours. -/
theorem false_of_four_nbrs {v a b c d : V} (hv : G.degree v = 3) (ha : G.Adj v a)
    (hb : G.Adj v b) (hc : G.Adj v c) (hd : G.Adj v d) (hnd : [a, b, c, d].Nodup) : False := by
  classical
  have hsub : [a, b, c, d].toFinset ⊆ G.neighborFinset v := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, card_neighborFinset_eq_degree, hv] at this
  simp at this

/-- The two other neighbours of a neighbour `y` of a cubic vertex. -/
theorem exists_other_nbrs {v y : V} (hv : G.degree v = 3) (hy : G.Adj v y) :
    ∃ a b, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ G.Adj v a ∧ G.Adj v b ∧
      ∀ w, G.Adj v w → w = y ∨ w = a ∨ w = b := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, hall⟩ := exists_three_nbrs hv
  rcases hall y hy with rfl | rfl | rfl
  · exact ⟨b, c, hbc, Ne.symm hab, Ne.symm hac, hb, hc, hall⟩
  · refine ⟨a, c, hac, hab, Ne.symm hbc, ha, hc, fun w hw => ?_⟩
    rcases hall w hw with e | e | e <;> simp only [e, true_or, or_true]
  · refine ⟨a, b, hab, hac, hbc, ha, hb, fun w hw => ?_⟩
    rcases hall w hw with e | e | e <;> simp only [e, true_or, or_true]

/-- The third neighbour of a cubic vertex with two given neighbours `y ≠ z`. -/
theorem exists_third_nbr {v y z : V} (hv : G.degree v = 3) (hy : G.Adj v y) (hz : G.Adj v z)
    (hyz : y ≠ z) :
    ∃ w, G.Adj v w ∧ w ≠ y ∧ w ≠ z ∧ ∀ u, G.Adj v u → u = y ∨ u = z ∨ u = w := by
  obtain ⟨a, b, hab, hay, hby, ha, hb, hall⟩ := exists_other_nbrs hv hy
  rcases hall z hz with rfl | rfl | rfl
  · exact absurd rfl hyz
  · refine ⟨b, hb, hby, Ne.symm hab, fun u hu => ?_⟩
    rcases hall u hu with e | e | e <;> simp only [e, true_or, or_true]
  · refine ⟨a, ha, hay, hab, fun u hu => ?_⟩
    rcases hall u hu with e | e | e <;> simp only [e, true_or, or_true]

section Rooted

variable (hconn : G.Connected) {x : V}
include hconn

/-- **No three-step climb by two layers.** With no edge inside layers `1, 2, 3` of `x`, a vertex
of layer one is not at distance three from a vertex of layer three. -/
theorem dist_ne_three (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (h3 : horiz G x 3 = 0)
    {y v : V} (hy : G.dist x y = 1) (hv : G.dist x v = 3) : G.dist y v ≠ 3 := by
  intro hyv
  obtain ⟨a, b, hya, hab, hbv, -, -⟩ := exists_three_path hconn hyv
  have e1 := dist_adj_le hconn x hya
  have e2 := dist_adj_le hconn x hab
  have e3 := dist_adj_le hconn x hbv
  rcases (show G.dist x b = 2 ∨ G.dist x b = 3 by omega) with hb | hb
  · rcases (show G.dist x a = 1 ∨ G.dist x a = 2 by omega) with ha | ha
    · exact not_adj_of_horiz_eq_zero h1 hy ha hya
    · exact not_adj_of_horiz_eq_zero h2 ha hb hab
  · exact not_adj_of_horiz_eq_zero h3 hb hv hbv

omit [Fintype V] [DecidableRel G.Adj] in
/-- A vertex of layer one within distance two of a vertex `v` of layer three is joined to it
through a vertex of layer two. -/
theorem exists_grand_path {y v : V} (hy : G.dist x y = 1) (hv : G.dist x v = 3)
    (hyv : G.dist y v ≤ 2) : ∃ c, G.Adj y c ∧ G.Adj c v ∧ G.dist x c = 2 := by
  have ht := dist_le_dist_add hconn x y v
  obtain ⟨c, hyc, hcv, -⟩ := exists_two_path hconn (y := y) (v := v) (by omega)
  have e1 := dist_adj_le hconn x hyc
  have e2 := dist_adj_le hconn x hcv
  exact ⟨c, hyc, hcv, by omega⟩

/-- **Unique grandparent.** With unique parents in layers `2, 3` of `x`, a vertex of layer three
is within distance two of at most one vertex of layer one. -/
theorem eq_of_dist_le_two (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) {y y' v : V}
    (hy : G.dist x y = 1) (hy' : G.dist x y' = 1) (hv : G.dist x v = 3)
    (h : G.dist y v ≤ 2) (h' : G.dist y' v ≤ 2) : y = y' := by
  obtain ⟨c, hyc, hcv, hc⟩ := exists_grand_path hconn hy hv h
  obtain ⟨c', hyc', hcv', hc'⟩ := exists_grand_path hconn hy' hv h'
  have hcc : c = c' := eq_of_surplus_eq_zero rfl b3 hv hc hc' hcv hcv'
  subst hcc
  exact eq_of_surplus_eq_zero rfl b2 hc hy hy' hyc hyc'

/-- **No hexagon through the root.** With no edge inside layers `1, 2` and unique parents in
layers `2, 3` of `x`, no cycle of length six passes through `x`. -/
theorem no_hexagon (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (b2 : surplus G x 2 = 0)
    (b3 : surplus G x 3 = 0) {v₁ v₂ v₃ v₄ v₅ : V} (a01 : G.Adj x v₁) (a12 : G.Adj v₁ v₂)
    (a23 : G.Adj v₂ v₃) (a34 : G.Adj v₃ v₄) (a45 : G.Adj v₄ v₅) (a50 : G.Adj v₅ x)
    (hnd : [x, v₁, v₂, v₃, v₄, v₅].Nodup) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or] at hnd
  obtain ⟨⟨-, n02, -, n04, -⟩, ⟨-, n13, -, -⟩, ⟨-, n24, -⟩, -, -⟩ := hnd
  have d1 : G.dist x v₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr a01
  have d5 : G.dist x v₅ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr a50.symm
  have hz := fun v => dist_eq_zero_iff_eq hconn (x := x) (v := v)
  have e2 := dist_adj_le hconn x a12
  have e3 := dist_adj_le hconn x a23
  have e4 := dist_adj_le hconn x a34
  have e5 := dist_adj_le hconn x a45
  have d2 : G.dist x v₂ = 2 := by
    rcases (show G.dist x v₂ = 0 ∨ G.dist x v₂ = 1 ∨ G.dist x v₂ = 2 by omega) with e | e | e
    · exact absurd ((hz v₂).mp e).symm n02
    · exact absurd a12 (not_adj_of_horiz_eq_zero h1 d1 e)
    · exact e
  have d4 : G.dist x v₄ = 2 := by
    rcases (show G.dist x v₄ = 0 ∨ G.dist x v₄ = 1 ∨ G.dist x v₄ = 2 by omega) with e | e | e
    · exact absurd ((hz v₄).mp e).symm n04
    · exact absurd a45 (not_adj_of_horiz_eq_zero h1 e d5)
    · exact e
  rcases (show G.dist x v₃ = 1 ∨ G.dist x v₃ = 2 ∨ G.dist x v₃ = 3 by omega) with e | e | e
  · exact n13 (eq_of_surplus_eq_zero rfl b2 d2 d1 e a12 a23.symm)
  · exact not_adj_of_horiz_eq_zero h2 d2 e a23
  · exact n24 (eq_of_surplus_eq_zero rfl b3 e d2 d4 a23 a34.symm)

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Cone path.** A vertex `r` of layer four at distance three from a vertex `y` of layer one is
reached from `y` by a path climbing the layers `1, 2, 3, 4`. -/
theorem exists_cone_path {y r : V} (hy : G.dist x y = 1) (hr : G.dist x r = 4)
    (hyr : G.dist y r = 3) :
    ∃ a b, G.Adj y a ∧ G.Adj a b ∧ G.Adj b r ∧ G.dist x a = 2 ∧ G.dist x b = 3 := by
  obtain ⟨a, b, hya, hab, hbr, -, -⟩ := exists_three_path hconn hyr
  have e1 := dist_adj_le hconn x hya
  have e2 := dist_adj_le hconn x hab
  have e3 := dist_adj_le hconn x hbr
  exact ⟨a, b, hya, hab, hbr, by omega, by omega⟩

/-- **Cone neighbour.** If every vertex is within distance four of `x` and there is no edge
inside layers `1, 2, 3` of `x`, a vertex `r` of layer four at distance four from a vertex `y` of
layer one has a neighbour in layer four at distance three from `y`. -/
theorem exists_cone_nbr (hrad : ∀ v, G.dist x v ≤ 4) (h1 : horiz G x 1 = 0)
    (h2 : horiz G x 2 = 0) (h3 : horiz G x 3 = 0) {y r : V} (hy : G.dist x y = 1)
    (hr : G.dist x r = 4) (hyr : G.dist y r = 4) :
    ∃ a, G.Adj a r ∧ G.dist y a = 3 ∧ G.dist x a = 4 := by
  obtain ⟨a, har, ha⟩ := exists_parent hconn y (v := r) (by omega)
  have e := dist_adj_le hconn x har
  have := hrad a
  refine ⟨a, har, by omega, ?_⟩
  rcases (show G.dist x a = 3 ∨ G.dist x a = 4 by omega) with e3 | e4
  · exact absurd (by omega) (dist_ne_three hconn h1 h2 h3 hy e3)
  · exact e4

/-- **Unique cone.** With unique parents in layers `2, 3` of `x` and no `C₈`, a vertex of layer
four is at distance three from at most one vertex of layer one. -/
theorem eq_of_cone (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    (no8 : ¬HasCycleOfLength G 8) {y z r : V} (hy : G.dist x y = 1) (hz : G.dist x z = 1)
    (hr : G.dist x r = 4) (hyr : G.dist y r = 3) (hzr : G.dist z r = 3) : y = z := by
  obtain ⟨a, b, hya, hab, hbr, ha, hb⟩ := exists_cone_path hconn hy hr hyr
  obtain ⟨c, d, hzc, hcd, hdr, hc, hd⟩ := exists_cone_path hconn hz hr hzr
  by_contra hyz
  have hac : a ≠ c := by
    rintro rfl
    exact hyz (eq_of_surplus_eq_zero rfl b2 ha hy hz hya hzc)
  have hbd : b ≠ d := by
    rintro rfl
    exact hac (eq_of_surplus_eq_zero rfl b3 hb ha hc hab hcd)
  have hx : G.dist x x = 0 := SimpleGraph.dist_self
  have hxy : G.Adj x y := SimpleGraph.dist_eq_one_iff_adj.mp hy
  have hxz : G.Adj x z := SimpleGraph.dist_eq_one_iff_adj.mp hz
  exact no8 (hasCycleOfLength_eight hxy hya hab hbr hdr.symm hcd.symm hzc.symm hxz.symm
    (by nodup_by neq_at (G.dist x)))

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Cone.** A vertex `r` of layer four is at distance three from some neighbour of `x`. -/
theorem exists_cone {r : V} (hr : G.dist x r = 4) : ∃ y, G.Adj x y ∧ G.dist y r = 3 := by
  obtain ⟨c, hcr, ec⟩ := exists_parent hconn x (v := r) (by omega)
  obtain ⟨b, hbc, eb⟩ := exists_parent hconn x (v := c) (by omega)
  obtain ⟨a, hab, ea⟩ := exists_parent hconn x (v := b) (by omega)
  have t1 := dist_le_dist_add hconn a b r
  have t2 := dist_le_dist_add hconn b c r
  have t3 := dist_le_dist_add hconn x a r
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at t1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hbc, SimpleGraph.dist_eq_one_iff_adj.mpr hcr] at t2
  exact ⟨a, SimpleGraph.dist_eq_one_iff_adj.mp (by omega), by omega⟩

/-- **The flat step.** With no edge inside layers `1, 2` of `x`, a vertex `v` of layer three at
distance three from a vertex `c` of layer one has a neighbour in layer three within distance two
of `c`: a three-step walk from layer one to layer three takes its step inside a layer last. -/
theorem exists_flat_nbr (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) {c v : V}
    (hc : G.dist x c = 1) (hv : G.dist x v = 3) (hcv : G.dist c v = 3) :
    ∃ u, G.Adj u v ∧ G.dist x u = 3 ∧ G.dist c u ≤ 2 := by
  obtain ⟨a, b, hca, hab, hbv, -, hcb⟩ := exists_three_path hconn hcv
  have e1 := dist_adj_le hconn x hca
  have e2 := dist_adj_le hconn x hab
  have e3 := dist_adj_le hconn x hbv
  have ha : G.dist x a = 2 := by
    rcases (show G.dist x a = 0 ∨ G.dist x a = 1 ∨ G.dist x a = 2 by omega) with e | e | e
    · omega
    · exact absurd hca (not_adj_of_horiz_eq_zero h1 hc e)
    · exact e
  refine ⟨b, hbv, ?_, by omega⟩
  rcases (show G.dist x b = 2 ∨ G.dist x b = 3 by omega) with e | e
  · exact absurd hab (not_adj_of_horiz_eq_zero h2 ha e)
  · exact e

/-- **One vertex of layer three at distance three.** With no edge inside layers `1, 2` and at
most one edge inside layer three of `x`, a vertex of layer one is at distance three from at most
one vertex of layer three. -/
theorem eq_of_dist_three (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0)
    (h3 : horiz G x 3 ≤ 2) {c u v : V} (hc : G.dist x c = 1) (hu : G.dist x u = 3)
    (hv : G.dist x v = 3) (hcu : G.dist c u = 3) (hcv : G.dist c v = 3) : u = v := by
  obtain ⟨a, hau, ha, hca⟩ := exists_flat_nbr hconn h1 h2 hc hu hcu
  obtain ⟨b, hbv, hb, hcb⟩ := exists_flat_nbr hconn h1 h2 hc hv hcv
  rcases eq_or_eq_of_horiz_le_two h3 ha hu hb hv hau hbv with rfl | rfl
  · rcases eq_or_eq_of_horiz_le_two h3 ha hu hv hb hau hbv.symm with rfl | rfl
    · omega
    · rfl
  · omega

/-- **A neighbour seeing two vertices at distance four.** If `x` is cubic, all distances are at
most four, there is no edge inside layers `1, 2, 3` of `x`, parents in layers `2, 3` are unique
and there is no `C₈`, then for `u` in layer three and `v` in layer four some neighbour of `x` is
at distance four from both: at most one neighbour is within distance two of `u`
(`eq_of_dist_le_two`) and at most one is at distance three from `v` (`eq_of_cone`). -/
theorem exists_nbr_four_four (hd : ∀ a b : V, G.dist a b ≤ 4) (hx : G.degree x = 3)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (h3 : horiz G x 3 = 0)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) (no8 : ¬HasCycleOfLength G 8) {u v : V}
    (hu : G.dist x u = 3) (hv : G.dist x v = 4) :
    ∃ w, G.Adj x w ∧ G.dist w u = 4 ∧ G.dist w v = 4 := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, -⟩ := exists_three_nbrs hx
  have d : ∀ {y}, G.Adj x y → G.dist x y = 1 := fun hy => SimpleGraph.dist_eq_one_iff_adj.mpr hy
  have uu : ∀ {y y'}, G.Adj x y → G.Adj x y' → G.dist y u ≤ 2 → G.dist y' u ≤ 2 → y = y' :=
    fun hy hy' e e' => eq_of_dist_le_two hconn b2 b3 (d hy) (d hy') hu e e'
  have uv : ∀ {y y'}, G.Adj x y → G.Adj x y' → G.dist y v = 3 → G.dist y' v = 3 → y = y' :=
    fun hy hy' e e' => eq_of_cone hconn b2 b3 no8 (d hy) (d hy') hv e e'
  by_contra hno
  have bad : ∀ {y}, G.Adj x y → G.dist y u ≤ 2 ∨ G.dist y v = 3 := fun {y} hy => by
    by_contra hg
    rw [not_or] at hg
    have t1 := dist_le_dist_add hconn x y u
    have t2 := dist_le_dist_add hconn x y v
    have n3 := dist_ne_three hconn h1 h2 h3 (d hy) hu
    have := hd y u
    have := hd y v
    rw [d hy] at t1 t2
    exact hno ⟨y, hy, by omega, by omega⟩
  rcases bad ha with ea | ea <;> rcases bad hb with eb | eb <;> rcases bad hc with ec | ec
  · exact hab (uu ha hb ea eb)
  · exact hab (uu ha hb ea eb)
  · exact hac (uu ha hc ea ec)
  · exact hbc (uv hb hc eb ec)
  · exact hbc (uu hb hc eb ec)
  · exact hac (uv ha hc ea ec)
  · exact hab (uv ha hb ea eb)
  · exact hab (uv ha hb ea eb)

/-- **A rim vertex has one neighbour per other cone.** Suppose `x` is cubic, all distances are at
most four, there is no edge inside layers `1, 2, 3`, parents in layers `2, 3` are unique and
there is no `C₈`. A cubic vertex `r` of layer four in the cone of `y` (at distance
three from the neighbour `y` of `x`) has a parent, and a neighbour in layer four in the cone of
each other neighbour of `x` (`exists_cone_nbr`, distinct by `eq_of_cone`); so it has no further
neighbour `w` in layer four in the cone of `y`. -/
theorem false_of_same_cone (hd : ∀ a b : V, G.dist a b ≤ 4) (hx : G.degree x = 3)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (h3 : horiz G x 3 = 0)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) (no8 : ¬HasCycleOfLength G 8)
    {y r w : V} (hy : G.Adj x y) (hr : G.dist x r = 4) (hrc : G.degree r = 3)
    (hyr : G.dist y r = 3) (hw : G.dist x w = 4) (hyw : G.dist y w = 3) (hrw : G.Adj r w) :
    False := by
  obtain ⟨y', y'', hne, hy', hy'', ha', ha'', -⟩ := exists_other_nbrs hx hy
  have d : ∀ {z}, G.Adj x z → G.dist x z = 1 := fun hz => SimpleGraph.dist_eq_one_iff_adj.mpr hz
  have far : ∀ {z}, G.Adj x z → z ≠ y → G.dist z r = 4 := fun {z} hz hzy => by
    have t := dist_le_dist_add hconn x z r
    have := hd z r
    rw [d hz] at t
    have : G.dist z r ≠ 3 := fun e => hzy (eq_of_cone hconn b2 b3 no8 (d hz) (d hy) hr e hyr)
    omega
  obtain ⟨a', ha'r, hya', hxa'⟩ :=
    exists_cone_nbr hconn (hd x) h1 h2 h3 (d ha') hr (far ha' hy')
  obtain ⟨a'', ha''r, hya'', hxa''⟩ :=
    exists_cone_nbr hconn (hd x) h1 h2 h3 (d ha'') hr (far ha'' hy'')
  obtain ⟨p, hpr, ep⟩ := exists_parent hconn x (v := r) (by omega)
  have n1 : a' ≠ a'' := fun e =>
    hne (eq_of_cone hconn b2 b3 no8 (d ha') (d ha'') hxa' hya' (e ▸ hya''))
  have n2 : a' ≠ w := fun e =>
    hy' (eq_of_cone hconn b2 b3 no8 (d ha') (d hy) hw (e ▸ hya') hyw)
  have n3 : a'' ≠ w := fun e =>
    hy'' (eq_of_cone hconn b2 b3 no8 (d ha'') (d hy) hw (e ▸ hya'') hyw)
  exact false_of_four_nbrs hrc hpr.symm hrw ha'r.symm ha''r.symm
    (by nodup_by neq_at (G.dist x))

end Rooted

end MathProofs.ErdosGyarfas.DiameterFour
