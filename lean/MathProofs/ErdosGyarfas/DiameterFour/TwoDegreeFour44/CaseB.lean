import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseA
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.All
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.All
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.All
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.All

/-!
# Two degree-four hubs at order 44: case (b) (PR #140, `two-degree-four/N42-N44-PROOF.md`)

Case (b) of the order-44 argument, and the theorem (`Hyp.false_of_44`). Call a vertex far if it
is at distance at least three from both hubs. Some far vertex `x` has two far neighbours `y ≠ z`
(`Hyp.exists_far_two_nbrs`, a count of the edges leaving the far vertices), and every far vertex
sees a hub at distance three (`Hyp.sees_hub`, by case (a)). So `x` sees one hub at distance three
and the other at distance four, or both at distance three.

* **One hub** (`Hyp.false_of_b1`): the deficits at `x` are `horiz₃ + b₄ = 3`
  (`Hyp.deficits_of_one`). One of `y, z` sees the hub `h` at distance three and the other sees
  `k`; the edge by which the first sees `h` is the only edge inside layer three, and the vertex of
  layer four with two parents lies below the third neighbour of `x`. The graph is labelled by
  chart B1h or B1s (`Hyp.false_of_b1_core`).
* **Both hubs** (`Hyp.false_of_b2`): `horiz₃ + b₄ ≤ 4` (`Hyp.deficits_of_both`); `y` and `z` see
  different hubs, through two disjoint edges inside layer three, which are all of them. Both hubs
  lie below the third neighbour of `x`, as siblings or not: chart B2s or B2c
  (`Hyp.false_of_b2_core`).

The labellings in `false_of_b1_core` and `false_of_b2_core` are long but uniform: each names the
vertices near `x` by the chart's labels, checks the chart's edges and the closed neighbourhoods,
and passes to `Hyp.false_of_chart_labels`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TwoDegreeFour44

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Two far neighbours.** Call a vertex far if it is at distance at least three from both
hubs. Some far vertex has two far neighbours. Each hub has at most eight vertices at distance
two (its neighbours are cubic, as the hubs are not adjacent), each with at most two far
neighbours (it has a neighbour nearer the hub, and a hub has no far neighbour); so at most `32`
edges join a far vertex to a vertex at distance two from a hub, which is where the other
neighbours of far vertices lie. There are at least `44 - 2 · 13 = 18` far vertices, and if each
had at most one far neighbour there would be at least `36` such edges. -/
theorem exists_far_two_nbrs : ∃ x y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧
    3 ≤ G.dist h x ∧ 3 ≤ G.dist k x ∧ 3 ≤ G.dist h y ∧ 3 ≤ G.dist k y ∧
    3 ≤ G.dist h z ∧ 3 ≤ G.dist k z := by
  classical
  have hc := H.conn
  let W : Finset V := univ.filter fun w => 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w
  let S : Finset V := layer G h 2 ∪ layer G k 2
  have mW : ∀ {w}, w ∈ W ↔ 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w := fun {w} => by simp [W]
  -- the hubs have cubic neighbours, so at most eight vertices at distance two
  have hub : ∀ {v}, v = h ∨ v = k → G.degree v = 4 ∧ ∀ w, G.Adj v w → G.degree w = 3 := by
    rintro v (rfl | rfl)
    · exact ⟨H.dh, fun w hw => H.cubic w hw.ne.symm fun e => H.nadj (e ▸ hw)⟩
    · exact ⟨H.dk, fun w hw => H.cubic w (fun e => H.nadj (e ▸ hw).symm) hw.ne.symm⟩
  have sph : ∀ {v}, v = h ∨ v = k → #(layer G v 2) ≤ 8 := by
    intro v hv
    obtain ⟨dv, nb⟩ := hub hv
    have h2 := card_layer_succ_le hc v (i := 1) le_rfl
    rw [layer_one] at h2
    have e : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) = ∑ _u ∈ G.neighborFinset v, 2 :=
      sum_congr rfl fun u hu => by
        rw [mem_neighborFinset] at hu
        rw [nb u hu]
    rw [e, sum_const, card_neighborFinset_eq_degree, dv, smul_eq_mul] at h2
    exact h2
  have bl : ∀ {v}, v = h ∨ v = k → #(ball G v 2) ≤ 13 := by
    intro v hv
    have hb := card_le_card (ball_two_subset (G := G) v)
    have u1 := card_union_le (layer G v 0 ∪ layer G v 1) (layer G v 2)
    have u2 := card_union_le (layer G v 0) (layer G v 1)
    have l0 : #(layer G v 0) = 1 := by rw [layer_zero hc, card_singleton]
    have l1 : #(layer G v 1) = 4 := by
      rw [layer_one, card_neighborFinset_eq_degree, (hub hv).1]
    have := sph hv
    omega
  -- at least eighteen far vertices
  have hW : 18 ≤ #W := by
    have hsub : (univ : Finset V) ⊆ W ∪ (ball G h 2 ∪ ball G k 2) := by
      intro w _
      rw [mem_union, mem_union, mem_ball, mem_ball, mW]
      omega
    have c := card_le_card hsub
    rw [card_univ, H.card] at c
    have := card_union_le W (ball G h 2 ∪ ball G k 2)
    have := card_union_le (ball G h 2) (ball G k 2)
    have := bl (v := h) (Or.inl rfl)
    have := bl (v := k) (Or.inr rfl)
    omega
  -- a vertex at distance two from a hub has at most two far neighbours
  have out : ∀ s ∈ S, #(W.filter (G.Adj s)) ≤ 2 := by
    intro s hs
    by_cases hsh : s = h ∨ s = k
    · have e : W.filter (G.Adj s) = ∅ := by
        refine filter_eq_empty_iff.mpr fun w hw hsw => ?_
        rw [mW] at hw
        have := SimpleGraph.dist_eq_one_iff_adj.mpr hsw
        rcases hsh with rfl | rfl <;> omega
      rw [e, card_empty]
      omega
    · rw [not_or] at hsh
      obtain ⟨v, hv, hvs⟩ : ∃ v, (v = h ∨ v = k) ∧ G.dist v s = 2 := by
        rcases mem_union.mp hs with hs | hs
        · exact ⟨h, Or.inl rfl, mem_layer.mp hs⟩
        · exact ⟨k, Or.inr rfl, mem_layer.mp hs⟩
      obtain ⟨p, hps, hp⟩ := exists_parent hc v (v := s) (by omega)
      have hsub : W.filter (G.Adj s) ⊆ (G.neighborFinset s).erase p := by
        intro w hw
        rw [mem_filter, mW] at hw
        obtain ⟨⟨w1, w2⟩, hsw⟩ := hw
        rw [mem_erase, mem_neighborFinset]
        refine ⟨?_, hsw⟩
        rintro rfl
        rcases hv with rfl | rfl <;> omega
      have c := card_le_card hsub
      rw [card_erase_of_mem (by rw [mem_neighborFinset]; exact hps.symm),
        card_neighborFinset_eq_degree, H.cubic s hsh.1 hsh.2] at c
      exact c
  by_contra hno
  -- otherwise every far vertex has two neighbours at distance two from a hub
  have inn : ∀ w ∈ W, 2 ≤ #(S.filter (G.Adj w)) := by
    intro w hw
    rw [mW] at hw
    have hwd : G.degree w = 3 :=
      H.cubic w (by rintro rfl; simp at hw) (by rintro rfl; simp at hw)
    have one : #(W.filter (G.Adj w)) ≤ 1 := by
      by_contra h2
      obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by omega : 1 < #(W.filter (G.Adj w)))
      rw [mem_filter, mW] at hy hz
      exact hno ⟨w, y, z, hyz, hy.2, hz.2, hw.1, hw.2, hy.1.1, hy.1.2, hz.1.1, hz.1.2⟩
    have hsub : G.neighborFinset w ⊆ W.filter (G.Adj w) ∪ S.filter (G.Adj w) := by
      intro v hv
      rw [mem_neighborFinset] at hv
      have t1 := dist_adj_le hc h hv
      have t2 := dist_adj_le hc k hv
      by_cases hf : 3 ≤ G.dist h v ∧ 3 ≤ G.dist k v
      · exact mem_union_left _ (mem_filter.mpr ⟨mW.mpr hf, hv⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨?_, hv⟩)
        rw [mem_union, mem_layer, mem_layer]
        omega
    have c := card_le_card hsub
    rw [card_neighborFinset_eq_degree, hwd] at c
    have := card_union_le (W.filter (G.Adj w)) (S.filter (G.Adj w))
    omega
  have e := sum_card_filter_adj_comm (G := G) W S
  have lo : #W * 2 ≤ ∑ w ∈ W, #(S.filter (G.Adj w)) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum inn
  have up : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ #S * 2 := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum out
  have hS : #S ≤ #(layer G h 2) + #(layer G k 2) := card_union_le _ _
  have := sph (v := h) (Or.inl rfl)
  have := sph (v := k) (Or.inr rfl)
  omega

/-- **Case (b).** By case (a) (`false_of_t0`), every vertex at distance at least three from both
hubs sees a hub at distance three. -/
theorem sees_hub {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    G.dist w h = 3 ∨ G.dist w k = 3 := by
  rw [SimpleGraph.dist_comm] at hw hw'
  by_contra hno
  rw [not_or] at hno
  have := H.diam.2 w h
  have := H.diam.2 w k
  exact H.false_of_t0 (x := w) (by omega) (by omega)

/-- **One hub at distance three.** At a vertex `x` with `h` at distance three and `k` at
distance four, `t(x) = 1`: there is no edge inside layers one and two, parents in layers two and
three are unique, and `horiz₃ + b₄ = 3`. -/
theorem deficits_of_one {x : V} (hxh : G.dist x h = 3) (hxk : G.dist x k = 4) :
    horiz G x 1 = 0 ∧ horiz G x 2 = 0 ∧ surplus G x 2 = 0 ∧ surplus G x 3 = 0 ∧
      horiz G x 3 + surplus G x 4 = 3 := by
  have hw1 : 3 ≤ G.dist h x := by rw [SimpleGraph.dist_comm]; omega
  have hw2 : 3 ≤ G.dist k x := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity hw1 hw2
  have t1 := H.one_le_excess hxh
  have t2 := H.symm.excess_le_one (w := x) (by omega)
  have n1 := horiz_ne_one (G := G) x 1
  have n2 := horiz_ne_one (G := G) x 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Both hubs at distance three.** At a vertex `x` with both hubs at distance three and a
neighbour `y` at distance at least three from both hubs, there is no edge inside layers one and
two, parents in layers two and three are unique, and `horiz₃ + b₄ ≤ 4`. A second parent in layer
three would use up the deficit, leaving no edge inside layer three; then `y` would see no hub at
distance three (`dist_ne_three`), against `sees_hub`. -/
theorem deficits_of_both {x y : V} (hxh : G.dist x h = 3) (hxk : G.dist x k = 3)
    (hxy : G.Adj x y) (hy1 : 3 ≤ G.dist h y) (hy2 : 3 ≤ G.dist k y) :
    horiz G x 1 = 0 ∧ horiz G x 2 = 0 ∧ surplus G x 2 = 0 ∧ surplus G x 3 = 0 ∧
      horiz G x 3 + surplus G x 4 ≤ 4 := by
  have hw1 : 3 ≤ G.dist h x := by rw [SimpleGraph.dist_comm]; omega
  have hw2 : 3 ≤ G.dist k x := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity hw1 hw2
  have t := H.excess_le x
  have n1 := horiz_ne_one (G := G) x 1
  have n2 := horiz_ne_one (G := G) x 2
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by
    by_contra hb
    have h3 : horiz G x 3 = 0 := by omega
    have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
    rcases H.sees_hub hy1 hy2 with e | e
    · exact dist_ne_three H.conn h1 h2 h3 dy hxh e
    · exact dist_ne_three H.conn h1 h2 h3 dy hxk e
  exact ⟨h1, h2, by omega, b3, by omega⟩

/-- **Case (b1): one hub at distance three.** Let `x` see `h` at distance three and `k` at
distance four, with neighbours `y ≠ z` at distance at least three from both hubs, `y` seeing `k`
and `z` seeing `h` at distance three. Then `t(x) = 1` (`deficits_of_one`); `z` sees `h` through an
edge `u h` inside layer three with `u` below `z` (`exists_flat_nbr`), the only such edge as
`horiz₃` is even, and one vertex `r` of layer four has two parents. These lie below one neighbour
of `x` (`fold`), which then sees both hubs at distance three: not `y`, which does not see `h`
(`false_of_common_flat`), and not `z`, which does not see `k` (`eq_of_cone`); so the third
neighbour `c`, below which `h` lies. The two parents of `r` are below different children of `c`
(else a `C₄`), the one below the parent of `h` being `h` or its sibling: the graph is labelled by
chart B1h or B1s with `k` on the rim below `y`, a row of `ChartB1h.refuted` or
`ChartB1s.refuted`. -/
theorem false_of_b1_core {x y z : V} (hxh : G.dist x h = 3) (hxk : G.dist x k = 4)
    (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z) (hy1 : 3 ≤ G.dist h y)
    (hy2 : 3 ≤ G.dist k y) (hz1 : 3 ≤ G.dist h z) (hz2 : 3 ≤ G.dist k z)
    (hyk : G.dist y k = 3) (hzh : G.dist z h = 3) : False := by
  have hc := H.conn
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  obtain ⟨h1, h2, b2, b3, e34⟩ := H.deficits_of_one hxh hxk
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun hv =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  have cub3 : ∀ {v}, G.dist x v = 3 → v ≠ h → G.degree v = 3 := fun hv hvh =>
    H.cubic _ hvh (by rintro rfl; omega)
  -- the edge `u h` inside layer three, with `u` below `z`, is the only one
  obtain ⟨u, huh, du, hzu⟩ := exists_flat_nbr hc h1 h2 dz hxh hzh
  have h3 : horiz G x 3 = 2 := by
    have := two_le_horiz du hxh huh
    obtain ⟨m, hm⟩ := even_horiz (G := G) x 3
    omega
  have hor : ∀ {c d}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d → c = u ∨ c = h :=
    fun hc' hd hcd => eq_or_eq_of_horiz_le_two (by omega) du hxh hc' hd huh hcd
  have hor' : ∀ {p w}, G.dist x p = 3 → G.Adj p w → p ≠ u → p ≠ h → G.dist x w ≠ 3 :=
    fun hp hpw hpu hph e => (hor hp e hpw).elim hpu hph
  -- `y` does not see `h` at distance three
  have yh : G.dist y h ≠ 3 := fun e => by
    obtain ⟨u', hu'h, du', hyu'⟩ := exists_flat_nbr hc h1 h2 dy hxh e
    exact false_of_common_flat hc b2 b3 H.no8 dy dz hyz du' du hxh hyu' hzu hu'h huh
  -- the vertex `r` of layer four with two parents, below the third neighbour `c` of `x`
  obtain ⟨r, dr, nr⟩ := exists_two_le_nbrAt (rfl : 4 = 3 + 1) (by omega : 1 ≤ surplus G x 4)
  obtain ⟨p₁, p₂, hp12, d₁, d₂, a₁, a₂⟩ := exists_two_nbrAt nr
  obtain ⟨w, hxw, hwr, e₁, e₂⟩ := fold hc b2 H.no8 dr d₁ d₂ hp12 a₁.symm a₂.symm
  have sw : 1 ≤ surplus G w 3 := by
    have := two_le_nbrAt e₁ e₂ a₁ a₂ hp12
    have := sub_one_le_surplus (rfl : 3 = 2 + 1) hwr
    omega
  obtain ⟨c, hxc, hcy, hcz, cl0⟩ := exists_third_nbr (cub2 (by omega)) hxy hxz hyz
  have dc : G.dist x c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxc
  have hcw : c = w := by
    rcases cl0 w hxw with e | e | e
    · rw [e] at sw
      have := H.identity hy1 hy2
      exact absurd (H.both_of_excess (by omega)).1 yh
    · rw [e] at sw
      have := H.identity hz1 hz2
      exact absurd (eq_of_cone hc b2 b3 H.no8 dy dz hxk hyk (H.both_of_excess (by omega)).2) hyz
    · exact e.symm
  subst hcw
  -- `h` is below `c`
  obtain ⟨c8, hc8h, ec8⟩ := exists_parent hc x (by omega : 0 < G.dist x h)
  have dc8 : G.dist x c8 = 2 := by omega
  have hcc8 : G.Adj c c8 := by
    obtain ⟨a, hac8, ea⟩ := exists_parent hc x (by omega : 0 < G.dist x c8)
    rcases cl0 a (SimpleGraph.dist_eq_one_iff_adj.mp (by omega)) with e | e | e
    · rw [e] at hac8
      have := dist_le_two_of_adj hc hac8 hc8h
      rw [SimpleGraph.dist_comm] at this
      omega
    · rw [e] at hac8
      have := dist_le_two_of_adj hc hac8 hc8h
      rw [SimpleGraph.dist_comm] at this
      omega
    · rw [e] at hac8
      exact hac8
  -- layers one and two
  obtain ⟨y4, y5, -, hy4x, hy5x, hy4, hy5, cl1⟩ := exists_other_nbrs (cub2 (by omega)) hxy.symm
  have dy4 : G.dist x y4 = 2 := dist_two_of_adj hc h1 dy hy4 hy4x
  have dy5 : G.dist x y5 = 2 := dist_two_of_adj hc h1 dy hy5 hy5x
  obtain ⟨z6, hz6, hz6u, dz6⟩ := exists_grand_path hc dz du hzu
  obtain ⟨z7, hz7, hz7x, hz7z6, cl2⟩ :=
    exists_third_nbr (cub2 (by omega)) hxz.symm hz6 (ne_of_apply_ne (G.dist x) (by omega))
  have dz7 : G.dist x z7 = 2 := dist_two_of_adj hc h1 dz hz7 hz7x
  obtain ⟨c9, hc9, hc9x, hc9c8, cl3⟩ :=
    exists_third_nbr (cub2 (by omega)) hxc.symm hcc8 (ne_of_apply_ne (G.dist x) (by omega))
  have dc9 : G.dist x c9 = 2 := dist_two_of_adj hc h1 dc hc9 hc9x
  have n_y4_z6 : y4 ≠ z6 := ne_of_parent_ne rfl b2 dy4 dy dz hy4 hz6 hyz
  have n_y5_z6 : y5 ≠ z6 := ne_of_parent_ne rfl b2 dy5 dy dz hy5 hz6 hyz
  have n_y4_c8 : y4 ≠ c8 := ne_of_parent_ne rfl b2 dy4 dy dc hy4 hcc8 hcy.symm
  have n_y5_c8 : y5 ≠ c8 := ne_of_parent_ne rfl b2 dy5 dy dc hy5 hcc8 hcy.symm
  have n_z6_c8 : z6 ≠ c8 := ne_of_parent_ne rfl b2 dz6 dz dc hz6 hcc8 hcz.symm
  have n_z7_c8 : z7 ≠ c8 := ne_of_parent_ne rfl b2 dz7 dz dc hz7 hcc8 hcz.symm
  have n_c9_z6 : c9 ≠ z6 := ne_of_parent_ne rfl b2 dc9 dc dz hc9 hz6 hcz
  -- layer three
  obtain ⟨w10, w11, -, h10y, h11y, h10, h11, cl4⟩ := exists_other_nbrs (cub2 (by omega)) hy4.symm
  obtain ⟨w12, w13, -, h12y, h13y, h12, h13, cl5⟩ := exists_other_nbrs (cub2 (by omega)) hy5.symm
  obtain ⟨w15, h15, h15z, h15u, cl6⟩ :=
    exists_third_nbr (cub2 (by omega)) hz6.symm hz6u (ne_of_apply_ne (G.dist x) (by omega))
  obtain ⟨w16, w17, -, h16z, h17z, h16, h17, cl7⟩ := exists_other_nbrs (cub2 (by omega)) hz7.symm
  obtain ⟨w19, h19, h19c, h19h, cl8⟩ :=
    exists_third_nbr (cub2 (by omega)) hcc8.symm hc8h (ne_of_apply_ne (G.dist x) (by omega))
  have d10 : G.dist x w10 = 3 := dist_three_of_adj hc h2 b2 dy dy4 hy4 h10 h10y
  have d11 : G.dist x w11 = 3 := dist_three_of_adj hc h2 b2 dy dy4 hy4 h11 h11y
  have d12 : G.dist x w12 = 3 := dist_three_of_adj hc h2 b2 dy dy5 hy5 h12 h12y
  have d13 : G.dist x w13 = 3 := dist_three_of_adj hc h2 b2 dy dy5 hy5 h13 h13y
  have d15 : G.dist x w15 = 3 := dist_three_of_adj hc h2 b2 dz dz6 hz6 h15 h15z
  have d16 : G.dist x w16 = 3 := dist_three_of_adj hc h2 b2 dz dz7 hz7 h16 h16z
  have d17 : G.dist x w17 = 3 := dist_three_of_adj hc h2 b2 dz dz7 hz7 h17 h17z
  have d19 : G.dist x w19 = 3 := dist_three_of_adj hc h2 b2 dc dc8 hcc8 h19 h19c
  have n10u : w10 ≠ u := ne_of_parent_ne rfl b3 d10 dy4 dz6 h10 hz6u n_y4_z6
  have n10h : w10 ≠ h := ne_of_parent_ne rfl b3 d10 dy4 dc8 h10 hc8h n_y4_c8
  have n11u : w11 ≠ u := ne_of_parent_ne rfl b3 d11 dy4 dz6 h11 hz6u n_y4_z6
  have n11h : w11 ≠ h := ne_of_parent_ne rfl b3 d11 dy4 dc8 h11 hc8h n_y4_c8
  have n12u : w12 ≠ u := ne_of_parent_ne rfl b3 d12 dy5 dz6 h12 hz6u n_y5_z6
  have n12h : w12 ≠ h := ne_of_parent_ne rfl b3 d12 dy5 dc8 h12 hc8h n_y5_c8
  have n13u : w13 ≠ u := ne_of_parent_ne rfl b3 d13 dy5 dz6 h13 hz6u n_y5_z6
  have n13h : w13 ≠ h := ne_of_parent_ne rfl b3 d13 dy5 dc8 h13 hc8h n_y5_c8
  have n15h : w15 ≠ h := ne_of_parent_ne rfl b3 d15 dz6 dc8 h15 hc8h n_z6_c8
  have n16u : w16 ≠ u := ne_of_parent_ne rfl b3 d16 dz7 dz6 h16 hz6u hz7z6
  have n16h : w16 ≠ h := ne_of_parent_ne rfl b3 d16 dz7 dc8 h16 hc8h n_z7_c8
  have n17u : w17 ≠ u := ne_of_parent_ne rfl b3 d17 dz7 dz6 h17 hz6u hz7z6
  have n17h : w17 ≠ h := ne_of_parent_ne rfl b3 d17 dz7 dc8 h17 hc8h n_z7_c8
  have n19u : w19 ≠ u := ne_of_parent_ne rfl b3 d19 dc8 dz6 h19 hz6u n_z6_c8.symm
  -- the parents of `r`: one below `c8`, the other (`P'`) below `c9`
  obtain ⟨q₁, hcq₁, hq₁p₁, dq₁⟩ := exists_grand_path hc dc d₁ (by omega)
  obtain ⟨q₂, hcq₂, hq₂p₂, dq₂⟩ := exists_grand_path hc dc d₂ (by omega)
  have hq12 : q₁ ≠ q₂ := by
    rintro rfl
    exact H.no4 (hasCycleOfLength_four a₁ hq₁p₁.symm hq₂p₂ a₂.symm
      (ne_of_apply_ne (G.dist x) (by omega)) hp12)
  obtain ⟨P, P', hc8P, hc9P', hPr, hP'r, dP, dP'⟩ : ∃ P P', G.Adj c8 P ∧ G.Adj c9 P' ∧
      G.Adj P r ∧ G.Adj P' r ∧ G.dist x P = 3 ∧ G.dist x P' = 3 := by
    have nx : ∀ {q}, G.dist x q = 2 → q ≠ x := fun hq e => by rw [e] at hq; omega
    rcases cl3 q₁ hcq₁ with e₁' | e₁' | e₁'
    · exact absurd e₁' (nx dq₁)
    · rcases cl3 q₂ hcq₂ with e₂' | e₂' | e₂'
      · exact absurd e₂' (nx dq₂)
      · exact absurd (e₁'.trans e₂'.symm) hq12
      · exact ⟨p₁, p₂, e₁' ▸ hq₁p₁, e₂' ▸ hq₂p₂, a₁.symm, a₂.symm, d₁, d₂⟩
    · rcases cl3 q₂ hcq₂ with e₂' | e₂' | e₂'
      · exact absurd e₂' (nx dq₂)
      · exact ⟨p₂, p₁, e₂' ▸ hq₂p₂, e₁' ▸ hq₁p₁, a₂.symm, a₁.symm, d₂, d₁⟩
      · exact absurd (e₁'.trans e₂'.symm) hq12
  obtain ⟨w21, h21, h21c, h21P', cl9⟩ :=
    exists_third_nbr (cub2 (by omega)) hc9.symm hc9P' (ne_of_apply_ne (G.dist x) (by omega))
  have d21 : G.dist x w21 = 3 := dist_three_of_adj hc h2 b2 dc dc9 hc9 h21 h21c
  have nP'u : P' ≠ u := ne_of_parent_ne rfl b3 dP' dc9 dz6 hc9P' hz6u n_c9_z6
  have nP'h : P' ≠ h := ne_of_parent_ne rfl b3 dP' dc9 dc8 hc9P' hc8h hc9c8
  have n21u : w21 ≠ u := ne_of_parent_ne rfl b3 d21 dc9 dz6 h21 hz6u n_c9_z6
  have n21h : w21 ≠ h := ne_of_parent_ne rfl b3 d21 dc9 dc8 h21 hc8h hc9c8
  -- the rim below `y`, `z` and `c9`
  obtain ⟨r30, hr30, hr30z6, hr30h, cl14⟩ :=
    exists_third_nbr (cub3 du huh.ne) hz6u.symm huh (ne_of_apply_ne (G.dist x) (by omega))
  have d30 : G.dist x r30 = 4 := dist_four_of_adj hc b3 dz6 du hz6u hr30 hr30z6
    (fun e => (hor e du hr30.symm).elim (fun e' => hr30.ne e'.symm) hr30h)
  obtain ⟨r22, r23, -, hr22y4, hr23y4, hr22, hr23, cl10⟩ :=
    exists_other_nbrs (cub3 d10 n10h) h10.symm
  have d22 : G.dist x r22 = 4 :=
    dist_four_of_adj hc b3 dy4 d10 h10 hr22 hr22y4 (hor' d10 hr22 n10u n10h)
  have d23 : G.dist x r23 = 4 :=
    dist_four_of_adj hc b3 dy4 d10 h10 hr23 hr23y4 (hor' d10 hr23 n10u n10h)
  obtain ⟨r24, r25, -, hr24y4, hr25y4, hr24, hr25, cl11⟩ :=
    exists_other_nbrs (cub3 d11 n11h) h11.symm
  have d24 : G.dist x r24 = 4 :=
    dist_four_of_adj hc b3 dy4 d11 h11 hr24 hr24y4 (hor' d11 hr24 n11u n11h)
  have d25 : G.dist x r25 = 4 :=
    dist_four_of_adj hc b3 dy4 d11 h11 hr25 hr25y4 (hor' d11 hr25 n11u n11h)
  obtain ⟨r26, r27, -, hr26y5, hr27y5, hr26, hr27, cl12⟩ :=
    exists_other_nbrs (cub3 d12 n12h) h12.symm
  have d26 : G.dist x r26 = 4 :=
    dist_four_of_adj hc b3 dy5 d12 h12 hr26 hr26y5 (hor' d12 hr26 n12u n12h)
  have d27 : G.dist x r27 = 4 :=
    dist_four_of_adj hc b3 dy5 d12 h12 hr27 hr27y5 (hor' d12 hr27 n12u n12h)
  obtain ⟨r28, r29, -, hr28y5, hr29y5, hr28, hr29, cl13⟩ :=
    exists_other_nbrs (cub3 d13 n13h) h13.symm
  have d28 : G.dist x r28 = 4 :=
    dist_four_of_adj hc b3 dy5 d13 h13 hr28 hr28y5 (hor' d13 hr28 n13u n13h)
  have d29 : G.dist x r29 = 4 :=
    dist_four_of_adj hc b3 dy5 d13 h13 hr29 hr29y5 (hor' d13 hr29 n13u n13h)
  obtain ⟨r31, r32, -, hr31z6, hr32z6, hr31, hr32, cl15⟩ :=
    exists_other_nbrs (cub3 d15 n15h) h15.symm
  have d31 : G.dist x r31 = 4 :=
    dist_four_of_adj hc b3 dz6 d15 h15 hr31 hr31z6 (hor' d15 hr31 h15u n15h)
  have d32 : G.dist x r32 = 4 :=
    dist_four_of_adj hc b3 dz6 d15 h15 hr32 hr32z6 (hor' d15 hr32 h15u n15h)
  obtain ⟨r33, r34, -, hr33z7, hr34z7, hr33, hr34, cl16⟩ :=
    exists_other_nbrs (cub3 d16 n16h) h16.symm
  have d33 : G.dist x r33 = 4 :=
    dist_four_of_adj hc b3 dz7 d16 h16 hr33 hr33z7 (hor' d16 hr33 n16u n16h)
  have d34 : G.dist x r34 = 4 :=
    dist_four_of_adj hc b3 dz7 d16 h16 hr34 hr34z7 (hor' d16 hr34 n16u n16h)
  obtain ⟨r35, r36, -, hr35z7, hr36z7, hr35, hr36, cl17⟩ :=
    exists_other_nbrs (cub3 d17 n17h) h17.symm
  have d35 : G.dist x r35 = 4 :=
    dist_four_of_adj hc b3 dz7 d17 h17 hr35 hr35z7 (hor' d17 hr35 n17u n17h)
  have d36 : G.dist x r36 = 4 :=
    dist_four_of_adj hc b3 dz7 d17 h17 hr36 hr36z7 (hor' d17 hr36 n17u n17h)
  obtain ⟨r42, r43, -, hr42c9, hr43c9, hr42, hr43, cl21⟩ :=
    exists_other_nbrs (cub3 d21 n21h) h21.symm
  have d42 : G.dist x r42 = 4 :=
    dist_four_of_adj hc b3 dc9 d21 h21 hr42 hr42c9 (hor' d21 hr42 n21u n21h)
  have d43 : G.dist x r43 = 4 :=
    dist_four_of_adj hc b3 dc9 d21 h21 hr43 hr43c9 (hor' d21 hr43 n21u n21h)
  -- `k` is on the rim below `y`
  have hk : k = r22 ∨ k = r23 ∨ k = r24 ∨ k = r25 ∨ k = r26 ∨ k = r27 ∨ k = r28 ∨ k = r29 := by
    obtain ⟨a, b, hya, hab, hbk, da, db⟩ := exists_cone_path hc dy hxk hyk
    have nk : ∀ {q}, G.dist x q ≤ 3 → k ≠ q := fun hq e => by rw [e] at hxk; omega
    rcases cl1 a hya with e | e | e
    · rw [e] at da; omega
    · rw [e] at hab
      rcases cl4 b hab with e' | e' | e'
      · rw [e'] at db; omega
      · rw [e'] at hbk
        rcases cl10 k hbk with e'' | e'' | e''
        · exact absurd e'' (nk (by omega))
        · exact Or.inl e''
        · exact Or.inr (Or.inl e'')
      · rw [e'] at hbk
        rcases cl11 k hbk with e'' | e'' | e''
        · exact absurd e'' (nk (by omega))
        · exact Or.inr (Or.inr (Or.inl e''))
        · exact Or.inr (Or.inr (Or.inr (Or.inl e'')))
    · rw [e] at hab
      rcases cl5 b hab with e' | e' | e'
      · rw [e'] at db; omega
      · rw [e'] at hbk
        rcases cl12 k hbk with e'' | e'' | e''
        · exact absurd e'' (nk (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e''))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e'')))))
      · rw [e'] at hbk
        rcases cl13 k hbk with e'' | e'' | e''
        · exact absurd e'' (nk (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e''))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e'')))))))
  rcases cl8 P hc8P with e | e | e
  · exact absurd e (ne_of_apply_ne (G.dist x) (by omega))
  · -- chart B1h: the parents of `r` are `h` and `P'`
    have hhr : G.Adj h r := e ▸ hPr
    obtain ⟨r38, hr38, hr38c8, hr38u, -, cl18⟩ := exists_fourth_nbr H.dh hc8h.symm huh.symm hhr
      (ne_of_apply_ne (G.dist x) (by omega)) (ne_of_apply_ne (G.dist x) (by omega))
      (ne_of_apply_ne (G.dist x) (by omega))
    have d38 : G.dist x r38 = 4 := dist_four_of_adj hc b3 dc8 hxh hc8h hr38 hr38c8
      (fun e => (hor e hxh hr38.symm).elim hr38u (fun e' => hr38.ne e'.symm))
    obtain ⟨r39, r40, -, hr39c8, hr40c8, hr39, hr40, cl19⟩ :=
      exists_other_nbrs (cub3 d19 h19h) h19.symm
    have d39 : G.dist x r39 = 4 :=
      dist_four_of_adj hc b3 dc8 d19 h19 hr39 hr39c8 (hor' d19 hr39 n19u h19h)
    have d40 : G.dist x r40 = 4 :=
      dist_four_of_adj hc b3 dc8 d19 h19 hr40 hr40c8 (hor' d19 hr40 n19u h19h)
    obtain ⟨r41, hr41, hr41c9, -, cl20⟩ :=
      exists_third_nbr (cub3 dP' nP'h) hc9P'.symm hP'r (ne_of_apply_ne (G.dist x) (by omega))
    have d41 : G.dist x r41 = 4 :=
      dist_four_of_adj hc b3 dc9 dP' hc9P' hr41 hr41c9 (hor' dP' hr41 nP'u nP'h)
    -- the labelling by chart B1h
    let g : ℕ → V := fun i => [x, y, z, c, y4, y5, z6, z7, c8, c9, w10, w11, w12, w13, u, w15, w16,
        w17, h, w19, P', w21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35,
        r36, r, r38, r39, r40, r41, r42, r43].getD i x
    have hErange : ∀ e ∈ ChartB1h.E, e.1 < 44 ∧ e.2 < 44 := by decide
    have hE : ∀ e ∈ ChartB1h.E, G.Adj (g e.1) (g e.2) := by
      simp only [ChartB1h.E, tree, List.cons_append, List.nil_append, List.forall_mem_cons]
      exact ⟨hxy, hxz, hxc, hy4, hy5, hz6, hz7, hcc8, hc9, h10, h11, h12, h13, hz6u, h15, h16, h17,
        hc8h, h19, hc9P', h21, huh, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31,
        hr32, hr33, hr34, hr35, hr36, hhr, hr38, hr39, hr40, hP'r, hr41, hr42, hr43,
        fun _ h => nomatch h⟩
    have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ ChartB1h.E ∨ (j, i) ∈ ChartB1h.E) ∧ w = g j := by
      intro i hi w hw
      simp only [cl, List.mem_range] at hi
      interval_cases i
      · rcases cl0 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
      · rcases cl1 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
      · rcases cl2 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨6, by decide, rfl⟩, ⟨7, by decide, rfl⟩]
      · rcases cl3 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨8, by decide, rfl⟩, ⟨9, by decide, rfl⟩]
      · rcases cl4 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨11, by decide, rfl⟩]
      · rcases cl5 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨12, by decide, rfl⟩, ⟨13, by decide, rfl⟩]
      · rcases cl6 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨15, by decide, rfl⟩]
      · rcases cl7 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨16, by decide, rfl⟩, ⟨17, by decide, rfl⟩]
      · rcases cl8 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨19, by decide, rfl⟩]
      · rcases cl9 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨20, by decide, rfl⟩, ⟨21, by decide, rfl⟩]
      · rcases cl10 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨22, by decide, rfl⟩, ⟨23, by decide, rfl⟩]
      · rcases cl11 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨24, by decide, rfl⟩, ⟨25, by decide, rfl⟩]
      · rcases cl12 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨26, by decide, rfl⟩, ⟨27, by decide, rfl⟩]
      · rcases cl13 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨28, by decide, rfl⟩, ⟨29, by decide, rfl⟩]
      · rcases cl14 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨30, by decide, rfl⟩]
      · rcases cl15 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨31, by decide, rfl⟩, ⟨32, by decide, rfl⟩]
      · rcases cl16 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨33, by decide, rfl⟩, ⟨34, by decide, rfl⟩]
      · rcases cl17 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨35, by decide, rfl⟩, ⟨36, by decide, rfl⟩]
      · rcases cl18 w hw with rfl | rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨37, by decide, rfl⟩,
          ⟨38, by decide, rfl⟩]
      · rcases cl19 w hw with rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨39, by decide, rfl⟩, ⟨40, by decide, rfl⟩]
      · rcases cl20 w hw with rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨37, by decide, rfl⟩, ⟨41, by decide, rfl⟩]
      · rcases cl21 w hw with rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨42, by decide, rfl⟩, ⟨43, by decide, rfl⟩]
    have hlay : ∀ i < 44, G.dist x (g i) = chartLayer i := by
      intro i hi
      interval_cases i
      exacts [dx, dy, dz, dc, dy4, dy5, dz6, dz7, dc8, dc9, d10, d11, d12, d13, du, d15, d16, d17,
        hxh, d19, dP', d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35,
        d36, dr, d38, d39, d40, d41, d42, d43]
    have hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
      intro i hi hni
      rw [show g 0 = x from rfl, hlay i hi]
      simp only [cl, List.mem_range, not_lt] at hni
      unfold chartLayer
      split_ifs <;> omega
    obtain ⟨q, hq1, hq2, hgq⟩ : ∃ q, 22 ≤ q ∧ q < 30 ∧ g q = k := by
      rcases hk with e | e | e | e | e | e | e | e
      exacts [⟨22, by omega, by omega, e.symm⟩, ⟨23, by omega, by omega, e.symm⟩,
        ⟨24, by omega, by omega, e.symm⟩, ⟨25, by omega, by omega, e.symm⟩,
        ⟨26, by omega, by omega, e.symm⟩, ⟨27, by omega, by omega, e.symm⟩,
        ⟨28, by omega, by omega, e.symm⟩, ⟨29, by omega, by omega, e.symm⟩]
    exact H.false_of_chart_labels g hErange hE hCl hfar (p := 18) (by omega) (by omega) rfl
      hgq (ChartB1h.refuted q hq1 hq2)
  · -- chart B1s: the parents of `r` are the sibling `w19` of `h` and `P'`
    have hwr : G.Adj w19 r := e ▸ hPr
    obtain ⟨r37, r38, -, hr37c8, hr37u, hr38c8, hr38u, hr37, hr38, cl18⟩ :=
      exists_two_more_nbrs H.dh hc8h.symm huh.symm (ne_of_apply_ne (G.dist x) (by omega))
    have d37 : G.dist x r37 = 4 := dist_four_of_adj hc b3 dc8 hxh hc8h hr37 hr37c8
      (fun e => (hor e hxh hr37.symm).elim hr37u (fun e' => hr37.ne e'.symm))
    have d38 : G.dist x r38 = 4 := dist_four_of_adj hc b3 dc8 hxh hc8h hr38 hr38c8
      (fun e => (hor e hxh hr38.symm).elim hr38u (fun e' => hr38.ne e'.symm))
    obtain ⟨r40, hr40, hr40c8, -, cl19⟩ :=
      exists_third_nbr (cub3 d19 h19h) h19.symm hwr (ne_of_apply_ne (G.dist x) (by omega))
    have d40 : G.dist x r40 = 4 :=
      dist_four_of_adj hc b3 dc8 d19 h19 hr40 hr40c8 (hor' d19 hr40 n19u h19h)
    obtain ⟨r41, hr41, hr41c9, -, cl20⟩ :=
      exists_third_nbr (cub3 dP' nP'h) hc9P'.symm hP'r (ne_of_apply_ne (G.dist x) (by omega))
    have d41 : G.dist x r41 = 4 :=
      dist_four_of_adj hc b3 dc9 dP' hc9P' hr41 hr41c9 (hor' dP' hr41 nP'u nP'h)
    -- the labelling by chart B1s
    let g : ℕ → V := fun i => [x, y, z, c, y4, y5, z6, z7, c8, c9, w10, w11, w12, w13, u, w15, w16,
        w17, h, w19, P', w21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35,
        r36, r37, r38, r, r40, r41, r42, r43].getD i x
    have hErange : ∀ e ∈ ChartB1s.E, e.1 < 44 ∧ e.2 < 44 := by decide
    have hE : ∀ e ∈ ChartB1s.E, G.Adj (g e.1) (g e.2) := by
      simp only [ChartB1s.E, tree, List.cons_append, List.nil_append, List.forall_mem_cons]
      exact ⟨hxy, hxz, hxc, hy4, hy5, hz6, hz7, hcc8, hc9, h10, h11, h12, h13, hz6u, h15, h16, h17,
        hc8h, h19, hc9P', h21, huh, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31,
        hr32, hr33, hr34, hr35, hr36, hr37, hr38, hwr, hr40, hP'r, hr41, hr42, hr43,
        fun _ h => nomatch h⟩
    have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ ChartB1s.E ∨ (j, i) ∈ ChartB1s.E) ∧ w = g j := by
      intro i hi w hw
      simp only [cl, List.mem_range] at hi
      interval_cases i
      · rcases cl0 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
      · rcases cl1 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
      · rcases cl2 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨6, by decide, rfl⟩, ⟨7, by decide, rfl⟩]
      · rcases cl3 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨8, by decide, rfl⟩, ⟨9, by decide, rfl⟩]
      · rcases cl4 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨11, by decide, rfl⟩]
      · rcases cl5 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨12, by decide, rfl⟩, ⟨13, by decide, rfl⟩]
      · rcases cl6 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨15, by decide, rfl⟩]
      · rcases cl7 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨16, by decide, rfl⟩, ⟨17, by decide, rfl⟩]
      · rcases cl8 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨19, by decide, rfl⟩]
      · rcases cl9 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨20, by decide, rfl⟩, ⟨21, by decide, rfl⟩]
      · rcases cl10 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨22, by decide, rfl⟩, ⟨23, by decide, rfl⟩]
      · rcases cl11 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨24, by decide, rfl⟩, ⟨25, by decide, rfl⟩]
      · rcases cl12 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨26, by decide, rfl⟩, ⟨27, by decide, rfl⟩]
      · rcases cl13 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨28, by decide, rfl⟩, ⟨29, by decide, rfl⟩]
      · rcases cl14 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨30, by decide, rfl⟩]
      · rcases cl15 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨31, by decide, rfl⟩, ⟨32, by decide, rfl⟩]
      · rcases cl16 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨33, by decide, rfl⟩, ⟨34, by decide, rfl⟩]
      · rcases cl17 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨35, by decide, rfl⟩, ⟨36, by decide, rfl⟩]
      · rcases cl18 w hw with rfl | rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨37, by decide, rfl⟩,
          ⟨38, by decide, rfl⟩]
      · rcases cl19 w hw with rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨39, by decide, rfl⟩, ⟨40, by decide, rfl⟩]
      · rcases cl20 w hw with rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨39, by decide, rfl⟩, ⟨41, by decide, rfl⟩]
      · rcases cl21 w hw with rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨42, by decide, rfl⟩, ⟨43, by decide, rfl⟩]
    have hlay : ∀ i < 44, G.dist x (g i) = chartLayer i := by
      intro i hi
      interval_cases i
      exacts [dx, dy, dz, dc, dy4, dy5, dz6, dz7, dc8, dc9, d10, d11, d12, d13, du, d15, d16, d17,
        hxh, d19, dP', d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35,
        d36, d37, d38, dr, d40, d41, d42, d43]
    have hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
      intro i hi hni
      rw [show g 0 = x from rfl, hlay i hi]
      simp only [cl, List.mem_range, not_lt] at hni
      unfold chartLayer
      split_ifs <;> omega
    obtain ⟨q, hq1, hq2, hgq⟩ : ∃ q, 22 ≤ q ∧ q < 30 ∧ g q = k := by
      rcases hk with e | e | e | e | e | e | e | e
      exacts [⟨22, by omega, by omega, e.symm⟩, ⟨23, by omega, by omega, e.symm⟩,
        ⟨24, by omega, by omega, e.symm⟩, ⟨25, by omega, by omega, e.symm⟩,
        ⟨26, by omega, by omega, e.symm⟩, ⟨27, by omega, by omega, e.symm⟩,
        ⟨28, by omega, by omega, e.symm⟩, ⟨29, by omega, by omega, e.symm⟩]
    exact H.false_of_chart_labels g hErange hE hCl hfar (p := 18) (by omega) (by omega) rfl
      hgq (ChartB1s.refuted q hq1 hq2)

/-- **Case (b2): both hubs at distance three.** Let `x` see both hubs at distance three, with
neighbours `y ≠ z` at distance at least three from both hubs, `y` seeing `h` and `z` seeing `k`
at distance three. Then there is no edge inside layers one and two and parents in layers two and
three are unique (`deficits_of_both`); `y` and `z` see their hubs through edges `u₁ h` and `u₂ k`
inside layer three with `u₁` below `y` and `u₂` below `z` (`exists_flat_nbr`). These are disjoint,
so they are the only edges inside layer three and no vertex of layer four has two parents. Both
hubs lie below the third neighbour `c` of `x`, as siblings or not: the graph is labelled by chart
B2s or B2c, refuted by `ChartB2s.refuted` or `ChartB2c.refuted`. -/
theorem false_of_b2_core {x y z : V} (hxh : G.dist x h = 3) (hxk : G.dist x k = 3)
    (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z) (hy1 : 3 ≤ G.dist h y)
    (hy2 : 3 ≤ G.dist k y) (hz1 : 3 ≤ G.dist h z) (hz2 : 3 ≤ G.dist k z)
    (hyh : G.dist y h = 3) (hzk : G.dist z k = 3) : False := by
  have hc := H.conn
  have hhk := H.ne
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  obtain ⟨h1, h2, b2, b3, e34⟩ := H.deficits_of_both hxh hxk hxy hy1 hy2
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun hv =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  -- the edges `u₁ h` and `u₂ k` inside layer three, the only ones
  obtain ⟨u₁, hu₁, du₁, hyu⟩ := exists_flat_nbr hc h1 h2 dy hxh hyh
  obtain ⟨u₂, hu₂, du₂, hzu⟩ := exists_flat_nbr hc h1 h2 dz hxk hzk
  have hu12 : u₁ ≠ u₂ := fun e =>
    hyz (eq_of_dist_le_two hc b2 b3 dy dz du₁ hyu (by rw [e]; exact hzu))
  have hu1k : u₁ ≠ k := fun e => by rw [e, SimpleGraph.dist_comm] at hyu; omega
  have hu2h : u₂ ≠ h := fun e => by rw [e, SimpleGraph.dist_comm] at hzu; omega
  have e4 : 4 ≤ horiz G x 3 := by
    have := sum_nbrAt_le_horiz (G := G) (y := x) (i := 3) (l := [u₁, h, u₂, k])
      (by nodup_by neq_at (G.dist x))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl | rfl | rfl) <;> assumption)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    have p1 : 1 ≤ nbrAt G x u₁ 3 := card_pos.mpr ⟨h, mem_nbrAt.mpr ⟨hxh, hu₁⟩⟩
    have p2 : 1 ≤ nbrAt G x h 3 := card_pos.mpr ⟨u₁, mem_nbrAt.mpr ⟨du₁, hu₁.symm⟩⟩
    have p3 : 1 ≤ nbrAt G x u₂ 3 := card_pos.mpr ⟨k, mem_nbrAt.mpr ⟨hxk, hu₂⟩⟩
    have p4 : 1 ≤ nbrAt G x k 3 := card_pos.mpr ⟨u₂, mem_nbrAt.mpr ⟨du₂, hu₂.symm⟩⟩
    omega
  have hor : ∀ {p q}, G.dist x p = 3 → G.dist x q = 3 → G.Adj p q →
      (p = u₁ ∧ q = h) ∨ (p = h ∧ q = u₁) ∨ (p = u₂ ∧ q = k) ∨ (p = k ∧ q = u₂) :=
    fun hp hq hpq =>
      eq_of_horiz_four (by omega) du₁ hxh du₂ hxk hu₁ hu₂ hu12 hu1k hu2h.symm hhk hp hq hpq
  have far : ∀ {p w}, G.dist x p = 3 → G.Adj p w → p ≠ u₁ → p ≠ h → p ≠ u₂ → p ≠ k →
      G.dist x w ≠ 3 := fun hp hpw n1 n2 n3 n4 e => by
    rcases hor hp e hpw with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
    exacts [n1 e1, n2 e1, n3 e1, n4 e1]
  have farU₁ : ∀ {w}, G.Adj u₁ w → w ≠ h → G.dist x w ≠ 3 := fun hw n e => by
    rcases hor du₁ e hw with ⟨-, e2⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
    exacts [n e2, hu₁.ne e1, hu12 e1, hu1k e1]
  have farH : ∀ {w}, G.Adj h w → w ≠ u₁ → G.dist x w ≠ 3 := fun hw n e => by
    rcases hor hxh e hw with ⟨e1, -⟩ | ⟨-, e2⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
    exacts [hu₁.ne e1.symm, n e2, hu2h e1.symm, hhk e1]
  have farU₂ : ∀ {w}, G.Adj u₂ w → w ≠ k → G.dist x w ≠ 3 := fun hw n e => by
    rcases hor du₂ e hw with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨-, e2⟩ | ⟨e1, -⟩
    exacts [hu12 e1.symm, hu2h e1, n e2, hu₂.ne e1]
  have farK : ∀ {w}, G.Adj k w → w ≠ u₂ → G.dist x w ≠ 3 := fun hw n e => by
    rcases hor hxk e hw with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨-, e2⟩
    exacts [hu1k e1.symm, hhk e1.symm, hu₂.ne e1.symm, n e2]
  -- both hubs lie below the third neighbour `c` of `x`
  obtain ⟨c, hxc, hcy, hcz, cl0⟩ := exists_third_nbr (cub2 (by omega)) hxy hxz hyz
  have dc : G.dist x c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxc
  have below : ∀ {v}, G.dist x v = 3 → 3 ≤ G.dist v y → 3 ≤ G.dist v z →
      ∃ q, G.Adj c q ∧ G.Adj q v ∧ G.dist x q = 2 := by
    intro v hv hvy hvz
    obtain ⟨q, hqv, eq⟩ := exists_parent hc x (by omega : 0 < G.dist x v)
    obtain ⟨a, haq, ea⟩ := exists_parent hc x (by omega : 0 < G.dist x q)
    rcases cl0 a (SimpleGraph.dist_eq_one_iff_adj.mp (by omega)) with e | e | e
    · rw [e] at haq
      have := dist_le_two_of_adj hc haq hqv
      rw [SimpleGraph.dist_comm] at this
      omega
    · rw [e] at haq
      have := dist_le_two_of_adj hc haq hqv
      rw [SimpleGraph.dist_comm] at this
      omega
    · rw [e] at haq
      exact ⟨q, haq, hqv, by omega⟩
  obtain ⟨c8, hcc8, hc8h, dc8⟩ := below hxh hy1 hz1
  obtain ⟨ck, hcck, hckk, dck⟩ := below hxk hy2 hz2
  -- layers one and two
  obtain ⟨y4, hy4, hy4u, dy4⟩ := exists_grand_path hc dy du₁ hyu
  obtain ⟨y5, hy5, hy5x, hy5y4, cl1⟩ :=
    exists_third_nbr (cub2 (by omega)) hxy.symm hy4 (ne_of_apply_ne (G.dist x) (by omega))
  have dy5 : G.dist x y5 = 2 := dist_two_of_adj hc h1 dy hy5 hy5x
  obtain ⟨z6, hz6, hz6u, dz6⟩ := exists_grand_path hc dz du₂ hzu
  obtain ⟨z7, hz7, hz7x, hz7z6, cl2⟩ :=
    exists_third_nbr (cub2 (by omega)) hxz.symm hz6 (ne_of_apply_ne (G.dist x) (by omega))
  have dz7 : G.dist x z7 = 2 := dist_two_of_adj hc h1 dz hz7 hz7x
  obtain ⟨c9, hc9, hc9x, hc9c8, cl3⟩ :=
    exists_third_nbr (cub2 (by omega)) hxc.symm hcc8 (ne_of_apply_ne (G.dist x) (by omega))
  have dc9 : G.dist x c9 = 2 := dist_two_of_adj hc h1 dc hc9 hc9x
  have n_y4_z6 : y4 ≠ z6 := ne_of_parent_ne rfl b2 dy4 dy dz hy4 hz6 hyz
  have n_y5_z6 : y5 ≠ z6 := ne_of_parent_ne rfl b2 dy5 dy dz hy5 hz6 hyz
  have n_y4_c8 : y4 ≠ c8 := ne_of_parent_ne rfl b2 dy4 dy dc hy4 hcc8 hcy.symm
  have n_y5_c8 : y5 ≠ c8 := ne_of_parent_ne rfl b2 dy5 dy dc hy5 hcc8 hcy.symm
  have n_y4_ck : y4 ≠ ck := ne_of_parent_ne rfl b2 dy4 dy dc hy4 hcck hcy.symm
  have n_y5_ck : y5 ≠ ck := ne_of_parent_ne rfl b2 dy5 dy dc hy5 hcck hcy.symm
  have n_z6_c8 : z6 ≠ c8 := ne_of_parent_ne rfl b2 dz6 dz dc hz6 hcc8 hcz.symm
  have n_z6_ck : z6 ≠ ck := ne_of_parent_ne rfl b2 dz6 dz dc hz6 hcck hcz.symm
  have n_z7_y4 : z7 ≠ y4 := ne_of_parent_ne rfl b2 dz7 dz dy hz7 hy4 hyz.symm
  have n_z7_c8 : z7 ≠ c8 := ne_of_parent_ne rfl b2 dz7 dz dc hz7 hcc8 hcz.symm
  have n_z7_ck : z7 ≠ ck := ne_of_parent_ne rfl b2 dz7 dz dc hz7 hcck hcz.symm
  have n_c9_y4 : c9 ≠ y4 := ne_of_parent_ne rfl b2 dc9 dc dy hc9 hy4 hcy
  have n_c9_z6 : c9 ≠ z6 := ne_of_parent_ne rfl b2 dc9 dc dz hc9 hz6 hcz
  -- layer three below `y` and `z`
  obtain ⟨w11, h11, h11y, h11u, cl4⟩ :=
    exists_third_nbr (cub2 (by omega)) hy4.symm hy4u (ne_of_apply_ne (G.dist x) (by omega))
  obtain ⟨w12, w13, -, h12y, h13y, h12, h13, cl5⟩ := exists_other_nbrs (cub2 (by omega)) hy5.symm
  obtain ⟨w15, h15, h15z, h15u, cl6⟩ :=
    exists_third_nbr (cub2 (by omega)) hz6.symm hz6u (ne_of_apply_ne (G.dist x) (by omega))
  obtain ⟨w16, w17, -, h16z, h17z, h16, h17, cl7⟩ := exists_other_nbrs (cub2 (by omega)) hz7.symm
  have d11 : G.dist x w11 = 3 := dist_three_of_adj hc h2 b2 dy dy4 hy4 h11 h11y
  have d12 : G.dist x w12 = 3 := dist_three_of_adj hc h2 b2 dy dy5 hy5 h12 h12y
  have d13 : G.dist x w13 = 3 := dist_three_of_adj hc h2 b2 dy dy5 hy5 h13 h13y
  have d15 : G.dist x w15 = 3 := dist_three_of_adj hc h2 b2 dz dz6 hz6 h15 h15z
  have d16 : G.dist x w16 = 3 := dist_three_of_adj hc h2 b2 dz dz7 hz7 h16 h16z
  have d17 : G.dist x w17 = 3 := dist_three_of_adj hc h2 b2 dz dz7 hz7 h17 h17z
  have n11h : w11 ≠ h := ne_of_parent_ne rfl b3 d11 dy4 dc8 h11 hc8h n_y4_c8
  have n11u₂ : w11 ≠ u₂ := ne_of_parent_ne rfl b3 d11 dy4 dz6 h11 hz6u n_y4_z6
  have n11k : w11 ≠ k := ne_of_parent_ne rfl b3 d11 dy4 dck h11 hckk n_y4_ck
  have n12u₁ : w12 ≠ u₁ := ne_of_parent_ne rfl b3 d12 dy5 dy4 h12 hy4u hy5y4
  have n12h : w12 ≠ h := ne_of_parent_ne rfl b3 d12 dy5 dc8 h12 hc8h n_y5_c8
  have n12u₂ : w12 ≠ u₂ := ne_of_parent_ne rfl b3 d12 dy5 dz6 h12 hz6u n_y5_z6
  have n12k : w12 ≠ k := ne_of_parent_ne rfl b3 d12 dy5 dck h12 hckk n_y5_ck
  have n13u₁ : w13 ≠ u₁ := ne_of_parent_ne rfl b3 d13 dy5 dy4 h13 hy4u hy5y4
  have n13h : w13 ≠ h := ne_of_parent_ne rfl b3 d13 dy5 dc8 h13 hc8h n_y5_c8
  have n13u₂ : w13 ≠ u₂ := ne_of_parent_ne rfl b3 d13 dy5 dz6 h13 hz6u n_y5_z6
  have n13k : w13 ≠ k := ne_of_parent_ne rfl b3 d13 dy5 dck h13 hckk n_y5_ck
  have n15u₁ : w15 ≠ u₁ := ne_of_parent_ne rfl b3 d15 dz6 dy4 h15 hy4u n_y4_z6.symm
  have n15h : w15 ≠ h := ne_of_parent_ne rfl b3 d15 dz6 dc8 h15 hc8h n_z6_c8
  have n15k : w15 ≠ k := ne_of_parent_ne rfl b3 d15 dz6 dck h15 hckk n_z6_ck
  have n16u₁ : w16 ≠ u₁ := ne_of_parent_ne rfl b3 d16 dz7 dy4 h16 hy4u n_z7_y4
  have n16h : w16 ≠ h := ne_of_parent_ne rfl b3 d16 dz7 dc8 h16 hc8h n_z7_c8
  have n16u₂ : w16 ≠ u₂ := ne_of_parent_ne rfl b3 d16 dz7 dz6 h16 hz6u hz7z6
  have n16k : w16 ≠ k := ne_of_parent_ne rfl b3 d16 dz7 dck h16 hckk n_z7_ck
  have n17u₁ : w17 ≠ u₁ := ne_of_parent_ne rfl b3 d17 dz7 dy4 h17 hy4u n_z7_y4
  have n17h : w17 ≠ h := ne_of_parent_ne rfl b3 d17 dz7 dc8 h17 hc8h n_z7_c8
  have n17u₂ : w17 ≠ u₂ := ne_of_parent_ne rfl b3 d17 dz7 dz6 h17 hz6u hz7z6
  have n17k : w17 ≠ k := ne_of_parent_ne rfl b3 d17 dz7 dck h17 hckk n_z7_ck
  -- the rim below `y` and `z`, and below `h`
  obtain ⟨r22, hr22, hr22y4, hr22h, cl10⟩ := exists_third_nbr (H.cubic _ hu₁.ne hu1k) hy4u.symm hu₁
    (ne_of_apply_ne (G.dist x) (by omega))
  have d22 : G.dist x r22 = 4 := dist_four_of_adj hc b3 dy4 du₁ hy4u hr22 hr22y4 (farU₁ hr22 hr22h)
  obtain ⟨r29, hr29, hr29z6, hr29k, cl14⟩ := exists_third_nbr (H.cubic _ hu2h hu₂.ne) hz6u.symm hu₂
    (ne_of_apply_ne (G.dist x) (by omega))
  have d29 : G.dist x r29 = 4 := dist_four_of_adj hc b3 dz6 du₂ hz6u hr29 hr29z6 (farU₂ hr29 hr29k)
  obtain ⟨r36, r37, -, hr36c8, hr36u, hr37c8, hr37u, hr36, hr37, cl18⟩ :=
    exists_two_more_nbrs H.dh hc8h.symm hu₁.symm (ne_of_apply_ne (G.dist x) (by omega))
  have d36 : G.dist x r36 = 4 := dist_four_of_adj hc b3 dc8 hxh hc8h hr36 hr36c8 (farH hr36 hr36u)
  have d37 : G.dist x r37 = 4 := dist_four_of_adj hc b3 dc8 hxh hc8h hr37 hr37c8 (farH hr37 hr37u)
  obtain ⟨r23, r24, -, hr23y4, hr24y4, hr23, hr24, cl11⟩ :=
    exists_other_nbrs (H.cubic _ n11h n11k) h11.symm
  have d23 : G.dist x r23 = 4 := dist_four_of_adj hc b3 dy4 d11 h11 hr23 hr23y4
    (far d11 hr23 h11u n11h n11u₂ n11k)
  have d24 : G.dist x r24 = 4 := dist_four_of_adj hc b3 dy4 d11 h11 hr24 hr24y4
    (far d11 hr24 h11u n11h n11u₂ n11k)
  obtain ⟨r25, r26, -, hr25y5, hr26y5, hr25, hr26, cl12⟩ :=
    exists_other_nbrs (H.cubic _ n12h n12k) h12.symm
  have d25 : G.dist x r25 = 4 := dist_four_of_adj hc b3 dy5 d12 h12 hr25 hr25y5
    (far d12 hr25 n12u₁ n12h n12u₂ n12k)
  have d26 : G.dist x r26 = 4 := dist_four_of_adj hc b3 dy5 d12 h12 hr26 hr26y5
    (far d12 hr26 n12u₁ n12h n12u₂ n12k)
  obtain ⟨r27, r28, -, hr27y5, hr28y5, hr27, hr28, cl13⟩ :=
    exists_other_nbrs (H.cubic _ n13h n13k) h13.symm
  have d27 : G.dist x r27 = 4 := dist_four_of_adj hc b3 dy5 d13 h13 hr27 hr27y5
    (far d13 hr27 n13u₁ n13h n13u₂ n13k)
  have d28 : G.dist x r28 = 4 := dist_four_of_adj hc b3 dy5 d13 h13 hr28 hr28y5
    (far d13 hr28 n13u₁ n13h n13u₂ n13k)
  obtain ⟨r30, r31, -, hr30z6, hr31z6, hr30, hr31, cl15⟩ :=
    exists_other_nbrs (H.cubic _ n15h n15k) h15.symm
  have d30 : G.dist x r30 = 4 := dist_four_of_adj hc b3 dz6 d15 h15 hr30 hr30z6
    (far d15 hr30 n15u₁ n15h h15u n15k)
  have d31 : G.dist x r31 = 4 := dist_four_of_adj hc b3 dz6 d15 h15 hr31 hr31z6
    (far d15 hr31 n15u₁ n15h h15u n15k)
  obtain ⟨r32, r33, -, hr32z7, hr33z7, hr32, hr33, cl16⟩ :=
    exists_other_nbrs (H.cubic _ n16h n16k) h16.symm
  have d32 : G.dist x r32 = 4 := dist_four_of_adj hc b3 dz7 d16 h16 hr32 hr32z7
    (far d16 hr32 n16u₁ n16h n16u₂ n16k)
  have d33 : G.dist x r33 = 4 := dist_four_of_adj hc b3 dz7 d16 h16 hr33 hr33z7
    (far d16 hr33 n16u₁ n16h n16u₂ n16k)
  obtain ⟨r34, r35, -, hr34z7, hr35z7, hr34, hr35, cl17⟩ :=
    exists_other_nbrs (H.cubic _ n17h n17k) h17.symm
  have d34 : G.dist x r34 = 4 := dist_four_of_adj hc b3 dz7 d17 h17 hr34 hr34z7
    (far d17 hr34 n17u₁ n17h n17u₂ n17k)
  have d35 : G.dist x r35 = 4 := dist_four_of_adj hc b3 dz7 d17 h17 hr35 hr35z7
    (far d17 hr35 n17u₁ n17h n17u₂ n17k)
  rcases cl3 ck hcck with e | e | e
  · rw [e] at dck; omega
  · -- chart B2s: `h` and `k` are siblings below `c8`
    rw [e] at hckk
    have cl8 := nbrs_eq_of_three (cub2 (by omega)) hcc8.symm hc8h hckk
      (ne_of_apply_ne (G.dist x) (by omega)) (ne_of_apply_ne (G.dist x) (by omega)) hhk
    obtain ⟨w20, w21, -, h20c, h21c, h20, h21, cl9⟩ := exists_other_nbrs (cub2 (by omega)) hc9.symm
    have d20 : G.dist x w20 = 3 := dist_three_of_adj hc h2 b2 dc dc9 hc9 h20 h20c
    have d21 : G.dist x w21 = 3 := dist_three_of_adj hc h2 b2 dc dc9 hc9 h21 h21c
    have n20u₁ : w20 ≠ u₁ := ne_of_parent_ne rfl b3 d20 dc9 dy4 h20 hy4u n_c9_y4
    have n20h : w20 ≠ h := ne_of_parent_ne rfl b3 d20 dc9 dc8 h20 hc8h hc9c8
    have n20u₂ : w20 ≠ u₂ := ne_of_parent_ne rfl b3 d20 dc9 dz6 h20 hz6u n_c9_z6
    have n20k : w20 ≠ k := ne_of_parent_ne rfl b3 d20 dc9 dc8 h20 hckk hc9c8
    have n21u₁ : w21 ≠ u₁ := ne_of_parent_ne rfl b3 d21 dc9 dy4 h21 hy4u n_c9_y4
    have n21h : w21 ≠ h := ne_of_parent_ne rfl b3 d21 dc9 dc8 h21 hc8h hc9c8
    have n21u₂ : w21 ≠ u₂ := ne_of_parent_ne rfl b3 d21 dc9 dz6 h21 hz6u n_c9_z6
    have n21k : w21 ≠ k := ne_of_parent_ne rfl b3 d21 dc9 dc8 h21 hckk hc9c8
    obtain ⟨r38, r39, -, hr38c8, hr38u, hr39c8, hr39u, hr38, hr39, cl19⟩ :=
      exists_two_more_nbrs H.dk hckk.symm hu₂.symm (ne_of_apply_ne (G.dist x) (by omega))
    have d38 : G.dist x r38 = 4 := dist_four_of_adj hc b3 dc8 hxk hckk hr38 hr38c8 (farK hr38 hr38u)
    have d39 : G.dist x r39 = 4 := dist_four_of_adj hc b3 dc8 hxk hckk hr39 hr39c8 (farK hr39 hr39u)
    obtain ⟨r40, r41, -, hr40c9, hr41c9, hr40, hr41, cl20⟩ :=
      exists_other_nbrs (H.cubic _ n20h n20k) h20.symm
    have d40 : G.dist x r40 = 4 := dist_four_of_adj hc b3 dc9 d20 h20 hr40 hr40c9
      (far d20 hr40 n20u₁ n20h n20u₂ n20k)
    have d41 : G.dist x r41 = 4 := dist_four_of_adj hc b3 dc9 d20 h20 hr41 hr41c9
      (far d20 hr41 n20u₁ n20h n20u₂ n20k)
    obtain ⟨r42, r43, -, hr42c9, hr43c9, hr42, hr43, cl21⟩ :=
      exists_other_nbrs (H.cubic _ n21h n21k) h21.symm
    have d42 : G.dist x r42 = 4 := dist_four_of_adj hc b3 dc9 d21 h21 hr42 hr42c9
      (far d21 hr42 n21u₁ n21h n21u₂ n21k)
    have d43 : G.dist x r43 = 4 := dist_four_of_adj hc b3 dc9 d21 h21 hr43 hr43c9
      (far d21 hr43 n21u₁ n21h n21u₂ n21k)
    -- the labelling by chart B2s
    let g : ℕ → V := fun i => [x, y, z, c, y4, y5, z6, z7, c8, c9, u₁, w11, w12, w13, u₂, w15, w16,
        w17, h, k, w20, w21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35,
        r36, r37, r38, r39, r40, r41, r42, r43].getD i x
    have hErange : ∀ e ∈ ChartB2s.E, e.1 < 44 ∧ e.2 < 44 := by decide
    have hE : ∀ e ∈ ChartB2s.E, G.Adj (g e.1) (g e.2) := by
      simp only [ChartB2s.E, tree, List.cons_append, List.nil_append, List.forall_mem_cons]
      exact ⟨hxy, hxz, hxc, hy4, hy5, hz6, hz7, hcc8, hc9, hy4u, h11, h12, h13, hz6u, h15, h16, h17,
        hc8h, hckk, h20, h21, hu₁, hu₂, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31,
        hr32, hr33, hr34, hr35, hr36, hr37, hr38, hr39, hr40, hr41, hr42, hr43,
        fun _ h => nomatch h⟩
    have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ ChartB2s.E ∨ (j, i) ∈ ChartB2s.E) ∧ w = g j := by
      intro i hi w hw
      simp only [cl, List.mem_range] at hi
      interval_cases i
      · rcases cl0 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
      · rcases cl1 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
      · rcases cl2 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨6, by decide, rfl⟩, ⟨7, by decide, rfl⟩]
      · rcases cl3 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨8, by decide, rfl⟩, ⟨9, by decide, rfl⟩]
      · rcases cl4 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨11, by decide, rfl⟩]
      · rcases cl5 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨12, by decide, rfl⟩, ⟨13, by decide, rfl⟩]
      · rcases cl6 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨15, by decide, rfl⟩]
      · rcases cl7 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨16, by decide, rfl⟩, ⟨17, by decide, rfl⟩]
      · rcases cl8 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨19, by decide, rfl⟩]
      · rcases cl9 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨20, by decide, rfl⟩, ⟨21, by decide, rfl⟩]
      · rcases cl10 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨22, by decide, rfl⟩]
      · rcases cl11 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨23, by decide, rfl⟩, ⟨24, by decide, rfl⟩]
      · rcases cl12 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨25, by decide, rfl⟩, ⟨26, by decide, rfl⟩]
      · rcases cl13 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨27, by decide, rfl⟩, ⟨28, by decide, rfl⟩]
      · rcases cl14 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨19, by decide, rfl⟩, ⟨29, by decide, rfl⟩]
      · rcases cl15 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨30, by decide, rfl⟩, ⟨31, by decide, rfl⟩]
      · rcases cl16 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨32, by decide, rfl⟩, ⟨33, by decide, rfl⟩]
      · rcases cl17 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨34, by decide, rfl⟩, ⟨35, by decide, rfl⟩]
      · rcases cl18 w hw with rfl | rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨36, by decide, rfl⟩,
          ⟨37, by decide, rfl⟩]
      · rcases cl19 w hw with rfl | rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨38, by decide, rfl⟩,
          ⟨39, by decide, rfl⟩]
      · rcases cl20 w hw with rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨40, by decide, rfl⟩, ⟨41, by decide, rfl⟩]
      · rcases cl21 w hw with rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨42, by decide, rfl⟩, ⟨43, by decide, rfl⟩]
    have hlay : ∀ i < 44, G.dist x (g i) = chartLayer i := by
      intro i hi
      interval_cases i
      exacts [dx, dy, dz, dc, dy4, dy5, dz6, dz7, dc8, dc9, du₁, d11, d12, d13, du₂, d15, d16, d17,
        hxh, hxk, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35,
        d36, d37, d38, d39, d40, d41, d42, d43]
    have hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
      intro i hi hni
      rw [show g 0 = x from rfl, hlay i hi]
      simp only [cl, List.mem_range, not_lt] at hni
      unfold chartLayer
      split_ifs <;> omega
    exact H.false_of_chart_labels g hErange hE hCl hfar (p := 18) (q := 19) (by omega)
      (by omega) rfl rfl ChartB2s.refuted
  · -- chart B2c: `h` is below `c8` and `k` below `c9`
    rw [e] at hckk
    obtain ⟨w19, h19, h19c, h19h, cl8⟩ :=
      exists_third_nbr (cub2 (by omega)) hcc8.symm hc8h (ne_of_apply_ne (G.dist x) (by omega))
    obtain ⟨w21, h21, h21c, h21k, cl9⟩ :=
      exists_third_nbr (cub2 (by omega)) hc9.symm hckk (ne_of_apply_ne (G.dist x) (by omega))
    have d19 : G.dist x w19 = 3 := dist_three_of_adj hc h2 b2 dc dc8 hcc8 h19 h19c
    have d21 : G.dist x w21 = 3 := dist_three_of_adj hc h2 b2 dc dc9 hc9 h21 h21c
    have n19u₁ : w19 ≠ u₁ := ne_of_parent_ne rfl b3 d19 dc8 dy4 h19 hy4u n_y4_c8.symm
    have n19u₂ : w19 ≠ u₂ := ne_of_parent_ne rfl b3 d19 dc8 dz6 h19 hz6u n_z6_c8.symm
    have n19k : w19 ≠ k := ne_of_parent_ne rfl b3 d19 dc8 dc9 h19 hckk hc9c8.symm
    have n21u₁ : w21 ≠ u₁ := ne_of_parent_ne rfl b3 d21 dc9 dy4 h21 hy4u n_c9_y4
    have n21u₂ : w21 ≠ u₂ := ne_of_parent_ne rfl b3 d21 dc9 dz6 h21 hz6u n_c9_z6
    have n21h : w21 ≠ h := ne_of_parent_ne rfl b3 d21 dc9 dc8 h21 hc8h hc9c8
    obtain ⟨r40, r41, -, hr40c9, hr40u, hr41c9, hr41u, hr40, hr41, cl20⟩ :=
      exists_two_more_nbrs H.dk hckk.symm hu₂.symm (ne_of_apply_ne (G.dist x) (by omega))
    have d40 : G.dist x r40 = 4 := dist_four_of_adj hc b3 dc9 hxk hckk hr40 hr40c9 (farK hr40 hr40u)
    have d41 : G.dist x r41 = 4 := dist_four_of_adj hc b3 dc9 hxk hckk hr41 hr41c9 (farK hr41 hr41u)
    obtain ⟨r38, r39, -, hr38c8, hr39c8, hr38, hr39, cl19⟩ :=
      exists_other_nbrs (H.cubic _ h19h n19k) h19.symm
    have d38 : G.dist x r38 = 4 := dist_four_of_adj hc b3 dc8 d19 h19 hr38 hr38c8
      (far d19 hr38 n19u₁ h19h n19u₂ n19k)
    have d39 : G.dist x r39 = 4 := dist_four_of_adj hc b3 dc8 d19 h19 hr39 hr39c8
      (far d19 hr39 n19u₁ h19h n19u₂ n19k)
    obtain ⟨r42, r43, -, hr42c9, hr43c9, hr42, hr43, cl21⟩ :=
      exists_other_nbrs (H.cubic _ n21h h21k) h21.symm
    have d42 : G.dist x r42 = 4 := dist_four_of_adj hc b3 dc9 d21 h21 hr42 hr42c9
      (far d21 hr42 n21u₁ n21h n21u₂ h21k)
    have d43 : G.dist x r43 = 4 := dist_four_of_adj hc b3 dc9 d21 h21 hr43 hr43c9
      (far d21 hr43 n21u₁ n21h n21u₂ h21k)
    -- the labelling by chart B2c
    let g : ℕ → V := fun i => [x, y, z, c, y4, y5, z6, z7, c8, c9, u₁, w11, w12, w13, u₂, w15, w16,
        w17, h, w19, k, w21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35,
        r36, r37, r38, r39, r40, r41, r42, r43].getD i x
    have hErange : ∀ e ∈ ChartB2c.E, e.1 < 44 ∧ e.2 < 44 := by decide
    have hE : ∀ e ∈ ChartB2c.E, G.Adj (g e.1) (g e.2) := by
      simp only [ChartB2c.E, tree, List.cons_append, List.nil_append, List.forall_mem_cons]
      exact ⟨hxy, hxz, hxc, hy4, hy5, hz6, hz7, hcc8, hc9, hy4u, h11, h12, h13, hz6u, h15, h16, h17,
        hc8h, h19, hckk, h21, hu₁, hu₂, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31,
        hr32, hr33, hr34, hr35, hr36, hr37, hr38, hr39, hr40, hr41, hr42, hr43,
        fun _ h => nomatch h⟩
    have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ ChartB2c.E ∨ (j, i) ∈ ChartB2c.E) ∧ w = g j := by
      intro i hi w hw
      simp only [cl, List.mem_range] at hi
      interval_cases i
      · rcases cl0 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]
      · rcases cl1 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
      · rcases cl2 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨6, by decide, rfl⟩, ⟨7, by decide, rfl⟩]
      · rcases cl3 w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, rfl⟩, ⟨8, by decide, rfl⟩, ⟨9, by decide, rfl⟩]
      · rcases cl4 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨11, by decide, rfl⟩]
      · rcases cl5 w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, rfl⟩, ⟨12, by decide, rfl⟩, ⟨13, by decide, rfl⟩]
      · rcases cl6 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨15, by decide, rfl⟩]
      · rcases cl7 w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, rfl⟩, ⟨16, by decide, rfl⟩, ⟨17, by decide, rfl⟩]
      · rcases cl8 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨19, by decide, rfl⟩]
      · rcases cl9 w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, rfl⟩, ⟨20, by decide, rfl⟩, ⟨21, by decide, rfl⟩]
      · rcases cl10 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨22, by decide, rfl⟩]
      · rcases cl11 w hw with rfl | rfl | rfl
        exacts [⟨4, by decide, rfl⟩, ⟨23, by decide, rfl⟩, ⟨24, by decide, rfl⟩]
      · rcases cl12 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨25, by decide, rfl⟩, ⟨26, by decide, rfl⟩]
      · rcases cl13 w hw with rfl | rfl | rfl
        exacts [⟨5, by decide, rfl⟩, ⟨27, by decide, rfl⟩, ⟨28, by decide, rfl⟩]
      · rcases cl14 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨20, by decide, rfl⟩, ⟨29, by decide, rfl⟩]
      · rcases cl15 w hw with rfl | rfl | rfl
        exacts [⟨6, by decide, rfl⟩, ⟨30, by decide, rfl⟩, ⟨31, by decide, rfl⟩]
      · rcases cl16 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨32, by decide, rfl⟩, ⟨33, by decide, rfl⟩]
      · rcases cl17 w hw with rfl | rfl | rfl
        exacts [⟨7, by decide, rfl⟩, ⟨34, by decide, rfl⟩, ⟨35, by decide, rfl⟩]
      · rcases cl18 w hw with rfl | rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨36, by decide, rfl⟩,
          ⟨37, by decide, rfl⟩]
      · rcases cl19 w hw with rfl | rfl | rfl
        exacts [⟨8, by decide, rfl⟩, ⟨38, by decide, rfl⟩, ⟨39, by decide, rfl⟩]
      · rcases cl20 w hw with rfl | rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨40, by decide, rfl⟩,
          ⟨41, by decide, rfl⟩]
      · rcases cl21 w hw with rfl | rfl | rfl
        exacts [⟨9, by decide, rfl⟩, ⟨42, by decide, rfl⟩, ⟨43, by decide, rfl⟩]
    have hlay : ∀ i < 44, G.dist x (g i) = chartLayer i := by
      intro i hi
      interval_cases i
      exacts [dx, dy, dz, dc, dy4, dy5, dz6, dz7, dc8, dc9, du₁, d11, d12, d13, du₂, d15, d16, d17,
        hxh, d19, hxk, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35,
        d36, d37, d38, d39, d40, d41, d42, d43]
    have hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
      intro i hi hni
      rw [show g 0 = x from rfl, hlay i hi]
      simp only [cl, List.mem_range, not_lt] at hni
      unfold chartLayer
      split_ifs <;> omega
    exact H.false_of_chart_labels g hErange hE hCl hfar (p := 18) (q := 20) (by omega)
      (by omega) rfl rfl ChartB2c.refuted

/-- **Case (b1).** If `x` sees `h` at distance three and `k` at distance four, its neighbours
`y ≠ z` far from both hubs cannot both see `h` at distance three (`false_of_common_flat`) nor both
see `k` (`eq_of_cone`); so one sees `h` and the other `k`, refuted by `false_of_b1_core`. -/
theorem false_of_b1 {x y z : V} (hxh : G.dist x h = 3) (hxk : G.dist x k = 4) (hyz : y ≠ z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hy1 : 3 ≤ G.dist h y) (hy2 : 3 ≤ G.dist k y)
    (hz1 : 3 ≤ G.dist h z) (hz2 : 3 ≤ G.dist k z) : False := by
  have hc := H.conn
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  obtain ⟨h1, h2, b2, b3, -⟩ := H.deficits_of_one hxh hxk
  rcases H.sees_hub hy1 hy2 with yh | yk <;> rcases H.sees_hub hz1 hz2 with zh | zk
  · obtain ⟨u, hu, du, hyu⟩ := exists_flat_nbr hc h1 h2 dy hxh yh
    obtain ⟨u', hu', du', hzu'⟩ := exists_flat_nbr hc h1 h2 dz hxh zh
    exact false_of_common_flat hc b2 b3 H.no8 dy dz hyz du du' hxh hyu hzu' hu hu'
  · exact H.false_of_b1_core hxh hxk hyz.symm hxz hxy hz1 hz2 hy1 hy2 zk yh
  · exact H.false_of_b1_core hxh hxk hyz hxy hxz hy1 hy2 hz1 hz2 yk zh
  · exact hyz (eq_of_cone hc b2 b3 H.no8 dy dz hxk yk zk)

/-- **Case (b2).** If `x` sees both hubs at distance three, its neighbours `y ≠ z` far from both
hubs cannot see the same hub at distance three (`false_of_common_flat`); so they see different
hubs, refuted by `false_of_b2_core` (for `H` or, with the hubs exchanged, `H.symm`). -/
theorem false_of_b2 {x y z : V} (hxh : G.dist x h = 3) (hxk : G.dist x k = 3) (hyz : y ≠ z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hy1 : 3 ≤ G.dist h y) (hy2 : 3 ≤ G.dist k y)
    (hz1 : 3 ≤ G.dist h z) (hz2 : 3 ≤ G.dist k z) : False := by
  have hc := H.conn
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  obtain ⟨h1, h2, b2, b3, -⟩ := H.deficits_of_both hxh hxk hxy hy1 hy2
  have common : ∀ {v}, G.dist x v = 3 → G.dist y v = 3 → G.dist z v = 3 → False :=
    fun hv hyv hzv => by
      obtain ⟨u, hu, du, hyu⟩ := exists_flat_nbr hc h1 h2 dy hv hyv
      obtain ⟨u', hu', du', hzu'⟩ := exists_flat_nbr hc h1 h2 dz hv hzv
      exact false_of_common_flat hc b2 b3 H.no8 dy dz hyz du du' hv hyu hzu' hu hu'
  rcases H.sees_hub hy1 hy2 with yh | yk <;> rcases H.sees_hub hz1 hz2 with zh | zk
  · exact common hxh yh zh
  · exact H.false_of_b2_core hxh hxk hyz hxy hxz hy1 hy2 hz1 hz2 yh zk
  · exact H.symm.false_of_b2_core hxk hxh hyz hxy hxz hy2 hy1 hz2 hz1 yk zh
  · exact common hxk yk zk

/-- **Order 44.** Under `Hyp`, a contradiction: take a vertex `x` far from both hubs with two far
neighbours (`exists_far_two_nbrs`); `x` sees no hub (case (a), `false_of_t0`), one hub
(`false_of_b1`, for `H` or `H.symm`) or both hubs (`false_of_b2`) at distance three. -/
theorem false_of_44 : False := by
  obtain ⟨x, y, z, hyz, hxy, hxz, hx1, hx2, hy1, hy2, hz1, hz2⟩ := H.exists_far_two_nbrs
  have e1 := H.diam.2 x h
  have e2 := H.diam.2 x k
  rw [SimpleGraph.dist_comm] at hx1 hx2
  rcases (show G.dist x h = 3 ∨ G.dist x h = 4 by omega) with xh | xh <;>
    rcases (show G.dist x k = 3 ∨ G.dist x k = 4 by omega) with xk | xk
  · exact H.false_of_b2 xh xk hyz hxy hxz hy1 hy2 hz1 hz2
  · exact H.false_of_b1 xh xk hyz hxy hxz hy1 hy2 hz1 hz2
  · exact H.symm.false_of_b1 xk xh hyz hxy hxz hy2 hy1 hz2 hz1
  · exact H.false_of_t0 xh xk

end Hyp

end TwoDegreeFour44

end MathProofs.ErdosGyarfas.DiameterFour
