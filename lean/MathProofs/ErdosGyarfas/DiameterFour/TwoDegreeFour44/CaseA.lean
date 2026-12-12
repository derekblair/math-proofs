import Mathlib.Tactic.IntervalCases
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Basic
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.All

/-!
# Two degree-four hubs at order 44: case (a) (PR #140, `two-degree-four/N42-N44-PROOF.md`)

Case (a) of the order-44 argument: no vertex `x` is at distance four from both hubs
(`Hyp.false_of_t0`). At such an `x` the excess `t(x)` would be zero, so the deficits add up to two
(`Hyp.identity`) and parents in layers two and three are unique. Either two vertices of layer four
have two parents (`false_of_a1`, a counting contradiction) or one edge lies inside layer three
(`false_of_a2`): then the graph is labelled by chart A with both hubs on the rim, a row refuted
by `ChartA.refuted`.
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

/-- **Case (a1): two rim folds.** At a W-root `x` seeing neither hub at distance three, with
unique parents in layers two and three, the surplus in layer four is not two. A vertex of layer
four with two parents lies below one neighbour `y` of `x` (`fold`), which then has a parent
surplus in its layer three, so `t(y) = 2`: both hubs are in the cone of `y`. Three parents, or two
such vertices (whose cones contain both hubs, so they are below the same `y`), give `y` surplus
two, more than its deficit allows. -/
theorem false_of_a1 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) (b4 : surplus G x 4 = 2) : False := by
  have hc := H.conn
  have wr : ∀ {y}, G.Adj x y → 3 ≤ G.dist h y ∧ 3 ≤ G.dist k y := fun {y} hy => by
    have t1 := dist_le_dist_add hc x y h
    have t2 := dist_le_dist_add hc x y k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hy] at t1 t2
    rw [SimpleGraph.dist_comm (u := h), SimpleGraph.dist_comm (u := k)]
    omega
  have s1 : ∀ {y}, G.Adj x y → surplus G y 3 ≤ 1 := fun {y} hy => by
    have := H.identity (wr hy).1 (wr hy).2
    have := H.excess_le y
    omega
  have two : ∀ {y}, G.Adj x y → 1 ≤ surplus G y 3 → G.dist y h = 3 := fun {y} hy hs => by
    have := H.identity (wr hy).1 (wr hy).2
    exact (H.both_of_excess (by omega)).1
  have d1 : ∀ {y}, G.Adj x y → G.dist x y = 1 := fun hy => SimpleGraph.dist_eq_one_iff_adj.mpr hy
  obtain ⟨r₁, hr₁, n₁⟩ := exists_two_le_nbrAt (rfl : 4 = 3 + 1) (by omega : 1 ≤ surplus G x 4)
  by_cases n3 : 3 ≤ nbrAt G x r₁ 3
  · obtain ⟨p₁, p₂, p₃, h12, h13, h23, d₁, d₂, d₃, a₁, a₂, a₃⟩ := exists_three_nbrAt n3
    obtain ⟨y, hy, hyr, e₁, e₂⟩ := fold hc b2 H.no8 hr₁ d₁ d₂ h12 a₁.symm a₂.symm
    obtain ⟨y', hy', hyr', -, e₃⟩ := fold hc b2 H.no8 hr₁ d₁ d₃ h13 a₁.symm a₃.symm
    obtain rfl := eq_of_cone hc b2 b3 H.no8 (d1 hy) (d1 hy') hr₁ hyr hyr'
    have := three_le_nbrAt e₁ e₂ e₃ a₁ a₂ a₃ h12 h13 h23
    have := sub_one_le_surplus (rfl : 3 = 2 + 1) hyr
    have := s1 hy
    omega
  · obtain ⟨r₂, hne, hr₂, n₂⟩ := exists_second (rfl : 4 = 3 + 1) hr₁ (by omega) (by omega)
    obtain ⟨p₁, p₂, h12, d₁, d₂, a₁, a₂⟩ := exists_two_nbrAt n₁
    obtain ⟨p₃, p₄, h34, d₃, d₄, a₃, a₄⟩ := exists_two_nbrAt n₂
    obtain ⟨y, hy, hyr, e₁, e₂⟩ := fold hc b2 H.no8 hr₁ d₁ d₂ h12 a₁.symm a₂.symm
    obtain ⟨y', hy', hyr', e₃, e₄⟩ := fold hc b2 H.no8 hr₂ d₃ d₄ h34 a₃.symm a₄.symm
    have m₁ := two_le_nbrAt e₁ e₂ a₁ a₂ h12
    have m₂ := two_le_nbrAt e₃ e₄ a₃ a₄ h34
    have yh := two hy (by have := sub_one_le_surplus (rfl : 3 = 2 + 1) hyr; omega)
    have yh' := two hy' (by have := sub_one_le_surplus (rfl : 3 = 2 + 1) hyr'; omega)
    obtain rfl := eq_of_cone hc b2 b3 H.no8 (d1 hy) (d1 hy') hxh yh yh'
    have := two_le_surplus (rfl : 3 = 2 + 1) (Ne.symm hne) hyr hyr' m₁ m₂
    have := s1 hy
    omega

/-- **Case (a2): one edge inside layer three.** At a W-root `x` seeing neither hub at distance
three whose only deficit is one edge `u v` inside layer three, `u` and `v` lie in different
branches (else the edge lies inside layer two of the branch root, a W-root with deficit at most
four), the neighbourhoods of layers `0` to `3` form chart A, and the hubs are two rim vertices: a
row of `ChartA.refuted`. -/
theorem false_of_a2 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (h3 : horiz G x 3 = 2)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) : False := by
  have hc := H.conn
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have cub : ∀ {w}, G.dist x w ≤ 3 → G.degree w = 3 := fun hw =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  have d1 : ∀ {w}, G.Adj x w → G.dist x w = 1 := fun hw => SimpleGraph.dist_eq_one_iff_adj.mpr hw
  -- the edge inside layer three
  obtain ⟨u, v, du, dv, huv⟩ := exists_adj_of_horiz_pos (G := G) (y := x) (i := 3) (by omega)
  have hor : ∀ {c d}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d → c = u ∨ c = v :=
    fun hcx hdx hcd => eq_or_eq_of_horiz_le_two (by omega) du dv hcx hdx huv hcd
  have hor' : ∀ {p w}, G.dist x p = 3 → G.Adj p w → p ≠ u → p ≠ v → G.dist x w ≠ 3 :=
    fun hp hpw hpu hpv e => (hor hp e hpw).elim hpu hpv
  -- the climbs of `u` and `v`
  obtain ⟨pu, hpuu, epu⟩ := exists_parent hc x (by omega : 0 < G.dist x u)
  obtain ⟨a, hapu, ea⟩ := exists_parent hc x (by omega : 0 < G.dist x pu)
  obtain ⟨pv, hpvv, epv⟩ := exists_parent hc x (by omega : 0 < G.dist x v)
  obtain ⟨b, hbpv, eb⟩ := exists_parent hc x (by omega : 0 < G.dist x pv)
  have dpu : G.dist x pu = 2 := by omega
  have dpv : G.dist x pv = 2 := by omega
  have da : G.dist x a = 1 := by omega
  have db : G.dist x b = 1 := by omega
  have hxa : G.Adj x a := SimpleGraph.dist_eq_one_iff_adj.mp da
  have hxb : G.Adj x b := SimpleGraph.dist_eq_one_iff_adj.mp db
  -- `u` and `v` are in different branches
  have hab : a ≠ b := by
    rintro rfl
    have ah : 3 ≤ G.dist h a := by
      have := dist_le_dist_add hc x a h
      rw [SimpleGraph.dist_comm]
      omega
    have ak : 3 ≤ G.dist k a := by
      have := dist_le_dist_add hc x a k
      rw [SimpleGraph.dist_comm]
      omega
    have au : ∀ {p w}, G.Adj a p → G.Adj p w → G.dist x w = 3 → G.dist a w = 2 := by
      intro p w hap hpw hw
      have t1 := dist_le_dist_add hc a p w
      have t2 := dist_le_dist_add hc x a w
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hap, SimpleGraph.dist_eq_one_iff_adj.mpr hpw] at t1
      omega
    have := two_le_horiz (au hapu hpuu du) (au hbpv hpvv dv) huv
    have := H.identity ah ak
    have := H.excess_le a
    omega
  have hxpu : x ≠ pu := ne_of_apply_ne (G.dist x) (by omega)
  have hxpv : x ≠ pv := ne_of_apply_ne (G.dist x) (by omega)
  have hau : a ≠ u := ne_of_apply_ne (G.dist x) (by omega)
  have hbv : b ≠ v := ne_of_apply_ne (G.dist x) (by omega)
  have hpuv : pu ≠ v := ne_of_apply_ne (G.dist x) (by omega)
  have hpvu : pv ≠ u := ne_of_apply_ne (G.dist x) (by omega)
  -- layers one and two
  obtain ⟨c, hxc, hca, hcb, cl0⟩ := exists_third_nbr (cub (by omega)) hxa hxb hab
  have dc : G.dist x c = 1 := d1 hxc
  obtain ⟨a5, ha5, ha5x, ha5pu, cl1⟩ := exists_third_nbr (cub (by omega)) hxa.symm hapu hxpu
  obtain ⟨b7, hb7, hb7x, hb7pv, cl2⟩ := exists_third_nbr (cub (by omega)) hxb.symm hbpv hxpv
  obtain ⟨c8, c9, -, hc8x, hc9x, hc8, hc9, cl3⟩ := exists_other_nbrs (cub (by omega)) hxc.symm
  have da5 : G.dist x a5 = 2 := dist_two_of_adj hc h1 da ha5 ha5x
  have db7 : G.dist x b7 = 2 := dist_two_of_adj hc h1 db hb7 hb7x
  have dc8 : G.dist x c8 = 2 := dist_two_of_adj hc h1 dc hc8 hc8x
  have dc9 : G.dist x c9 = 2 := dist_two_of_adj hc h1 dc hc9 hc9x
  have hpupv : pu ≠ pv := ne_of_parent_ne rfl b2 dpu da db hapu hbpv hab
  have ha5pv : a5 ≠ pv := ne_of_parent_ne rfl b2 da5 da db ha5 hbpv hab
  have hb7pu : b7 ≠ pu := ne_of_parent_ne rfl b2 db7 db da hb7 hapu hab.symm
  have hc8pu : c8 ≠ pu := ne_of_parent_ne rfl b2 dc8 dc da hc8 hapu hca
  have hc8pv : c8 ≠ pv := ne_of_parent_ne rfl b2 dc8 dc db hc8 hbpv hcb
  have hc9pu : c9 ≠ pu := ne_of_parent_ne rfl b2 dc9 dc da hc9 hapu hca
  have hc9pv : c9 ≠ pv := ne_of_parent_ne rfl b2 dc9 dc db hc9 hbpv hcb
  -- layer three
  obtain ⟨u1, hu1, hu1a, hu1u, cl4⟩ := exists_third_nbr (cub (by omega)) hapu.symm hpuu hau
  obtain ⟨w12, w13, -, h12a, h13a, h12, h13, cl5⟩ := exists_other_nbrs (cub (by omega)) ha5.symm
  obtain ⟨v1, hv1, hv1b, hv1v, cl6⟩ := exists_third_nbr (cub (by omega)) hbpv.symm hpvv hbv
  obtain ⟨w16, w17, -, h16b, h17b, h16, h17, cl7⟩ := exists_other_nbrs (cub (by omega)) hb7.symm
  obtain ⟨w18, w19, -, h18c, h19c, h18, h19, cl8⟩ := exists_other_nbrs (cub (by omega)) hc8.symm
  obtain ⟨w20, w21, -, h20c, h21c, h20, h21, cl9⟩ := exists_other_nbrs (cub (by omega)) hc9.symm
  have du1 : G.dist x u1 = 3 := dist_three_of_adj hc h2 b2 da dpu hapu hu1 hu1a
  have d12 : G.dist x w12 = 3 := dist_three_of_adj hc h2 b2 da da5 ha5 h12 h12a
  have d13 : G.dist x w13 = 3 := dist_three_of_adj hc h2 b2 da da5 ha5 h13 h13a
  have dv1 : G.dist x v1 = 3 := dist_three_of_adj hc h2 b2 db dpv hbpv hv1 hv1b
  have d16 : G.dist x w16 = 3 := dist_three_of_adj hc h2 b2 db db7 hb7 h16 h16b
  have d17 : G.dist x w17 = 3 := dist_three_of_adj hc h2 b2 db db7 hb7 h17 h17b
  have d18 : G.dist x w18 = 3 := dist_three_of_adj hc h2 b2 dc dc8 hc8 h18 h18c
  have d19 : G.dist x w19 = 3 := dist_three_of_adj hc h2 b2 dc dc8 hc8 h19 h19c
  have d20 : G.dist x w20 = 3 := dist_three_of_adj hc h2 b2 dc dc9 hc9 h20 h20c
  have d21 : G.dist x w21 = 3 := dist_three_of_adj hc h2 b2 dc dc9 hc9 h21 h21c
  have hu1v : u1 ≠ v := ne_of_parent_ne rfl b3 du1 dpu dpv hu1 hpvv hpupv
  have h12u : w12 ≠ u := ne_of_parent_ne rfl b3 d12 da5 dpu h12 hpuu ha5pu
  have h12v : w12 ≠ v := ne_of_parent_ne rfl b3 d12 da5 dpv h12 hpvv ha5pv
  have h13u : w13 ≠ u := ne_of_parent_ne rfl b3 d13 da5 dpu h13 hpuu ha5pu
  have h13v : w13 ≠ v := ne_of_parent_ne rfl b3 d13 da5 dpv h13 hpvv ha5pv
  have hv1u : v1 ≠ u := ne_of_parent_ne rfl b3 dv1 dpv dpu hv1 hpuu hpupv.symm
  have h16u : w16 ≠ u := ne_of_parent_ne rfl b3 d16 db7 dpu h16 hpuu hb7pu
  have h16v : w16 ≠ v := ne_of_parent_ne rfl b3 d16 db7 dpv h16 hpvv hb7pv
  have h17u : w17 ≠ u := ne_of_parent_ne rfl b3 d17 db7 dpu h17 hpuu hb7pu
  have h17v : w17 ≠ v := ne_of_parent_ne rfl b3 d17 db7 dpv h17 hpvv hb7pv
  have h18u : w18 ≠ u := ne_of_parent_ne rfl b3 d18 dc8 dpu h18 hpuu hc8pu
  have h18v : w18 ≠ v := ne_of_parent_ne rfl b3 d18 dc8 dpv h18 hpvv hc8pv
  have h19u : w19 ≠ u := ne_of_parent_ne rfl b3 d19 dc8 dpu h19 hpuu hc8pu
  have h19v : w19 ≠ v := ne_of_parent_ne rfl b3 d19 dc8 dpv h19 hpvv hc8pv
  have h20u : w20 ≠ u := ne_of_parent_ne rfl b3 d20 dc9 dpu h20 hpuu hc9pu
  have h20v : w20 ≠ v := ne_of_parent_ne rfl b3 d20 dc9 dpv h20 hpvv hc9pv
  have h21u : w21 ≠ u := ne_of_parent_ne rfl b3 d21 dc9 dpu h21 hpuu hc9pu
  have h21v : w21 ≠ v := ne_of_parent_ne rfl b3 d21 dc9 dpv h21 hpvv hc9pv
  -- the rim, labelled by parent slots
  obtain ⟨r22, hr22, hr22pu, hr22v, cl10⟩ := exists_third_nbr (cub (by omega)) hpuu.symm huv hpuv
  obtain ⟨r29, hr29, hr29pv, hr29u, cl14⟩ :=
      exists_third_nbr (cub (by omega)) hpvv.symm huv.symm hpvu
  have d22 : G.dist x r22 = 4 := dist_four_of_adj hc b3 dpu du hpuu hr22 hr22pu
    (fun e => (hor e du hr22.symm).elim (fun e' => hr22.ne e'.symm) hr22v)
  have d29 : G.dist x r29 = 4 := dist_four_of_adj hc b3 dpv dv hpvv hr29 hr29pv
    (fun e => (hor e dv hr29.symm).elim hr29u (fun e' => hr29.ne e'.symm))
  obtain ⟨r23, r24, -, hr23pu, hr24pu, hr23, hr24, cl11⟩ :=
    exists_other_nbrs (cub (by omega)) hu1.symm
  have d23 : G.dist x r23 = 4 :=
      dist_four_of_adj hc b3 dpu du1 hu1 hr23 hr23pu (hor' du1 hr23 hu1u hu1v)
  have d24 : G.dist x r24 = 4 :=
      dist_four_of_adj hc b3 dpu du1 hu1 hr24 hr24pu (hor' du1 hr24 hu1u hu1v)
  obtain ⟨r25, r26, -, hr25a5, hr26a5, hr25, hr26, cl12⟩ :=
    exists_other_nbrs (cub (by omega)) h12.symm
  have d25 : G.dist x r25 = 4 :=
      dist_four_of_adj hc b3 da5 d12 h12 hr25 hr25a5 (hor' d12 hr25 h12u h12v)
  have d26 : G.dist x r26 = 4 :=
      dist_four_of_adj hc b3 da5 d12 h12 hr26 hr26a5 (hor' d12 hr26 h12u h12v)
  obtain ⟨r27, r28, -, hr27a5, hr28a5, hr27, hr28, cl13⟩ :=
    exists_other_nbrs (cub (by omega)) h13.symm
  have d27 : G.dist x r27 = 4 :=
      dist_four_of_adj hc b3 da5 d13 h13 hr27 hr27a5 (hor' d13 hr27 h13u h13v)
  have d28 : G.dist x r28 = 4 :=
      dist_four_of_adj hc b3 da5 d13 h13 hr28 hr28a5 (hor' d13 hr28 h13u h13v)
  obtain ⟨r30, r31, -, hr30pv, hr31pv, hr30, hr31, cl15⟩ :=
    exists_other_nbrs (cub (by omega)) hv1.symm
  have d30 : G.dist x r30 = 4 :=
      dist_four_of_adj hc b3 dpv dv1 hv1 hr30 hr30pv (hor' dv1 hr30 hv1u hv1v)
  have d31 : G.dist x r31 = 4 :=
      dist_four_of_adj hc b3 dpv dv1 hv1 hr31 hr31pv (hor' dv1 hr31 hv1u hv1v)
  obtain ⟨r32, r33, -, hr32b7, hr33b7, hr32, hr33, cl16⟩ :=
    exists_other_nbrs (cub (by omega)) h16.symm
  have d32 : G.dist x r32 = 4 :=
      dist_four_of_adj hc b3 db7 d16 h16 hr32 hr32b7 (hor' d16 hr32 h16u h16v)
  have d33 : G.dist x r33 = 4 :=
      dist_four_of_adj hc b3 db7 d16 h16 hr33 hr33b7 (hor' d16 hr33 h16u h16v)
  obtain ⟨r34, r35, -, hr34b7, hr35b7, hr34, hr35, cl17⟩ :=
    exists_other_nbrs (cub (by omega)) h17.symm
  have d34 : G.dist x r34 = 4 :=
      dist_four_of_adj hc b3 db7 d17 h17 hr34 hr34b7 (hor' d17 hr34 h17u h17v)
  have d35 : G.dist x r35 = 4 :=
      dist_four_of_adj hc b3 db7 d17 h17 hr35 hr35b7 (hor' d17 hr35 h17u h17v)
  obtain ⟨r36, r37, -, hr36c8, hr37c8, hr36, hr37, cl18⟩ :=
    exists_other_nbrs (cub (by omega)) h18.symm
  have d36 : G.dist x r36 = 4 :=
      dist_four_of_adj hc b3 dc8 d18 h18 hr36 hr36c8 (hor' d18 hr36 h18u h18v)
  have d37 : G.dist x r37 = 4 :=
      dist_four_of_adj hc b3 dc8 d18 h18 hr37 hr37c8 (hor' d18 hr37 h18u h18v)
  obtain ⟨r38, r39, -, hr38c8, hr39c8, hr38, hr39, cl19⟩ :=
    exists_other_nbrs (cub (by omega)) h19.symm
  have d38 : G.dist x r38 = 4 :=
      dist_four_of_adj hc b3 dc8 d19 h19 hr38 hr38c8 (hor' d19 hr38 h19u h19v)
  have d39 : G.dist x r39 = 4 :=
      dist_four_of_adj hc b3 dc8 d19 h19 hr39 hr39c8 (hor' d19 hr39 h19u h19v)
  obtain ⟨r40, r41, -, hr40c9, hr41c9, hr40, hr41, cl20⟩ :=
    exists_other_nbrs (cub (by omega)) h20.symm
  have d40 : G.dist x r40 = 4 :=
      dist_four_of_adj hc b3 dc9 d20 h20 hr40 hr40c9 (hor' d20 hr40 h20u h20v)
  have d41 : G.dist x r41 = 4 :=
      dist_four_of_adj hc b3 dc9 d20 h20 hr41 hr41c9 (hor' d20 hr41 h20u h20v)
  obtain ⟨r42, r43, -, hr42c9, hr43c9, hr42, hr43, cl21⟩ :=
    exists_other_nbrs (cub (by omega)) h21.symm
  have d42 : G.dist x r42 = 4 :=
      dist_four_of_adj hc b3 dc9 d21 h21 hr42 hr42c9 (hor' d21 hr42 h21u h21v)
  have d43 : G.dist x r43 = 4 :=
      dist_four_of_adj hc b3 dc9 d21 h21 hr43 hr43c9 (hor' d21 hr43 h21u h21v)
  -- the labelling
  let g : ℕ → V := fun i => [x, a, b, c, pu, a5, pv, b7, c8, c9, u, u1, w12, w13, v, v1, w16,
      w17, w18, w19, w20, w21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35,
      r36, r37, r38, r39, r40, r41, r42, r43].getD i x
  have hErange : ∀ e ∈ ChartA.E, e.1 < 44 ∧ e.2 < 44 := by decide
  have hE : ∀ e ∈ ChartA.E, G.Adj (g e.1) (g e.2) := by
    simp only [ChartA.E, tree, List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨hxa, hxb, hxc, hapu, ha5, hbpv, hb7, hc8, hc9, hpuu, hu1, h12, h13, hpvv, hv1, h16,
      h17, h18, h19, h20, h21, huv, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30, hr31,
      hr32, hr33, hr34, hr35, hr36, hr37, hr38, hr39, hr40, hr41, hr42, hr43,
      fun _ h => nomatch h⟩
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ ChartA.E ∨ (j, i) ∈ ChartA.E) ∧ w = g j := by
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
      exacts [⟨4, by decide, rfl⟩, ⟨14, by decide, rfl⟩, ⟨22, by decide, rfl⟩]
    · rcases cl11 w hw with rfl | rfl | rfl
      exacts [⟨4, by decide, rfl⟩, ⟨23, by decide, rfl⟩, ⟨24, by decide, rfl⟩]
    · rcases cl12 w hw with rfl | rfl | rfl
      exacts [⟨5, by decide, rfl⟩, ⟨25, by decide, rfl⟩, ⟨26, by decide, rfl⟩]
    · rcases cl13 w hw with rfl | rfl | rfl
      exacts [⟨5, by decide, rfl⟩, ⟨27, by decide, rfl⟩, ⟨28, by decide, rfl⟩]
    · rcases cl14 w hw with rfl | rfl | rfl
      exacts [⟨6, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨29, by decide, rfl⟩]
    · rcases cl15 w hw with rfl | rfl | rfl
      exacts [⟨6, by decide, rfl⟩, ⟨30, by decide, rfl⟩, ⟨31, by decide, rfl⟩]
    · rcases cl16 w hw with rfl | rfl | rfl
      exacts [⟨7, by decide, rfl⟩, ⟨32, by decide, rfl⟩, ⟨33, by decide, rfl⟩]
    · rcases cl17 w hw with rfl | rfl | rfl
      exacts [⟨7, by decide, rfl⟩, ⟨34, by decide, rfl⟩, ⟨35, by decide, rfl⟩]
    · rcases cl18 w hw with rfl | rfl | rfl
      exacts [⟨8, by decide, rfl⟩, ⟨36, by decide, rfl⟩, ⟨37, by decide, rfl⟩]
    · rcases cl19 w hw with rfl | rfl | rfl
      exacts [⟨8, by decide, rfl⟩, ⟨38, by decide, rfl⟩, ⟨39, by decide, rfl⟩]
    · rcases cl20 w hw with rfl | rfl | rfl
      exacts [⟨9, by decide, rfl⟩, ⟨40, by decide, rfl⟩, ⟨41, by decide, rfl⟩]
    · rcases cl21 w hw with rfl | rfl | rfl
      exacts [⟨9, by decide, rfl⟩, ⟨42, by decide, rfl⟩, ⟨43, by decide, rfl⟩]
  have hlay : ∀ i < 44, G.dist x (g i) = chartLayer i := by
    intro i hi
    interval_cases i
    exacts [dx, da, db, dc, dpu, da5, dpv, db7, dc8, dc9, du, du1, d12, d13, dv, dv1, d16, d17,
      d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35,
      d36, d37, d38, d39, d40, d41, d42, d43]
  have hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    rw [show g 0 = x from rfl, hlay i hi]
    simp only [cl, List.mem_range, not_lt] at hni
    unfold chartLayer
    split_ifs <;> omega
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by norm_num) H.diam H.card
  obtain ⟨⟨p, hp⟩, hgp⟩ := hb.2 h
  obtain ⟨⟨q, hq⟩, hgq⟩ := hb.2 k
  change g p = h at hgp
  change g q = k at hgq
  have rim : ∀ {i}, i < 44 → G.dist x (g i) = 4 → 22 ≤ i := fun {i} hi e => by
    rw [hlay i hi] at e
    unfold chartLayer at e
    split_ifs at e <;> omega
  have hp22 := rim hp (by rw [hgp]; exact hxh)
  have hq22 := rim hq (by rw [hgq]; exact hxk)
  have hpq : p ≠ q := fun e => H.ne (by rw [← hgp, ← hgq, e])
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact H.false_of_chart_labels g hErange hE hCl hfar hp hq hgp hgq
      (ChartA.refuted p q hp22 hlt hq)
  · exact H.symm.false_of_chart_labels g hErange hE hCl hfar hq hp hgq hgp
      (ChartA.refuted q p hq22 hlt hp)

/-- **Case (a): no W-root sees neither hub at distance three.** At such a root the deficits add up
to two: either two rim folds (`false_of_a1`) or one edge inside layer three (`false_of_a2`). -/
theorem false_of_t0 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) : False := by
  have hw1 : 3 ≤ G.dist h x := by rw [SimpleGraph.dist_comm]; omega
  have hw2 : 3 ≤ G.dist k x := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity hw1 hw2
  have h0 := H.excess_eq_zero hxh hxk
  have n1 := horiz_ne_one (G := G) x 1
  have n2 := horiz_ne_one (G := G) x 2
  have n3 := horiz_ne_one (G := G) x 3
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  by_cases h3 : horiz G x 3 = 0
  · exact H.false_of_a1 hxh hxk b2 b3 (by omega)
  · exact H.false_of_a2 hxh hxk (by omega) (by omega) (by omega) b2 b3

end Hyp

end TwoDegreeFour44

end MathProofs.ErdosGyarfas.DiameterFour
