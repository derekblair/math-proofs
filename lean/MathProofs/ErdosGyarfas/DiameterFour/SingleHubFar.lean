import MathProofs.ErdosGyarfas.DiameterFour.Rooted

/-!
# Single hub of eccentricity four: orders 45 and 46 (PR #140, `single-hub/PROOF.md`)

**Theorem** (`SingleHubFar.card_le_44`). Let `G` be a finite simple graph of diameter at most
four with one vertex `h` of degree `D > 3`, all other vertices cubic, and a vertex at distance
four from `h`. If `G` has no `C₄` and no `C₈`, its order is at most `44`.

This is the "saturation, without a search" part of `single-hub/PROOF.md`. Call a vertex at
distance four from `h` *far*. Assume no `C₄` and no `C₈` and order `n ≥ 43` (`Hyp`; steps 1 and
2 serve the charts of orders `43` and `44` in `SingleHubCharts` too).

1. `Hyp.far_identity`: at a far root `x` the hub is not within distance three, so the deficit
   count of `Deficit` reads `n + 7 horiz₁ + 3 horiz₂ + horiz₃ + 10 b₂ + 4 b₃ + b₄ = 46`. Hence
   (`Hyp.far_tight`) no edge lies inside layers `1, 2` of `x`, layers `2, 3` have unique
   parents and `horiz₃ + b₄ = 46 - n ≤ 3`; at order `n ≥ 45` (`Hyp.far_tight₄₅`) no edge lies
   inside layer `3` either, and `b₄ = 46 - n ≤ 1`.
2. `Hyp.far_parent_unique`: a far vertex has exactly one neighbour at distance three from `h`:
   two would close a `C₄`, a `C₆` through the far vertex (`no_hexagon`) or a `C₈`. So a far
   vertex `x` has two far neighbours `y ≠ z` (`Hyp.exists_far_nbrs`).
3. `Hyp.no_far_rim_nbr` and `Hyp.degree_le_sum` (order `n ≥ 45`): every neighbour of `h` is at
   distance three from `x`, from `y` or from `z`. A neighbour `r` at distance four from all
   three would be cubic with a parent towards `x`, a neighbour at distance three from `y` and one
   from `z` (`exists_cone_nbr`, distinct by `eq_of_cone`), and `h`: four neighbours. So
   `D ≤ nbrAt x h 3 + nbrAt y h 3 + nbrAt z h 3`.
4. **Order 46** (`Hyp.false_of_46`): `b₄ = 0` at every far root, so each term is at most one and
   `D ≤ 3`.
5. **Order 45** (`Hyp.false_of_45`): each term is at most two, so `D ≤ 6`. The unique vertex of
   layer four of a far root `x` with two parents is `h` (`Hyp.two_le_nbrAt_hub`: otherwise it is
   cubic and the parents, the `C₈`, `C₄` and `C₆` exclusions leave it a fourth neighbour). The
   two geodesics from `x` to `h` then share their first edge `x p` and split
   (`Hyp.exists_fork`), so `p` is at distance three from `h` with two neighbours at distance two,
   and hence at most one far neighbour. Counting edges between layers two and three of `h`,
   `|L₃(h)| + |far| ≤ 2 |L₂(h)| ≤ 4D`, so `n ≤ 1 + 7D ≤ 43`.

No other step of `single-hub/PROOF.md` is used: orders `41`–`44` remain its enumeration.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

namespace SingleHubFar

variable {V : Type u} {G : SimpleGraph V}

/-- The hypotheses of `SingleHubGap` at orders at least `43`, with the negation of its
conclusion. -/
structure Hyp (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (h : V) : Prop where
  diam : DiamLE G 4
  deg : 3 < G.degree h
  cubic : ∀ v, v ≠ h → G.degree v = 3
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  big : 43 ≤ Fintype.card V

variable [Fintype V] [DecidableRel G.Adj] {h : V}

namespace Hyp

variable (H : Hyp G h)
include H

theorem conn : G.Connected := H.diam.1

theorem ne_of_far {x : V} (hx : G.dist h x = 4) {v : V} (hv : G.dist x v ≤ 3) : v ≠ h := by
  rintro rfl
  rw [SimpleGraph.dist_comm] at hv
  omega

/-- **Step 1.** The deficit count at a far root. -/
theorem far_identity {x : V} (hx : G.dist h x = 4) :
    Fintype.card V + 7 * horiz G x 1 + 3 * horiz G x 2 + horiz G x 3 +
        10 * surplus G x 2 + 4 * surplus G x 3 + surplus G x 4 = 46 := by
  have hi := deficit_identity H.conn (H.diam.2 x)
    (fun v hv => H.cubic v (H.ne_of_far hx (by omega)))
    (fun v hv => (H.cubic v (H.ne_of_far hx (by omega))).ge)
  have h0 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 0 :=
    sum_eq_zero fun u hu => by
      rw [H.cubic u (H.ne_of_far hx (by rw [mem_layer.mp hu])), Nat.sub_self]
  omega

/-- At a far root the deficits other than `horiz₃` and `b₄` vanish, and
`horiz₃ + b₄ = 46 - n ≤ 3`. -/
theorem far_tight {x : V} (hx : G.dist h x = 4) :
    horiz G x 1 = 0 ∧ horiz G x 2 = 0 ∧ surplus G x 2 = 0 ∧ surplus G x 3 = 0 ∧
      Fintype.card V + horiz G x 3 + surplus G x 4 = 46 := by
  have := H.far_identity hx
  have := H.big
  have := horiz_ne_one (G := G) x 2
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have h2 : horiz G x 2 = 0 := by omega
  exact ⟨h1, h2, b2, b3, by omega⟩

/-- At order `n ≥ 45` every deficit at a far root other than `b₄` vanishes, and
`b₄ = 46 - n ≤ 1`. -/
theorem far_tight₄₅ (hn : 45 ≤ Fintype.card V) {x : V} (hx : G.dist h x = 4) :
    horiz G x 1 = 0 ∧ horiz G x 2 = 0 ∧ horiz G x 3 = 0 ∧ surplus G x 2 = 0 ∧
      surplus G x 3 = 0 ∧ Fintype.card V + surplus G x 4 = 46 := by
  obtain ⟨h1, h2, b2, b3, e⟩ := H.far_tight hx
  have := horiz_ne_one (G := G) x 3
  exact ⟨h1, h2, by omega, b2, b3, by omega⟩

/-- **Step 2.** A far vertex has at most one neighbour at distance three from `h`. -/
theorem far_parent_unique {x p q : V} (hx : G.dist h x = 4) (hxp : G.Adj x p)
    (hxq : G.Adj x q) (hp : G.dist h p = 3) (hq : G.dist h q = 3) : p = q := by
  obtain ⟨h1, h2, b2, b3, -⟩ := H.far_tight hx
  by_contra hpq
  obtain ⟨p₁, hp₁, ep₁⟩ := exists_parent H.conn h (v := p) (by omega)
  obtain ⟨q₁, hq₁, eq₁⟩ := exists_parent H.conn h (v := q) (by omega)
  obtain ⟨p₂, hp₂, ep₂⟩ := exists_parent H.conn h (v := p₁) (by omega)
  obtain ⟨q₂, hq₂, eq₂⟩ := exists_parent H.conn h (v := q₁) (by omega)
  have hhp₂ : G.Adj h p₂ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hhq₂ : G.Adj h q₂ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  by_cases e₁ : p₁ = q₁
  · exact H.no4 (hasCycleOfLength_four hxp hp₁.symm (by rw [e₁]; exact hq₁) hxq.symm
      (ne_of_apply_ne (G.dist h) (by omega)) hpq)
  by_cases e₂ : p₂ = q₂
  · exact no_hexagon H.conn h1 h2 b2 b3 hxp hp₁.symm hp₂.symm (by rw [e₂]; exact hq₂) hq₁
      hxq.symm (by nodup_by neq_at (G.dist h))
  · exact H.no8 (hasCycleOfLength_eight hxp hp₁.symm hp₂.symm hhp₂.symm hhq₂ hq₂ hq₁ hxq.symm
      (by nodup_by neq_at (G.dist h)))

/-- A far vertex has two far neighbours. -/
theorem exists_far_nbrs {x : V} (hx : G.dist h x = 4) :
    ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ G.dist h y = 4 ∧ G.dist h z = 4 := by
  have xh : x ≠ h := by rintro rfl; simp at hx
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, -⟩ := exists_three_nbrs (H.cubic x xh)
  have d : ∀ {w}, G.Adj x w → G.dist h w = 3 ∨ G.dist h w = 4 := fun {w} hw => by
    have e := dist_adj_le H.conn h hw
    have := H.diam.2 h w
    omega
  have un : ∀ {w w'}, G.Adj x w → G.Adj x w' → G.dist h w = 3 → G.dist h w' = 3 → w = w' :=
    fun hw hw' e e' => H.far_parent_unique hx hw hw' e e'
  rcases d ha with ea | ea
  · rcases d hb with eb | eb
    · exact absurd (un ha hb ea eb) hab
    rcases d hc with ec | ec
    · exact absurd (un ha hc ea ec) hac
    exact ⟨b, c, hbc, hb, hc, eb, ec⟩
  · rcases d hb with eb | eb
    · rcases d hc with ec | ec
      · exact absurd (un hb hc eb ec) hbc
      exact ⟨a, c, hac, ha, hc, ea, ec⟩
    exact ⟨a, b, hab, ha, hb, ea, eb⟩

/-- **Step 3.** At a far root `x` with far neighbours `y ≠ z`, no neighbour of `h` is at
distance four from each of `x`, `y` and `z`. -/
theorem no_far_rim_nbr (hn : 45 ≤ Fintype.card V) {x y z r : V} (hx : G.dist h x = 4)
    (hy : G.dist h y = 4) (hz : G.dist h z = 4) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z)
    (hhr : G.Adj h r) (hxr : G.dist x r = 4) (hyr : G.dist y r = 4) (hzr : G.dist z r = 4) :
    False := by
  obtain ⟨h1, h2, h3, b2, b3, -⟩ := H.far_tight₄₅ hn hx
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  rw [SimpleGraph.dist_comm] at hx hy hz
  obtain ⟨p, hpr, hp⟩ := exists_parent H.conn x (v := r) (by omega)
  obtain ⟨a, har, hya, hxa⟩ := exists_cone_nbr H.conn (H.diam.2 x) h1 h2 h3 dy hxr hyr
  obtain ⟨b, hbr, hzb, hxb⟩ := exists_cone_nbr H.conn (H.diam.2 x) h1 h2 h3 dz hxr hzr
  have hab : a ≠ b := by
    rintro rfl
    exact hyz (eq_of_cone H.conn b2 b3 H.no8 dy dz hxa hya hzb)
  exact false_of_four_nbrs (H.cubic r hhr.ne.symm) hpr.symm har.symm hbr.symm hhr.symm
    (by nodup_by first | neq_at (G.dist x) | neq_at (G.dist y) | neq_at (G.dist z))

/-- Every neighbour of `h` is at distance three from `x`, `y` or `z`. -/
theorem degree_le_sum (hn : 45 ≤ Fintype.card V) {x y z : V} (hx : G.dist h x = 4)
    (hy : G.dist h y = 4) (hz : G.dist h z = 4) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : y ≠ z) :
    G.degree h ≤ nbrAt G x h 3 + nbrAt G y h 3 + nbrAt G z h 3 := by
  classical
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hx
  have hsub : G.neighborFinset h ⊆ ((layer G x 3).filter (G.Adj h) ∪
      (layer G y 3).filter (G.Adj h)) ∪ (layer G z 3).filter (G.Adj h) := by
    intro r hr
    rw [mem_neighborFinset] at hr
    simp only [mem_union, mem_nbrAt]
    have e := dist_adj_le H.conn x hr
    have rx := H.diam.2 x r
    have ry := H.diam.2 y r
    have rz := H.diam.2 z r
    have ty := dist_le_dist_add H.conn x y r
    have tz := dist_le_dist_add H.conn x z r
    by_cases e3 : G.dist x r = 3
    · exact Or.inl (Or.inl ⟨e3, hr⟩)
    by_cases ey : G.dist y r = 3
    · exact Or.inl (Or.inr ⟨ey, hr⟩)
    by_cases ez : G.dist z r = 3
    · exact Or.inr ⟨ez, hr⟩
    exact absurd (H.no_far_rim_nbr hn hx hy hz hxy hxz hyz hr (by omega) (by omega) (by omega))
      not_false
  have := card_le_card hsub
  have u1 := card_union_le (((layer G x 3).filter (G.Adj h) ∪
      (layer G y 3).filter (G.Adj h))) ((layer G z 3).filter (G.Adj h))
  have u2 := card_union_le ((layer G x 3).filter (G.Adj h)) ((layer G y 3).filter (G.Adj h))
  rw [card_neighborFinset_eq_degree] at this
  unfold nbrAt
  omega

/-- At a far root `w`, the hub has at most `b₄(w) + 1` neighbours at distance three from `w`. -/
theorem nbrAt_hub_le {w : V} (hw : G.dist h w = 4) :
    Fintype.card V + nbrAt G w h 3 ≤ 47 := by
  have := (H.far_tight hw).2.2.2.2
  have hwh : G.dist w h = 4 := by rw [SimpleGraph.dist_comm]; exact hw
  have := nbrAt_le_surplus_add_one (G := G) (x := w) (i := 3) (j := 4) rfl hwh
  omega

/-- **Step 4: order 46.** -/
theorem false_of_46 (hn : Fintype.card V = 46) {x : V} (hx : G.dist h x = 4) : False := by
  obtain ⟨y, z, hyz, hxy, hxz, hy, hz⟩ := H.exists_far_nbrs hx
  have := H.degree_le_sum (by omega) hx hy hz hxy hxz hyz
  have := H.nbrAt_hub_le hx
  have := H.nbrAt_hub_le hy
  have := H.nbrAt_hub_le hz
  have := H.deg
  omega

/-- A vertex `r` of layer four of a far root `x`, with two parents, is at distance four from each
far neighbour `w` of `x`. -/
theorem dist_nbr_eq_four {x w r p q : V} (hx : G.dist h x = 4) (hw : G.dist h w = 4)
    (hxw : G.Adj x w) (hxr : G.dist x r = 4) (hp : G.dist x p = 3) (hq : G.dist x q = 3)
    (hpr : G.Adj r p) (hqr : G.Adj r q) (hpq : p ≠ q) : G.dist w r = 4 := by
  obtain ⟨-, -, b2, b3, -⟩ := H.far_tight hx
  obtain ⟨wh1, wh2, wb2, wb3, -⟩ := H.far_tight hw
  have dw : G.dist x w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxw
  have tw := dist_le_dist_add H.conn x w r
  have := H.diam.2 w r
  by_contra hne
  have hwr : G.dist w r = 3 := by omega
  obtain ⟨u₁, u₂, hwu₁, hu₁u₂, hu₂r, eu₁, eu₂⟩ := exists_cone_path H.conn dw hxr hwr
  -- the other parent of `r`
  obtain ⟨p', hp', hp'r, hne'⟩ : ∃ p', G.dist x p' = 3 ∧ G.Adj r p' ∧ p' ≠ u₂ := by
    by_cases e : p = u₂
    · exact ⟨q, hq, hqr, fun e' => hpq (e.trans e'.symm)⟩
    · exact ⟨p, hp, hpr, e⟩
  obtain ⟨c', hc'p', ec'⟩ := exists_parent H.conn x (v := p') (by omega)
  obtain ⟨w', hw'c', ew'⟩ := exists_parent H.conn x (v := c') (by omega)
  have hxw' : G.Adj x w' := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hx0 : G.dist x x = 0 := SimpleGraph.dist_self
  by_cases ew : w' = w
  · subst ew
    by_cases ec : c' = u₁
    · subst ec
      exact H.no4 (hasCycleOfLength_four hu₂r.symm hu₁u₂.symm hc'p' hp'r.symm
        (ne_of_apply_ne (G.dist x) (by omega)) (Ne.symm hne'))
    · exact no_hexagon H.conn wh1 wh2 wb2 wb3 hwu₁ hu₁u₂ hu₂r hp'r hc'p'.symm hw'c'.symm
        (by nodup_by neq_at (G.dist x))
  · have hc : u₁ ≠ c' := by
      rintro rfl
      exact ew (eq_of_surplus_eq_zero rfl b2 eu₁ (by omega) dw hw'c' hwu₁)
    exact H.no8 (hasCycleOfLength_eight hxw hwu₁ hu₁u₂ hu₂r hp'r hc'p'.symm hw'c'.symm
      hxw'.symm (by nodup_by neq_at (G.dist x)))

/-- **Step 5a.** At order `45`, the hub has two neighbours at distance three from each far
root. -/
theorem two_le_nbrAt_hub (hn : Fintype.card V = 45) {x : V} (hx : G.dist h x = 4) :
    2 ≤ nbrAt G x h 3 := by
  obtain ⟨h1, h2, h3, b2, b3, b4⟩ := H.far_tight₄₅ (by omega) hx
  obtain ⟨r, hr, hr2⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
  by_cases hrh : r = h
  · rw [← hrh]; exact hr2
  exfalso
  obtain ⟨y, z, hyz, hxy, hxz, hy, hz⟩ := H.exists_far_nbrs hx
  obtain ⟨p, q, hpq, hp, hq, hpr, hqr⟩ := exists_two_nbrAt hr2
  have hyr := H.dist_nbr_eq_four hx hy hxy hr hp hq hpr hqr hpq
  have hzr := H.dist_nbr_eq_four hx hz hxz hr hp hq hpr hqr hpq
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  obtain ⟨a, har, hya, hxa⟩ := exists_cone_nbr H.conn (H.diam.2 x) h1 h2 h3 dy hr hyr
  obtain ⟨b, hbr, hzb, hxb⟩ := exists_cone_nbr H.conn (H.diam.2 x) h1 h2 h3 dz hr hzr
  have hab : a ≠ b := by
    rintro rfl
    exact hyz (eq_of_cone H.conn b2 b3 H.no8 dy dz hxa hya hzb)
  exact false_of_four_nbrs (H.cubic r hrh) hpr hqr har.symm hbr.symm
    (by nodup_by neq_at (G.dist x))

/-- **Step 5b: the fork.** At order `45`, every far vertex `x` has a neighbour `p` at distance
three from `h` with two neighbours at distance two from `h`. -/
theorem exists_fork (hn : Fintype.card V = 45) {x : V} (hx : G.dist h x = 4) :
    ∃ p, G.Adj x p ∧ G.dist h p = 3 ∧ 2 ≤ nbrAt G h p 2 := by
  obtain ⟨-, -, b2, -, -⟩ := H.far_tight hx
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hx
  obtain ⟨q₁, q₂, hq, eq₁, eq₂, hq₁, hq₂⟩ := exists_two_nbrAt (H.two_le_nbrAt_hub hn hx)
  obtain ⟨b₁, hb₁, eb₁⟩ := exists_parent H.conn x (v := q₁) (by omega)
  obtain ⟨b₂, hb₂, eb₂⟩ := exists_parent H.conn x (v := q₂) (by omega)
  obtain ⟨a₁, ha₁, ea₁⟩ := exists_parent H.conn x (v := b₁) (by omega)
  obtain ⟨a₂, ha₂, ea₂⟩ := exists_parent H.conn x (v := b₂) (by omega)
  have hxa₁ : G.Adj x a₁ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hxa₂ : G.Adj x a₂ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hx0 : G.dist x x = 0 := SimpleGraph.dist_self
  by_cases ea : a₁ = a₂
  · subst ea
    by_cases eb : b₁ = b₂
    · subst eb
      exact absurd (hasCycleOfLength_four hq₁ hb₁.symm hb₂ hq₂.symm
        (ne_of_apply_ne (G.dist x) (by omega)) hq) H.no4
    · have d1 : G.dist h q₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hq₁
      have d2 : G.dist h q₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hq₂
      have e1 := dist_adj_le H.conn h hb₁
      have e2 := dist_adj_le H.conn h hb₂
      have e3 := dist_adj_le H.conn h ha₁
      have e4 := dist_adj_le H.conn h ha₂
      have e5 := dist_adj_le H.conn h hxa₁
      refine ⟨a₁, hxa₁, by omega, two_le_nbrAt (p := b₁) (q := b₂) (by omega) (by omega)
        ha₁ ha₂ eb⟩
  · have hb : b₁ ≠ b₂ := by
      rintro rfl
      exact ea (eq_of_surplus_eq_zero rfl b2 (by omega) (by omega) (by omega) ha₁ ha₂)
    exact absurd (hasCycleOfLength_eight hxa₁ ha₁ hb₁ hq₁.symm hq₂ hb₂.symm ha₂.symm hxa₂.symm
      (by nodup_by neq_at (G.dist x))) H.no8

/-- **Step 5: order 45.** -/
theorem false_of_45 (hn : Fintype.card V = 45) {x : V} (hx : G.dist h x = 4) : False := by
  classical
  -- the hub has degree at most six
  obtain ⟨y, z, hyz, hxy, hxz, hy, hz⟩ := H.exists_far_nbrs hx
  have hd := H.degree_le_sum (by omega) hx hy hz hxy hxz hyz
  have := H.nbrAt_hub_le hx
  have := H.nbrAt_hub_le hy
  have := H.nbrAt_hub_le hz
  -- the layers of `h`
  have hn' := card_eq_sum_layers (H.diam.2 h)
  simp only [sum_range_succ, sum_range_zero, zero_add] at hn'
  have s0 : #(layer G h 0) = 1 := by rw [layer_zero H.conn]; rfl
  have s1 : #(layer G h 1) = G.degree h := by rw [layer_one, card_neighborFinset_eq_degree]
  have ne_h : ∀ {v i}, G.dist h v = i + 1 → v ≠ h := fun {v i} hv e => by
    rw [e, SimpleGraph.dist_self] at hv
    omega
  have s2 : #(layer G h 2) ≤ 2 * G.degree h := by
    have := card_layer_succ_le H.conn h (i := 1) le_rfl
    rwa [sum_degree_sub_one_of_cubic fun u hu => H.cubic u (ne_h (i := 0) (mem_layer.mp hu)),
      s1] at this
  -- edges between layers two and three of `h`
  set Pd := (layer G h 3).filter fun v => 2 ≤ nbrAt G h v 2 with hPd
  have c23 := sum_nbrAt_comm (G := G) h 2 3
  have up : ∑ u ∈ layer G h 2, nbrAt G h u 3 ≤ 2 * #(layer G h 2) := by
    rw [card_eq_sum_ones, mul_sum]
    refine sum_le_sum fun u hu => ?_
    have := degree_eq_nbrAt H.conn (x := h) (i := 1) (j := 2) (k := 3) rfl rfl (mem_layer.mp hu)
    have := one_le_nbrAt H.conn (x := h) (i := 1) (mem_layer.mp hu)
    have := H.cubic u (ne_h (i := 1) (mem_layer.mp hu))
    omega
  have low : #(layer G h 3) + #Pd ≤ ∑ v ∈ layer G h 3, nbrAt G h v 2 := by
    rw [hPd, card_eq_sum_ones, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have := one_le_nbrAt H.conn (x := h) (i := 2) (mem_layer.mp hv)
    split_ifs <;> omega
  -- far vertices inject into `Pd` through their forks
  have fp : #(layer G h 4) ≤ #Pd := by
    have dc := sum_card_filter_adj_comm (G := G) (layer G h 4) Pd
    have lo : #(layer G h 4) ≤ ∑ w ∈ layer G h 4, #(Pd.filter (G.Adj w)) := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun w hw => ?_
      obtain ⟨p, hwp, hp3, hp2⟩ := H.exists_fork hn (mem_layer.mp hw)
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_layer.mpr hp3, hp2⟩, hwp⟩⟩
    have hi : ∑ p ∈ Pd, #((layer G h 4).filter (G.Adj p)) ≤ #Pd := by
      rw [card_eq_sum_ones Pd]
      refine sum_le_sum fun p hp => ?_
      rw [hPd, mem_filter, mem_layer] at hp
      have := degree_eq_nbrAt H.conn (x := h) (i := 2) (j := 3) (k := 4) rfl rfl hp.1
      have := H.cubic p (ne_h (i := 2) hp.1)
      show nbrAt G h p 4 ≤ 1
      omega
    omega
  have := H.deg
  omega

end Hyp

/-- **Orders 45 and 46.** With a single hub `h` of degree greater than three, all other
vertices cubic, diameter at most four and a vertex at distance four from `h`, a graph with no
`C₄` and no `C₈` has order at most `44`. -/
theorem card_le_44 (hdiam : DiamLE G 4) (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) {x : V} (hx : G.dist h x = 4) : Fintype.card V ≤ 44 := by
  by_contra hbig
  have H : Hyp G h := ⟨hdiam, hdeg, hcub, no4, no8, by omega⟩
  have := H.far_identity hx
  rcases (show Fintype.card V = 45 ∨ Fintype.card V = 46 by omega) with hn | hn
  · exact H.false_of_45 hn hx
  · exact H.false_of_46 hn hx

end SingleHubFar

end MathProofs.ErdosGyarfas.DiameterFour
