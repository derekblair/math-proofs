import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs

/-!
# Two degree-four hubs: order 46 (PR #140, `two-degree-four/N46-PROOF.md`)

**Theorem** (`TwoDegreeFour46.false_of_46`). Let `G` have diameter at most four, two nonadjacent
vertices `h ≠ k` of degree four and all other vertices cubic. If `G` has no `C₄` and no `C₈`, its
order is not `46`.

Order `46` is two below the top order `48`, so by `false_of_sub_two` it suffices that every
W-root sees a hub at distance three. This file proves that (`Hyp.false_of_t0`), following the
"preliminary geometry" of `N46-PROOF.md`. Let `x` be a W-root seeing neither hub at distance three.
Then every deficit vanishes at `x` (`Hyp.wroot_zero`) and both hubs are in layer four.

* Every vertex of layer four lies in the *cone* of exactly one neighbour `c` of `x`: it is at
  distance three from `c` (`exists_cone`, `eq_of_cone`). A cubic vertex of layer four has, besides
  its parent, one neighbour in each other cone (`false_of_same_cone`), so a rim neighbour of a hub
  is not in the hub's cone (`Hyp.nbr_not_in_cone`). A hub has three rim neighbours
  (`Hyp.three_le_nbrAt`); a neighbour `c'` of `x` whose cone holds no hub is a W-root with all
  deficits zero, so a hub has at most one neighbour in the cone of `c'`.
* **Both hubs in one cone**: the three rim neighbours of `h` lie in the other two cones, at most
  one in each. Impossible.
* **Hubs in different cones** (`h` in the cone of `c_h`, `k` in that of `c_k`): `k` has two rim
  neighbours `a₁, a₂` in the cone of `c_h` (`Hyp.two_in_cone`). Their climbs from `c_h` meet in a
  vertex `p` of layer two and split there (else a `C₈` or a `C₄`), closing the hexagon
  `p q₁ a₁ k a₂ q₂`. As `p` is then not a W-root (`no_hexagon`), it is within distance two of `h`,
  so one of `q₁, q₂`, say `q₁`, is the parent of `h` (`Hyp.fork`). Symmetrically `k` and a rim
  neighbour `b` of `h` in the cone of `c_k` share a parent `Q`. Then
  `p q₁ h b Q k a₂ q₂` is a `C₈`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

namespace TwoDegreeFour46

variable {V : Type u} {G : SimpleGraph V}

/-- The hypotheses of `TwoDegreeFourGap` at order `46`, with the negation of `C₄` and `C₈`. -/
structure Hyp (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  ne : h ≠ k
  dh : G.degree h = 4
  dk : G.degree k = 4
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  nadj : ¬G.Adj h k
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 46

variable [Fintype V] [DecidableRel G.Adj] {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- The hypotheses are symmetric in the two hubs. -/
theorem symm : Hyp G k h :=
  ⟨H.diam, H.ne.symm, H.dk, H.dh, fun v hv hv' => H.cubic v hv' hv, fun e => H.nadj e.symm,
    H.no4, H.no8, H.card⟩

theorem conn : G.Connected := H.diam.1

/-- At a W-root the deficits add up to the degree excess at distance three. -/
theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 = ∑ u ∈ layer G w 3, (G.degree u - 3) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  have := H.card
  omega

/-- At a W-root there is no edge inside layers `1, 2` and parents in layers `2, 3` are unique. -/
theorem wroot {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    horiz G w 1 = 0 ∧ horiz G w 2 = 0 ∧ surplus G w 2 = 0 ∧ surplus G w 3 = 0 := by
  have hi := H.identity hw hw'
  have hx := sum_excess_two H.ne H.cubic
  have tx := (sum_excess_le (G := G) (layer G w 3)).trans (le_of_eq hx)
  rw [H.dh, H.dk] at tx
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- At a W-root seeing neither hub at distance three, every deficit vanishes. -/
theorem wroot_zero {w : V} (hw : G.dist w h = 4) (hw' : G.dist w k = 4) :
    horiz G w 1 = 0 ∧ horiz G w 2 = 0 ∧ horiz G w 3 = 0 ∧ surplus G w 2 = 0 ∧
      surplus G w 3 = 0 ∧ surplus G w 4 = 0 := by
  have hw1 : 3 ≤ G.dist h w := by rw [SimpleGraph.dist_comm]; omega
  have hw2 : 3 ≤ G.dist k w := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity hw1 hw2
  have h0 := sum_excess_eq_zero_of_notMem H.cubic (S := layer G w 3)
    (fun hm => by rw [mem_layer] at hm; omega) (fun hm => by rw [mem_layer] at hm; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A vertex at distance four from both hubs is cubic. -/
theorem cubic_of_four {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) :
    G.degree x = 3 :=
  H.cubic x (by rintro rfl; simp at hxh) (by rintro rfl; simp at hxk)

/-- A neighbour of `x` other than the cone of a vertex `u` of layer four is at distance four
from `u`. -/
theorem dist_eq_four_of_ne_cone {x z c u : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (hz : G.Adj x z) (hc : G.Adj x c) (hu : G.dist x u = 4) (hcu : G.dist c u = 3)
    (hzc : z ≠ c) : G.dist z u = 4 := by
  obtain ⟨-, -, -, b2, b3, -⟩ := H.wroot_zero hxh hxk
  have t := dist_le_dist_add H.conn x z u
  have := H.diam.2 z u
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz] at t
  have : G.dist z u ≠ 3 := fun e =>
    hzc (eq_of_cone H.conn b2 b3 H.no8 (SimpleGraph.dist_eq_one_iff_adj.mpr hz)
      (SimpleGraph.dist_eq_one_iff_adj.mpr hc) hu e hcu)
  omega

/-- **A hub's rim neighbours leave its cone.** At a W-root `x` seeing neither hub at distance
three, a neighbour `r` of `h` in layer four is not in the cone of `h`. -/
theorem nbr_not_in_cone {x y r : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (hy : G.Adj x y) (hyh : G.dist y h = 3) (hr : G.dist x r = 4) (hhr : G.Adj h r) :
    G.dist y r ≠ 3 := by
  obtain ⟨h1, h2, h3, b2, b3, -⟩ := H.wroot_zero hxh hxk
  have rc : G.degree r = 3 := H.cubic r hhr.ne.symm fun e => H.nadj (by rw [← e]; exact hhr)
  intro hyr
  exact false_of_same_cone H.conn H.diam.2 (H.cubic_of_four hxh hxk) h1 h2 h3 b2 b3 H.no8 hy hr
    rc hyr hxh hyh hhr.symm

/-- At a W-root `x` seeing neither hub at distance three, `h` has three neighbours in layer
four. -/
theorem three_le_nbrAt {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) :
    3 ≤ nbrAt G x h 4 := by
  obtain ⟨-, -, -, -, -, b4⟩ := H.wroot_zero hxh hxk
  have hd := degree_eq_nbrAt H.conn (x := x) (v := h) (i := 3) (j := 4) (k := 5) rfl rfl hxh
  have h3 := nbrAt_le_surplus_add_one (G := G) (x := x) (i := 3) (j := 4) rfl hxh
  have h5 : nbrAt G x h 5 = 0 := by
    unfold nbrAt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv
    rw [mem_layer] at hv
    have := H.diam.2 x v
    exfalso
    omega
  rw [H.dh] at hd
  omega

/-- **Two neighbours in the other cone.** At a W-root `x` seeing neither hub at distance three,
with `h` in the cone of `ch`, `k` in that of `ck ≠ ch` and `c₃` the third neighbour of `x`, the
hub `k` has two neighbours in layer four in the cone of `ch`: none in its own cone and at most one
in the cone of `c₃`, which holds no hub. -/
theorem two_in_cone {x ch ck c₃ : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (hch : G.dist ch h = 3) (hck : G.dist ck k = 3) (ach : G.Adj x ch) (ack : G.Adj x ck)
    (ac₃ : G.Adj x c₃) (h3h : c₃ ≠ ch) (h3k : c₃ ≠ ck)
    (hall : ∀ w, G.Adj x w → w = ch ∨ w = ck ∨ w = c₃) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ G.Adj a₁ k ∧ G.Adj a₂ k ∧ G.dist x a₁ = 4 ∧ G.dist x a₂ = 4 ∧
      G.dist ch a₁ = 3 ∧ G.dist ch a₂ = 3 := by
  classical
  have c3h := H.dist_eq_four_of_ne_cone hxh hxk ac₃ ach hxh hch h3h
  have c3k := H.dist_eq_four_of_ne_cone hxh hxk ac₃ ack hxk hck h3k
  obtain ⟨-, -, -, -, -, z3⟩ := H.wroot_zero c3h c3k
  have l3 := nbrAt_le_surplus_add_one (G := G) (x := c₃) (i := 3) (j := 4) rfl c3k
  have hk3 := H.symm.three_le_nbrAt hxk hxh
  have hsub : (layer G x 4).filter (G.Adj k) ⊆
      ((layer G x 4).filter (G.Adj k)).filter (fun r => G.dist ch r = 3) ∪
        (layer G c₃ 3).filter (G.Adj k) := by
    intro r hr
    simp only [mem_filter, mem_layer] at hr
    obtain ⟨y, hxy, hyr⟩ := exists_cone H.conn hr.1
    simp only [mem_union, mem_filter, mem_layer]
    rcases hall y hxy with e | e | e
    · exact Or.inl ⟨hr, e ▸ hyr⟩
    · exact ((H.symm.nbr_not_in_cone hxk hxh ack hck hr.1 hr.2) (e ▸ hyr)).elim
    · exact Or.inr ⟨e ▸ hyr, hr.2⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  unfold nbrAt at l3 hk3
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp (show 1 < #(((layer G x 4).filter
    (G.Adj k)).filter (fun r => G.dist ch r = 3)) by omega)
  simp only [mem_filter, mem_layer] at ha₁ ha₂
  exact ⟨a₁, a₂, hne, ha₁.1.2.symm, ha₂.1.2.symm, ha₁.1.1, ha₂.1.1, ha₁.2, ha₂.2⟩

/-- **The fork.** At a W-root `x` seeing neither hub at distance three, suppose `k` is at distance
four from the neighbour `c` of `x` and has two neighbours `a₁ ≠ a₂` in layer four in the cone of
`c`. Their climbs `c pᵢ qᵢ aᵢ` from `c` meet in layer two
(else a `C₈`) and split in layer three (else a `C₄`). The common vertex `p` lies on the hexagon
`p q₁ a₁ k a₂ q₂`, so it is not a W-root (`no_hexagon`); as it is far from `k`, it is within
distance two of `h`, and the parent of `h` is one of its two children. -/
theorem fork {x c a₁ a₂ : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) (hxc : G.Adj x c)
    (hck : G.dist c k = 4) (hne : a₁ ≠ a₂) (ha₁ : G.Adj a₁ k)
    (ha₂ : G.Adj a₂ k) (hx₁ : G.dist x a₁ = 4) (hx₂ : G.dist x a₂ = 4)
    (hc₁ : G.dist c a₁ = 3) (hc₂ : G.dist c a₂ = 3) :
    ∃ p q q' a a', G.Adj c p ∧ G.Adj p q ∧ G.Adj p q' ∧ G.Adj q h ∧ G.Adj q a ∧ G.Adj a k ∧
      G.Adj q' a' ∧ G.Adj a' k ∧ G.dist x p = 2 ∧ G.dist x q = 3 ∧ G.dist x q' = 3 ∧ q ≠ q' ∧
      G.dist c a = 3 ∧ G.dist c a' = 3 ∧ G.dist x a = 4 ∧ G.dist x a' = 4 := by
  obtain ⟨-, -, -, b2, b3, -⟩ := H.wroot_zero hxh hxk
  have dc : G.dist x c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxc
  obtain ⟨p₁, q₁, hcp₁, hpq₁, hqa₁, xp₁, xq₁⟩ := exists_cone_path H.conn dc hx₁ hc₁
  obtain ⟨p₂, q₂, hcp₂, hpq₂, hqa₂, xp₂, xq₂⟩ := exists_cone_path H.conn dc hx₂ hc₂
  -- the climbs meet in layer two
  have hp : p₁ = p₂ := by
    by_contra hp
    have hq : q₁ ≠ q₂ := by
      intro e
      rw [← e] at hpq₂
      exact hp (eq_of_surplus_eq_zero rfl b3 xq₁ xp₁ xp₂ hpq₁ hpq₂)
    exact H.no8 (hasCycleOfLength_eight hcp₁ hpq₁ hqa₁ ha₁ ha₂.symm hqa₂.symm hpq₂.symm
      hcp₂.symm (by nodup_by neq_at (G.dist x)))
  rw [← hp] at hcp₂ hpq₂ xp₂
  -- and split in layer three
  have hq : q₁ ≠ q₂ := by
    intro e
    rw [← e] at hqa₂
    exact H.no4 (hasCycleOfLength_four hqa₁ ha₁ ha₂.symm hqa₂.symm
      (ne_of_apply_ne (G.dist x) (by omega)) hne)
  -- `p₁` is not a W-root
  have hpk : 3 ≤ G.dist k p₁ := by
    have t := dist_le_dist_add H.conn c p₁ k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcp₁] at t
    rw [SimpleGraph.dist_comm]
    omega
  have hph : G.dist p₁ h ≤ 2 := by
    by_contra hfar
    have hph' : 3 ≤ G.dist h p₁ := by rw [SimpleGraph.dist_comm]; omega
    obtain ⟨g1, g2, g3, g4⟩ := H.wroot hph' hpk
    exact no_hexagon H.conn g1 g2 g3 g4 hpq₁ hqa₁ ha₁ ha₂.symm hqa₂.symm hpq₂.symm
      (by nodup_by neq_at (G.dist x))
  -- so the parent of `h` is a child of `p₁`
  have hph2 : G.dist p₁ h = 2 := by
    have t := dist_le_dist_add H.conn x p₁ h
    omega
  obtain ⟨q, hpq, hqh, -⟩ := exists_two_path H.conn hph2
  have xq : G.dist x q = 3 := by
    have e1 := dist_adj_le H.conn x hpq
    have e2 := dist_adj_le H.conn x hqh
    omega
  have pc : G.degree p₁ = 3 :=
    H.cubic p₁ (ne_of_apply_ne (G.dist x) (by omega)) (ne_of_apply_ne (G.dist x) (by omega))
  have hq12 : q = q₁ ∨ q = q₂ := by
    by_contra hno
    rw [not_or] at hno
    obtain ⟨n1, n2⟩ := hno
    exact false_of_four_nbrs pc hcp₁.symm hpq₁ hpq₂ hpq (by nodup_by neq_at (G.dist x))
  rcases hq12 with e | e
  · rw [e] at hqh
    exact ⟨p₁, q₁, q₂, a₁, a₂, hcp₁, hpq₁, hpq₂, hqh, hqa₁, ha₁, hqa₂, ha₂, xp₁, xq₁, xq₂, hq,
      hc₁, hc₂, hx₁, hx₂⟩
  · rw [e] at hqh
    exact ⟨p₁, q₂, q₁, a₂, a₁, hcp₁, hpq₂, hpq₁, hqh, hqa₂, ha₂, hqa₁, ha₁, xp₁, xq₂, xq₁,
      Ne.symm hq, hc₂, hc₁, hx₂, hx₁⟩

/-- **No W-root sees neither hub at distance three.** -/
theorem false_of_t0 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) : False := by
  classical
  obtain ⟨-, -, -, b2, b3, -⟩ := H.wroot_zero hxh hxk
  have xc := H.cubic_of_four hxh hxk
  have d : ∀ {z}, G.Adj x z → G.dist x z = 1 := fun hz => SimpleGraph.dist_eq_one_iff_adj.mpr hz
  obtain ⟨ch, ach, hch⟩ := exists_cone H.conn hxh
  obtain ⟨ck, ack, hck⟩ := exists_cone H.conn hxk
  by_cases hhk : ch = ck
  · -- both hubs in one cone: `h` has at most one rim neighbour in each other cone
    rw [← hhk] at ack hck
    obtain ⟨c₂, c₃, -, h2c, h3c, a₂, a₃, hall⟩ := exists_other_nbrs xc ach
    have e2h := H.dist_eq_four_of_ne_cone hxh hxk a₂ ach hxh hch h2c
    have e3h := H.dist_eq_four_of_ne_cone hxh hxk a₃ ach hxh hch h3c
    obtain ⟨-, -, -, -, -, z2⟩ :=
      H.wroot_zero e2h (H.dist_eq_four_of_ne_cone hxh hxk a₂ ach hxk hck h2c)
    obtain ⟨-, -, -, -, -, z3⟩ :=
      H.wroot_zero e3h (H.dist_eq_four_of_ne_cone hxh hxk a₃ ach hxk hck h3c)
    have l2 := nbrAt_le_surplus_add_one (G := G) (x := c₂) (i := 3) (j := 4) rfl e2h
    have l3 := nbrAt_le_surplus_add_one (G := G) (x := c₃) (i := 3) (j := 4) rfl e3h
    have hsub : (layer G x 4).filter (G.Adj h) ⊆
        (layer G c₂ 3).filter (G.Adj h) ∪ (layer G c₃ 3).filter (G.Adj h) := by
      intro r hr
      simp only [mem_filter, mem_layer] at hr
      obtain ⟨y, hxy, hyr⟩ := exists_cone H.conn hr.1
      simp only [mem_union, mem_filter, mem_layer]
      rcases hall y hxy with e | e | e
      · exact ((H.nbr_not_in_cone hxh hxk ach hch hr.1 hr.2) (e ▸ hyr)).elim
      · exact Or.inl ⟨e ▸ hyr, hr.2⟩
      · exact Or.inr ⟨e ▸ hyr, hr.2⟩
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have h3 := H.three_le_nbrAt hxh hxk
    unfold nbrAt at l2 l3 h3
    omega
  · -- the hubs in different cones: two forks close a `C₈`
    obtain ⟨c₃, a₃, h3h, h3k, hall⟩ := exists_third_nbr xc ach ack hhk
    have hck' := H.dist_eq_four_of_ne_cone hxh hxk ach ack hxk hck hhk
    have hch' := H.dist_eq_four_of_ne_cone hxh hxk ack ach hxh hch (Ne.symm hhk)
    obtain ⟨a₁, a₂, hne, ha₁, ha₂, hx₁, hx₂, hc₁, hc₂⟩ :=
      H.two_in_cone hxh hxk hch hck ach ack a₃ h3h h3k hall
    obtain ⟨b₁, b₂, hne', hb₁, hb₂, hy₁, hy₂, hd₁, hd₂⟩ :=
      H.symm.two_in_cone hxk hxh hck hch ack ach a₃ h3k h3h fun w hw => by
        rcases hall w hw with e | e | e <;> simp only [e, true_or, or_true]
    obtain ⟨p, q, q', -, a', hcp, hpq, hpq', hqh, -, -, hqa', hak', xp, xq, xq', hqq, -, hca', -,
      xa'⟩ := H.fork hxh hxk ach hck' hne ha₁ ha₂ hx₁ hx₂ hc₁ hc₂
    obtain ⟨P, Q, -, B, -, hcP, hPQ, -, hQk, hQB, hBh, -, -, -, xQ, -, -, hcB, -, xB, -⟩ :=
      H.symm.fork hxk hxh ack hch' hne' hb₁ hb₂ hy₁ hy₂ hd₁ hd₂
    -- the vertices of the octagon `p q h B Q k a' q'` are distinct
    have two : ∀ {c m n : V}, G.Adj c m → G.Adj m n → G.dist c n ≤ 2 := fun {c m n} hcm hmn => by
      have t := dist_le_dist_add H.conn c m n
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcm, SimpleGraph.dist_eq_one_iff_adj.mpr hmn] at t
      exact t
    have hk := H.ne
    have hqQ : q ≠ Q := fun e =>
      hhk (eq_of_dist_le_two H.conn b2 b3 (d ach) (d ack) xq (two hcp hpq)
        (by rw [e]; exact two hcP hPQ))
    have hq'Q : q' ≠ Q := fun e =>
      hhk (eq_of_dist_le_two H.conn b2 b3 (d ach) (d ack) xq' (two hcp hpq')
        (by rw [e]; exact two hcP hPQ))
    have hha' : h ≠ a' := fun e => H.nadj (by rw [e]; exact hak')
    have hBk : B ≠ k := fun e => H.nadj (by rw [← e]; exact hBh.symm)
    have hBa' : B ≠ a' := fun e =>
      hhk (eq_of_cone H.conn b2 b3 H.no8 (d ach) (d ack) xa' hca' (by rw [← e]; exact hcB))
    exact H.no8 (hasCycleOfLength_eight hpq hqh hBh.symm hQB.symm hQk hak'.symm hqa'.symm
      hpq'.symm (by nodup_by neq_at (G.dist x)))

/-- **Order 46.** -/
theorem false_of_46 : False := by
  have := H.card
  have := H.dh
  have := H.dk
  refine false_of_sub_two H.diam H.ne (by omega) (by omega) (by omega) H.cubic H.no8 (by omega)
    fun x hxh hxk => ?_
  by_contra hne
  rw [not_or] at hne
  have := H.diam.2 x h
  have := H.diam.2 x k
  rw [SimpleGraph.dist_comm] at hxh hxk
  exact H.false_of_t0 (x := x) (by omega) (by omega)

end Hyp

/-- **Two degree-four hubs, order 46** (`two-degree-four/N46-PROOF.md`). With two nonadjacent
vertices of degree four and all others cubic, a graph of diameter at most four with no `C₄` and
no `C₈` does not have order `46`. -/
theorem false_of_46 (hdiam : DiamLE G 4) (hk : h ≠ k) (dh : G.degree h = 4)
    (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) (nadj : ¬G.Adj h k)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8)
    (hn : Fintype.card V = 46) : False :=
  (Hyp.mk hdiam hk dh dk hcub nadj no4 no8 hn).false_of_46

end TwoDegreeFour46

end MathProofs.ErdosGyarfas.DiameterFour
