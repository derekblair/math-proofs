import MathProofs.ErdosGyarfas.DiameterFour.TreeChart

/-!
# Generic L2-horizontal charts (`horiz₂ = 2, b₂ = b₃ = 0`)

At a cubic root `x` with `horiz G x 1 = 0`, `horiz G x 2 = 2` (one undirected edge inside layer
two), `surplus G x 2 = 0`, and `surplus G x 3 = 0`, the closed radius-three ball has `20` vertices
(`0..19`) in one of two isomorphism types (`mode : Bool`):

* `mode = false` (Mode 0, sibling L2 edge `(4, 5)`): `4` and `5` have one layer-three child each
  (`10`, `11`), while `6, 7, 8, 9` have two each (`12..19`).
* `mode = true` (Mode 1, cross-branch L2 edge `(4, 6)`): `4` and `6` have one layer-three child
  each (`10`, `13`), while `5, 7, 8, 9` have two each (`11, 12`, `14, 15`, `16..19`).

This module provides:
* `IsL2Tree m G x f` and `exists_l2tree` (existence of one of the two labellings);
* Automorphism groups `l2Aut m code` (`256` elements for `false`, `64` for `true`) with
  `IsL2Tree.comp`;
* Parameterized chart builder `L2Chart.E m near hor folds` and `L2Chart.exists_labels`;
* Rim-fold geometry (`l2_fold_labels`, `nbrAt_le_two_of_l2tree`), distance lemmas
  (`l2_dist_ge_three_of_anc_ne`, `l2_dist_three_l3`, `l2_dist_three_rim`), and horizontal/fold
  extraction and transfer.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.L2Chart

open SimpleGraph Finset TreeChart

universe u

/-! ### Fixed radius-three structure -/

/-- The layer (`0..3`) of a label `i < 20`. -/
def l2layer (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i < 4 then 1 else if i < 10 then 2 else 3

/-- The unique tree parent of a label `i < 20`. -/
def l2par (m : Bool) (i : ℕ) : ℕ :=
  if m then
    [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9].getD i 0
  else
    [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9].getD i 0

/-- The first-neighbor branch (`1, 2, 3`) of a label `i < 20` (`0` for `0`). -/
def l2anc (m : Bool) (i : ℕ) : ℕ :=
  if i < 4 then i else if i < 10 then (i - 4) / 2 + 1 else (l2par m i - 4) / 2 + 1

/-- The unique horizontal edge inside layer two. -/
def l2edge (m : Bool) : ℕ × ℕ := if m then (4, 6) else (4, 5)

/-- The `20` edges of the closed radius-three ball (`19` tree edges + the L2 horizontal edge). -/
def l2tree (m : Bool) : List (ℕ × ℕ) :=
  ((List.range 19).map fun k => (l2par m (k + 1), k + 1)) ++ [l2edge m]

/-- Layer-three labels `10..19`. -/
def l2parents : List ℕ := (List.range 10).map (· + 10)

/-- Closed labels `0..19`. -/
def l2cl : List ℕ := List.range 20

/-- All `45` unordered layer-three pairs `(a, b)` with `10 ≤ a < b < 20`. -/
def l2AllHor : List (ℕ × ℕ) :=
  l2parents.flatMap fun a => (l2parents.filter fun b => a < b).map (a, ·)

/-- All valid rim-fold pairs `(u, v)` in mode `m`: same branch, distinct L2 parents. -/
def l2ValidFolds (m : Bool) : List (ℕ × ℕ) :=
  l2AllHor.filter fun e => l2anc m e.1 == l2anc m e.2 && l2par m e.1 != l2par m e.2

theorem mem_l2parents_iff {l : ℕ} : l ∈ l2parents ↔ 10 ≤ l ∧ l < 20 := by
  simp only [l2parents, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨l - 10, by omega, by omega⟩

theorem mem_l2AllHor_iff {a b : ℕ} : (a, b) ∈ l2AllHor ↔ 10 ≤ a ∧ a < b ∧ b < 20 := by
  simp only [l2AllHor, List.mem_flatMap, List.mem_map, List.mem_filter,
    mem_l2parents_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨a', ⟨ha1, ha2⟩, b', ⟨⟨hb1, hb2⟩, hab⟩, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨ha1, hab, hb2⟩
  · rintro ⟨ha, hab, hb⟩
    exact ⟨a, ⟨ha, by omega⟩, b, ⟨⟨by omega, hb⟩, hab⟩, rfl⟩

theorem l2AllHor_nodup : l2AllHor.Nodup := by decide +kernel
theorem l2ValidFolds_nodup (m : Bool) : (l2ValidFolds m).Nodup := by cases m <;> decide +kernel

theorem l2tree_spec (m : Bool) :
    ∀ e ∈ l2tree m, e.1 < e.2 ∧ e.2 < 20 ∧ (e = l2edge m ∨ e.1 = l2par m e.2) := by
  cases m <;> decide +kernel

theorem l2par_lt (m : Bool) : ∀ i < 20, 0 < i → l2par m i < i := by
  cases m <;> decide +kernel

theorem mem_l2tree_par (m : Bool) : ∀ i < 20, 0 < i → (l2par m i, i) ∈ l2tree m := by
  cases m <;> decide +kernel

theorem mem_l2tree_edge (m : Bool) : l2edge m ∈ l2tree m := by
  cases m <;> decide

/-! ### Labelling of the L2-horizontal ball -/

/-- `f` labels the radius-three L2-horizontal ball of type `m` at `x`. -/
structure IsL2Tree {V : Type u} (m : Bool) (G : SimpleGraph V) (x : V) (f : ℕ → V) : Prop where
  root : f 0 = x
  inj : ∀ i < 20, ∀ j < 20, f i = f j → i = j
  dist : ∀ i < 20, G.dist x (f i) = l2layer i
  adj : ∀ e ∈ l2tree m, G.Adj (f e.1) (f e.2)
  nbr : ∀ i < 10, ∀ w, G.Adj (f i) w → ∃ j < 20, ((i, j) ∈ l2tree m ∨ (j, i) ∈ l2tree m) ∧ w = f j
  up : ∀ i, 10 ≤ i → i < 20 → ∀ w, G.Adj (f i) w → G.dist x w = 2 → w = f (l2par m i)

namespace IsL2Tree

variable {V : Type u} {m : Bool} {G : SimpleGraph V} {x : V} {f : ℕ → V}

theorem ne (hL : IsL2Tree m G x f) {i j : ℕ} (hi : i < 20) (hj : j < 20) (hij : i ≠ j) :
    f i ≠ f j := fun e => hij (hL.inj i hi j hj e)

theorem dist_three (hL : IsL2Tree m G x f) {i : ℕ} (hi : 10 ≤ i) (hi' : i < 20) :
    G.dist x (f i) = 3 := by
  rw [hL.dist i hi']; unfold l2layer; split_ifs <;> omega

theorem dist_two (hL : IsL2Tree m G x f) {i : ℕ} (hi : 4 ≤ i) (hi' : i < 10) :
    G.dist x (f i) = 2 := by
  rw [hL.dist i (by omega)]; unfold l2layer; split_ifs <;> omega

theorem dist_one (hL : IsL2Tree m G x f) {i : ℕ} (hi : 0 < i) (hi' : i < 4) :
    G.dist x (f i) = 1 := by
  rw [hL.dist i (by omega)]; unfold l2layer; split_ifs <;> omega

theorem adj_par (hL : IsL2Tree m G x f) {i : ℕ} (h0 : 0 < i) (hi : i < 20) :
    G.Adj (f (l2par m i)) (f i) :=
  hL.adj (l2par m i, i) (mem_l2tree_par m i hi h0)

theorem cover₁ (hL : IsL2Tree m G x f) {w : V} (dw : G.dist x w = 1) :
    ∃ i, 0 < i ∧ i < 4 ∧ f i = w := by
  have hxw : G.Adj (f 0) w := hL.root.symm ▸ SimpleGraph.dist_eq_one_iff_adj.mp dw
  obtain ⟨j, hj, hm, rfl⟩ := hL.nbr 0 (by decide) w hxw
  have hfin : ∀ j < 20, ((0, j) ∈ l2tree m ∨ (j, 0) ∈ l2tree m) → 0 < j ∧ j < 4 := by
    cases m <;> decide +kernel
  obtain ⟨h1, h2⟩ := hfin j hj hm
  exact ⟨j, h1, h2, rfl⟩

theorem cover₂ (hL : IsL2Tree m G x f) (hc : G.Connected) {w : V} (dw : G.dist x w = 2) :
    ∃ i, 4 ≤ i ∧ i < 10 ∧ f i = w := by
  obtain ⟨p, hpw, hp⟩ := exists_parent hc x (v := w) (by omega)
  obtain ⟨b, hb1, hb2, rfl⟩ := hL.cover₁ (by omega : G.dist x p = 1)
  obtain ⟨j, hj, hm, rfl⟩ := hL.nbr b (by omega) w hpw
  have hdj : l2layer j = 2 := (hL.dist j hj).symm.trans dw
  have h4 : 4 ≤ j ∧ j < 10 := by unfold l2layer at hdj; split_ifs at hdj <;> omega
  exact ⟨j, h4.1, h4.2, rfl⟩

theorem cover₃ (hL : IsL2Tree m G x f) (hc : G.Connected) {w : V} (dw : G.dist x w = 3) :
    ∃ i, 10 ≤ i ∧ i < 20 ∧ f i = w := by
  obtain ⟨p, hpw, hp⟩ := exists_parent hc x (v := w) (by omega)
  obtain ⟨q, hq1, hq2, rfl⟩ := hL.cover₂ hc (by omega : G.dist x p = 2)
  obtain ⟨j, hj, hm, rfl⟩ := hL.nbr q hq2 w hpw
  have hdj : l2layer j = 3 := (hL.dist j hj).symm.trans dw
  have h10 : 10 ≤ j := by unfold l2layer at hdj; split_ifs at hdj <;> omega
  exact ⟨j, h10, hj, rfl⟩

end IsL2Tree

/-! ### Existence of `IsL2Tree` -/

private theorem dist_three_of_adj_l2 {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : G.Connected) {x a p w : V}
    (b2 : surplus G x 2 = 0)
    (da : G.dist x a = 1) (dp : G.dist x p = 2) (hap : G.Adj a p) (hpw : G.Adj p w)
    (hwa : w ≠ a) (hw2 : G.dist x w ≠ 2) : G.dist x w = 3 := by
  have hd := dist_adj_le hc x hpw
  have hne1 : G.dist x w ≠ 1 := fun dw1 =>
    hwa (eq_of_surplus_eq_zero rfl b2 dp dw1 da hpw.symm hap)
  omega

private theorem l2par_same_layer2_false : ∀ a ∈ List.range 10, ∀ b ∈ List.range 10,
    4 ≤ a → 4 ≤ b → l2par false a = l2par false b →
    a = b ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨
    (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 8) := by decide

private theorem l2par_same_layer3_false : ∀ a ∈ l2parents, ∀ b ∈ l2parents,
    l2par false a = l2par false b →
    a = b ∨ (a = 12 ∧ b = 13) ∨ (a = 13 ∧ b = 12) ∨ (a = 14 ∧ b = 15) ∨ (a = 15 ∧ b = 14) ∨
    (a = 16 ∧ b = 17) ∨ (a = 17 ∧ b = 16) ∨ (a = 18 ∧ b = 19) ∨ (a = 19 ∧ b = 18) := by decide

private theorem l2par_same_layer2_true : ∀ a ∈ List.range 10, ∀ b ∈ List.range 10,
    4 ≤ a → 4 ≤ b → l2par true a = l2par true b →
    a = b ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨ (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) ∨
    (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 8) := by decide

private theorem l2par_same_layer3_true : ∀ a ∈ l2parents, ∀ b ∈ l2parents,
    l2par true a = l2par true b →
    a = b ∨ (a = 11 ∧ b = 12) ∨ (a = 12 ∧ b = 11) ∨ (a = 14 ∧ b = 15) ∨ (a = 15 ∧ b = 14) ∨
    (a = 16 ∧ b = 17) ∨ (a = 17 ∧ b = 16) ∨ (a = 18 ∧ b = 19) ∨ (a = 19 ∧ b = 18) := by decide

private theorem l2par_in_layer2 (m : Bool) :
    ∀ u ∈ l2parents, 4 ≤ l2par m u ∧ l2par m u < 10 := by
  cases m <;> decide

/-- **Existence.** At a cubic root `x` with `horiz₁ = 0`, `horiz₂ = 2`, `b₂ = 0`, `b₃ = 0`,
there exists a mode `m : Bool` and labelling `f` with `IsL2Tree m G x f`. -/
theorem exists_l2tree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) {x : V}
    (cub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 2) (b2 : surplus G x 2 = 0)
    (b3 : surplus G x 3 = 0) :
    ∃ (m : Bool) (f : ℕ → V), IsL2Tree m G x f := by
  classical
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have hxc : G.degree x = 3 := cub (by simp)
  -- Extract the unique undirected horizontal edge `{u₀, v₀}` inside layer 2
  have hex2 : ∃ u₀ v₀, G.dist x u₀ = 2 ∧ G.dist x v₀ = 2 ∧ G.Adj u₀ v₀ := by
    have hpos : 0 < horiz G x 2 := by omega
    unfold horiz at hpos
    obtain ⟨u₀, hu₀, hu₀pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu₀pos)
    rw [mem_layer] at hu₀; rw [mem_filter, mem_layer] at hv₀
    exact ⟨u₀, v₀, hu₀, hv₀.1, hv₀.2⟩
  obtain ⟨u₀, v₀, du₀, dv₀, huv₀⟩ := hex2
  have huniq2 : ∀ {a b : V}, G.dist x a = 2 → G.dist x b = 2 → G.Adj a b →
      (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀) := by
    intro a b da db hab
    rcases eq_or_eq_of_horiz_le_two (by omega : horiz G x 2 ≤ 2) du₀ dv₀ da db huv₀ hab with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      rcases eq_or_eq_of_horiz_le_two (by omega : horiz G x 2 ≤ 2) dv₀ du₀ db du₀ huv₀.symm hab.symm with h | h
      · exact h
      · exact absurd h hab.ne.symm
    · right; refine ⟨rfl, ?_⟩
      rcases eq_or_eq_of_horiz_le_two (by omega : horiz G x 2 ≤ 2) du₀ dv₀ db dv₀ huv₀ hab.symm with h | h
      · exact h
      · exact absurd h hab.ne.symm
  obtain ⟨p₁, hp₁u, hp₁d⟩ := exists_parent hc x (v := u₀) (by omega)
  obtain ⟨p₂, hp₂v, hp₂d⟩ := exists_parent hc x (v := v₀) (by omega)
  have dp₁ : G.dist x p₁ = 1 := by omega
  have dp₂ : G.dist x p₂ = 1 := by omega
  have hxp₁ : G.Adj x p₁ := SimpleGraph.dist_eq_one_iff_adj.mp dp₁
  have hxp₂ : G.Adj x p₂ := SimpleGraph.dist_eq_one_iff_adj.mp dp₂
  have hpar2 : ∀ {w a b : V}, G.dist x w = 2 → G.dist x a = 1 → G.dist x b = 1 →
      G.Adj a w → G.Adj b w → a = b :=
    fun dw da db haw hbw => eq_of_surplus_eq_zero rfl b2 dw da db haw hbw
  have hpar3 : ∀ {w a b : V}, G.dist x w = 3 → G.dist x a = 2 → G.dist x b = 2 →
      G.Adj a w → G.Adj b w → a = b :=
    fun dw da db haw hbw => eq_of_surplus_eq_zero rfl b3 dw da db haw hbw
  by_cases hsame : p₁ = p₂
  · -- Mode 0 (`m = false`): sibling L2 edge `(4, 5)` under `p₁ = f 1`
    subst hsame
    obtain ⟨q₂, q₃, hq₂₃, hq₂x, hq₃x, hxq₂, hxq₃, clx⟩ := exists_other_nbrs hxc hxp₁
    have dq₂ : G.dist x q₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxq₂
    have dq₃ : G.dist x q₃ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxq₃
    have clp₁ : ∀ w, G.Adj p₁ w → w = x ∨ w = u₀ ∨ w = v₀ := by
      have h3 := cub (by omega : G.dist x p₁ ≤ 2)
      have hne1 : x ≠ u₀ := ne_of_apply_ne (G.dist x) (by omega)
      have hne2 : x ≠ v₀ := ne_of_apply_ne (G.dist x) (by omega)
      have hne3 : u₀ ≠ v₀ := huv₀.ne
      have hs : ({x, u₀, v₀} : Finset V) ⊆ G.neighborFinset p₁ := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact (mem_neighborFinset ..).mpr hxp₁.symm
        · exact (mem_neighborFinset ..).mpr hp₁u
        · exact (mem_neighborFinset ..).mpr hp₂v
      have hcard : #({x, u₀, v₀} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
      have heq := Finset.eq_of_subset_of_card_le hs (by rw [card_neighborFinset_eq_degree, h3, hcard])
      intro w hw; have := heq ▸ (mem_neighborFinset ..).mpr hw
      simpa only [mem_insert, mem_singleton] using this
    obtain ⟨a₆, a₇, ha₆₇, ha₆x, ha₇x, hq₂a₆, hq₂a₇, clq₂⟩ := exists_other_nbrs (cub (by omega)) hxq₂.symm
    obtain ⟨a₈, a₉, ha₈₉, ha₈x, ha₉x, hq₃a₈, hq₃a₉, clq₃⟩ := exists_other_nbrs (cub (by omega)) hxq₃.symm
    have da₆ : G.dist x a₆ = 2 := dist_two_of_adj hc h1 dq₂ hq₂a₆ ha₆x
    have da₇ : G.dist x a₇ = 2 := dist_two_of_adj hc h1 dq₂ hq₂a₇ ha₇x
    have da₈ : G.dist x a₈ = 2 := dist_two_of_adj hc h1 dq₃ hq₃a₈ ha₈x
    have da₉ : G.dist x a₉ = 2 := dist_two_of_adj hc h1 dq₃ hq₃a₉ ha₉x
    -- Layer 3 vertices
    obtain ⟨c₀, hu₀c₀, hc₀p, hc₀v, clu₀⟩ := exists_third_nbr (cub (by omega)) hp₁u.symm huv₀
      (ne_of_apply_ne (G.dist x) (by omega))
    obtain ⟨c₁, hv₀c₁, hc₁p, hc₁u, clv₀⟩ := exists_third_nbr (cub (by omega)) hp₂v.symm huv₀.symm
      (ne_of_apply_ne (G.dist x) (by omega))
    obtain ⟨c₂, c₃, hc₂₃, hc₂q, hc₃q, ha₆c₂, ha₆c₃, cla₆⟩ := exists_other_nbrs (cub (by omega)) hq₂a₆.symm
    obtain ⟨c₄, c₅, hc₄₅, hc₄q, hc₅q, ha₇c₄, ha₇c₅, cla₇⟩ := exists_other_nbrs (cub (by omega)) hq₂a₇.symm
    obtain ⟨c₆, c₇, hc₆₇, hc₆q, hc₇q, ha₈c₆, ha₈c₇, cla₈⟩ := exists_other_nbrs (cub (by omega)) hq₃a₈.symm
    obtain ⟨c₈, c₉, hc₈₉, hc₈q, hc₉q, ha₉c₈, ha₉c₉, cla₉⟩ := exists_other_nbrs (cub (by omega)) hq₃a₉.symm
    have hnot2_u₀ : G.dist x c₀ ≠ 2 := fun h => by
      rcases huniq2 du₀ h hu₀c₀ with ⟨-, rfl⟩ | ⟨h', -⟩
      · exact hc₀v rfl
      · exact huv₀.ne h'
    have hnot2_v₀ : G.dist x c₁ ≠ 2 := fun h => by
      rcases huniq2 dv₀ h hv₀c₁ with ⟨h', -⟩ | ⟨-, rfl⟩
      · exact huv₀.ne.symm h'
      · exact hc₁u rfl
    have hnot2_other : ∀ {a p w : V}, G.dist x a = 1 → G.dist x p = 2 → p ≠ u₀ → p ≠ v₀ →
        G.Adj p w → G.dist x w ≠ 2 := fun _ dp hpu hpv hpw dw2 => by
      rcases huniq2 dp dw2 hpw with ⟨h1', -⟩ | ⟨h1', -⟩
      · exact hpu h1'
      · exact hpv h1'
    have hne_l2 : ∀ {p q : V}, G.dist x p = 2 → G.dist x q = 2 → ∀ {ap aq : V},
        G.dist x ap = 1 → G.dist x aq = 1 → ap ≠ aq → G.Adj ap p → G.Adj aq q → p ≠ q :=
      fun {_ _} dp _ {_ _} dap daq hne hap haq hpq => hne (hpar2 dp dap daq hap (hpq ▸ haq))
    have ha₆u : a₆ ≠ u₀ := hne_l2 da₆ du₀ dq₂ dp₁ hq₂x hq₂a₆ hp₁u
    have ha₆v : a₆ ≠ v₀ := hne_l2 da₆ dv₀ dq₂ dp₁ hq₂x hq₂a₆ hp₂v
    have ha₇u : a₇ ≠ u₀ := hne_l2 da₇ du₀ dq₂ dp₁ hq₂x hq₂a₇ hp₁u
    have ha₇v : a₇ ≠ v₀ := hne_l2 da₇ dv₀ dq₂ dp₁ hq₂x hq₂a₇ hp₂v
    have ha₈u : a₈ ≠ u₀ := hne_l2 da₈ du₀ dq₃ dp₁ hq₃x hq₃a₈ hp₁u
    have ha₈v : a₈ ≠ v₀ := hne_l2 da₈ dv₀ dq₃ dp₁ hq₃x hq₃a₈ hp₂v
    have ha₉u : a₉ ≠ u₀ := hne_l2 da₉ du₀ dq₃ dp₁ hq₃x hq₃a₉ hp₁u
    have ha₉v : a₉ ≠ v₀ := hne_l2 da₉ dv₀ dq₃ dp₁ hq₃x hq₃a₉ hp₂v
    have dc₀ : G.dist x c₀ = 3 := dist_three_of_adj_l2 hc b2 dp₁ du₀ hp₁u hu₀c₀ hc₀p hnot2_u₀
    have dc₁ : G.dist x c₁ = 3 := dist_three_of_adj_l2 hc b2 dp₁ dv₀ hp₂v hv₀c₁ hc₁p hnot2_v₀
    have dc₂ : G.dist x c₂ = 3 := dist_three_of_adj_l2 hc b2 dq₂ da₆ hq₂a₆ ha₆c₂ hc₂q (hnot2_other dq₂ da₆ ha₆u ha₆v ha₆c₂)
    have dc₃ : G.dist x c₃ = 3 := dist_three_of_adj_l2 hc b2 dq₂ da₆ hq₂a₆ ha₆c₃ hc₃q (hnot2_other dq₂ da₆ ha₆u ha₆v ha₆c₃)
    have dc₄ : G.dist x c₄ = 3 := dist_three_of_adj_l2 hc b2 dq₂ da₇ hq₂a₇ ha₇c₄ hc₄q (hnot2_other dq₂ da₇ ha₇u ha₇v ha₇c₄)
    have dc₅ : G.dist x c₅ = 3 := dist_three_of_adj_l2 hc b2 dq₂ da₇ hq₂a₇ ha₇c₅ hc₅q (hnot2_other dq₂ da₇ ha₇u ha₇v ha₇c₅)
    have dc₆ : G.dist x c₆ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₈ hq₃a₈ ha₈c₆ hc₆q (hnot2_other dq₃ da₈ ha₈u ha₈v ha₈c₆)
    have dc₇ : G.dist x c₇ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₈ hq₃a₈ ha₈c₇ hc₇q (hnot2_other dq₃ da₈ ha₈u ha₈v ha₈c₇)
    have dc₈ : G.dist x c₈ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₉ hq₃a₉ ha₉c₈ hc₈q (hnot2_other dq₃ da₉ ha₉u ha₉v ha₉c₈)
    have dc₉ : G.dist x c₉ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₉ hq₃a₉ ha₉c₉ hc₉q (hnot2_other dq₃ da₉ ha₉u ha₉v ha₉c₉)
    let f : ℕ → V := fun i =>
      [x, p₁, q₂, q₃, u₀, v₀, a₆, a₇, a₈, a₉, c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉].getD i x
    have hdist : ∀ i < 20, G.dist x (f i) = l2layer i := by
      intro i hi; interval_cases i
      exacts [dx, dp₁, dq₂, dq₃, du₀, dv₀, da₆, da₇, da₈, da₉, dc₀, dc₁, dc₂, dc₃, dc₄, dc₅, dc₆, dc₇, dc₈, dc₉]
    have hadj : ∀ e ∈ l2tree false, G.Adj (f e.1) (f e.2) := by
      intro e he
      simp only [l2tree, l2edge, List.mem_append, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨k, hk, rfl⟩ | rfl
      · interval_cases k
        exacts [hxp₁, hxq₂, hxq₃, hp₁u, hp₂v, hq₂a₆, hq₂a₇, hq₃a₈, hq₃a₉,
          hu₀c₀, hv₀c₁, ha₆c₂, ha₆c₃, ha₇c₄, ha₇c₅, ha₈c₆, ha₈c₇, ha₉c₈, ha₉c₉]
      · exact huv₀
    have hnbr : ∀ i < 10, ∀ w, G.Adj (f i) w →
        ∃ j < 20, ((i, j) ∈ l2tree false ∨ (j, i) ∈ l2tree false) ∧ w = f j := by
      intro i hi w hw; interval_cases i
      · rcases clx w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, Or.inl (by decide), rfl⟩, ⟨2, by decide, Or.inl (by decide), rfl⟩,
          ⟨3, by decide, Or.inl (by decide), rfl⟩]
      · rcases clp₁ w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨4, by decide, Or.inl (by decide), rfl⟩,
          ⟨5, by decide, Or.inl (by decide), rfl⟩]
      · rcases clq₂ w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨6, by decide, Or.inl (by decide), rfl⟩,
          ⟨7, by decide, Or.inl (by decide), rfl⟩]
      · rcases clq₃ w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨8, by decide, Or.inl (by decide), rfl⟩,
          ⟨9, by decide, Or.inl (by decide), rfl⟩]
      · rcases clu₀ w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, Or.inr (by decide), rfl⟩, ⟨5, by decide, Or.inl (by decide), rfl⟩,
          ⟨10, by decide, Or.inl (by decide), rfl⟩]
      · rcases clv₀ w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, Or.inr (by decide), rfl⟩, ⟨4, by decide, Or.inr (by decide), rfl⟩,
          ⟨11, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₆ w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, Or.inr (by decide), rfl⟩, ⟨12, by decide, Or.inl (by decide), rfl⟩,
          ⟨13, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₇ w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, Or.inr (by decide), rfl⟩, ⟨14, by decide, Or.inl (by decide), rfl⟩,
          ⟨15, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₈ w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, Or.inr (by decide), rfl⟩, ⟨16, by decide, Or.inl (by decide), rfl⟩,
          ⟨17, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₉ w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, Or.inr (by decide), rfl⟩, ⟨18, by decide, Or.inl (by decide), rfl⟩,
          ⟨19, by decide, Or.inl (by decide), rfl⟩]
    have hinj1 : ∀ i j, 0 < i → i < 4 → 0 < j → j < 4 → f i = f j → i = j := by
      intro i j hi1 hi2 hj1 hj2 heq
      interval_cases i <;> interval_cases j <;> first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    have hinj2 : ∀ i j, 4 ≤ i → i < 10 → 4 ≤ j → j < 10 → f i = f j → i = j := by
      intro i j hi1 hi2 hj1 hj2 heq
      have hp_eq : l2par false i = l2par false j := by
        have hpi := hpar2 (hdist i (by omega) ▸ by unfold l2layer; split_ifs <;> omega)
          (hdist (l2par false i) (by have := l2par_lt false i (by omega) (by omega); omega) ▸ by interval_cases i <;> decide)
          (hdist (l2par false j) (by have := l2par_lt false j (by omega) (by omega); omega) ▸ by interval_cases j <;> decide)
          (hadj (l2par false i, i) (mem_l2tree_par false i (by omega) (by omega)))
          (heq ▸ hadj (l2par false j, j) (mem_l2tree_par false j (by omega) (by omega)))
        exact hinj1 _ _ (by interval_cases i <;> decide) (by interval_cases i <;> decide)
          (by interval_cases j <;> decide) (by interval_cases j <;> decide) hpi
      rcases l2par_same_layer2_false i (List.mem_range.mpr hi2) j (List.mem_range.mpr hj2) hi1 hj1 hp_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd heq huv₀.ne
      · exact absurd heq huv₀.ne.symm
      · exact absurd heq ha₆₇
      · exact absurd heq ha₆₇.symm
      · exact absurd heq ha₈₉
      · exact absurd heq ha₈₉.symm
    have hinj : ∀ i < 20, ∀ j < 20, f i = f j → i = j := by
      intro i hi j hj heq
      have hlay : l2layer i = l2layer j := by rw [← hdist i hi, ← hdist j hj, heq]
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · exact hj0.symm
        · simp [l2layer, hj0] at hlay; split_ifs at hlay
      by_cases hi4 : i < 4
      · have hj1 : 0 < j ∧ j < 4 := by unfold l2layer at hlay; split_ifs at hlay <;> omega
        exact hinj1 i j (by omega) hi4 hj1.1 hj1.2 heq
      by_cases hi10 : i < 10
      · have hj2 : 4 ≤ j ∧ j < 10 := by unfold l2layer at hlay; split_ifs at hlay <;> omega
        exact hinj2 i j (by omega) hi10 hj2.1 hj2.2 heq
      · have hj3 : 10 ≤ j := by unfold l2layer at hlay; split_ifs at hlay <;> omega
        have hp_eq : l2par false i = l2par false j := by
          have hpi := hpar3 (hdist i hi ▸ by unfold l2layer; split_ifs; omega)
            (hdist (l2par false i) (by have := l2par_lt false i hi (by omega); omega) ▸ by interval_cases i <;> decide)
            (hdist (l2par false j) (by have := l2par_lt false j hj (by omega); omega) ▸ by interval_cases j <;> decide)
            (hadj (l2par false i, i) (mem_l2tree_par false i hi (by omega)))
            (heq ▸ hadj (l2par false j, j) (mem_l2tree_par false j hj (by omega)))
          exact hinj2 _ _ (by interval_cases i <;> decide) (by interval_cases i <;> decide)
            (by interval_cases j <;> decide) (by interval_cases j <;> decide) hpi
        rcases l2par_same_layer3_false i (mem_l2parents_iff.mpr ⟨by omega, hi⟩)
            j (mem_l2parents_iff.mpr ⟨hj3, hj⟩) hp_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd heq hc₂₃
        · exact absurd heq hc₂₃.symm
        · exact absurd heq hc₄₅
        · exact absurd heq hc₄₅.symm
        · exact absurd heq hc₆₇
        · exact absurd heq hc₆₇.symm
        · exact absurd heq hc₈₉
        · exact absurd heq hc₈₉.symm
    refine ⟨false, f, rfl, hinj, hdist, hadj, hnbr, ?_⟩
    intro i hi1 hi2 w hw dw
    exact hpar3 (hdist i hi2 ▸ by unfold l2layer; split_ifs <;> omega) dw
      (hdist (l2par false i) (by have := l2par_lt false i hi2 (by omega); omega) ▸ by interval_cases i <;> decide)
      hw.symm (hadj (l2par false i, i) (mem_l2tree_par false i hi2 (by omega)))
  · -- Mode 1 (`m = true`): cross-branch L2 edge `(4, 6)` between `p₁ = f 1` and `p₂ = f 2`
    obtain ⟨q₃, hxq₃, hq₃p₁, hq₃p₂, clx⟩ := exists_third_nbr hxc hxp₁ hxp₂ hsame
    have dq₃ : G.dist x q₃ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxq₃
    obtain ⟨a₅, hp₁a₅, ha₅x, ha₅u, clp₁⟩ := exists_third_nbr (cub (by omega)) hxp₁.symm hp₁u
      (ne_of_apply_ne (G.dist x) (by omega))
    obtain ⟨a₇, hp₂a₇, ha₇x, ha₇v, clp₂⟩ := exists_third_nbr (cub (by omega)) hxp₂.symm hp₂v
      (ne_of_apply_ne (G.dist x) (by omega))
    obtain ⟨a₈, a₉, ha₈₉, ha₈x, ha₉x, hq₃a₈, hq₃a₉, clq₃⟩ := exists_other_nbrs (cub (by omega)) hxq₃.symm
    have da₅ : G.dist x a₅ = 2 := dist_two_of_adj hc h1 dp₁ hp₁a₅ ha₅x
    have da₇ : G.dist x a₇ = 2 := dist_two_of_adj hc h1 dp₂ hp₂a₇ ha₇x
    have da₈ : G.dist x a₈ = 2 := dist_two_of_adj hc h1 dq₃ hq₃a₈ ha₈x
    have da₉ : G.dist x a₉ = 2 := dist_two_of_adj hc h1 dq₃ hq₃a₉ ha₉x
    -- Layer 3 vertices
    obtain ⟨c₀, hu₀c₀, hc₀p, hc₀v, clu₀⟩ := exists_third_nbr (cub (by omega)) hp₁u.symm huv₀
      (ne_of_apply_ne (G.dist x) (by omega))
    obtain ⟨c₁, c₂, hc₁₂, hc₁p, hc₂p, ha₅c₁, ha₅c₂, cla₅⟩ := exists_other_nbrs (cub (by omega)) hp₁a₅.symm
    obtain ⟨c₃, hv₀c₃, hc₃p, hc₃u, clv₀⟩ := exists_third_nbr (cub (by omega)) hp₂v.symm huv₀.symm
      (ne_of_apply_ne (G.dist x) (by omega))
    obtain ⟨c₄, c₅, hc₄₅, hc₄p, hc₅p, ha₇c₄, ha₇c₅, cla₇⟩ := exists_other_nbrs (cub (by omega)) hp₂a₇.symm
    obtain ⟨c₆, c₇, hc₆₇, hc₆q, hc₇q, ha₈c₆, ha₈c₇, cla₈⟩ := exists_other_nbrs (cub (by omega)) hq₃a₈.symm
    obtain ⟨c₈, c₉, hc₈₉, hc₈q, hc₉q, ha₉c₈, ha₉c₉, cla₉⟩ := exists_other_nbrs (cub (by omega)) hq₃a₉.symm
    have hnot2_u₀ : G.dist x c₀ ≠ 2 := fun h => by
      rcases huniq2 du₀ h hu₀c₀ with ⟨-, rfl⟩ | ⟨h', -⟩
      · exact hc₀v rfl
      · exact huv₀.ne h'
    have hnot2_v₀ : G.dist x c₃ ≠ 2 := fun h => by
      rcases huniq2 dv₀ h hv₀c₃ with ⟨h', -⟩ | ⟨-, rfl⟩
      · exact huv₀.ne.symm h'
      · exact hc₃u rfl
    have hnot2_other : ∀ {a p w : V}, G.dist x a = 1 → G.dist x p = 2 → p ≠ u₀ → p ≠ v₀ →
        G.Adj p w → G.dist x w ≠ 2 := fun _ dp hpu hpv hpw dw2 => by
      rcases huniq2 dp dw2 hpw with ⟨h1', -⟩ | ⟨h1', -⟩
      · exact hpu h1'
      · exact hpv h1'
    have hne_l2 : ∀ {p q : V}, G.dist x p = 2 → G.dist x q = 2 → ∀ {ap aq : V},
        G.dist x ap = 1 → G.dist x aq = 1 → ap ≠ aq → G.Adj ap p → G.Adj aq q → p ≠ q :=
      fun {_ _} dp _ {_ _} dap daq hne hap haq hpq => hne (hpar2 dp dap daq hap (hpq ▸ haq))
    have ha₅v : a₅ ≠ v₀ := hne_l2 da₅ dv₀ dp₁ dp₂ hsame hp₁a₅ hp₂v
    have ha₇u : a₇ ≠ u₀ := hne_l2 da₇ du₀ dp₂ dp₁ (Ne.symm hsame) hp₂a₇ hp₁u
    have ha₈u : a₈ ≠ u₀ := hne_l2 da₈ du₀ dq₃ dp₁ hq₃p₁ hq₃a₈ hp₁u
    have ha₈v : a₈ ≠ v₀ := hne_l2 da₈ dv₀ dq₃ dp₂ hq₃p₂ hq₃a₈ hp₂v
    have ha₉u : a₉ ≠ u₀ := hne_l2 da₉ du₀ dq₃ dp₁ hq₃p₁ hq₃a₉ hp₁u
    have ha₉v : a₉ ≠ v₀ := hne_l2 da₉ dv₀ dq₃ dp₂ hq₃p₂ hq₃a₉ hp₂v
    have dc₀ : G.dist x c₀ = 3 := dist_three_of_adj_l2 hc b2 dp₁ du₀ hp₁u hu₀c₀ hc₀p hnot2_u₀
    have dc₁ : G.dist x c₁ = 3 := dist_three_of_adj_l2 hc b2 dp₁ da₅ hp₁a₅ ha₅c₁ hc₁p (hnot2_other dp₁ da₅ ha₅u ha₅v ha₅c₁)
    have dc₂ : G.dist x c₂ = 3 := dist_three_of_adj_l2 hc b2 dp₁ da₅ hp₁a₅ ha₅c₂ hc₂p (hnot2_other dp₁ da₅ ha₅u ha₅v ha₅c₂)
    have dc₃ : G.dist x c₃ = 3 := dist_three_of_adj_l2 hc b2 dp₂ dv₀ hp₂v hv₀c₃ hc₃p hnot2_v₀
    have dc₄ : G.dist x c₄ = 3 := dist_three_of_adj_l2 hc b2 dp₂ da₇ hp₂a₇ ha₇c₄ hc₄p (hnot2_other dp₂ da₇ ha₇u ha₇v ha₇c₄)
    have dc₅ : G.dist x c₅ = 3 := dist_three_of_adj_l2 hc b2 dp₂ da₇ hp₂a₇ ha₇c₅ hc₅p (hnot2_other dp₂ da₇ ha₇u ha₇v ha₇c₅)
    have dc₆ : G.dist x c₆ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₈ hq₃a₈ ha₈c₆ hc₆q (hnot2_other dq₃ da₈ ha₈u ha₈v ha₈c₆)
    have dc₇ : G.dist x c₇ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₈ hq₃a₈ ha₈c₇ hc₇q (hnot2_other dq₃ da₈ ha₈u ha₈v ha₈c₇)
    have dc₈ : G.dist x c₈ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₉ hq₃a₉ ha₉c₈ hc₈q (hnot2_other dq₃ da₉ ha₉u ha₉v ha₉c₈)
    have dc₉ : G.dist x c₉ = 3 := dist_three_of_adj_l2 hc b2 dq₃ da₉ hq₃a₉ ha₉c₉ hc₉q (hnot2_other dq₃ da₉ ha₉u ha₉v ha₉c₉)
    let f : ℕ → V := fun i =>
      [x, p₁, p₂, q₃, u₀, a₅, v₀, a₇, a₈, a₉, c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉].getD i x
    have hdist : ∀ i < 20, G.dist x (f i) = l2layer i := by
      intro i hi; interval_cases i
      exacts [dx, dp₁, dp₂, dq₃, du₀, da₅, dv₀, da₇, da₈, da₉, dc₀, dc₁, dc₂, dc₃, dc₄, dc₅, dc₆, dc₇, dc₈, dc₉]
    have hadj : ∀ e ∈ l2tree true, G.Adj (f e.1) (f e.2) := by
      intro e he
      simp only [l2tree, l2edge, List.mem_append, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨k, hk, rfl⟩ | rfl
      · interval_cases k
        exacts [hxp₁, hxp₂, hxq₃, hp₁u, hp₁a₅, hp₂v, hp₂a₇, hq₃a₈, hq₃a₉,
          hu₀c₀, ha₅c₁, ha₅c₂, hv₀c₃, ha₇c₄, ha₇c₅, ha₈c₆, ha₈c₇, ha₉c₈, ha₉c₉]
      · exact huv₀
    have hnbr : ∀ i < 10, ∀ w, G.Adj (f i) w →
        ∃ j < 20, ((i, j) ∈ l2tree true ∨ (j, i) ∈ l2tree true) ∧ w = f j := by
      intro i hi w hw; interval_cases i
      · rcases clx w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, Or.inl (by decide), rfl⟩, ⟨2, by decide, Or.inl (by decide), rfl⟩,
          ⟨3, by decide, Or.inl (by decide), rfl⟩]
      · rcases clp₁ w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨4, by decide, Or.inl (by decide), rfl⟩,
          ⟨5, by decide, Or.inl (by decide), rfl⟩]
      · rcases clp₂ w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨6, by decide, Or.inl (by decide), rfl⟩,
          ⟨7, by decide, Or.inl (by decide), rfl⟩]
      · rcases clq₃ w hw with rfl | rfl | rfl
        exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨8, by decide, Or.inl (by decide), rfl⟩,
          ⟨9, by decide, Or.inl (by decide), rfl⟩]
      · rcases clu₀ w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, Or.inr (by decide), rfl⟩, ⟨6, by decide, Or.inl (by decide), rfl⟩,
          ⟨10, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₅ w hw with rfl | rfl | rfl
        exacts [⟨1, by decide, Or.inr (by decide), rfl⟩, ⟨11, by decide, Or.inl (by decide), rfl⟩,
          ⟨12, by decide, Or.inl (by decide), rfl⟩]
      · rcases clv₀ w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, Or.inr (by decide), rfl⟩, ⟨4, by decide, Or.inr (by decide), rfl⟩,
          ⟨13, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₇ w hw with rfl | rfl | rfl
        exacts [⟨2, by decide, Or.inr (by decide), rfl⟩, ⟨14, by decide, Or.inl (by decide), rfl⟩,
          ⟨15, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₈ w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, Or.inr (by decide), rfl⟩, ⟨16, by decide, Or.inl (by decide), rfl⟩,
          ⟨17, by decide, Or.inl (by decide), rfl⟩]
      · rcases cla₉ w hw with rfl | rfl | rfl
        exacts [⟨3, by decide, Or.inr (by decide), rfl⟩, ⟨18, by decide, Or.inl (by decide), rfl⟩,
          ⟨19, by decide, Or.inl (by decide), rfl⟩]
    have hinj1 : ∀ i j, 0 < i → i < 4 → 0 < j → j < 4 → f i = f j → i = j := by
      intro i j hi1 hi2 hj1 hj2 heq
      interval_cases i <;> interval_cases j <;> first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    have hinj2 : ∀ i j, 4 ≤ i → i < 10 → 4 ≤ j → j < 10 → f i = f j → i = j := by
      intro i j hi1 hi2 hj1 hj2 heq
      have hp_eq : l2par true i = l2par true j := by
        have hpi := hpar2 (hdist i (by omega) ▸ by unfold l2layer; split_ifs <;> omega)
          (hdist (l2par true i) (by have := l2par_lt true i (by omega) (by omega); omega) ▸ by interval_cases i <;> decide)
          (hdist (l2par true j) (by have := l2par_lt true j (by omega) (by omega); omega) ▸ by interval_cases j <;> decide)
          (hadj (l2par true i, i) (mem_l2tree_par true i (by omega) (by omega)))
          (heq ▸ hadj (l2par true j, j) (mem_l2tree_par true j (by omega) (by omega)))
        exact hinj1 _ _ (by interval_cases i <;> decide) (by interval_cases i <;> decide)
          (by interval_cases j <;> decide) (by interval_cases j <;> decide) hpi
      rcases l2par_same_layer2_true i (List.mem_range.mpr hi2) j (List.mem_range.mpr hj2) hi1 hj1 hp_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd heq ha₅u.symm
      · exact absurd heq ha₅u
      · exact absurd heq ha₇v.symm
      · exact absurd heq ha₇v
      · exact absurd heq ha₈₉
      · exact absurd heq ha₈₉.symm
    have hinj : ∀ i < 20, ∀ j < 20, f i = f j → i = j := by
      intro i hi j hj heq
      have hlay : l2layer i = l2layer j := by rw [← hdist i hi, ← hdist j hj, heq]
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj0 : j = 0
        · exact hj0.symm
        · simp [l2layer, hj0] at hlay; split_ifs at hlay
      by_cases hi4 : i < 4
      · have hj1 : 0 < j ∧ j < 4 := by unfold l2layer at hlay; split_ifs at hlay <;> omega
        exact hinj1 i j (by omega) hi4 hj1.1 hj1.2 heq
      by_cases hi10 : i < 10
      · have hj2 : 4 ≤ j ∧ j < 10 := by unfold l2layer at hlay; split_ifs at hlay <;> omega
        exact hinj2 i j (by omega) hi10 hj2.1 hj2.2 heq
      · have hj3 : 10 ≤ j := by unfold l2layer at hlay; split_ifs at hlay <;> omega
        have hp_eq : l2par true i = l2par true j := by
          have hpi := hpar3 (hdist i hi ▸ by unfold l2layer; split_ifs; omega)
            (hdist (l2par true i) (by have := l2par_lt true i hi (by omega); omega) ▸ by interval_cases i <;> decide)
            (hdist (l2par true j) (by have := l2par_lt true j hj (by omega); omega) ▸ by interval_cases j <;> decide)
            (hadj (l2par true i, i) (mem_l2tree_par true i hi (by omega)))
            (heq ▸ hadj (l2par true j, j) (mem_l2tree_par true j hj (by omega)))
          exact hinj2 _ _ (by interval_cases i <;> decide) (by interval_cases i <;> decide)
            (by interval_cases j <;> decide) (by interval_cases j <;> decide) hpi
        rcases l2par_same_layer3_true i (mem_l2parents_iff.mpr ⟨by omega, hi⟩)
            j (mem_l2parents_iff.mpr ⟨hj3, hj⟩) hp_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd heq hc₁₂
        · exact absurd heq hc₁₂.symm
        · exact absurd heq hc₄₅
        · exact absurd heq hc₄₅.symm
        · exact absurd heq hc₆₇
        · exact absurd heq hc₆₇.symm
        · exact absurd heq hc₈₉
        · exact absurd heq hc₈₉.symm
    refine ⟨true, f, rfl, hinj, hdist, hadj, hnbr, ?_⟩
    intro i hi1 hi2 w hw dw
    exact hpar3 (hdist i hi2 ▸ by unfold l2layer; split_ifs <;> omega) dw
      (hdist (l2par true i) (by have := l2par_lt true i hi2 (by omega); omega) ▸ by interval_cases i <;> decide)
      hw.symm (hadj (l2par true i, i) (mem_l2tree_par true i hi2 (by omega)))

/-! ### Automorphisms of `l2tree m` -/

/-- `σ` is an automorphism of `l2tree m` on `0..19` preserving root `0`, layers, and edges. -/
def IsL2Aut (m : Bool) (σ : ℕ → ℕ) : Prop :=
  σ 0 = 0 ∧
  (∀ i ∈ List.range 20, σ i < 20) ∧
  (∀ i ∈ List.range 20, l2layer (σ i) = l2layer i) ∧
  (∀ i ∈ List.range 20, ∀ j ∈ List.range 20, σ i = σ j → i = j) ∧
  (∀ e ∈ l2tree m, (σ e.1, σ e.2) ∈ l2tree m ∨ (σ e.2, σ e.1) ∈ l2tree m) ∧
  (∀ i ∈ List.range 10, ∀ j ∈ List.range 20,
    ((σ i, σ j) ∈ l2tree m ∨ (σ j, σ i) ∈ l2tree m) → ((i, j) ∈ l2tree m ∨ (j, i) ∈ l2tree m)) ∧
  (∀ i ∈ l2parents, σ (l2par m i) = l2par m (σ i))

theorem isL2Aut_id (m : Bool) : IsL2Aut m id := by
  cases m <;> (unfold IsL2Aut; decide +kernel)

theorem isL2Aut_comp {m : Bool} {σ τ : ℕ → ℕ} (hσ : IsL2Aut m σ) (hτ : IsL2Aut m τ) :
    IsL2Aut m (σ ∘ τ) := by
  obtain ⟨s0, s20, slay, sinj, sadj, snbr, spar⟩ := hσ
  obtain ⟨t0, t20, tlay, tinj, tadj, tnbr, tpar⟩ := hτ
  refine ⟨by simp [t0, s0],
    fun i hi => s20 (τ i) (List.mem_range.mpr (t20 i hi)),
    fun i hi => by simp only [Function.comp_apply]; rw [slay _ (List.mem_range.mpr (t20 i hi)), tlay i hi],
    fun i hi j hj e => tinj i hi j hj (sinj _ (List.mem_range.mpr (t20 i hi)) _ (List.mem_range.mpr (t20 j hj)) e),
    fun e he => by
      simp only [Function.comp_apply]
      rcases tadj e he with h | h
      · exact sadj _ h
      · exact (sadj _ h).symm,
    fun i hi j hj h => by
      simp only [Function.comp_apply] at h
      have hti : τ i < 10 := by
        have h1 := tlay i (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))
        have h2 := t20 i (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))
        have hi10 := List.mem_range.mp hi
        unfold l2layer at h1; split_ifs at h1 <;> omega
      exact tnbr i hi j hj (snbr _ (List.mem_range.mpr hti) _ (List.mem_range.mpr (t20 j hj)) h),
    fun i hi => by
      simp only [Function.comp_apply]
      have hti : τ i ∈ l2parents := by
        have h1 := tlay i (List.mem_range.mpr (mem_l2parents_iff.mp hi).2)
        have h2 := t20 i (List.mem_range.mpr (mem_l2parents_iff.mp hi).2)
        have h3 := (mem_l2parents_iff.mp hi).1
        rw [mem_l2parents_iff]
        unfold l2layer at h1; split_ifs at h1 <;> omega
      rw [tpar i hi, spar _ hti]⟩

/-- Composing `IsL2Tree m G x f` with an automorphism `σ` yields `IsL2Tree m G x (f ∘ σ)`. -/
theorem IsL2Tree.comp {V : Type u} {m : Bool} {G : SimpleGraph V} {x : V} {f : ℕ → V}
    (hL : IsL2Tree m G x f) {σ : ℕ → ℕ} (hσ : IsL2Aut m σ) : IsL2Tree m G x (f ∘ σ) := by
  obtain ⟨s0, s20, slay, sinj, sadj, snbr, spar⟩ := hσ
  have hlt : ∀ i < 20, σ i < 20 := fun i hi => s20 i (List.mem_range.mpr hi)
  have hsurj : ∀ k < 20, ∃ j < 20, σ j = k := by
    have hinj' : Set.InjOn σ (Finset.range 20 : Set ℕ) := fun a ha b hb e =>
      sinj a (List.mem_range.mpr (Finset.mem_range.mp ha)) b (List.mem_range.mpr (Finset.mem_range.mp hb)) e
    have hmaps : ∀ a ∈ Finset.range 20, σ a ∈ Finset.range 20 := fun a ha =>
      Finset.mem_range.mpr (hlt a (Finset.mem_range.mp ha))
    have hcard : #(Finset.image σ (Finset.range 20)) = #(Finset.range 20) :=
      Finset.card_image_of_injOn hinj'
    have hsub : Finset.image σ (Finset.range 20) ⊆ Finset.range 20 :=
      Finset.image_subset_iff.mpr hmaps
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro k hk
    have hm : k ∈ Finset.image σ (Finset.range 20) := by rw [heq]; exact Finset.mem_range.mpr hk
    obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp hm
    exact ⟨j, Finset.mem_range.mp hj, hjk⟩
  refine ⟨by simp [s0, hL.root],
    fun i hi j hj e => sinj i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
      (hL.inj (σ i) (hlt i hi) (σ j) (hlt j hj) e),
    fun i hi => by
      simp only [Function.comp_apply]
      rw [hL.dist (σ i) (hlt i hi), slay i (List.mem_range.mpr hi)],
    fun e he => by
      simp only [Function.comp_apply]
      rcases sadj e he with h | h
      · exact hL.adj _ h
      · exact (hL.adj _ h).symm,
    fun i hi w hw => by
      have hsi10 : σ i < 10 := by
        have h1 := slay i (List.mem_range.mpr (by omega)); have h2 := hlt i (by omega)
        unfold l2layer at h1; split_ifs at h1 <;> omega
      obtain ⟨k, hk, hmk, rfl⟩ := hL.nbr (σ i) hsi10 w hw
      obtain ⟨j, hj, rfl⟩ := hsurj k hk
      exact ⟨j, hj, snbr i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) hmk, rfl⟩,
    fun i hi1 hi2 w hw dw => by
      have hsi : 10 ≤ σ i ∧ σ i < 20 := by
        have h1 := slay i (List.mem_range.mpr hi2); have h2 := hlt i hi2
        unfold l2layer at h1; split_ifs at h1 <;> omega
      have hup := hL.up (σ i) hsi.1 hsi.2 w hw dw
      rw [← spar i (mem_l2parents_iff.mpr ⟨hi1, hi2⟩)] at hup
      exact hup⟩

/-! ### Explicit automorphism groups `l2Aut false` (`256`) and `l2Aut true` (`64`) -/

private def swapPair (a b i : ℕ) : ℕ := if i = a then b else if i = b then a else i

private def optA (code k : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if (code >>> k) % 2 = 1 then f i else i

private theorem isL2Aut_opt {m : Bool} {code k : ℕ} {f : ℕ → ℕ} (hf : IsL2Aut m f) :
    IsL2Aut m (optA code k f) := by
  unfold optA; split_ifs; exact hf; exact isL2Aut_id m

private def m0g0 (i : ℕ) : ℕ := match i with | 4 => 5 | 5 => 4 | 10 => 11 | 11 => 10 | _ => i
private def m0g1 (i : ℕ) : ℕ :=
  match i with
  | 2 => 3 | 3 => 2 | 6 => 8 | 7 => 9 | 8 => 6 | 9 => 7
  | 12 => 16 | 13 => 17 | 14 => 18 | 15 => 19 | 16 => 12 | 17 => 13 | 18 => 14 | 19 => 15 | _ => i
private def m0g2 (i : ℕ) : ℕ :=
  match i with | 6 => 7 | 7 => 6 | 12 => 14 | 13 => 15 | 14 => 12 | 15 => 13 | _ => i
private def m0g3 (i : ℕ) : ℕ :=
  match i with | 8 => 9 | 9 => 8 | 16 => 18 | 17 => 19 | 18 => 16 | 19 => 17 | _ => i

private def m1g0 (i : ℕ) : ℕ :=
  match i with
  | 1 => 2 | 2 => 1 | 4 => 6 | 6 => 4 | 5 => 7 | 7 => 5
  | 10 => 13 | 13 => 10 | 11 => 14 | 14 => 11 | 12 => 15 | 15 => 12 | _ => i
private def m1g3 (i : ℕ) : ℕ := m0g3 i

private theorem isL2Aut_m0g0 : IsL2Aut false m0g0 := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m0g1 : IsL2Aut false m0g1 := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m0g2 : IsL2Aut false m0g2 := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m0g3 : IsL2Aut false m0g3 := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m0g4 : IsL2Aut false (swapPair 12 13) := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m0g5 : IsL2Aut false (swapPair 14 15) := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m0g6 : IsL2Aut false (swapPair 16 17) := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m0g7 : IsL2Aut false (swapPair 18 19) := by unfold IsL2Aut; decide +kernel

private theorem isL2Aut_m1g0 : IsL2Aut true m1g0 := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m1g1 : IsL2Aut true (swapPair 11 12) := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m1g2 : IsL2Aut true (swapPair 14 15) := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m1g3 : IsL2Aut true m1g3 := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m1g4 : IsL2Aut true (swapPair 16 17) := by unfold IsL2Aut; decide +kernel
private theorem isL2Aut_m1g5 : IsL2Aut true (swapPair 18 19) := by unfold IsL2Aut; decide +kernel

/-- Automorphism group of `l2tree m`: `8`-bit (`256` elements) for `m = false` (edge `(4, 5)`),
`6`-bit (`64` elements) for `m = true` (edge `(4, 6)`). Order matches `l2Aut0` / `l2Aut1` in
`certgen.cpp`. -/
def l2Aut (m : Bool) (code : ℕ) : ℕ → ℕ :=
  if m then
    optA code 5 (swapPair 18 19) ∘
    optA code 4 (swapPair 16 17) ∘
    optA code 3 m1g3 ∘
    optA code 2 (swapPair 14 15) ∘
    optA code 1 (swapPair 11 12) ∘
    optA code 0 m1g0
  else
    optA code 7 (swapPair 18 19) ∘
    optA code 6 (swapPair 16 17) ∘
    optA code 5 (swapPair 14 15) ∘
    optA code 4 (swapPair 12 13) ∘
    optA code 3 m0g3 ∘
    optA code 2 m0g2 ∘
    optA code 1 m0g1 ∘
    optA code 0 m0g0

theorem isL2Aut_l2Aut (m : Bool) (code : ℕ) : IsL2Aut m (l2Aut m code) := by
  cases m <;> simp only [l2Aut, Bool.false_eq_true, ↓reduceIte]
  · exact isL2Aut_comp (isL2Aut_opt isL2Aut_m0g7) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m0g6) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m0g5) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m0g4) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m0g3) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m0g2) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m0g1) (isL2Aut_opt isL2Aut_m0g0)
  · exact isL2Aut_comp (isL2Aut_opt isL2Aut_m1g5) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m1g4) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m1g3) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m1g2) <|
      isL2Aut_comp (isL2Aut_opt isL2Aut_m1g1) (isL2Aut_opt isL2Aut_m1g0)

/-! ### Generic L2-horizontal chart builder and labelling -/

/-- Number of unique-parent rim children of layer-three label `l`. -/
def freshCap (near hor folds : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  2 + excessOf near l - pairDeg hor l - pairDeg folds l

/-- Ordered list of `(parent, slotIndex)` pairs for unique-parent rim vertices. -/
def freshSlots (near hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l2parents.flatMap fun l => (List.range (freshCap near hor folds l)).map (l, ·)

/-- Rim edges from fold vertices `20..20 + folds.length - 1`. -/
def foldEdges (folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  folds.zipIdx.flatMap fun ⟨(u, v), k⟩ => [(u, 20 + k), (v, 20 + k)]

/-- Rim edges from fresh vertices `20 + folds.length..`. -/
def freshEdges (near hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (freshSlots near hor folds).zipIdx.map fun ⟨(l, _), k⟩ => (l, 20 + folds.length + k)

/-- Full L2-horizontal chart edge list. -/
def E (m : Bool) (near hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l2tree m ++ hor ++ foldEdges folds ++ freshEdges near hor folds

/-- Branch (`1, 2, 3`) of a vertex label `k` in an L2 chart. -/
def rimBranch (m : Bool) (near hor folds : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  if k < 20 then l2anc m k
  else if k - 20 < folds.length then l2anc m (folds.getD (k - 20) (10, 10)).1
  else l2anc m ((freshSlots near hor folds).getD (k - 20 - folds.length) (10, 0)).1

/-- All rim labels `20..n-1`. -/
def allRim (n : ℕ) : List ℕ := (List.range (n - 20)).map (· + 20)

/-- Rim labels `20..n-1` belonging to branch `b ∈ {1, 2, 3}`. -/
def branchRim (m : Bool) (n : ℕ) (near hor folds : List (ℕ × ℕ)) (b : ℕ) : List ℕ :=
  (allRim n).filter fun k => rimBranch m near hor folds k = b

/-- Capacity feasibility check on `l2parents`. -/
def l2IsFeas (near hor folds : List (ℕ × ℕ)) : Bool :=
  l2parents.all fun l => pairDeg hor l + pairDeg folds l ≤ 2 + excessOf near l

theorem mem_freshSlots_iff {near hor folds : List (ℕ × ℕ)} {l j : ℕ} :
    (l, j) ∈ freshSlots near hor folds ↔ 10 ≤ l ∧ l < 20 ∧ j < freshCap near hor folds l := by
  simp only [freshSlots, List.mem_flatMap, List.mem_map, List.mem_range, mem_l2parents_iff]
  constructor
  · rintro ⟨l', ⟨h1, h2⟩, j', hj', h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨h1, h2, hj'⟩
  · rintro ⟨h1, h2, hj⟩
    exact ⟨l, ⟨h1, h2⟩, j, hj, rfl⟩

/-- **Generic L2-chart labelling.** Mirrors `TreeChart.exists_labels` on `0..19` + rim `20..n-1`. -/
theorem exists_labels {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hc : G.Connected) (hL : IsL2Tree m G x f)
    {n : ℕ} {near hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hdeg : ∀ l, 10 ≤ l → l < 20 → G.degree (f l) = 3 + excessOf near l)
    (hhor_nodup : hor.Nodup)
    (hhor_valid : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20)
    (hhor_adj : ∀ e ∈ hor, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 20 → G.Adj (f a) (f b) → (a, b) ∈ hor)
    (hr_nodup : (rlist.map Prod.fst).Nodup)
    (hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧
      l2anc m t.2.1 = l2anc m t.2.2 ∧ G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hr_le2 : ∀ r, G.dist x r = 4 → nbrAt G x r 3 ≤ 2)
    (hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst)
    (hn : 20 + rlist.length + (freshSlots near hor (rlist.map Prod.snd)).length = n) :
    let folds := rlist.map Prod.snd
    ∃ g : ℕ → V, (∀ i < 20, g i = f i) ∧
      (∀ e ∈ E m near hor folds, e.1 < n ∧ e.2 < n) ∧
      (∀ e ∈ E m near hor folds, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ l2cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ E m near hor folds ∨ (j, i) ∈ E m near hor folds) ∧ w = g j) ∧
      (∀ i < n, i ∉ l2cl → 4 ≤ G.dist (g 0) (g i)) ∧
      (∀ w, G.dist x w = 4 → ∃ i, 20 ≤ i ∧ i < n ∧ g i = w ∧
        (∀ l, 10 ≤ l → l < 20 → G.Adj (f l) w → rimBranch m near hor folds i = l2anc m l)) ∧
      (∀ w, G.dist x w = 4 → ∀ l, 10 ≤ l → l < 20 → G.Adj (f l) w → folds = [] →
        ∃ i, 20 ≤ i ∧ i < n ∧ g i = w ∧ (l, i) ∈ E m near hor folds) := by
  classical
  set folds := rlist.map Prod.snd
  have hflen : folds.length = rlist.length := List.length_map ..
  have hr_parents : ∀ t ∈ rlist, ∀ l, 10 ≤ l → l < 20 → G.Adj t.1 (f l) →
      l = t.2.1 ∨ l = t.2.2 := by
    intro t ht l hl hl' hal
    obtain ⟨dr, hu1, huv, hv2, -, au, av⟩ := hr_valid t ht
    have hle := hr_le2 t.1 dr
    by_contra hne
    rw [not_or] at hne
    have d1 : G.dist x (f t.2.1) = 3 := hL.dist_three hu1 (by omega)
    have d2 : G.dist x (f t.2.2) = 3 := hL.dist_three (by omega) hv2
    have dl : G.dist x (f l) = 3 := hL.dist_three hl hl'
    have n12 : f t.2.1 ≠ f t.2.2 := hL.ne (by omega) hv2 (by omega)
    have n1l : f t.2.1 ≠ f l := fun e => hne.1 (hL.inj _ (by omega) _ hl' e).symm
    have n2l : f t.2.2 ≠ f l := fun e => hne.2 (hL.inj _ hv2 _ hl' e).symm
    have h3 := three_le_nbrAt d1 d2 dl au av hal n12 n1l n2l
    omega
  let Fset : Finset V := (rlist.map Prod.fst).toFinset
  let HorN (l : ℕ) : Finset V :=
    ((hor.filter fun e => e.1 = l ∨ e.2 = l).map fun e => if e.1 = l then f e.2 else f e.1).toFinset
  let FoldN (l : ℕ) : Finset V :=
    ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).toFinset
  let Fresh (l : ℕ) : Finset V := (G.neighborFinset (f l)).filter fun w => G.dist x w = 4 ∧ w ∉ Fset
  have hHor_card : ∀ l, 10 ≤ l → l < 20 → #(HorN l) = pairDeg hor l := by
    intro l hl hl'
    unfold HorN pairDeg
    rw [List.toFinset_card_of_nodup]
    · exact List.length_map ..
    · refine (hhor_nodup.filter _).map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_filter] at he₁ he₂
      have hv1 := hhor_valid e₁ he₁.1
      have hv2 := hhor_valid e₂ he₂.1
      have h1 : e₁.1 = l ∨ e₁.2 = l := by simpa using he₁.2
      have h2 : e₂.1 = l ∨ e₂.2 = l := by simpa using he₂.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Prod.ext (h1.trans h2.symm) (hL.inj _ hv1.2.2 _ hv2.2.2 heq)
      · have hne2 : e₂.1 ≠ l := by omega
        simp only [h1, hne2, ↓reduceIte] at heq
        have := hL.inj _ hv1.2.2 _ (by omega) heq; omega
      · have hne1 : e₁.1 ≠ l := by omega
        simp only [hne1, h2, ↓reduceIte] at heq
        have := hL.inj _ (by omega) _ hv2.2.2 heq; omega
      · have hne1 : e₁.1 ≠ l := by omega
        have hne2 : e₂.1 ≠ l := by omega
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Prod.ext (hL.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
  have hFold_card : ∀ l, #(FoldN l) = pairDeg folds l := by
    intro l
    unfold FoldN pairDeg folds
    have hnd : ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).Nodup :=
      hr_nodup.sublist ((List.filter_sublist).map Prod.fst)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.filter_map]
    simp [Function.comp_def]
  have hHor_mem : ∀ {l}, 10 ≤ l → l < 20 → ∀ {w},
      w ∈ HorN l ↔ G.Adj (f l) w ∧ G.dist x w = 3 := by
    intro l hl hl' w
    simp only [HorN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, h1 | h1⟩, rfl⟩
      · have hv := hhor_valid e he; simp only [h1, ↓reduceIte]
        exact ⟨h1 ▸ hhor_adj e he, hL.dist_three (by omega) hv.2.2⟩
      · have hv := hhor_valid e he
        have hne : e.1 ≠ l := by omega
        simp only [hne, ↓reduceIte]
        exact ⟨(h1 ▸ hhor_adj e he).symm, hL.dist_three hv.1 (by omega)⟩
    · rintro ⟨hadj, dw⟩
      obtain ⟨j, hj, hj', rfl⟩ := hL.cover₃ hc dw
      have hlj : l ≠ j := fun e => G.irrefl (e ▸ hadj)
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · exact ⟨(l, j), ⟨hhor_all l j hl hlt hj' hadj, Or.inl rfl⟩, by simp⟩
      · exact ⟨(j, l), ⟨hhor_all j l hj hgt hl' hadj.symm, Or.inr rfl⟩, by simp [Nat.ne_of_lt hgt]⟩
  have hFold_mem : ∀ {l}, 10 ≤ l → l < 20 → ∀ {w},
      w ∈ FoldN l ↔ G.Adj (f l) w ∧ G.dist x w = 4 ∧ w ∈ Fset := by
    intro l hl hl' w
    simp only [FoldN, Fset, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ⟨ht, h1 | h1⟩, rfl⟩
      · obtain ⟨dr, -, -, -, -, au, -⟩ := hr_valid t ht
        exact ⟨h1 ▸ au.symm, dr, ⟨t, ht, rfl⟩⟩
      · obtain ⟨dr, -, -, -, -, -, av⟩ := hr_valid t ht
        exact ⟨h1 ▸ av.symm, dr, ⟨t, ht, rfl⟩⟩
    · rintro ⟨hadj, -, t, ht, rfl⟩
      exact ⟨t, ⟨ht, (hr_parents t ht l hl hl' hadj.symm).imp Eq.symm Eq.symm⟩, rfl⟩
  have hFresh_card : ∀ l, 10 ≤ l → l < 20 → #(Fresh l) = freshCap near hor folds l := by
    intro l hl hl'
    have hpar_rng : 4 ≤ l2par m l ∧ l2par m l < 10 := by
      have : ∀ u ∈ l2parents, 4 ≤ l2par m u ∧ l2par m u < 10 := by cases m <;> decide
      exact this l (mem_l2parents_iff.mpr ⟨hl, hl'⟩)
    let ParS : Finset V := {f (l2par m l)}
    have hPar_mem : ∀ w, w ∈ ParS ↔ G.Adj (f l) w ∧ G.dist x w = 2 := by
      intro w; simp only [ParS, mem_singleton]
      constructor
      · rintro rfl; exact ⟨(hL.adj_par (by omega) hl').symm, hL.dist_two hpar_rng.1 hpar_rng.2⟩
      · rintro ⟨hw, h2⟩; exact hL.up l hl hl' w hw h2
    have hdl : G.dist x (f l) = 3 := hL.dist_three hl hl'
    have hunion : G.neighborFinset (f l) = (ParS ∪ HorN l) ∪ (FoldN l ∪ Fresh l) := by
      ext w
      simp only [mem_neighborFinset, mem_union, hPar_mem, hHor_mem hl hl',
        hFold_mem hl hl', Fresh, mem_filter]
      constructor
      · intro hw
        have hd := dist_adj_le hc x hw
        by_cases h2 : G.dist x w = 2
        · exact Or.inl (Or.inl ⟨hw, h2⟩)
        by_cases h3 : G.dist x w = 3
        · exact Or.inl (Or.inr ⟨hw, h3⟩)
        · have h4 : G.dist x w = 4 := by omega
          by_cases hf : w ∈ Fset
          · exact Or.inr (Or.inl ⟨hw, h4, hf⟩)
          · exact Or.inr (Or.inr ⟨hw, h4, hf⟩)
      · rintro ((⟨hw, -⟩ | ⟨hw, -⟩) | (⟨hw, -⟩ | ⟨hw, -⟩)) <;> exact hw
    have hd1 : Disjoint ParS (HorN l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hPar_mem] at hw1; rw [hHor_mem hl hl'] at hw2; omega
    have hd2 : Disjoint (FoldN l) (Fresh l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hFold_mem hl hl'] at hw1; simp only [Fresh, mem_filter] at hw2
      exact hw2.2.2 hw1.2.2
    have hd3 : Disjoint (ParS ∪ HorN l) (FoldN l ∪ Fresh l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [mem_union, hPar_mem, hHor_mem hl hl', hFold_mem hl hl', Fresh, mem_filter] at hw1 hw2
      rcases hw1 with ⟨-, h2⟩ | ⟨-, h3⟩ <;> rcases hw2 with ⟨-, h4, -⟩ | ⟨-, h4, -⟩ <;> omega
    have hcard : G.degree (f l) = 1 + pairDeg hor l + pairDeg folds l + #(Fresh l) := by
      rw [← card_neighborFinset_eq_degree, hunion, card_union_of_disjoint hd3,
        card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_singleton,
        hHor_card l hl hl', hFold_card l]
      omega
    have hdg := hdeg l hl hl'
    unfold freshCap; omega
  have enum_ex : ∀ l, ∃ R : ℕ → V,
      (∀ j, 10 ≤ l → l < 20 → j < freshCap near hor folds l → R j ∈ Fresh l) ∧
      (∀ w, 10 ≤ l → l < 20 → w ∈ Fresh l → ∃ j < freshCap near hor folds l, R j = w) := by
    intro l
    by_cases hl : 10 ≤ l ∧ l < 20
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq
        ((Fintype.card_coe (Fresh l)).trans (hFresh_card l hl.1 hl.2))
      refine ⟨fun j => if h : j < freshCap near hor folds l then (e.symm ⟨j, h⟩).1 else x, ?_, ?_⟩
      · intro j _ _ hj; simp only [hj, ↓reduceDIte]; exact (e.symm ⟨j, hj⟩).2
      · intro w _ _ hw
        refine ⟨(e ⟨w, hw⟩).1, (e ⟨w, hw⟩).2, ?_⟩
        simp only [(e ⟨w, hw⟩).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · exact ⟨fun _ => x, fun _ h1 h2 _ => (hl ⟨h1, h2⟩).elim, fun _ h1 h2 _ => (hl ⟨h1, h2⟩).elim⟩
  choose R hRmem hRsurj using enum_ex
  let g : ℕ → V := fun k =>
    if k < 20 then f k
    else if k - 20 < folds.length then (rlist.getD (k - 20) (x, (10, 11))).1
    else
      let s := (freshSlots near hor folds).getD (k - 20 - folds.length) (10, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 20, g i = f i := fun i hi => by simp [g, hi]
  have hg_fold : ∀ {k} (hk : k < rlist.length), g (20 + k) = (rlist[k]).1 := by
    intro k hk
    have h1 : ¬(20 + k < 20) := by omega
    have h2 : k < folds.length := by omega
    simp only [g, h1, ↓reduceIte, Nat.add_sub_cancel_left, h2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  have hg_fresh : ∀ {s : ℕ × ℕ} (hs : s ∈ freshSlots near hor folds),
      g (20 + folds.length + (freshSlots near hor folds).idxOf s) = R s.1 s.2 := by
    intro s hs
    have h1 : ¬(20 + folds.length + (freshSlots near hor folds).idxOf s < 20) := by omega
    have h2 : ¬(20 + folds.length + (freshSlots near hor folds).idxOf s - 20 < folds.length) := by omega
    have hsub : 20 + folds.length + (freshSlots near hor folds).idxOf s - 20 - folds.length =
        (freshSlots near hor folds).idxOf s := by omega
    simp only [g, h1, h2, ↓reduceIte, hsub, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs,
      Option.getD_some]
  refine ⟨g, hg_tree, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hErange
    intro e he
    simp only [E, List.mem_append] at he
    rcases he with ((ht | hh) | hf) | hfr
    · obtain ⟨h12, h20, -⟩ := l2tree_spec m e ht; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hhor_valid e hh; exact ⟨by omega, by omega⟩
    · simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
        List.mem_cons, List.mem_nil_iff, or_false] at hf
      obtain ⟨⟨⟨u, v⟩, k⟩, hget, rfl | rfl⟩ := hf <;> (
        dsimp only at hget ⊢; rw [List.getElem?_eq_some_iff] at hget; obtain ⟨hlt, hv_eq⟩ := hget
        have hm := hr_valid rlist[k] (List.getElem_mem (by omega))
        have heq : (rlist[k]'(by omega)).2 = (u, v) := by simpa [folds] using hv_eq
        rw [heq] at hm; exact ⟨by omega, by omega⟩)
    · simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?] at hfr
      obtain ⟨⟨⟨l, j⟩, k⟩, hget, rfl⟩ := hfr
      dsimp only at hget ⊢; rw [List.getElem?_eq_some_iff] at hget; obtain ⟨hlt, hv_eq⟩ := hget
      have hmem : (l, j) ∈ freshSlots near hor folds := hv_eq ▸ List.getElem_mem hlt
      obtain ⟨h1, h2, -⟩ := mem_freshSlots_iff.mp hmem; exact ⟨by omega, by omega⟩
  · -- hE
    intro e he
    simp only [E, List.mem_append] at he
    rcases he with ((ht | hh) | hf) | hfr
    · obtain ⟨h12, h20, -⟩ := l2tree_spec m e ht
      rw [hg_tree e.1 (by omega), hg_tree e.2 h20]; exact hL.adj e ht
    · obtain ⟨h1, h2, h3⟩ := hhor_valid e hh
      rw [hg_tree e.1 (by omega), hg_tree e.2 h3]; exact hhor_adj e hh
    · simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
        List.mem_cons, List.mem_nil_iff, or_false] at hf
      obtain ⟨⟨⟨u, v⟩, k⟩, hget, rfl | rfl⟩ := hf <;> (
        dsimp only at hget ⊢; rw [List.getElem?_eq_some_iff] at hget; obtain ⟨hlt, hv_eq⟩ := hget
        have hlt' : k < rlist.length := by omega
        have hm := hr_valid rlist[k] (List.getElem_mem hlt')
        have heq : (rlist[k]).2 = (u, v) := by simpa [folds] using hv_eq
        rw [heq] at hm; rw [hg_tree _ (by omega), hg_fold hlt'])
      · exact hm.2.2.2.2.2.1.symm
      · exact hm.2.2.2.2.2.2.symm
    · simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?] at hfr
      obtain ⟨⟨⟨l, j⟩, k⟩, hget, rfl⟩ := hfr
      dsimp only at hget ⊢; rw [List.getElem?_eq_some_iff] at hget; obtain ⟨hlt, hv_eq⟩ := hget
      have hmem : (l, j) ∈ freshSlots near hor folds := hv_eq ▸ List.getElem_mem hlt
      obtain ⟨h1, h2, hj⟩ := mem_freshSlots_iff.mp hmem
      have hg_k : g (20 + folds.length + k) = R l j := by
        have h1' : ¬(20 + folds.length + k < 20) := by omega
        have h2' : ¬(20 + folds.length + k - 20 < folds.length) := by omega
        have hsub : 20 + folds.length + k - 20 - folds.length = k := by omega
        simp only [g, h1', h2', ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, hv_eq, Option.getD_some]
      rw [hg_tree l h2, hg_k]
      exact (mem_neighborFinset ..).mp (mem_filter.mp (hRmem l j h1 h2 hj)).1
  · -- hCl
    intro i hi w hw
    have hi20 : i < 20 := List.mem_range.mp hi
    by_cases hi10 : i < 10
    · rw [hg_tree i hi20] at hw
      obtain ⟨j, hj, hmj, rfl⟩ := hL.nbr i hi10 w hw
      refine ⟨j, ?_, (hg_tree j hj).symm⟩
      rcases hmj with h | h
      · left; simp [E, h]
      · right; simp [E, h]
    · have hi10' : 10 ≤ i := by omega
      rw [hg_tree i hi20] at hw
      have hd := dist_adj_le hc x hw
      have hdi : G.dist x (f i) = 3 := hL.dist_three hi10' hi20
      by_cases h2 : G.dist x w = 2
      · have hmp : l2par m i < 20 := by have := l2par_lt m i hi20 (by omega); omega
        refine ⟨l2par m i, Or.inr ?_, (hL.up i hi10' hi20 w hw h2).trans (hg_tree _ hmp).symm⟩
        simp [E, mem_l2tree_par m i hi20 (by omega)]
      by_cases h3 : G.dist x w = 3
      · obtain ⟨j, hj, hj', rfl⟩ := hL.cover₃ hc h3
        have hij : i ≠ j := fun e => G.irrefl (e ▸ hw)
        refine ⟨j, ?_, (hg_tree j hj').symm⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · left; simp only [E, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (hhor_all i j hi10' hlt hj' hw)))
        · right; simp only [E, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (hhor_all j i hj hgt hi20 hw.symm)))
      · have h4 : G.dist x w = 4 := by omega
        by_cases hf : w ∈ Fset
        · have hmemF : w ∈ FoldN i := (hFold_mem hi10' hi20).mpr ⟨hw, h4, hf⟩
          simp only [FoldN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmemF
          obtain ⟨t, ⟨ht, ht_inc⟩, rfl⟩ := hmemF
          obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
          refine ⟨20 + k, Or.inl ?_, ?_⟩
          · simp only [E, List.mem_append]; refine Or.inl (Or.inr ?_)
            simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
              List.mem_cons, List.mem_nil_iff, or_false]
            refine ⟨(t.2, k), ?_, ?_⟩
            · simp [folds, List.getElem?_eq_getElem (by omega : k < rlist.length), htk]
            · rcases ht_inc with h1 | h2
              · simp [h1]
              · simp [h2]
          · rw [hg_fold hk, htk]
        · have hmemFr : w ∈ Fresh i := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hw, h4, hf⟩
          obtain ⟨j, hj, hRj⟩ := hRsurj i w hi10' hi20 hmemFr
          have hs : (i, j) ∈ freshSlots near hor folds := mem_freshSlots_iff.mpr ⟨hi10', hi20, hj⟩
          let k := (freshSlots near hor folds).idxOf (i, j)
          refine ⟨20 + folds.length + k, Or.inl ?_, ?_⟩
          · simp only [E, List.mem_append]; refine Or.inr ?_
            simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?]
            exact ⟨((i, j), k), by simp [k, List.getElem?_idxOf hs], rfl⟩
          · rw [hg_fresh hs, hRj]
  · -- hfar
    intro i hi hni
    have hi20 : 20 ≤ i := by by_contra hlt; exact hni (List.mem_range.mpr (by omega))
    rw [hg_tree 0 (by decide), hL.root]
    have h1 : ¬(i < 20) := by omega
    by_cases h2 : i - 20 < folds.length
    · have hk : i - 20 < rlist.length := by omega
      have hgi : g i = (rlist[i - 20]).1 := by
        have := hg_fold hk; simpa [Nat.add_sub_of_le hi20] using this
      rw [hgi]; exact (hr_valid rlist[i - 20] (List.getElem_mem hk)).1.ge
    · have hk : i - 20 - folds.length < (freshSlots near hor folds).length := by omega
      let s := (freshSlots near hor folds)[i - 20 - folds.length]
      have hs : s ∈ freshSlots near hor folds := List.getElem_mem hk
      obtain ⟨h1', h2', hj⟩ := mem_freshSlots_iff.mp hs
      have hgi : g i = R s.1 s.2 := by
        simp only [g, h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, Option.getD_some, s]
      rw [hgi]; exact (mem_filter.mp (hRmem s.1 s.2 h1' h2' hj)).2.1.ge
  · -- hsurj with rimBranch tracking
    intro w hw
    by_cases hf : w ∈ Fset
    · have hmem : w ∈ rlist.map Prod.fst := List.mem_toFinset.mp hf
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
      refine ⟨20 + k, by omega, by omega, by rw [hg_fold hk, htk], fun l hl hl' hal => ?_⟩
      have h1 : ¬(20 + k < 20) := by omega
      have h2 : k < folds.length := by omega
      simp only [rimBranch, h1, ↓reduceIte, Nat.add_sub_cancel_left, h2,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      have hfk : folds[k]'h2 = t.2 := by simp [folds, htk]
      rw [hfk]
      rcases hr_parents t ht l hl hl' hal.symm with rfl | rfl
      · rfl
      · exact (hr_valid t ht).2.2.2.2.1
    · obtain ⟨p, hpw, hp⟩ := exists_parent hc x (v := w) (by omega)
      obtain ⟨l₀, hl₀, hl₀', rfl⟩ := hL.cover₃ hc (by omega : G.dist x p = 3)
      have hmemFr : w ∈ Fresh l₀ := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hpw, hw, hf⟩
      obtain ⟨j, hj, hRj⟩ := hRsurj l₀ w hl₀ hl₀' hmemFr
      have hs : (l₀, j) ∈ freshSlots near hor folds := mem_freshSlots_iff.mpr ⟨hl₀, hl₀', hj⟩
      let k := (freshSlots near hor folds).idxOf (l₀, j)
      have hk : k < (freshSlots near hor folds).length := List.idxOf_lt_length_of_mem hs
      refine ⟨20 + folds.length + k, by omega, by omega, by rw [hg_fresh hs, hRj], fun l hl hl' hal => ?_⟩
      have h1 : ¬(20 + folds.length + k < 20) := by omega
      have h2 : ¬(20 + folds.length + k - 20 < folds.length) := by omega
      have hsub : 20 + folds.length + k - 20 - folds.length = k := by omega
      simp only [rimBranch, h1, h2, ↓reduceIte, hsub, k, List.getD_eq_getElem?_getD,
        List.getElem?_idxOf hs, Option.getD_some]
      -- Since `w ∉ Fset`, `nbrAt G x w 3 ≤ 1`, so `l = l₀`.
      have hll0 : l = l₀ := by
        by_contra hne
        have h2' := two_le_nbrAt (hL.dist_three hl hl') (hL.dist_three hl₀ hl₀') hal.symm hpw.symm
          (hL.ne hl' hl₀' hne)
        exact hf (List.mem_toFinset.mpr (hr_all w hw h2'))
      rw [hll0]
  · -- Exact fresh-parent edge when `folds = []`
    intro w hw l hl hl' hal hnil
    have hnf : w ∉ Fset := by
      intro hf
      have hmem := List.mem_toFinset.mp hf
      obtain ⟨t, ht, -⟩ := List.mem_map.mp hmem
      have hne : folds ≠ [] := by
        intro heq
        have h0 : rlist.length = 0 := by rw [← hflen, heq]; simp
        exact absurd (List.eq_nil_of_length_eq_zero h0 ▸ ht) (List.not_mem_nil)
      exact hne hnil
    have hmemFr : w ∈ Fresh l := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hal, hw, hnf⟩
    obtain ⟨j, hj, hRj⟩ := hRsurj l w hl hl' hmemFr
    have hs : (l, j) ∈ freshSlots near hor folds := mem_freshSlots_iff.mpr ⟨hl, hl', hj⟩
    let k := (freshSlots near hor folds).idxOf (l, j)
    have hk : k < (freshSlots near hor folds).length := List.idxOf_lt_length_of_mem hs
    refine ⟨20 + folds.length + k, by omega, by omega, by rw [hg_fresh hs, hRj], ?_⟩
    simp only [E, List.mem_append]; right
    simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?]
    exact ⟨((l, j), k), by simp [k, List.getElem?_idxOf hs], rfl⟩

/-! ### Rim-fold geometry, extraction, transfer, and distance lemmas for `IsL2Tree` -/

/-- Any two distinct layer-three parents of a rim fold in `IsL2Tree m` lie in the same branch and
have distinct layer-two parents. -/
theorem l2_fold_labels {V : Type u} {m : Bool} {G : SimpleGraph V} {x : V} {f : ℕ → V}
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) (hL : IsL2Tree m G x f)
    {r : V} (dr : G.dist x r = 4) {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 20)
    (hj : 10 ≤ j) (hj' : j < 20) (hij : i ≠ j)
    (ai : G.Adj r (f i)) (aj : G.Adj r (f j)) :
    l2anc m i = l2anc m j ∧ l2par m i ≠ l2par m j := by
  have lprop : ∀ k ∈ l2parents,
      0 < l2anc m k ∧ l2anc m k < 4 ∧ l2par m (l2anc m k) = 0 ∧
      4 ≤ l2par m k ∧ l2par m k < 10 ∧ l2par m (l2par m k) = l2anc m k := by
    cases m <;> decide +kernel
  obtain ⟨hi0, hi4, hpai, hpi4, hpi10, hppi⟩ := lprop i (mem_l2parents_iff.mpr ⟨hi, hi'⟩)
  obtain ⟨hj0, hj4, hpaj, hpj4, hpj10, hppj⟩ := lprop j (mem_l2parents_iff.mpr ⟨hj, hj'⟩)
  have di : G.dist x (f i) = 3 := hL.dist_three hi hi'
  have dj : G.dist x (f j) = 3 := hL.dist_three hj hj'
  have dpi : G.dist x (f (l2par m i)) = 2 := hL.dist_two hpi4 hpi10
  have dpj : G.dist x (f (l2par m j)) = 2 := hL.dist_two hpj4 hpj10
  have dai : G.dist x (f (l2anc m i)) = 1 := hL.dist_one hi0 hi4
  have daj : G.dist x (f (l2anc m j)) = 1 := hL.dist_one hj0 hj4
  have api : G.Adj (f (l2par m i)) (f i) := hL.adj_par (by omega) hi'
  have apj : G.Adj (f (l2par m j)) (f j) := hL.adj_par (by omega) hj'
  have nij : f i ≠ f j := hL.ne hi' hj' hij
  have hpne : l2par m i ≠ l2par m j := by
    intro hp; rw [← hp] at apj
    exact no4 (hasCycleOfLength_four ai api.symm apj aj.symm
      (ne_of_apply_ne (G.dist x) (by omega)) nij)
  have hanc : l2anc m i = l2anc m j := by
    by_contra ha
    have axai : G.Adj x (f (l2anc m i)) := by
      have := hL.adj_par hi0 (by omega); rwa [hpai, hL.root] at this
    have axaj : G.Adj x (f (l2anc m j)) := by
      have := hL.adj_par hj0 (by omega); rwa [hpaj, hL.root] at this
    have aapi : G.Adj (f (l2anc m i)) (f (l2par m i)) := by
      have := hL.adj_par (by omega : 0 < l2par m i) (by omega); rwa [hppi] at this
    have aapj : G.Adj (f (l2anc m j)) (f (l2par m j)) := by
      have := hL.adj_par (by omega : 0 < l2par m j) (by omega); rwa [hppj] at this
    have npp : f (l2par m i) ≠ f (l2par m j) := hL.ne (by omega) (by omega) hpne
    have naa : f (l2anc m i) ≠ f (l2anc m j) := hL.ne (by omega) (by omega) ha
    have dx : G.dist x x = 0 := SimpleGraph.dist_self
    exact no8 (hasCycleOfLength_eight axai aapi api ai.symm aj apj.symm aapj.symm axaj.symm
      (by nodup_by neq_at (G.dist x)))
  exact ⟨hanc, hpne⟩

/-- Every rim vertex in `IsL2Tree m` has at most two layer-three parents. -/
theorem nbrAt_le_two_of_l2tree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hc : G.Connected) (hL : IsL2Tree m G x f)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8)
    {r : V} (hr : G.dist x r = 4) : nbrAt G x r 3 ≤ 2 := by
  by_contra hgt
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, d₁, d₂, d₃, a₁, a₂, a₃⟩ :=
    exists_three_nbrAt (by omega : 3 ≤ nbrAt G x r 3)
  obtain ⟨i₁, hi₁, hi₁', rfl⟩ := hL.cover₃ hc d₁
  obtain ⟨i₂, hi₂, hi₂', rfl⟩ := hL.cover₃ hc d₂
  obtain ⟨i₃, hi₃, hi₃', rfl⟩ := hL.cover₃ hc d₃
  have n12 : i₁ ≠ i₂ := fun e => h12 (congrArg f e)
  have n13 : i₁ ≠ i₃ := fun e => h13 (congrArg f e)
  have n23 : i₂ ≠ i₃ := fun e => h23 (congrArg f e)
  have f12 := l2_fold_labels no4 no8 hL hr hi₁ hi₁' hi₂ hi₂' n12 a₁ a₂
  have f13 := l2_fold_labels no4 no8 hL hr hi₁ hi₁' hi₃ hi₃' n13 a₁ a₃
  have f23 := l2_fold_labels no4 no8 hL hr hi₂ hi₂' hi₃ hi₃' n23 a₂ a₃
  have hfin : ∀ a ∈ l2parents, ∀ b ∈ l2parents, ∀ c ∈ l2parents,
      l2anc m a = l2anc m b → l2anc m a = l2anc m c →
      l2par m a ≠ l2par m b → l2par m a ≠ l2par m c → l2par m b ≠ l2par m c → False := by
    cases m <;> decide +kernel
  exact hfin i₁ (mem_l2parents_iff.mpr ⟨hi₁, hi₁'⟩) i₂ (mem_l2parents_iff.mpr ⟨hi₂, hi₂'⟩)
    i₃ (mem_l2parents_iff.mpr ⟨hi₃, hi₃'⟩) f12.1 f13.1 f12.2 f13.2 f23.2

/-- Two distinct rim fold vertices in `IsL2Tree m` cannot share the same parent pair (`C₄`). -/
theorem l2_fold_pair_ne {V : Type u} {m : Bool} {G : SimpleGraph V} {x : V} {f : ℕ → V}
    (hL : IsL2Tree m G x f) (no4 : ¬HasCycleOfLength G 4)
    {r₁ r₂ : V} (hr : r₁ ≠ r₂) {u v : ℕ} (hu : u < 20) (hv : v < 20) (huv : u ≠ v)
    (a₁ : G.Adj r₁ (f u)) (a₂ : G.Adj r₁ (f v)) (b₁ : G.Adj r₂ (f u)) (b₂ : G.Adj r₂ (f v)) :
    False :=
  no4 (hasCycleOfLength_four a₁ b₁.symm b₂ a₂.symm hr (hL.ne hu hv huv))

private theorem sum_pairDeg_eq_l2 {es : List (ℕ × ℕ)}
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20) :
    ∑ l ∈ l2parents.toFinset, pairDeg es l = 2 * es.length := by
  have hpnd : l2parents.Nodup := List.nodup_range.map (fun _ _ h => by omega)
  rw [List.sum_toFinset _ hpnd]
  induction es with
  | nil => decide
  | cons e rest ih =>
    have he := hvalid e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, 10 ≤ e'.1 ∧ e'.1 < e'.2 ∧ e'.2 < 20 :=
      fun e' he' => hvalid e' (List.mem_cons_of_mem e he')
    have hstep : ∀ l, pairDeg (e :: rest) l =
        (if e.1 = l ∨ e.2 = l then 1 else 0) + pairDeg rest l := fun l => by
      simp only [pairDeg, List.filter_cons]; by_cases h : e.1 = l ∨ e.2 = l <;> simp [h, Nat.add_comm]
    have hsplit : ∀ xs : List ℕ, (xs.map (pairDeg (e :: rest))).sum =
        (xs.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum + (xs.map (pairDeg rest)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons a as iha => simp [hstep a, iha]; omega
    rw [hsplit l2parents, ih hrest]
    have htwo : (l2parents.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum = 2 := by
      have hfin : ∀ a ∈ l2parents, ∀ b ∈ l2parents, a < b →
          (l2parents.map fun l => if a = l ∨ b = l then 1 else 0).sum = 2 := by decide +kernel
      exact hfin e.1 (mem_l2parents_iff.mpr ⟨he.1, by omega⟩) e.2 (mem_l2parents_iff.mpr ⟨by omega, he.2.2⟩) he.2.1
    rw [htwo, List.length_cons]; omega

/-- Extract the sorted list of all layer-three horizontal edges of `IsL2Tree m G x f`. -/
theorem horiz_extract_l2tree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hc : G.Connected) (hL : IsL2Tree m G x f) :
    ∃ hor : List (ℕ × ℕ), hor.Sublist l2AllHor ∧ hor.Nodup ∧ 2 * hor.length = horiz G x 3 ∧
      (∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ a b, 10 ≤ a → a < b → b < 20 → G.Adj (f a) (f b) → (a, b) ∈ hor) := by
  classical
  let hor := l2AllHor.filter fun e => decide (G.Adj (f e.1) (f e.2))
  have hsub : hor.Sublist l2AllHor := List.filter_sublist
  have hnd : hor.Nodup := l2AllHor_nodup.filter _
  have hv : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20 ∧ G.Adj (f e.1) (f e.2) := by
    intro e he; simp only [hor, List.mem_filter, decide_eq_true_eq] at he
    have hm := mem_l2AllHor_iff.mp he.1; exact ⟨hm.1, hm.2.1, hm.2.2, he.2⟩
  have hall : ∀ a b, 10 ≤ a → a < b → b < 20 → G.Adj (f a) (f b) → (a, b) ∈ hor := fun a b ha hab hb h =>
    List.mem_filter.mpr ⟨mem_l2AllHor_iff.mpr ⟨ha, hab, hb⟩, decide_eq_true h⟩
  have hlen : 2 * hor.length = horiz G x 3 := by
    have hbij : layer G x 3 = l2parents.toFinset.image f := by
      ext v; simp only [mem_layer, mem_image, List.mem_toFinset, mem_l2parents_iff]
      exact ⟨fun dv => let ⟨i, h1, h2, hfi⟩ := hL.cover₃ hc dv; ⟨i, ⟨h1, h2⟩, hfi⟩,
        fun ⟨i, ⟨h1, h2⟩, hfi⟩ => hfi ▸ hL.dist_three h1 h2⟩
    have hinj : Set.InjOn f (l2parents.toFinset : Set ℕ) := fun a ha b hb e =>
      hL.inj a (mem_l2parents_iff.mp (List.mem_toFinset.mp ha)).2
        b (mem_l2parents_iff.mp (List.mem_toFinset.mp hb)).2 e
    have hpt : ∀ l ∈ l2parents.toFinset, nbrAt G x (f l) 3 = pairDeg hor l := by
      intro l hl
      have ⟨hl1, hl2⟩ := mem_l2parents_iff.mp (List.mem_toFinset.mp hl)
      let S : Finset V := ((hor.filter fun e => e.1 = l ∨ e.2 = l).map fun e =>
        if e.1 = l then f e.2 else f e.1).toFinset
      have hSeq : (layer G x 3).filter (G.Adj (f l)) = S := by
        ext w; simp only [mem_filter, mem_layer, S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨dw, hw⟩
          obtain ⟨j, hj1, hj2, rfl⟩ := hL.cover₃ hc dw
          have hne : l ≠ j := fun e => G.irrefl (e ▸ hw)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨(l, j), ⟨hall l j hl1 hlt hj2 hw, Or.inl rfl⟩, by simp⟩
          · exact ⟨(j, l), ⟨hall j l hj1 hgt hl2 hw.symm, Or.inr rfl⟩, by simp [Nat.ne_of_lt hgt]⟩
        · rintro ⟨e, ⟨he, h1 | h1⟩, rfl⟩
          · have hve := hv e he
            simp only [h1, ↓reduceIte]
            exact ⟨hL.dist_three (by omega) hve.2.2.1, h1 ▸ hve.2.2.2⟩
          · have hve := hv e he
            have hne : e.1 ≠ l := by omega
            simp only [hne, ↓reduceIte]
            exact ⟨hL.dist_three hve.1 (by omega), (h1 ▸ hve.2.2.2).symm⟩
      have hndS : ((hor.filter fun e => e.1 = l ∨ e.2 = l).map fun e =>
          if e.1 = l then f e.2 else f e.1).Nodup := by
        refine (hnd.filter _).map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        rw [List.mem_filter] at he₁ he₂
        have v1 := hv e₁ he₁.1; have v2 := hv e₂ he₂.1
        have h1 : e₁.1 = l ∨ e₁.2 = l := by simpa using he₁.2
        have h2 : e₂.1 = l ∨ e₂.2 = l := by simpa using he₂.2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Prod.ext (h1.trans h2.symm) (hL.inj _ v1.2.2.1 _ v2.2.2.1 heq)
        · have hn2 : e₂.1 ≠ l := by omega
          simp only [h1, hn2, ↓reduceIte] at heq
          have := hL.inj _ v1.2.2.1 _ (by omega) heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          simp only [hn1, h2, ↓reduceIte] at heq
          have := hL.inj _ (by omega) _ v2.2.2.1 heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          have hn2 : e₂.1 ≠ l := by omega
          simp only [hn1, hn2, ↓reduceIte] at heq
          exact Prod.ext (hL.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
      show #((layer G x 3).filter (G.Adj (f l))) = pairDeg hor l
      rw [hSeq, List.toFinset_card_of_nodup hndS, List.length_map]; rfl
    unfold horiz
    rw [hbij, Finset.sum_image hinj, Finset.sum_congr rfl hpt]
    exact (sum_pairDeg_eq_l2 fun e he => let h := hv e he; ⟨h.1, h.2.1, h.2.2.1⟩).symm
  exact ⟨hor, hsub, hnd, hlen, hv, hall⟩

/-- Extract the sorted list of all rim folds of `IsL2Tree m G x f`. -/
theorem fold_extract_l2tree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hc : G.Connected) (hL : IsL2Tree m G x f)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) :
    ∃ rlist : List (V × ℕ × ℕ), (rlist.map Prod.snd).Sublist (l2ValidFolds m) ∧
      (rlist.map Prod.fst).Nodup ∧ rlist.length = surplus G x 4 ∧
      (∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ l2ValidFolds m ∧
        10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧ l2anc m t.2.1 = l2anc m t.2.2 ∧
        l2par m t.2.1 ≠ l2par m t.2.2 ∧ G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) ∧
      (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst) := by
  classical
  let foldPairs := (l2ValidFolds m).filter fun e =>
    decide (∃ r : V, G.dist x r = 4 ∧ G.Adj r (f e.1) ∧ G.Adj r (f e.2))
  have hpick : ∀ e : ℕ × ℕ, ∃ r : V,
      e ∈ foldPairs → G.dist x r = 4 ∧ G.Adj r (f e.1) ∧ G.Adj r (f e.2) := by
    intro e
    by_cases he : e ∈ foldPairs
    · simp only [foldPairs, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨r, hr⟩ := he.2; exact ⟨r, fun _ => hr⟩
    · exact ⟨x, fun h => (he h).elim⟩
  choose pick hpick_spec using hpick
  let rlist : List (V × ℕ × ℕ) := foldPairs.map fun e => (pick e, e)
  have hvf_spec : ∀ e ∈ l2ValidFolds m,
      10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20 ∧ l2anc m e.1 = l2anc m e.2 ∧ l2par m e.1 ≠ l2par m e.2 := by
    cases m <;> decide +kernel
  have hmap_snd : rlist.map Prod.snd = foldPairs := by simp [rlist, Function.comp_def]
  have hsub : (rlist.map Prod.snd).Sublist (l2ValidFolds m) := by rw [hmap_snd]; exact List.filter_sublist
  have hfp_nd : foldPairs.Nodup := (l2ValidFolds_nodup m).filter _
  have hv : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ l2ValidFolds m ∧
      10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧ l2anc m t.2.1 = l2anc m t.2.2 ∧
      l2par m t.2.1 ≠ l2par m t.2.2 ∧ G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2) := by
    intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hmem : e ∈ l2ValidFolds m := (List.mem_filter.mp he).1
    obtain ⟨h1, h2, h3, h4, h5⟩ := hvf_spec e hmem
    obtain ⟨dr, au, av⟩ := hpick_spec e he
    exact ⟨dr, hmem, h1, h2, h3, h4, h5, au, av⟩
  have hnd : (rlist.map Prod.fst).Nodup := by
    simp only [rlist, List.map_map, Function.comp_def]
    refine hfp_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ hpeq
    by_contra hne
    have hm1 := (List.mem_filter.mp he₁).1; have hm2 := (List.mem_filter.mp he₂).1
    obtain ⟨h11, h12, h13, -, -⟩ := hvf_spec e₁ hm1
    obtain ⟨h21, h22, h23, -, -⟩ := hvf_spec e₂ hm2
    obtain ⟨dr1, au1, av1⟩ := hpick_spec e₁ he₁
    obtain ⟨-, au2, av2⟩ := hpick_spec e₂ he₂
    rw [← hpeq] at au2 av2
    have hle := nbrAt_le_two_of_l2tree hc hL no4 no8 dr1
    have hsub3 : ({f e₁.1, f e₁.2} : Finset V) ⊆ (layer G x 3).filter (G.Adj (pick e₁)) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_nbrAt.mpr ⟨hL.dist_three h11 (by omega), au1⟩
      · exact mem_nbrAt.mpr ⟨hL.dist_three (by omega) h13, av1⟩
    have hcard2 : #({f e₁.1, f e₁.2} : Finset V) = 2 := card_pair (hL.ne (by omega) h13 (by omega))
    have heqS := Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard2]; exact hle)
    have h21_mem : f e₂.1 ∈ ({f e₁.1, f e₁.2} : Finset V) :=
      heqS ▸ mem_nbrAt.mpr ⟨hL.dist_three h21 (by omega), au2⟩
    have h22_mem : f e₂.2 ∈ ({f e₁.1, f e₁.2} : Finset V) :=
      heqS ▸ mem_nbrAt.mpr ⟨hL.dist_three (by omega) h23, av2⟩
    simp only [mem_insert, mem_singleton] at h21_mem h22_mem
    rcases h21_mem with h1 | h1 <;> rcases h22_mem with h2 | h2
    · have := hL.inj _ (by omega) _ (by omega) h1; have := hL.inj _ h23 _ (by omega) h2; omega
    · exact hne (Prod.ext (hL.inj _ (by omega) _ (by omega) h1).symm (hL.inj _ h23 _ h13 h2).symm)
    · have := hL.inj _ (by omega) _ h13 h1; have := hL.inj _ h23 _ (by omega) h2; omega
    · have := hL.inj _ (by omega) _ h13 h1; have := hL.inj _ h23 _ h13 h2; omega
  have hall : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst := by
    intro r dr h2
    obtain ⟨p₁, p₂, hp12, d1, d2, a1, a2⟩ := exists_two_nbrAt h2
    obtain ⟨i₁, hi₁, hi₁', rfl⟩ := hL.cover₃ hc d1
    obtain ⟨i₂, hi₂, hi₂', rfl⟩ := hL.cover₃ hc d2
    have hne : i₁ ≠ i₂ := fun e => hp12 (congrArg f e)
    let a := min i₁ i₂; let b := max i₁ i₂
    have ha : 10 ≤ a := by dsimp [a]; omega
    have hab : a < b := by dsimp [a, b]; omega
    have hb : b < 20 := by dsimp [b]; omega
    have aa : G.Adj r (f a) := by
      dsimp [a]; rcases le_total i₁ i₂ with h | h
      · simp [min_eq_left h, a1]
      · simp [min_eq_right h, a2]
    have ab : G.Adj r (f b) := by
      dsimp [b]; rcases le_total i₁ i₂ with h | h
      · simp [max_eq_right h, a2]
      · simp [max_eq_left h, a1]
    obtain ⟨hanc, hpar⟩ := l2_fold_labels no4 no8 hL dr ha (by omega) (by omega) hb (by omega) aa ab
    have hmem_vf : (a, b) ∈ l2ValidFolds m := by
      simp only [l2ValidFolds, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨mem_l2AllHor_iff.mpr ⟨ha, hab, hb⟩, hanc, hpar⟩
    have hmem_fp : (a, b) ∈ foldPairs := List.mem_filter.mpr ⟨hmem_vf, decide_eq_true ⟨r, dr, aa, ab⟩⟩
    obtain ⟨-, au', av'⟩ := hpick_spec (a, b) hmem_fp
    have hreq : r = pick (a, b) := by
      by_contra hneq; exact l2_fold_pair_ne hL no4 hneq (by omega) hb (by omega) aa ab au' av'
    rw [hreq]; exact List.mem_map.mpr ⟨(pick (a, b), (a, b)), List.mem_map.mpr ⟨(a, b), hmem_fp, rfl⟩, rfl⟩
  have hlen : rlist.length = surplus G x 4 := by
    let F := (rlist.map Prod.fst).toFinset
    have hFsub : F ⊆ layer G x 4 := fun r hr => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      exact mem_layer.mpr (hv t ht).1
    have hsurp : surplus G x 4 = #F := by
      unfold surplus
      rw [← Finset.sum_subset hFsub]
      · have h1 : ∀ r ∈ F, nbrAt G x r 3 - 1 = 1 := fun r hr => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
          obtain ⟨dr, -, h1, h2, h3, -, -, au, av⟩ := hv t ht
          have hge := two_le_nbrAt (hL.dist_three h1 (by omega)) (hL.dist_three (by omega) h3) au av (hL.ne (by omega) h3 (by omega))
          have hle := nbrAt_le_two_of_l2tree hc hL no4 no8 dr
          omega
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      · intro r hr hnr
        have hlt : ¬(2 ≤ nbrAt G x r 3) := fun h2 => hnr (List.mem_toFinset.mpr (hall r (mem_layer.mp hr) h2))
        change nbrAt G x r 3 - 1 = 0
        omega
    rw [hsurp]; exact (List.length_map Prod.fst).symm.trans (List.toFinset_card_of_nodup hnd).symm
  exact ⟨rlist, hsub, hnd, hlen, hv, hall⟩

/-- Capacity feasibility of `IsL2Tree m`. -/
theorem l2IsFeas_of_l2tree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hL : IsL2Tree m G x f)
    {near hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hdeg : ∀ l, 10 ≤ l → l < 20 → G.degree (f l) = 3 + excessOf near l)
    (hhor_nd : hor.Nodup) (hhor_v : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20 ∧ G.Adj (f e.1) (f e.2))
    (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 20 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) :
    l2IsFeas near hor (rlist.map Prod.snd) = true := by
  classical
  simp only [l2IsFeas, List.all_eq_true, decide_eq_true_eq]
  intro l hl
  obtain ⟨hl1, hl2⟩ := mem_l2parents_iff.mp hl
  have hpar_rng : 4 ≤ l2par m l ∧ l2par m l < 10 := l2par_in_layer2 m l hl
  let P : Finset V := {f (l2par m l)}
  let H : Finset V := ((hor.filter fun e => e.1 = l ∨ e.2 = l).map fun e =>
    if e.1 = l then f e.2 else f e.1).toFinset
  let F : Finset V := ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).toFinset
  have hsub : (P ∪ H) ∪ F ⊆ G.neighborFinset (f l) := by
    intro w hw
    simp only [mem_union, P, H, F, mem_singleton, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, mem_neighborFinset] at hw ⊢
    rcases hw with (rfl | ⟨e, ⟨he, h1 | h1⟩, rfl⟩) | ⟨t, ⟨ht, h1 | h1⟩, rfl⟩
    · exact (hL.adj_par (by omega) hl2).symm
    · simp only [h1, ↓reduceIte]; exact h1 ▸ (hhor_v e he).2.2.2
    · have hne : e.1 ≠ l := by have := (hhor_v e he).2.1; omega
      simp only [hne, ↓reduceIte]; exact (h1 ▸ (hhor_v e he).2.2.2).symm
    · exact (h1 ▸ (hr_v t ht).2.2.2.2.1).symm
    · exact (h1 ▸ (hr_v t ht).2.2.2.2.2).symm
  have hd_PH : Disjoint P H := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [P, mem_singleton] at h1; subst h1
    simp only [H, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h2
    obtain ⟨e, ⟨he, h1 | h1⟩, heq⟩ := h2
    · have hv := hhor_v e he; simp only [h1, ↓reduceIte] at heq
      have := hL.dist_two hpar_rng.1 hpar_rng.2; have := hL.dist_three (by omega) hv.2.2.1; rw [heq] at this; omega
    · have hv := hhor_v e he
      have hne : e.1 ≠ l := by omega
      simp only [hne, ↓reduceIte] at heq
      have := hL.dist_two hpar_rng.1 hpar_rng.2; have := hL.dist_three hv.1 (by omega); rw [heq] at this; omega
  have hd_F : Disjoint (P ∪ H) F := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h2
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := h2; have dt := (hr_v t ht).1
    simp only [mem_union, P, H, mem_singleton, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
    rcases h1 with h1 | ⟨e, ⟨he, h1 | h1⟩, heq⟩
    · have := hL.dist_two hpar_rng.1 hpar_rng.2; rw [← h1] at this; omega
    · have hv := hhor_v e he
      simp only [h1, ↓reduceIte] at heq
      have := hL.dist_three (by omega) hv.2.2.1; rw [heq] at this; omega
    · have hv := hhor_v e he
      have hne : e.1 ≠ l := by omega
      simp only [hne, ↓reduceIte] at heq
      have := hL.dist_three hv.1 (by omega); rw [heq] at this; omega
  have hHcard : #H = pairDeg hor l := by
    unfold H pairDeg; rw [List.toFinset_card_of_nodup]
    · exact List.length_map ..
    · refine (hhor_nd.filter _).map_on ?_
      intro e₁ he₁ e₂ he₂ heq; rw [List.mem_filter] at he₁ he₂
      have v1 := hhor_v e₁ he₁.1; have v2 := hhor_v e₂ he₂.1
      have h1 : e₁.1 = l ∨ e₁.2 = l := by simpa using he₁.2
      have h2 : e₂.1 = l ∨ e₂.2 = l := by simpa using he₂.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) (hL.inj _ v1.2.2.1 _ v2.2.2.1 heq)
      · have hn2 : e₂.1 ≠ l := by omega
        simp only [h1, hn2, ↓reduceIte] at heq
        have := hL.inj _ v1.2.2.1 _ (by omega) heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        simp only [hn1, h2, ↓reduceIte] at heq
        have := hL.inj _ (by omega) _ v2.2.2.1 heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        have hn2 : e₂.1 ≠ l := by omega
        simp only [hn1, hn2, ↓reduceIte] at heq
        exact Prod.ext (hL.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
  have hFcard : #F = pairDeg (rlist.map Prod.snd) l := by
    unfold F pairDeg
    have hnd : ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).Nodup :=
      hr_nd.sublist ((List.filter_sublist).map Prod.fst)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.filter_map]; simp [Function.comp_def]
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd_F, card_union_of_disjoint hd_PH, card_singleton, hHcard, hFcard,
    card_neighborFinset_eq_degree, hdeg l hl1 hl2] at hcard
  omega

/-- Distance lower bound in `IsL2Tree m`: a layer-three vertex outside branch `b` is at distance
at least `3` from `f b`. -/
theorem l2_dist_ge_three_of_anc_ne {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hc : G.Connected) (hL : IsL2Tree m G x f)
    (h1 : horiz G x 1 = 0) {b lu : ℕ} (hb : 0 < b) (hb' : b < 4)
    (hlu : 10 ≤ lu) (hlu' : lu < 20) (hne : l2anc m lu ≠ b) : 3 ≤ G.dist (f lu) (f b) := by
  have db : G.dist x (f b) = 1 := hL.dist_one hb hb'
  have dlu : G.dist x (f lu) = 3 := hL.dist_three hlu hlu'
  rw [SimpleGraph.dist_comm]
  by_contra hlt
  have hge2 : 2 ≤ G.dist (f b) (f lu) := by have := dist_le_dist_add hc x (f b) (f lu); omega
  have hd2 : G.dist (f b) (f lu) = 2 := by omega
  obtain ⟨p, hplu, hbp⟩ := exists_parent hc (f b) (by omega : 0 < G.dist (f b) (f lu))
  have hbp' : G.Adj (f b) p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have dxp : G.dist x p = 2 := by
    have t1 := dist_adj_le hc x hbp'
    have t2 := dist_adj_le hc x hplu.symm
    have hp1 : G.dist x p ≠ 1 := fun e => not_adj_of_horiz_eq_zero h1 db e hbp'
    omega
  have hp_eq : p = f (l2par m lu) := hL.up lu hlu hlu' p hplu.symm dxp
  subst hp_eq
  obtain ⟨j, hj, hmj, heq⟩ := hL.nbr b (by omega) (f (l2par m lu)) hbp'
  have hpar_lt : l2par m lu < 20 := by have := l2par_lt m lu hlu' (by omega); omega
  have ej : j = l2par m lu := hL.inj j hj (l2par m lu) hpar_lt heq.symm
  rw [ej] at hmj
  have hfin : ∀ br ∈ [1, 2, 3], ∀ u ∈ l2parents,
      ((br, l2par m u) ∈ l2tree m ∨ (l2par m u, br) ∈ l2tree m) → l2anc m u = br := by
    cases m <;> decide +kernel
  exact hne (hfin b (by simp; omega) lu (mem_l2parents_iff.mpr ⟨hlu, hlu'⟩) hmj)

/-- Bitmask of branches `b ∈ {1, 2, 3}` seeing `f lu` within distance `3` in `l2tree m` alone. -/
def l2BaseMask (m : Bool) (lu : ℕ) : ℕ :=
  let c := 1 <<< (l2anc m lu - 1)
  if m then
    if lu = 13 then c ||| 1 else if lu = 10 then c ||| 2 else c
  else c

/-- In `IsL2Tree m` with `horiz₁ = 0`, if `G.dist (f b) (f lu) = 3`, then either `b` is already in
`l2BaseMask m lu` (via the L2 edge `(4, 6)` in Mode 1) OR there is an L3 horizontal edge from
branch `b` to `lu`. -/
theorem l2_dist_three_l3 {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hc : G.Connected) (hL : IsL2Tree m G x f)
    (h1 : horiz G x 1 = 0) {b lu : ℕ} (hb : 0 < b) (hb' : b < 4)
    (hlu : 10 ≤ lu) (hlu' : lu < 20) (d3 : G.dist (f b) (f lu) = 3) :
    (l2BaseMask m lu >>> (b - 1)) % 2 = 1 ∨
      ∃ w, 10 ≤ w ∧ w < 20 ∧ l2anc m w = b ∧ G.Adj (f w) (f lu) := by
  have db : G.dist x (f b) = 1 := hL.dist_one hb hb'
  have dlu : G.dist x (f lu) = 3 := hL.dist_three hlu hlu'
  obtain ⟨p, q, hbp, hpq, hqu, dp, dq⟩ := TreeChart.dist_three_step_layer3 hc h1 db dlu d3
  obtain ⟨lp, hlp1, hlp2, rfl⟩ := hL.cover₂ hc dp
  obtain ⟨j1, hj1, hm1, heq1⟩ := hL.nbr b (by omega) (f lp) hbp
  have ej1 : j1 = lp := hL.inj j1 hj1 lp (by omega) heq1.symm
  rw [ej1] at hm1
  rcases dq with dq2 | dq3
  · left
    have hq_eq : q = f (l2par m lu) := hL.up lu hlu hlu' q hqu.symm dq2
    subst hq_eq
    obtain ⟨j2, hj2, hm2, heq2⟩ := hL.nbr lp hlp2 (f (l2par m lu)) hpq
    have hpar_lt : l2par m lu < 20 := by have := l2par_lt m lu hlu' (by omega); omega
    have ej2 : j2 = l2par m lu := hL.inj j2 hj2 (l2par m lu) hpar_lt heq2.symm
    rw [ej2] at hm2
    have hfin : ∀ br ∈ [1, 2, 3], ∀ p ∈ List.range 10, 4 ≤ p → ∀ u ∈ l2parents,
        ((br, p) ∈ l2tree m ∨ (p, br) ∈ l2tree m) →
        ((p, l2par m u) ∈ l2tree m ∨ (l2par m u, p) ∈ l2tree m) →
        (l2BaseMask m u >>> (br - 1)) % 2 = 1 := by
      cases m <;> decide +kernel
    exact hfin b (by simp; omega) lp (List.mem_range.mpr hlp2) hlp1
      lu (mem_l2parents_iff.mpr ⟨hlu, hlu'⟩) hm1 hm2
  · right
    obtain ⟨lq, hlq1, hlq2, rfl⟩ := hL.cover₃ hc dq3
    obtain ⟨j2, hj2, hm2, heq2⟩ := hL.nbr lp hlp2 (f lq) hpq
    have ej2 : j2 = lq := hL.inj j2 hj2 lq hlq2 heq2.symm
    rw [ej2] at hm2
    have hfin : ∀ br ∈ [1, 2, 3], ∀ p ∈ List.range 10, 4 ≤ p → ∀ u ∈ l2parents,
        ((br, p) ∈ l2tree m ∨ (p, br) ∈ l2tree m) →
        ((p, u) ∈ l2tree m ∨ (u, p) ∈ l2tree m) → l2anc m u = br := by
      cases m <;> decide +kernel
    exact ⟨lq, hlq1, hlq2, hfin b (by simp; omega) lp (List.mem_range.mpr hlp2) hlp1
      lq (mem_l2parents_iff.mpr ⟨hlq1, hlq2⟩) hm1 hm2, hqu⟩

/-- In `IsL2Tree m`, if `G.dist (f b) w = 3` for a rim vertex `w` (`G.dist x w = 4`), then `w` has
a layer-three neighbour `f l` in branch `b`. -/
theorem l2_dist_three_rim {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Bool} {x : V} {f : ℕ → V} (hc : G.Connected) (hL : IsL2Tree m G x f)
    {b : ℕ} (hb : 0 < b) (hb' : b < 4) {w : V} (dw : G.dist x w = 4)
    (d3 : G.dist (f b) w = 3) :
    ∃ l, 10 ≤ l ∧ l < 20 ∧ l2anc m l = b ∧ G.Adj (f l) w := by
  have db : G.dist x (f b) = 1 := hL.dist_one hb hb'
  obtain ⟨p, q, hbp, hpq, hqw, dp, dq⟩ := TreeChart.dist_three_step_layer4 hc db dw d3
  obtain ⟨lp, hlp1, hlp2, rfl⟩ := hL.cover₂ hc dp
  obtain ⟨lq, hlq1, hlq2, rfl⟩ := hL.cover₃ hc dq
  obtain ⟨j1, hj1, hm1, heq1⟩ := hL.nbr b (by omega) (f lp) hbp
  have ej1 : j1 = lp := hL.inj j1 hj1 lp (by omega) heq1.symm
  rw [ej1] at hm1
  obtain ⟨j2, hj2, hm2, heq2⟩ := hL.nbr lp hlp2 (f lq) hpq
  have ej2 : j2 = lq := hL.inj j2 hj2 lq hlq2 heq2.symm
  rw [ej2] at hm2
  have hfin : ∀ br ∈ [1, 2, 3], ∀ p ∈ List.range 10, 4 ≤ p → ∀ u ∈ l2parents,
      ((br, p) ∈ l2tree m ∨ (p, br) ∈ l2tree m) →
      ((p, u) ∈ l2tree m ∨ (u, p) ∈ l2tree m) → l2anc m u = br := by
    cases m <;> decide +kernel
  exact ⟨lq, hlq1, hlq2, hfin b (by simp; omega) lp (List.mem_range.mpr hlp2) hlp1
    lq (mem_l2parents_iff.mpr ⟨hlq1, hlq2⟩) hm1 hm2, hqw⟩

end MathProofs.ErdosGyarfas.DiameterFour.L2Chart

