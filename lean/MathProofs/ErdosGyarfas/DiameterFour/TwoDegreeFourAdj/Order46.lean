import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CaseT0
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs46

/-!
# Adjacent degree-four hubs at order `46`

No finite simple graph of diameter at most four on `46` vertices with two adjacent degree-four
hubs `h ≠ k` and all remaining vertices cubic can avoid both `C₄` and `C₈` (`false_of_46`).

By `TwoHubs.false_of_sub_two` (which does not assume `¬G.Adj h k`), it suffices to refute the
existence of a W-root `x` at distance four from both hubs (`Hyp46.false_of_t0`). At such an `x`,
every deficit vanishes (`wroot_zero`), and `h`, `k` lie in cones `ch`, `ck` of neighbours of `x`:

* **Case 1 (`ch = ck`, `false_of_same_cone_hubs`):** `c₁ := ch = ck` is a `t = 2` W-root whose
  only deficit is the horizontal edge `h k` (`h₃ = 2`, all other deficits zero).
  - If `h` and `k` lie in different branches of `c₁`, normalizing `(h, k) ↦ (10, 14)` is refuted
    by `Certs46.ref_46_diff`.
  - If `h` and `k` lie in the same branch of `c₁`, normalizing `f 2 = x`, `h = 10`, `k ∈ {11, 12}`
    places the four vertices of `L₃(x)` in each of the other two cones `c₂, c₃` at rim slots
    `30..33` and `34..37`. Each hub has one cubic rim neighbour in `c₂` and one in `c₃`, yielding
    18 normalized `(k, w₁, w₂)` configurations: 13 are refuted directly by
    `Certs46.refuted_same_direct`, and the remaining 5 split on the third neighbour of rim vertex
    `22` (normalized to `{23..29, 38}`), refuted by `Certs46.refuted_same_ext`.
* **Case 2 (`ch ≠ ck`, `false_of_diff_cone_hubs`):** `ch` and `ck` are `t = 1` W-roots while the
  third neighbour `c₃` of `x` has all deficits zero. Counting `k`'s three rim neighbours forces
  `k` to have `h` and one cubic neighbour `a' ≠ h` in cone `ch` (making `k` the unique rim fold
  of `ch`) plus one neighbour `s₂` in cone `c₃`; symmetrically `h` has `k`, one cubic neighbour
  `B ≠ k` in cone `ck`, and one neighbour `r₂` in cone `c₃`. Normalizing the `ch`-tree with
  `f 2 = x`, `h = 10`, `a' = 12`, `k = 22`, `B = 23`, `r₂ = 24`, `P = 14`, `Q = 30`, `Q' = 31`,
  and `r₂`'s parent `34` reduces `s₂` (and its parent in `c₃`) to `s₂ = 24` (`Certs46.ref_46_fork_24`)
  or `(s₂, w) ∈ {25, 27, 28, 38} × {34, 35, 36}` (`Certs46.refuted_fork_ext`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj

open SimpleGraph Finset RootedTree TreeChart TwoDegreeFour42

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Swap two natural-number indices `a` and `b`. -/
private def swapIdx (a b i : ℕ) : ℕ :=
  if i = a then b else if i = b then a else i

private theorem swapIdx_invol (a b i : ℕ) : swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx; split_ifs <;> omega

private theorem swapIdx_eq_self {a b i : ℕ} (ha : i ≠ a) (hb : i ≠ b) : swapIdx a b i = i := by
  unfold swapIdx; simp [ha, hb]

private theorem swapIdx_left (a b : ℕ) : swapIdx a b a = b := by
  unfold swapIdx; simp

private theorem swapIdx_right (a b : ℕ) : swapIdx a b b = a := by
  unfold swapIdx; split_ifs <;> omega

/-- Bundled labelling data for a 46-vertex `TreeChart` rooted at `x` with tree `f`. -/
private structure TreeLabelling (G : SimpleGraph V) (x : V) (f : ℕ → V)
    (E : List (ℕ × ℕ)) (g : ℕ → V) : Prop where
  gt : ∀ i < 22, g i = f i
  erange : ∀ e ∈ E, e.1 < 46 ∧ e.2 < 46
  eadj : ∀ e ∈ E, G.Adj (g e.1) (g e.2)
  cl_cov : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j
  far : ∀ i < 46, i ∉ cl → 4 ≤ G.dist (g 0) (g i)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem TreeLabelling.swap {x : V} {f : ℕ → V} {E : List (ℕ × ℕ)} {g : ℕ → V}
    (L : TreeLabelling G x f E g) {a b : ℕ} (ha : 22 ≤ a) (ha' : a < 46)
    (hb : 22 ≤ b) (hb' : b < 46)
    (hinv : ∀ e ∈ E, (swapIdx a b e.1, swapIdx a b e.2) ∈ E) :
    TreeLabelling G x f E (g ∘ swapIdx a b) where
  gt i hi := by
    change g (swapIdx a b i) = f i
    rw [swapIdx_eq_self (by omega) (by omega), L.gt i hi]
  erange := L.erange
  eadj e he := by
    change G.Adj (g (swapIdx a b e.1)) (g (swapIdx a b e.2))
    exact L.eadj _ (hinv e he)
  cl_cov i hi w hw := by
    have hi22 : i < 22 := List.mem_range.mp hi
    change G.Adj (g (swapIdx a b i)) w at hw
    rw [swapIdx_eq_self (by omega) (by omega)] at hw
    obtain ⟨j, hj, rfl⟩ := L.cl_cov i hi w hw
    refine ⟨swapIdx a b j, ?_, by change g j = g (swapIdx a b (swapIdx a b j)); rw [swapIdx_invol]⟩
    have hsi : swapIdx a b i = i := swapIdx_eq_self (by omega) (by omega)
    rcases hj with hj | hj
    · left; have := hinv (i, j) hj; rwa [hsi] at this
    · right; have := hinv (j, i) hj; rwa [hsi] at this
  far i hi hni := by
    have hi22 : 22 ≤ i := by simp only [cl, List.mem_range, not_lt] at hni; exact hni
    have hs0 : swapIdx a b 0 = 0 := swapIdx_eq_self (by omega) (by omega)
    have hsi_lt : swapIdx a b i < 46 := by unfold swapIdx; split_ifs <;> omega
    have hsi_ni : swapIdx a b i ∉ cl := by
      simp only [cl, List.mem_range, not_lt]; unfold swapIdx; split_ifs <;> omega
    change 4 ≤ G.dist (g (swapIdx a b 0)) (g (swapIdx a b i))
    rw [hs0]; exact L.far _ hsi_lt hsi_ni

private theorem mem_extSameSpecs_of_not_direct :
    ∀ k ∈ [11, 12], ∀ w₁ ∈ [30, 31, 32], ∀ w₂ ∈ [34, 35, 36],
      (k, w₁, w₂) ∉ Certs46.directSameSpecs →
      ∀ v ∈ [23, 24, 25, 26, 27, 28, 29, 38], (k, w₁, w₂, v) ∈ Certs46.extSameSpecs := by
  decide

private theorem extraSameBase_range :
    ∀ k ∈ [11, 12], ∀ w₁ ∈ [30, 31, 32], ∀ w₂ ∈ [34, 35, 36],
      ∀ e ∈ Certs46.extraSameBase k w₁ w₂, e.1 < 46 ∧ e.2 < 46 := by
  decide

private theorem extraSameExt_range :
    ∀ k ∈ [11, 12], ∀ w₁ ∈ [30, 31, 32], ∀ w₂ ∈ [34, 35, 36],
      ∀ v ∈ [23, 24, 25, 26, 27, 28, 29, 38],
      ∀ e ∈ Certs46.extraSameBase k w₁ w₂ ++ [(22, v)], e.1 < 46 ∧ e.2 < 46 := by
  decide

/-- Hypotheses of two adjacent degree-four hubs at order `46` with no `C₄` and no `C₈`. -/
structure Hyp46 (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  ne : h ≠ k
  dh : G.degree h = 4
  dk : G.degree k = 4
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  adj : G.Adj h k
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 46

variable {h k : V}

namespace Hyp46

variable (H : Hyp46 G h k)
include H

theorem symm : Hyp46 G k h :=
  ⟨H.diam, H.ne.symm, H.dk, H.dh, fun v hv hv' => H.cubic v hv' hv, H.adj.symm,
    H.no4, H.no8, H.card⟩

theorem conn : G.Connected := H.diam.1

theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 = ∑ u ∈ layer G w 3, (G.degree u - 3) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  have := H.card
  omega

theorem wroot_zero {w : V} (hw : G.dist w h = 4) (hw' : G.dist w k = 4) :
    horiz G w 1 = 0 ∧ horiz G w 2 = 0 ∧ horiz G w 3 = 0 ∧ surplus G w 2 = 0 ∧
      surplus G w 3 = 0 ∧ surplus G w 4 = 0 := by
  have hw1 : 3 ≤ G.dist h w := by rw [SimpleGraph.dist_comm]; omega
  have hw2 : 3 ≤ G.dist k w := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity hw1 hw2
  have h0 := sum_excess_eq_zero_of_notMem H.cubic (S := layer G w 3)
    (fun hm => by rw [mem_layer] at hm; omega) (fun hm => by rw [mem_layer] at hm; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem cubic_of_four {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) :
    G.degree x = 3 :=
  H.cubic x (by rintro rfl; simp at hxh) (by rintro rfl; simp at hxk)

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

/-- A cubic rim neighbour of `h` (i.e. `r ≠ k`) cannot lie in the cone of `h`. -/
theorem nbr_not_in_cone_of_ne {x y r : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (hy : G.Adj x y) (hyh : G.dist y h = 3) (hr : G.dist x r = 4) (hhr : G.Adj h r)
    (hrk : r ≠ k) : G.dist y r ≠ 3 := by
  obtain ⟨h1, h2, h3, b2, b3, -⟩ := H.wroot_zero hxh hxk
  have rc : G.degree r = 3 := H.cubic r hhr.ne.symm hrk
  intro hyr
  exact false_of_same_cone H.conn H.diam.2 (H.cubic_of_four hxh hxk) h1 h2 h3 b2 b3 H.no8 hy hr
    rc hyr hxh hyh hhr.symm

/-- At a W-root `x` seeing neither hub at distance three, `h` has three neighbours in layer four. -/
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

/-- Refute a 46-vertex chart `E ++ extra` given a `TreeLabelling` for `E` and valid `extra` edges. -/
private theorem false_of_chart_extra {x : V} {f : ℕ → V} {E : List (ℕ × ℕ)} {g : ℕ → V}
    (L : TreeLabelling G x f E g) {p q : ℕ} (hp : p < 46) (hq : q < 46)
    (hgp : g p = h) (hgq : g q = k) {extra : List (ℕ × ℕ)}
    (hexR : ∀ e ∈ extra, e.1 < 46 ∧ e.2 < 46) (hexA : ∀ e ∈ extra, G.Adj (g e.1) (g e.2))
    (href : Completion.Refuted 46 [(p, 4), (q, 4)] (Completion.init 46 (E ++ extra) cl 0 0)) :
    False := by
  have hErange : ∀ e ∈ E ++ extra, e.1 < 46 ∧ e.2 < 46 := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact L.erange e he
    · exact hexR e he
  have hE : ∀ e ∈ E ++ extra, G.Adj (g e.1) (g e.2) := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact L.eadj e he
    · exact hexA e he
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ E ++ extra ∨ (j, i) ∈ E ++ extra) ∧ w = g j := by
    intro i hi w hw
    obtain ⟨j, hj, rfl⟩ := L.cl_cov i hi w hw
    exact ⟨j, hj.elim (fun h => Or.inl (List.mem_append_left _ h))
      (fun h => Or.inr (List.mem_append_left _ h)), rfl⟩
  have hb := Completion.bijective_of_labelling g hErange hCl L.far (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 46 → j < 46 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  refine Completion.false_of_labelling g hErange hE hCl L.far (by omega) H.card
    (by omega : 0 < 46) (by omega : 0 < 46) G.irrefl (fun i hi => ?_) H.no4 H.no8 H.diam href
  rw [Completion.degOf_two]
  split_ifs with hiq
  · rcases hiq with rfl | rfl
    · rw [hgp, H.dh]
    · rw [hgq, H.dk]
  · rw [not_or] at hiq
    exact H.cubic _ (fun e => hiq.1 (inj hi hp (e.trans hgp.symm)))
      (fun e => hiq.2 (inj hi hq (e.trans hgq.symm)))

/-- **Helper for Case 1 (`ch = ck`):** given `c₁` holding both hubs `h, k` and `c₂, c₃` the other
two neighbours of `x`, any hub `u ∈ {h, k}` has one cubic rim neighbour in cone `c₂` and one in
cone `c₃` (alongside its layer-three parent from `x` and the other hub). -/
private theorem hub_rim_cones {x c₁ c₂ c₃ : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (ac1 : G.Adj x c₁) (ac2 : G.Adj x c₂) (ac3 : G.Adj x c₃)
    (h1h : G.dist c₁ h = 3) (h1k : G.dist c₁ k = 3) (h2c : c₂ ≠ c₁) (h3c : c₃ ≠ c₁)
    (hall : ∀ w, G.Adj x w → w = c₁ ∨ w = c₂ ∨ w = c₃) :
    ∃ r₁ r₂, G.Adj h r₁ ∧ G.Adj h r₂ ∧ G.dist x r₁ = 4 ∧ G.dist x r₂ = 4 ∧
      G.dist c₂ r₁ = 3 ∧ G.dist c₃ r₂ = 3 ∧ G.dist c₁ r₁ = 4 ∧ G.dist c₁ r₂ = 4 ∧
      r₁ ≠ k ∧ r₂ ≠ k ∧ r₁ ≠ r₂ := by
  classical
  have e2h := H.dist_eq_four_of_ne_cone hxh hxk ac2 ac1 hxh h1h h2c
  have e3h := H.dist_eq_four_of_ne_cone hxh hxk ac3 ac1 hxh h1h h3c
  have e2k := H.dist_eq_four_of_ne_cone hxh hxk ac2 ac1 hxk h1k h2c
  have e3k := H.dist_eq_four_of_ne_cone hxh hxk ac3 ac1 hxk h1k h3c
  obtain ⟨-, -, -, -, -, z2⟩ := H.wroot_zero e2h e2k
  obtain ⟨-, -, -, -, -, z3⟩ := H.wroot_zero e3h e3k
  have l2 := nbrAt_le_surplus_add_one (G := G) (x := c₂) (i := 3) (j := 4) rfl e2h
  have l3 := nbrAt_le_surplus_add_one (G := G) (x := c₃) (i := 3) (j := 4) rfl e3h
  have h3 := H.three_le_nbrAt hxh hxk
  let A : Finset V := ((layer G x 4).filter (G.Adj h)).erase k
  have hk_mem : k ∈ (layer G x 4).filter (G.Adj h) :=
    mem_filter.mpr ⟨mem_layer.mpr hxk, H.adj⟩
  have hA2 : 2 ≤ #A := by
    have := card_erase_of_mem hk_mem
    dsimp only [A]; unfold nbrAt at h3; omega
  let A2 : Finset V := A.filter fun r => G.dist c₂ r = 3
  let A3 : Finset V := A.filter fun r => G.dist c₃ r = 3
  have hsub : A ⊆ A2 ∪ A3 := by
    intro r hr
    rw [mem_erase, mem_filter, mem_layer] at hr
    obtain ⟨hrk, hxr, hhr⟩ := hr
    obtain ⟨y, hxy, hyr⟩ := exists_cone H.conn hxr
    rw [mem_union, mem_filter, mem_filter]
    rcases hall y hxy with rfl | rfl | rfl
    · exact absurd hyr (H.nbr_not_in_cone_of_ne hxh hxk ac1 h1h hxr hhr hrk)
    · exact Or.inl ⟨mem_erase.mpr ⟨hrk, mem_filter.mpr ⟨mem_layer.mpr hxr, hhr⟩⟩, hyr⟩
    · exact Or.inr ⟨mem_erase.mpr ⟨hrk, mem_filter.mpr ⟨mem_layer.mpr hxr, hhr⟩⟩, hyr⟩
  have hA2_le : #A2 ≤ 1 := by
    have hs : A2 ⊆ (layer G c₂ 3).filter (G.Adj h) := fun r hr => by
      simp only [A2, A, mem_filter, mem_erase, mem_layer] at hr ⊢
      exact ⟨hr.2, hr.1.2.2⟩
    have := card_le_card hs; unfold nbrAt at l2; omega
  have hA3_le : #A3 ≤ 1 := by
    have hs : A3 ⊆ (layer G c₃ 3).filter (G.Adj h) := fun r hr => by
      simp only [A3, A, mem_filter, mem_erase, mem_layer] at hr ⊢
      exact ⟨hr.2, hr.1.2.2⟩
    have := card_le_card hs; unfold nbrAt at l3; omega
  have hcA := (card_le_card hsub).trans (card_union_le A2 A3)
  obtain ⟨r₁, hr1⟩ := Finset.card_pos.mp (by omega : 0 < #A2)
  obtain ⟨r₂, hr2⟩ := Finset.card_pos.mp (by omega : 0 < #A3)
  simp only [A2, A3, A, mem_filter, mem_erase, mem_layer] at hr1 hr2
  have hc1r1 := H.dist_eq_four_of_ne_cone hxh hxk ac1 ac2 hr1.1.2.1 hr1.2 h2c.symm
  have hc1r2 := H.dist_eq_four_of_ne_cone hxh hxk ac1 ac3 hr2.1.2.1 hr2.2 h3c.symm
  have hr12 : r₁ ≠ r₂ := by
    rintro rfl
    obtain ⟨-, -, -, b2, b3, -⟩ := H.wroot_zero hxh hxk
    have h23 : c₂ ≠ c₃ := by
      -- `c₂` and `c₃` are distinct since otherwise `r₁` is in both cones; actually wait:
      -- we didn't pass `c₂ ≠ c₃` yet! Check `r₁ ≠ r₂` by `hr1`, `hr2`? Let's pass `c₂ ≠ c₃`!
      by_contra heq; subst heq
      have : A2 = A3 := rfl
      have : #(A2 ∪ A3) = #A2 := by rw [← this, union_idempotent]
      have := card_le_card hsub; omega
    exact h23 (eq_of_cone H.conn b2 b3 H.no8 (SimpleGraph.dist_eq_one_iff_adj.mpr ac2)
      (SimpleGraph.dist_eq_one_iff_adj.mpr ac3) hr1.1.2.1 hr1.2 hr2.2)
  exact ⟨r₁, r₂, hr1.1.2.2, hr2.1.2.2, hr1.1.2.1, hr2.1.2.1, hr1.2, hr2.2, hc1r1, hc1r2,
    hr1.1.1, hr2.1.1, hr12⟩

/-- **Case 1b (`ch = ck`, same branch of `c₁`):** given `IsTree G c₁ f₃` with `f₃ 2 = x`,
`f₃ 10 = h`, `f₃ kk = k` (`kk ∈ {11, 12}`), and all deficits at `c₁` vanishing except `h₃ = 2`. -/
private theorem false_of_same_branch_hubs {x c₁ c₂ c₃ : V} (hxh : G.dist x h = 4)
    (hxk : G.dist x k = 4) (ac1 : G.Adj x c₁) (ac2 : G.Adj x c₂) (ac3 : G.Adj x c₃)
    (h1h : G.dist c₁ h = 3) (h1k : G.dist c₁ k = 3) (h2c : c₂ ≠ c₁) (h3c : c₃ ≠ c₁)
    (hall : ∀ w, G.Adj x w → w = c₁ ∨ w = c₂ ∨ w = c₃)
    (h3 : horiz G c₁ 3 = 2) (b2 : surplus G c₁ 2 = 0) (b3 : surplus G c₁ 3 = 0)
    (b4 : surplus G c₁ 4 = 0) {f₃ : ℕ → V} (hT₃ : IsTree G c₁ f₃) (hf3_x : f₃ 2 = x)
    (hf3_10 : f₃ 10 = h) {kk : ℕ} (hkk_or : kk = 11 ∨ kk = 12) (hf3_kk : f₃ kk = k) : False := by
  have hc := H.conn
  have hc23_at_67 : (f₃ 6 = c₂ ∧ f₃ 7 = c₃) ∨ (f₃ 6 = c₃ ∧ f₃ 7 = c₂) := by
    have h6 := hT₃.adj 6 (by decide) (by decide)
    have h7 := hT₃.adj 7 (by decide) (by decide)
    have h6_ne : f₃ 6 ≠ c₁ := fun e => by have := hT₃.dist 6 (by decide); rw [e] at this; simp [chartLayer] at this
    have h7_ne : f₃ 7 ≠ c₁ := fun e => by have := hT₃.dist 7 (by decide); rw [e] at this; simp [chartLayer] at this
    have h67 : f₃ 6 ≠ f₃ 7 := fun e => by have := hT₃.inj 6 (by decide) 7 (by decide) e; omega
    change G.Adj (f₃ 2) (f₃ 6) at h6; change G.Adj (f₃ 2) (f₃ 7) at h7
    rw [hf3_x] at h6 h7
    rcases hall _ h6 with e6 | e6 | e6 <;> rcases hall _ h7 with e7 | e7 | e7
    all_goals first | exact absurd e6 h6_ne | exact absurd e7 h7_ne
                    | exact absurd (e6.trans e7.symm) h67 | exact Or.inl ⟨e6, e7⟩ | exact Or.inr ⟨e6, e7⟩
  obtain ⟨r₁, r₂, ahr1, ahr2, xr1, xr2, c2r1, c3r2, c1r1, c1r2, hr1k, hr2k, hr12⟩ :=
    H.hub_rim_cones hxh hxk ac1 ac2 ac3 h1h h1k h2c h3c hall
  obtain ⟨s₁, s₂, aks1, aks2, xs1, xs2, c2s1, c3s2, c1s1, c1s2, hs1h, hs2h, hs12⟩ :=
    H.symm.hub_rim_cones hxk hxh ac1 ac2 ac3 h1k h1h h2c h3c hall
  obtain ⟨m₁, u₁, ac2m1, am1u1, au1r1, xm1, xu1⟩ :=
    exists_cone_path hc (SimpleGraph.dist_eq_one_iff_adj.mpr ac2) xr1 c2r1
  obtain ⟨m₂, u₂, ac3m2, am2u2, au2r2, xm2, xu2⟩ :=
    exists_cone_path hc (SimpleGraph.dist_eq_one_iff_adj.mpr ac3) xr2 c3r2
  obtain ⟨ms₁, us₁, ac2ms1, ams1us1, aus1s1, xms1, xus1⟩ :=
    exists_cone_path hc (SimpleGraph.dist_eq_one_iff_adj.mpr ac2) xs1 c2s1
  obtain ⟨ms₂, us₂, ac3ms2, ams2us2, aus2s2, xms2, xus2⟩ :=
    exists_cone_path hc (SimpleGraph.dist_eq_one_iff_adj.mpr ac3) xs2 c3s2
  have hr1_cub : G.degree r₁ = 3 := H.cubic r₁ ahr1.ne.symm hr1k
  have hhu1 : h ≠ u₁ := ne_of_apply_ne (G.dist x) (by omega)
  obtain ⟨vr1, ar1v, hvr1_h, hvr1_u1, -⟩ :=
    exists_third_nbr hr1_cub ahr1.symm au1r1.symm hhu1
  obtain ⟨f₄, hT₄, hf4_x, hf4_10, hf4_kk, hf4_6, hf4_7⟩ :
      ∃ f₄, IsTree G c₁ f₄ ∧ f₄ 2 = x ∧ f₄ 10 = h ∧ f₄ kk = k ∧ f₄ 6 = c₂ ∧ f₄ 7 = c₃ := by
    rcases hc23_at_67 with ⟨e6, e7⟩ | ⟨e6, e7⟩
    · exact ⟨f₃, hT₃, hf3_x, hf3_10, hf3_kk, e6, e7⟩
    · refine ⟨f₃ ∘ swapSub 1, hT₃.comp (isAut_swapSub 1 (by decide)),
        by change f₃ (swapSub 1 2) = x; simp [swapSub, hf3_x],
        by change f₃ (swapSub 1 10) = h; simp [swapSub, hf3_10],
        by change f₃ (swapSub 1 kk) = k; rcases hkk_or with rfl | rfl <;> simp [swapSub, hf3_kk],
        by change f₃ (swapSub 1 6) = c₂; simp [swapSub, e7],
        by change f₃ (swapSub 1 7) = c₃; simp [swapSub, e6]⟩
  have hm1_at : f₄ 14 = m₁ ∨ f₄ 15 = m₁ := by
    obtain ⟨j, hj, hmj, hjm⟩ := hT₄.nbr 6 (by decide) m₁ (hf4_6.symm ▸ ac2m1)
    have hj_ne2 : j ≠ 2 := fun e => by subst e; rw [hf4_x] at hjm; rw [← hjm] at xm1; simp at xm1
    have : j = 14 ∨ j = 15 := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hj_ne2
      · interval_cases j <;> simp [par] at h <;> omega
    rcases this with rfl | rfl; exact Or.inl hjm.symm; exact Or.inr hjm.symm
  obtain ⟨f₅, hT₅, hf5_x, hf5_10, hf5_kk, hf5_6, hf5_7, hf5_14⟩ :
      ∃ f₅, IsTree G c₁ f₅ ∧ f₅ 2 = x ∧ f₅ 10 = h ∧ f₅ kk = k ∧ f₅ 6 = c₂ ∧ f₅ 7 = c₃ ∧
        f₅ 14 = m₁ := by
    rcases hm1_at with e14 | e15
    · exact ⟨f₄, hT₄, hf4_x, hf4_10, hf4_kk, hf4_6, hf4_7, e14⟩
    · refine ⟨f₄ ∘ swapLeaves 6, hT₄.comp (isAut_swapLeaves 6 (by decide) (by decide)),
        by change f₄ (swapLeaves 6 2) = x; simp [swapLeaves, hf4_x],
        by change f₄ (swapLeaves 6 10) = h; simp [swapLeaves, hf4_10],
        by change f₄ (swapLeaves 6 kk) = k; rcases hkk_or with rfl | rfl <;> simp [swapLeaves, hf4_kk],
        by change f₄ (swapLeaves 6 6) = c₂; simp [swapLeaves, hf4_6],
        by change f₄ (swapLeaves 6 7) = c₃; simp [swapLeaves, hf4_7],
        by change f₄ (swapLeaves 6 14) = m₁; simp [swapLeaves, e15]⟩
  have hm2_at5 : f₅ 16 = m₂ ∨ f₅ 17 = m₂ := by
    obtain ⟨j, hj, hmj, hjm⟩ := hT₅.nbr 7 (by decide) m₂ (hf5_7.symm ▸ ac3m2)
    have hj_ne2 : j ≠ 2 := fun e => by subst e; rw [hf5_x] at hjm; rw [← hjm] at xm2; simp at xm2
    have : j = 16 ∨ j = 17 := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hj_ne2
      · interval_cases j <;> simp [par] at h <;> omega
    rcases this with rfl | rfl; exact Or.inl hjm.symm; exact Or.inr hjm.symm
  obtain ⟨f₆, hT₆, hf6_x, hf6_10, hf6_kk, hf6_6, hf6_7, hf6_14, hf6_16⟩ :
      ∃ f₆, IsTree G c₁ f₆ ∧ f₆ 2 = x ∧ f₆ 10 = h ∧ f₆ kk = k ∧ f₆ 6 = c₂ ∧ f₆ 7 = c₃ ∧
        f₆ 14 = m₁ ∧ f₆ 16 = m₂ := by
    rcases hm2_at5 with e16 | e17
    · exact ⟨f₅, hT₅, hf5_x, hf5_10, hf5_kk, hf5_6, hf5_7, hf5_14, e16⟩
    · refine ⟨f₅ ∘ swapLeaves 7, hT₅.comp (isAut_swapLeaves 7 (by decide) (by decide)),
        by change f₅ (swapLeaves 7 2) = x; simp [swapLeaves, hf5_x],
        by change f₅ (swapLeaves 7 10) = h; simp [swapLeaves, hf5_10],
        by change f₅ (swapLeaves 7 kk) = k; rcases hkk_or with rfl | rfl <;> simp [swapLeaves, hf5_kk],
        by change f₅ (swapLeaves 7 6) = c₂; simp [swapLeaves, hf5_6],
        by change f₅ (swapLeaves 7 7) = c₃; simp [swapLeaves, hf5_7],
        by change f₅ (swapLeaves 7 14) = m₁; simp [swapLeaves, hf5_14],
        by change f₅ (swapLeaves 7 16) = m₂; simp [swapLeaves, e17]⟩
  have hvr1_c1_4 : G.dist c₁ vr1 = 4 := by
    have hle := H.diam.2 c₁ vr1
    have hge := dist_adj_le hc c₁ ar1v.symm
    have hne3 : G.dist c₁ vr1 ≠ 3 := fun hv3 => by
      have hnb := nbrAt_le_surplus_add_one (G := G) (x := c₁) (i := 3) (j := 4) rfl c1r1
      rw [b4] at hnb
      have := two_le_nbrAt h1h hv3 ahr1.symm ar1v hvr1_h.symm
      omega
    omega
  obtain ⟨p_v, hpv_adj, hpv_d⟩ := exists_parent hc c₁ (by omega : 0 < G.dist c₁ vr1)
  obtain ⟨lv, hlv, hlv', hflv⟩ := hT₆.cover₃ hc (by omega : G.dist c₁ p_v = 3)
  obtain ⟨f, hT, hf_x, hf_10, hf_kk, hf_6, hf_7, hf_14, hf_16, hvr1_br3⟩ :
      ∃ f, IsTree G c₁ f ∧ f 2 = x ∧ f 10 = h ∧ f kk = k ∧ f 6 = c₂ ∧ f 7 = c₃ ∧
        f 14 = m₁ ∧ f 16 = m₂ ∧ (18 ≤ lv → G.Adj (f 18) vr1) := by
    by_cases h18 : 18 ≤ lv
    · have halv : anc lv = 3 := by unfold anc; split_ifs <;> omega
      have hfix : ∀ i < 18, anc i ≠ 3 → toLeaf lv i = i := fun i hi hi3 =>
        toLeaf_of_anc_ne lv hlv' hlv i (by omega) (by rw [halv]; exact hi3)
      have h18_eq : toLeaf lv 18 = lv := by
        have := toLeaf_first lv hlv' hlv; have hdiv : (lv - 10) / 4 = 2 := by omega
        rw [hdiv] at this; simpa using this
      refine ⟨f₆ ∘ toLeaf lv, hT₆.comp (isAut_toLeaf lv hlv' hlv),
        by change f₆ (toLeaf lv 2) = x; rw [hfix 2 (by decide) (by decide), hf6_x],
        by change f₆ (toLeaf lv 10) = h; rw [hfix 10 (by decide) (by decide), hf6_10],
        by change f₆ (toLeaf lv kk) = k; rw [hfix kk (by rcases hkk_or with rfl | rfl <;> decide)
            (by rcases hkk_or with rfl | rfl <;> decide), hf6_kk],
        by change f₆ (toLeaf lv 6) = c₂; rw [hfix 6 (by decide) (by decide), hf6_6],
        by change f₆ (toLeaf lv 7) = c₃; rw [hfix 7 (by decide) (by decide), hf6_7],
        by change f₆ (toLeaf lv 14) = m₁; rw [hfix 14 (by decide) (by decide), hf6_14],
        by change f₆ (toLeaf lv 16) = m₂; rw [hfix 16 (by decide) (by decide), hf6_16],
        fun _ => by change G.Adj (f₆ (toLeaf lv 18)) vr1; rw [h18_eq, hflv]; exact hpv_adj⟩
    · exact ⟨f₆, hT₆, hf6_x, hf6_10, hf6_kk, hf6_6, hf6_7, hf6_14, hf6_16, fun h => absurd h h18⟩
  let E0 := TreeChart.E [(10, 1), (kk, 1)] [(10, kk)] []
  have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(10, 1), (kk, 1)] l := by
    intro l hl hl'
    by_cases h10l : l = 10
    · subst h10l; rw [hf_10, H.dh]; rcases hkk_or with rfl | rfl <;> decide
    by_cases hkkl : l = kk
    · subst hkkl; rw [hf_kk, H.dk]; rcases hkk_or with rfl | rfl <;> decide
    · rw [H.cubic (f l) (fun e => h10l (hT.inj l hl' 10 (by decide) (e.trans hf_10.symm)))
        (fun e => hkkl (hT.inj l hl' kk (by rcases hkk_or with rfl | rfl <;> decide) (e.trans hf_kk.symm)))]
      have hex0 : excessOf [(10, 1), (kk, 1)] l = 0 := by simp [excessOf, Ne.symm h10l, Ne.symm hkkl]
      rw [hex0]
  have ha10_kk : G.Adj (f 10) (f kk) := by rw [hf_10, hf_kk]; exact H.adj
  have hh_all := all_horiz_of_eq hc hT (es := [(10, kk)]) (by simp)
    (by intro e he; simp at he; subst he; dsimp only
        exact ⟨by decide, by rcases hkk_or with rfl | rfl <;> decide,
          by rcases hkk_or with rfl | rfl <;> decide, ha10_kk⟩)
    (by simp [h3])
  have hlen46 : 22 + ([] : List (V × ℕ × ℕ)).length +
      (freshSlots [(10, 1), (kk, 1)] [(10, kk)] (([] : List (V × ℕ × ℕ)).map Prod.snd)).length = 46 := by
    rcases hkk_or with rfl | rfl <;> (simp; decide)
  obtain ⟨-, g0, hgt0, hErange0, hE0, hCl0, hfar0, -⟩ :=
    TreeChart.exists_labels hc hT (n := 46) (near := [(10, 1), (kk, 1)]) (hor := [(10, kk)])
      (rlist := []) hdeg_f (by simp)
      (by intro e he; simp at he; subst he; dsimp only; rcases hkk_or with rfl | rfl <;> decide)
      (by intro e he; simp at he; subst he; exact ha10_kk)
      hh_all (by simp) (fun _ hm => by cases hm)
      (fun r dr => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr)
      (fun r dr nr => by
        have := sub_one_le_surplus (G := G) (y := c₁) (i := 3) (j := 4) rfl dr; omega)
      hlen46
  have L0 : TreeLabelling G c₁ f E0 g0 := ⟨hgt0, hErange0, hE0, hCl0, hfar0⟩
  have hinv_pair : ∀ a b, (a, b) ∈ [(22, 23), (30, 31), (32, 33), (34, 35), (36, 37), (38, 39)] ∨
      (kk = 11 ∧ a = 24 ∧ b = 25) ∨ (kk = 12 ∧ a = 26 ∧ b = 27) →
      ∀ e ∈ E0, (swapIdx a b e.1, swapIdx a b e.2) ∈ E0 := by
    intro a b hab
    rcases hab with hab | ⟨h11, rfl, rfl⟩ | ⟨h12, rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hkk_or with rfl | rfl <;> decide
    · subst h11; decide
    · subst h12; decide
  have rim_of_parent : ∀ (g : ℕ → V) (_L : TreeLabelling G c₁ f E0 g) (l a b : ℕ),
      (∀ j, (l, j) ∈ E0 ∨ (j, l) ∈ E0 → j < 22 ∨ j = a ∨ j = b) →
      10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist c₁ w = 4 → w = g a ∨ w = g b := by
    intro g L l a b hcov hl hl' w hlw dw4
    obtain ⟨j, hj, rfl⟩ := L.cl_cov l (List.mem_range.mpr (by omega)) w (by rw [L.gt l (by omega)]; exact hlw)
    rcases hcov j hj with hj22 | rfl | rfl
    · exfalso; rw [L.gt j hj22] at dw4
      have := hT.dist j hj22; have := lay_le_three j hj22; omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  have cov10 : ∀ j, (10, j) ∈ E0 ∨ (j, 10) ∈ E0 → j < 22 ∨ j = 22 ∨ j = 23 := by
    rcases hkk_or with rfl | rfl <;>
      exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 10 → e.2 < 22 ∨ e.2 = 22 ∨ e.2 = 23) ∧
            (e.2 = 10 → e.1 < 22 ∨ e.1 = 22 ∨ e.1 = 23) := by decide
        rcases hj with hj | hj
        · exact (this (10, j) hj).1 rfl
        · exact (this (j, 10) hj).2 rfl
  have cov14 : ∀ j, (14, j) ∈ E0 ∨ (j, 14) ∈ E0 → j < 22 ∨ j = 30 ∨ j = 31 := by
    rcases hkk_or with rfl | rfl <;>
      exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 14 → e.2 < 22 ∨ e.2 = 30 ∨ e.2 = 31) ∧
            (e.2 = 14 → e.1 < 22 ∨ e.1 = 30 ∨ e.1 = 31) := by decide
        rcases hj with hj | hj
        · exact (this (14, j) hj).1 rfl
        · exact (this (j, 14) hj).2 rfl
  have cov15 : ∀ j, (15, j) ∈ E0 ∨ (j, 15) ∈ E0 → j < 22 ∨ j = 32 ∨ j = 33 := by
    rcases hkk_or with rfl | rfl <;>
      exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 15 → e.2 < 22 ∨ e.2 = 32 ∨ e.2 = 33) ∧
            (e.2 = 15 → e.1 < 22 ∨ e.1 = 32 ∨ e.1 = 33) := by decide
        rcases hj with hj | hj
        · exact (this (15, j) hj).1 rfl
        · exact (this (j, 15) hj).2 rfl
  have cov16 : ∀ j, (16, j) ∈ E0 ∨ (j, 16) ∈ E0 → j < 22 ∨ j = 34 ∨ j = 35 := by
    rcases hkk_or with rfl | rfl <;>
      exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 16 → e.2 < 22 ∨ e.2 = 34 ∨ e.2 = 35) ∧
            (e.2 = 16 → e.1 < 22 ∨ e.1 = 34 ∨ e.1 = 35) := by decide
        rcases hj with hj | hj
        · exact (this (16, j) hj).1 rfl
        · exact (this (j, 16) hj).2 rfl
  have cov17 : ∀ j, (17, j) ∈ E0 ∨ (j, 17) ∈ E0 → j < 22 ∨ j = 36 ∨ j = 37 := by
    rcases hkk_or with rfl | rfl <;>
      exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 17 → e.2 < 22 ∨ e.2 = 36 ∨ e.2 = 37) ∧
            (e.2 = 17 → e.1 < 22 ∨ e.1 = 36 ∨ e.1 = 37) := by decide
        rcases hj with hj | hj
        · exact (this (17, j) hj).1 rfl
        · exact (this (j, 17) hj).2 rfl
  have cov18 : ∀ j, (18, j) ∈ E0 ∨ (j, 18) ∈ E0 → j < 22 ∨ j = 38 ∨ j = 39 := by
    rcases hkk_or with rfl | rfl <;>
      exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 18 → e.2 < 22 ∨ e.2 = 38 ∨ e.2 = 39) ∧
            (e.2 = 18 → e.1 < 22 ∨ e.1 = 38 ∨ e.1 = 39) := by decide
        rcases hj with hj | hj
        · exact (this (18, j) hj).1 rfl
        · exact (this (j, 18) hj).2 rfl
  let ck0 : ℕ := if kk = 11 then 24 else 26
  let ck1 : ℕ := if kk = 11 then 25 else 27
  have covkk : ∀ j, (kk, j) ∈ E0 ∨ (j, kk) ∈ E0 → j < 22 ∨ j = ck0 ∨ j = ck1 := by
    rcases hkk_or with rfl | rfl
    · exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 11 → e.2 < 22 ∨ e.2 = 24 ∨ e.2 = 25) ∧
            (e.2 = 11 → e.1 < 22 ∨ e.1 = 24 ∨ e.1 = 25) := by decide
        rcases hj with hj | hj
        · exact (this (11, j) hj).1 rfl
        · exact (this (j, 11) hj).2 rfl
    · exact fun j hj => by
        have : ∀ e ∈ E0, (e.1 = 12 → e.2 < 22 ∨ e.2 = 26 ∨ e.2 = 27) ∧
            (e.2 = 12 → e.1 < 22 ∨ e.1 = 26 ∨ e.1 = 27) := by decide
        rcases hj with hj | hj
        · exact (this (12, j) hj).1 rfl
        · exact (this (j, 12) hj).2 rfl
  have hr1_0 := rim_of_parent g0 L0 10 22 23 cov10 (by decide) (by decide) r₁ (hf_10.symm ▸ ahr1) c1r1
  have hr2_0 := rim_of_parent g0 L0 10 22 23 cov10 (by decide) (by decide) r₂ (hf_10.symm ▸ ahr2) c1r2
  obtain ⟨g1, L1, hg1_22, hg1_23⟩ : ∃ g1, TreeLabelling G c₁ f E0 g1 ∧ g1 22 = r₁ ∧ g1 23 = r₂ := by
    rcases hr1_0 with e1 | e1
    · refine ⟨g0, L0, e1.symm, ?_⟩
      rcases hr2_0 with e2 | e2
      · exact absurd (e1.trans e2.symm) hr12
      · exact e2.symm
    · refine ⟨g0 ∘ swapIdx 22 23,
        L0.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 22 23 (Or.inl (by decide))),
        by change g0 (swapIdx 22 23 22) = r₁; rw [swapIdx_left, ← e1], ?_⟩
      rcases hr2_0 with e2 | e2
      · change g0 (swapIdx 22 23 23) = r₂; rw [swapIdx_right, ← e2]
      · exact absurd (e1.trans e2.symm) hr12
  have hs1_1 := rim_of_parent g1 L1 kk ck0 ck1 covkk (by rcases hkk_or with rfl | rfl <;> decide)
    (by rcases hkk_or with rfl | rfl <;> decide) s₁ (hf_kk.symm ▸ aks1) c1s1
  have hs2_1 := rim_of_parent g1 L1 kk ck0 ck1 covkk (by rcases hkk_or with rfl | rfl <;> decide)
    (by rcases hkk_or with rfl | rfl <;> decide) s₂ (hf_kk.symm ▸ aks2) c1s2
  obtain ⟨g2, L2, hg2_22, hg2_23, hg2_ck0, hg2_ck1⟩ :
      ∃ g2, TreeLabelling G c₁ f E0 g2 ∧ g2 22 = r₁ ∧ g2 23 = r₂ ∧ g2 ck0 = s₁ ∧ g2 ck1 = s₂ := by
    rcases hs1_1 with e1 | e1
    · refine ⟨g1, L1, hg1_22, hg1_23, e1.symm, ?_⟩
      rcases hs2_1 with e2 | e2
      · exact absurd (e1.trans e2.symm) hs12
      · exact e2.symm
    · have hck_inv : ∀ e ∈ E0, (swapIdx ck0 ck1 e.1, swapIdx ck0 ck1 e.2) ∈ E0 := by
        rcases hkk_or with rfl | rfl
        · exact hinv_pair 24 25 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact hinv_pair 26 27 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      have hck_ge : 22 ≤ ck0 ∧ ck0 < 46 ∧ 22 ≤ ck1 ∧ ck1 < 46 ∧ ck0 ≠ 22 ∧ ck1 ≠ 22 ∧ ck0 ≠ 23 ∧ ck1 ≠ 23 := by
        rcases hkk_or with rfl | rfl <;> decide
      refine ⟨g1 ∘ swapIdx ck0 ck1, L1.swap hck_ge.1 hck_ge.2.1 hck_ge.2.2.1 hck_ge.2.2.2.1 hck_inv,
        by change g1 (swapIdx ck0 ck1 22) = r₁; rw [swapIdx_eq_self hck_ge.2.2.2.2.1.symm hck_ge.2.2.2.2.2.1.symm, hg1_22],
        by change g1 (swapIdx ck0 ck1 23) = r₂; rw [swapIdx_eq_self hck_ge.2.2.2.2.2.2.1.symm hck_ge.2.2.2.2.2.2.2.symm, hg1_23],
        by change g1 (swapIdx ck0 ck1 ck0) = s₁; rw [swapIdx_left, ← e1], ?_⟩
      rcases hs2_1 with e2 | e2
      · change g1 (swapIdx ck0 ck1 ck1) = s₂; rw [swapIdx_right, ← e2]
      · exact absurd (e1.trans e2.symm) hs12
  have hc1u1 : G.dist c₁ u₁ = 4 := by
    have hle := H.diam.2 c₁ u₁
    have hm1_3 : G.dist c₁ m₁ = 3 := by rw [← hf_14]; exact (hT.dists_three (l := 14) (by decide) (by decide)).1
    have hne3 : G.dist c₁ u₁ ≠ 3 := fun e => by
      have hne_h : m₁ ≠ h := ne_of_apply_ne (G.dist x) (by omega)
      have hne_k : m₁ ≠ k := ne_of_apply_ne (G.dist x) (by omega)
      rcases eq_or_eq_of_horiz_le_two (by omega) h1h h1k hm1_3 e H.adj am1u1 with rfl | rfl
      · exact hne_h rfl
      · exact hne_k rfl
    have hne2 : G.dist c₁ u₁ ≠ 2 := fun e => by
      have hp := hT.up 14 (by decide) (by decide) u₁ (hf_14.symm ▸ am1u1) e
      change u₁ = f 6 at hp; rw [hf_6] at hp; rw [hp] at xu1
      have := SimpleGraph.dist_eq_one_iff_adj.mpr ac2; omega
    have hge := dist_adj_le hc c₁ am1u1.symm
    omega
  have hc1u2 : G.dist c₁ u₂ = 4 := by
    have hle := H.diam.2 c₁ u₂
    have hm2_3 : G.dist c₁ m₂ = 3 := by rw [← hf_16]; exact (hT.dists_three (l := 16) (by decide) (by decide)).1
    have hne3 : G.dist c₁ u₂ ≠ 3 := fun e => by
      have hne_h : m₂ ≠ h := ne_of_apply_ne (G.dist x) (by omega)
      have hne_k : m₂ ≠ k := ne_of_apply_ne (G.dist x) (by omega)
      rcases eq_or_eq_of_horiz_le_two (by omega) h1h h1k hm2_3 e H.adj am2u2 with rfl | rfl
      · exact hne_h rfl
      · exact hne_k rfl
    have hne2 : G.dist c₁ u₂ ≠ 2 := fun e => by
      have hp := hT.up 16 (by decide) (by decide) u₂ (hf_16.symm ▸ am2u2) e
      change u₂ = f 7 at hp; rw [hf_7] at hp; rw [hp] at xu2
      have := SimpleGraph.dist_eq_one_iff_adj.mpr ac3; omega
    have hge := dist_adj_le hc c₁ am2u2.symm
    omega
  have hu1_2 := rim_of_parent g2 L2 14 30 31 cov14 (by decide) (by decide) u₁ (hf_14.symm ▸ am1u1) hc1u1
  obtain ⟨g3, L3, hg3_22, hg3_23, hg3_ck0, hg3_ck1, hg3_30⟩ :
      ∃ g3, TreeLabelling G c₁ f E0 g3 ∧ g3 22 = r₁ ∧ g3 23 = r₂ ∧ g3 ck0 = s₁ ∧ g3 ck1 = s₂ ∧
        g3 30 = u₁ := by
    rcases hu1_2 with e | e
    · exact ⟨g2, L2, hg2_22, hg2_23, hg2_ck0, hg2_ck1, e.symm⟩
    · have hne : ck0 ≠ 30 ∧ ck0 ≠ 31 ∧ ck1 ≠ 30 ∧ ck1 ≠ 31 := by rcases hkk_or with rfl | rfl <;> decide
      refine ⟨g2 ∘ swapIdx 30 31,
        L2.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 30 31 (Or.inl (by decide))),
        by change g2 (swapIdx 30 31 22) = r₁; rw [swapIdx_eq_self (by decide) (by decide), hg2_22],
        by change g2 (swapIdx 30 31 23) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg2_23],
        by change g2 (swapIdx 30 31 ck0) = s₁; rw [swapIdx_eq_self hne.1 hne.2.1, hg2_ck0],
        by change g2 (swapIdx 30 31 ck1) = s₂; rw [swapIdx_eq_self hne.2.2.1 hne.2.2.2, hg2_ck1],
        by change g2 (swapIdx 30 31 30) = u₁; rw [swapIdx_left, ← e]⟩
  have hu2_3 := rim_of_parent g3 L3 16 34 35 cov16 (by decide) (by decide) u₂ (hf_16.symm ▸ am2u2) hc1u2
  obtain ⟨g4, L4, hg4_22, hg4_23, hg4_ck0, hg4_ck1, hg4_30, hg4_34⟩ :
      ∃ g4, TreeLabelling G c₁ f E0 g4 ∧ g4 22 = r₁ ∧ g4 23 = r₂ ∧ g4 ck0 = s₁ ∧ g4 ck1 = s₂ ∧
        g4 30 = u₁ ∧ g4 34 = u₂ := by
    rcases hu2_3 with e | e
    · exact ⟨g3, L3, hg3_22, hg3_23, hg3_ck0, hg3_ck1, hg3_30, e.symm⟩
    · have hne : ck0 ≠ 34 ∧ ck0 ≠ 35 ∧ ck1 ≠ 34 ∧ ck1 ≠ 35 := by rcases hkk_or with rfl | rfl <;> decide
      refine ⟨g3 ∘ swapIdx 34 35,
        L3.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 34 35 (Or.inl (by decide))),
        by change g3 (swapIdx 34 35 22) = r₁; rw [swapIdx_eq_self (by decide) (by decide), hg3_22],
        by change g3 (swapIdx 34 35 23) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg3_23],
        by change g3 (swapIdx 34 35 ck0) = s₁; rw [swapIdx_eq_self hne.1 hne.2.1, hg3_ck0],
        by change g3 (swapIdx 34 35 ck1) = s₂; rw [swapIdx_eq_self hne.2.2.1 hne.2.2.2, hg3_ck1],
        by change g3 (swapIdx 34 35 30) = u₁; rw [swapIdx_eq_self (by decide) (by decide), hg3_30],
        by change g3 (swapIdx 34 35 34) = u₂; rw [swapIdx_left, ← e]⟩
  have hus1_loc : us₁ = g4 30 ∨ us₁ = g4 31 ∨ us₁ = g4 32 ∨ us₁ = g4 33 := by
    obtain ⟨j, hj, hmj, hjm⟩ := hT.nbr 6 (by decide) ms₁ (hf_6.symm ▸ ac2ms1)
    have hj_ne2 : j ≠ 2 := fun e => by subst e; rw [hf_x] at hjm; rw [← hjm] at xms1; simp at xms1
    have hj1415 : j = 14 ∨ j = 15 := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hj_ne2
      · interval_cases j <;> simp [par] at h <;> omega
    have hc1us1 : G.dist c₁ us₁ = 4 := by
      have hle := H.diam.2 c₁ us₁
      have hms_3 : G.dist c₁ ms₁ = 3 := by
        rw [hjm]; rcases hj1415 with rfl | rfl <;> exact (hT.dists_three (by decide) (by decide)).1
      have hne3 : G.dist c₁ us₁ ≠ 3 := fun e => by
        have hne_h : ms₁ ≠ h := ne_of_apply_ne (G.dist x) (by omega)
        have hne_k : ms₁ ≠ k := ne_of_apply_ne (G.dist x) (by omega)
        rcases eq_or_eq_of_horiz_le_two (by omega) h1h h1k hms_3 e H.adj ams1us1 with rfl | rfl
        · exact hne_h rfl
        · exact hne_k rfl
      have hne2 : G.dist c₁ us₁ ≠ 2 := fun e => by
        rcases hj1415 with rfl | rfl
        · have hp := hT.up 14 (by decide) (by decide) us₁ (hjm.symm ▸ ams1us1) e
          change us₁ = f 6 at hp; rw [hf_6] at hp; rw [hp] at xus1
          have := SimpleGraph.dist_eq_one_iff_adj.mpr ac2; omega
        · have hp := hT.up 15 (by decide) (by decide) us₁ (hjm.symm ▸ ams1us1) e
          change us₁ = f 6 at hp; rw [hf_6] at hp; rw [hp] at xus1
          have := SimpleGraph.dist_eq_one_iff_adj.mpr ac2; omega
      have hge := dist_adj_le hc c₁ ams1us1.symm; omega
    rcases hj1415 with rfl | rfl
    · rcases rim_of_parent g4 L4 14 30 31 cov14 (by decide) (by decide) us₁ (hjm.symm ▸ ams1us1) hc1us1 with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases rim_of_parent g4 L4 15 32 33 cov15 (by decide) (by decide) us₁ (hjm.symm ▸ ams1us1) hc1us1 with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  obtain ⟨g5, L5, hg5_22, hg5_23, hg5_ck0, hg5_ck1, hg5_30, hg5_34, w₁, hw1_or, hg5_w1⟩ :
      ∃ g5, TreeLabelling G c₁ f E0 g5 ∧ g5 22 = r₁ ∧ g5 23 = r₂ ∧ g5 ck0 = s₁ ∧ g5 ck1 = s₂ ∧
        g5 30 = u₁ ∧ g5 34 = u₂ ∧ ∃ w₁, (w₁ = 30 ∨ w₁ = 31 ∨ w₁ = 32) ∧ g5 w₁ = us₁ := by
    rcases hus1_loc with e | e | e | e
    · exact ⟨g4, L4, hg4_22, hg4_23, hg4_ck0, hg4_ck1, hg4_30, hg4_34, 30, Or.inl rfl, e.symm⟩
    · exact ⟨g4, L4, hg4_22, hg4_23, hg4_ck0, hg4_ck1, hg4_30, hg4_34, 31, Or.inr (Or.inl rfl), e.symm⟩
    · exact ⟨g4, L4, hg4_22, hg4_23, hg4_ck0, hg4_ck1, hg4_30, hg4_34, 32, Or.inr (Or.inr rfl), e.symm⟩
    · have hne : ck0 ≠ 32 ∧ ck0 ≠ 33 ∧ ck1 ≠ 32 ∧ ck1 ≠ 33 := by rcases hkk_or with rfl | rfl <;> decide
      refine ⟨g4 ∘ swapIdx 32 33,
        L4.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 32 33 (Or.inl (by decide))),
        by change g4 (swapIdx 32 33 22) = r₁; rw [swapIdx_eq_self (by decide) (by decide), hg4_22],
        by change g4 (swapIdx 32 33 23) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg4_23],
        by change g4 (swapIdx 32 33 ck0) = s₁; rw [swapIdx_eq_self hne.1 hne.2.1, hg4_ck0],
        by change g4 (swapIdx 32 33 ck1) = s₂; rw [swapIdx_eq_self hne.2.2.1 hne.2.2.2, hg4_ck1],
        by change g4 (swapIdx 32 33 30) = u₁; rw [swapIdx_eq_self (by decide) (by decide), hg4_30],
        by change g4 (swapIdx 32 33 34) = u₂; rw [swapIdx_eq_self (by decide) (by decide), hg4_34],
        32, Or.inr (Or.inr rfl), by change g4 (swapIdx 32 33 32) = us₁; rw [swapIdx_left, ← e]⟩
  have hus2_loc : us₂ = g5 34 ∨ us₂ = g5 35 ∨ us₂ = g5 36 ∨ us₂ = g5 37 := by
    obtain ⟨j, hj, hmj, hjm⟩ := hT.nbr 7 (by decide) ms₂ (hf_7.symm ▸ ac3ms2)
    have hj_ne2 : j ≠ 2 := fun e => by subst e; rw [hf_x] at hjm; rw [← hjm] at xms2; simp at xms2
    have hj1617 : j = 16 ∨ j = 17 := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hj_ne2
      · interval_cases j <;> simp [par] at h <;> omega
    have hc1us2 : G.dist c₁ us₂ = 4 := by
      have hle := H.diam.2 c₁ us₂
      have hms_3 : G.dist c₁ ms₂ = 3 := by
        rw [hjm]; rcases hj1617 with rfl | rfl <;> exact (hT.dists_three (by decide) (by decide)).1
      have hne3 : G.dist c₁ us₂ ≠ 3 := fun e => by
        have hne_h : ms₂ ≠ h := ne_of_apply_ne (G.dist x) (by omega)
        have hne_k : ms₂ ≠ k := ne_of_apply_ne (G.dist x) (by omega)
        rcases eq_or_eq_of_horiz_le_two (by omega) h1h h1k hms_3 e H.adj ams2us2 with rfl | rfl
        · exact hne_h rfl
        · exact hne_k rfl
      have hne2 : G.dist c₁ us₂ ≠ 2 := fun e => by
        rcases hj1617 with rfl | rfl
        · have hp := hT.up 16 (by decide) (by decide) us₂ (hjm.symm ▸ ams2us2) e
          change us₂ = f 7 at hp; rw [hf_7] at hp; rw [hp] at xus2
          have := SimpleGraph.dist_eq_one_iff_adj.mpr ac3; omega
        · have hp := hT.up 17 (by decide) (by decide) us₂ (hjm.symm ▸ ams2us2) e
          change us₂ = f 7 at hp; rw [hf_7] at hp; rw [hp] at xus2
          have := SimpleGraph.dist_eq_one_iff_adj.mpr ac3; omega
      have hge := dist_adj_le hc c₁ ams2us2.symm; omega
    rcases hj1617 with rfl | rfl
    · rcases rim_of_parent g5 L5 16 34 35 cov16 (by decide) (by decide) us₂ (hjm.symm ▸ ams2us2) hc1us2 with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases rim_of_parent g5 L5 17 36 37 cov17 (by decide) (by decide) us₂ (hjm.symm ▸ ams2us2) hc1us2 with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  obtain ⟨g6, L6, hg6_22, hg6_23, hg6_ck0, hg6_ck1, hg6_30, hg6_34, hg6_w1, w₂, hw2_or, hg6_w2⟩ :
      ∃ g6, TreeLabelling G c₁ f E0 g6 ∧ g6 22 = r₁ ∧ g6 23 = r₂ ∧ g6 ck0 = s₁ ∧ g6 ck1 = s₂ ∧
        g6 30 = u₁ ∧ g6 34 = u₂ ∧ g6 w₁ = us₁ ∧ ∃ w₂, (w₂ = 34 ∨ w₂ = 35 ∨ w₂ = 36) ∧ g6 w₂ = us₂ := by
    rcases hus2_loc with e | e | e | e
    · exact ⟨g5, L5, hg5_22, hg5_23, hg5_ck0, hg5_ck1, hg5_30, hg5_34, hg5_w1, 34, Or.inl rfl, e.symm⟩
    · exact ⟨g5, L5, hg5_22, hg5_23, hg5_ck0, hg5_ck1, hg5_30, hg5_34, hg5_w1, 35, Or.inr (Or.inl rfl), e.symm⟩
    · exact ⟨g5, L5, hg5_22, hg5_23, hg5_ck0, hg5_ck1, hg5_30, hg5_34, hg5_w1, 36, Or.inr (Or.inr rfl), e.symm⟩
    · have hne : ck0 ≠ 36 ∧ ck0 ≠ 37 ∧ ck1 ≠ 36 ∧ ck1 ≠ 37 := by rcases hkk_or with rfl | rfl <;> decide
      have hw1ne : w₁ ≠ 36 ∧ w₁ ≠ 37 := by rcases hw1_or with rfl | rfl | rfl <;> decide
      refine ⟨g5 ∘ swapIdx 36 37,
        L5.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 36 37 (Or.inl (by decide))),
        by change g5 (swapIdx 36 37 22) = r₁; rw [swapIdx_eq_self (by decide) (by decide), hg5_22],
        by change g5 (swapIdx 36 37 23) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg5_23],
        by change g5 (swapIdx 36 37 ck0) = s₁; rw [swapIdx_eq_self hne.1 hne.2.1, hg5_ck0],
        by change g5 (swapIdx 36 37 ck1) = s₂; rw [swapIdx_eq_self hne.2.2.1 hne.2.2.2, hg5_ck1],
        by change g5 (swapIdx 36 37 30) = u₁; rw [swapIdx_eq_self (by decide) (by decide), hg5_30],
        by change g5 (swapIdx 36 37 34) = u₂; rw [swapIdx_eq_self (by decide) (by decide), hg5_34],
        by change g5 (swapIdx 36 37 w₁) = us₁; rw [swapIdx_eq_self hw1ne.1 hw1ne.2, hg5_w1],
        36, Or.inr (Or.inr rfl), by change g5 (swapIdx 36 37 36) = us₂; rw [swapIdx_left, ← e]⟩
  have hkk_mem : kk ∈ [11, 12] := by simp [hkk_or]
  have hw1_mem : w₁ ∈ [30, 31, 32] := by simp [hw1_or]
  have hw2_mem : w₂ ∈ [34, 35, 36] := by simp [hw2_or]
  by_cases hdir : (kk, w₁, w₂) ∈ Certs46.directSameSpecs
  · refine H.false_of_chart_extra L6 (by decide) (by rcases hkk_or with rfl | rfl <;> decide)
      ((L6.gt 10 (by decide)).trans hf_10)
      ((L6.gt kk (by rcases hkk_or with rfl | rfl <;> decide)).trans hf_kk)
      (extra := Certs46.extraSameBase kk w₁ w₂)
      (extraSameBase_range kk hkk_mem w₁ hw1_mem w₂ hw2_mem) ?_
      (Certs46.refuted_same_direct kk w₁ w₂ hdir)
    intro e he
    simp only [Certs46.extraSameBase, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [hg6_22, hg6_30]; exact au1r1.symm
    · rw [hg6_23, hg6_34]; exact au2r2.symm
    · change G.Adj (g6 ck0) (g6 w₁); rw [hg6_ck0, hg6_w1]; exact aus1s1.symm
    · change G.Adj (g6 ck1) (g6 w₂); rw [hg6_ck1, hg6_w2]; exact aus2s2.symm
  · have hb6 := Completion.bijective_of_labelling g6 L6.erange L6.cl_cov L6.far (by omega) H.diam H.card
    obtain ⟨⟨jv, hjv46⟩, hgv⟩ := hb6.2 vr1
    change g6 jv = vr1 at hgv
    have hjv22 : 22 ≤ jv := by
      by_contra hlt; push Not at hlt
      rw [L6.gt jv hlt] at hgv
      have hd := hT.dist jv hlt; have hl := lay_le_three jv hlt; rw [hgv] at hd; omega
    have hjv_ne22 : jv ≠ 22 := fun e => ar1v.ne (hg6_22.symm.trans ((congrArg g6 e.symm).trans hgv))
    have hdx_30_37 : ∀ j, 30 ≤ j → j < 38 → G.dist x (g6 j) = 3 := by
      intro j hj1 hj2
      have hp_l : ∃ l, 14 ≤ l ∧ l < 18 ∧ (l, j) ∈ E0 := by
        rcases hkk_or with rfl | rfl <;> interval_cases j <;>
          first | exact ⟨14, by decide, by decide, by decide⟩
                | exact ⟨15, by decide, by decide, by decide⟩
                | exact ⟨16, by decide, by decide, by decide⟩
                | exact ⟨17, by decide, by decide, by decide⟩
      obtain ⟨l, hl1, hl2, hlj⟩ := hp_l
      have hadj_lj : G.Adj (f l) (g6 j) := by rw [← L6.gt l (by omega)]; exact L6.eadj _ hlj
      have dxl : G.dist x (f l) = 2 := by
        have hpl : par l = 6 ∨ par l = 7 := by interval_cases l <;> decide
        have a1 : G.Adj x (f (par l)) := by
          rw [← hf_x]
          rcases hpl with hp | hp <;> rw [hp]
          · exact hT.adj 6 (by decide) (by decide)
          · exact hT.adj 7 (by decide) (by decide)
        have a2 : G.Adj (f (par l)) (f l) := hT.adj l (by omega) (by omega)
        have hle := dist_le_two_of_adj hc a1 a2
        have hc1l := (hT.dists_three (l := l) (by omega) (by omega)).1
        have t := dist_le_dist_add hc c₁ x (f l)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr ac1.symm] at t; omega
      have hle3 := dist_adj_le hc x hadj_lj
      have hc1j := L6.far j (by omega) (by simp [cl]; omega)
      rw [L6.gt 0 (by decide), hT.root] at hc1j
      have t := dist_le_dist_add hc c₁ x (g6 j)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ac1.symm] at t; omega
    have hvr1_dx4 : G.dist x vr1 ≠ 3 := fun hv3 => by
      obtain ⟨-, -, -, -, -, b4x⟩ := H.wroot_zero hxh hxk
      have hnb := nbrAt_le_surplus_add_one (G := G) (x := x) (i := 3) (j := 4) rfl xr1
      rw [b4x] at hnb
      have := two_le_nbrAt xu1 hv3 au1r1.symm ar1v hvr1_u1.symm
      omega
    have hjv_not30 : ¬(30 ≤ jv ∧ jv < 38) := fun h => hvr1_dx4 (hgv ▸ hdx_30_37 jv h.1 h.2)
    have hjv_or : jv ∈ [23, 24, 25, 26, 27, 28, 29] ∨ jv = 38 ∨ jv = 39 := by
      by_cases h38 : 38 ≤ jv
      · have hlv18 : 18 ≤ lv := by
          by_contra hlt; push Not at hlt
          have hex_par : ∃ l, 18 ≤ l ∧ l < 22 ∧ (l, jv) ∈ E0 := by
            rcases hkk_or with rfl | rfl <;> interval_cases jv <;>
              first | exact ⟨18, by decide, by decide, by decide⟩
                    | exact ⟨19, by decide, by decide, by decide⟩
                    | exact ⟨20, by decide, by decide, by decide⟩
                    | exact ⟨21, by decide, by decide, by decide⟩
          obtain ⟨l, hl1, hl2, hlj⟩ := hex_par
          have hadj_l : G.Adj (f l) vr1 := by
            rw [← L6.gt l (by omega), ← hgv]; exact L6.eadj _ hlj
          have d1 : G.dist c₁ (f l) = 3 := (hT.dists_three (l := l) (by omega) hl2).1
          have d2 : G.dist c₁ p_v = 3 := by omega
          have hnb := nbrAt_le_surplus_add_one (G := G) (x := c₁) (i := 3) (j := 4) rfl hvr1_c1_4
          rw [b4] at hnb
          have hfl_eq : f l = p_v := by
            by_contra hne
            have := two_le_nbrAt d1 d2 hadj_l.symm hpv_adj.symm hne; omega
          have hf1_eq : f 1 = f₆ 1 := by
            have a1 : G.dist (f 1) h = 2 := by
              rw [← hf_10]; exact hT.dist_anc hc (l := 10) (by decide) (by decide)
            have a2 : G.dist (f₆ 1) h = 2 := by
              rw [← hf6_10]; exact hT₆.dist_anc hc (l := 10) (by decide) (by decide)
            exact eq_of_dist_le_two hc b2 b3 (hT.dist 1 (by decide)) (hT₆.dist 1 (by decide)) h1h
              (by omega) (by omega)
          have hf3_ne1 : f 3 ≠ f₆ 1 := by
            rw [← hf1_eq]; exact fun e => by have := hT.inj 3 (by decide) 1 (by decide) e; omega
          have hf3_ne2 : f 3 ≠ f₆ 2 := by
            rw [hf6_x, ← hf_x]; exact fun e => by have := hT.inj 3 (by decide) 2 (by decide) e; omega
          have d3p : G.dist (f 3) p_v = 2 := by
            rw [← hfl_eq]; have := hT.dist_anc hc (l := l) (by omega) hl2
            have hal : anc l = 3 := by unfold anc; split_ifs <;> omega
            rwa [hal] at this
          have dlvp : G.dist (f₆ (anc lv)) p_v = 2 := by
            rw [← hflv]; exact hT₆.dist_anc hc hlv hlv'
          have halv12 : anc lv = 1 ∨ anc lv = 2 := by unfold anc; split_ifs <;> omega
          have heq := eq_of_dist_le_two hc b2 b3 (hT.dist 3 (by decide))
            (hT₆.dists_three hlv hlv').2.2 d2 (by omega) (by omega)
          rcases halv12 with ha | ha <;> rw [ha] at heq
          · exact hf3_ne1 heq
          · exact hf3_ne2 heq
        have h18_adj := hvr1_br3 hlv18
        rcases rim_of_parent g6 L6 18 38 39 cov18 (by decide) (by decide) vr1 h18_adj hvr1_c1_4 with e | e
        · exact Or.inr (Or.inl (by
            have := hb6.1 (a₁ := ⟨jv, hjv46⟩) (a₂ := ⟨38, by decide⟩) (hgv.trans e)
            exact congrArg Fin.val this))
        · exact Or.inr (Or.inr (by
            have := hb6.1 (a₁ := ⟨jv, hjv46⟩) (a₂ := ⟨39, by decide⟩) (hgv.trans e)
            exact congrArg Fin.val this))
      · left; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨g7, L7, hg7_22, hg7_23, hg7_ck0, hg7_ck1, hg7_30, hg7_34, hg7_w1, hg7_w2, jv', hjv'_mem, hgv'⟩ :
        ∃ g7, TreeLabelling G c₁ f E0 g7 ∧ g7 22 = r₁ ∧ g7 23 = r₂ ∧ g7 ck0 = s₁ ∧ g7 ck1 = s₂ ∧
          g7 30 = u₁ ∧ g7 34 = u₂ ∧ g7 w₁ = us₁ ∧ g7 w₂ = us₂ ∧
          ∃ jv', jv' ∈ [23, 24, 25, 26, 27, 28, 29, 38] ∧ g7 jv' = vr1 := by
      rcases hjv_or with hmem | rfl | rfl
      · exact ⟨g6, L6, hg6_22, hg6_23, hg6_ck0, hg6_ck1, hg6_30, hg6_34, hg6_w1, hg6_w2, jv,
          by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢; omega, hgv⟩
      · exact ⟨g6, L6, hg6_22, hg6_23, hg6_ck0, hg6_ck1, hg6_30, hg6_34, hg6_w1, hg6_w2, 38,
          by decide, hgv⟩
      · have hne : ck0 ≠ 38 ∧ ck0 ≠ 39 ∧ ck1 ≠ 38 ∧ ck1 ≠ 39 := by rcases hkk_or with rfl | rfl <;> decide
        have hw1ne : w₁ ≠ 38 ∧ w₁ ≠ 39 := by rcases hw1_or with rfl | rfl | rfl <;> decide
        have hw2ne : w₂ ≠ 38 ∧ w₂ ≠ 39 := by rcases hw2_or with rfl | rfl | rfl <;> decide
        refine ⟨g6 ∘ swapIdx 38 39,
          L6.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 38 39 (Or.inl (by decide))),
          by change g6 (swapIdx 38 39 22) = r₁; rw [swapIdx_eq_self (by decide) (by decide), hg6_22],
          by change g6 (swapIdx 38 39 23) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg6_23],
          by change g6 (swapIdx 38 39 ck0) = s₁; rw [swapIdx_eq_self hne.1 hne.2.1, hg6_ck0],
          by change g6 (swapIdx 38 39 ck1) = s₂; rw [swapIdx_eq_self hne.2.2.1 hne.2.2.2, hg6_ck1],
          by change g6 (swapIdx 38 39 30) = u₁; rw [swapIdx_eq_self (by decide) (by decide), hg6_30],
          by change g6 (swapIdx 38 39 34) = u₂; rw [swapIdx_eq_self (by decide) (by decide), hg6_34],
          by change g6 (swapIdx 38 39 w₁) = us₁; rw [swapIdx_eq_self hw1ne.1 hw1ne.2, hg6_w1],
          by change g6 (swapIdx 38 39 w₂) = us₂; rw [swapIdx_eq_self hw2ne.1 hw2ne.2, hg6_w2],
          38, by decide, by change g6 (swapIdx 38 39 38) = vr1; rw [swapIdx_left, hgv]⟩
    have hext_mem : (kk, w₁, w₂, jv') ∈ Certs46.extSameSpecs :=
      mem_extSameSpecs_of_not_direct kk hkk_mem w₁ hw1_mem w₂ hw2_mem hdir jv' hjv'_mem
    have href := Certs46.refuted_same_ext kk w₁ w₂ jv' hext_mem
    rw [List.append_assoc] at href
    refine H.false_of_chart_extra L7 (by decide) (by rcases hkk_or with rfl | rfl <;> decide)
      ((L7.gt 10 (by decide)).trans hf_10)
      ((L7.gt kk (by rcases hkk_or with rfl | rfl <;> decide)).trans hf_kk)
      (extra := Certs46.extraSameBase kk w₁ w₂ ++ [(22, jv')])
      (extraSameExt_range kk hkk_mem w₁ hw1_mem w₂ hw2_mem jv' hjv'_mem) ?_ href
    intro e he
    simp only [Certs46.extraSameBase, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rw [hg7_22, hg7_30]; exact au1r1.symm
    · rw [hg7_23, hg7_34]; exact au2r2.symm
    · change G.Adj (g7 ck0) (g7 w₁); rw [hg7_ck0, hg7_w1]; exact aus1s1.symm
    · change G.Adj (g7 ck1) (g7 w₂); rw [hg7_ck1, hg7_w2]; exact aus2s2.symm
    · rw [hg7_22, hgv']; exact ar1v

/-- **Case 1 (`ch = ck`):** both hubs lie in the cone of the same neighbour `c₁` of `x`. -/
theorem false_of_same_cone_hubs {x c₁ : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (ac1 : G.Adj x c₁) (h1h : G.dist c₁ h = 3) (h1k : G.dist c₁ k = 3) : False := by
  have hc := H.conn
  have xc := H.cubic_of_four hxh hxk
  obtain ⟨c₂, c₃, h23, h2c, h3c, ac2, ac3, hall⟩ := exists_other_nbrs xc ac1
  have h1h' : 3 ≤ G.dist h c₁ := by rw [SimpleGraph.dist_comm]; omega
  have h1k' : 3 ≤ G.dist k c₁ := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity h1h' h1k'
  have hex : ∑ u ∈ layer G c₁ 3, (G.degree u - 3) ≤ 2 := by
    have hx := sum_excess_two H.ne H.cubic
    have tx := (sum_excess_le (G := G) (layer G c₁ 3)).trans (le_of_eq hx)
    rw [H.dh, H.dk] at tx; omega
  have hhk2 : 2 ≤ horiz G c₁ 3 := two_le_horiz h1h h1k H.adj
  have h1 : horiz G c₁ 1 = 0 := by omega
  have h2 : horiz G c₁ 2 = 0 := by omega
  have h3 : horiz G c₁ 3 = 2 := by omega
  have b2 : surplus G c₁ 2 = 0 := by omega
  have b3 : surplus G c₁ 3 = 0 := by omega
  have b4 : surplus G c₁ 4 = 0 := by omega
  have cub2 : ∀ {w}, G.dist c₁ w ≤ 2 → G.degree w = 3 := fun hw =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  obtain ⟨p₁, p₂, hp12, hp1x, hp2x, ap1, ap2, -⟩ := exists_other_nbrs (cub2 (by simp)) ac1.symm
  obtain ⟨f₀, hT₀, hf1, hf2, hf3⟩ :=
    exists_isTree hc cub2 h1 h2 b2 b3 ap1 ac1.symm ap2 hp1x hp12 hp2x.symm
  obtain ⟨lh0, hlh0, hlh0', hflh0⟩ := hT₀.cover₃ hc h1h
  obtain ⟨lk0, hlk0, hlk0', hflk0⟩ := hT₀.cover₃ hc h1k
  have hanc_h_ne2 : anc lh0 ≠ 2 := fun e => by
    have := hT₀.dist_anc hc hlh0 hlh0'; rw [e, hf2, hflh0] at this; omega
  have hanc_k_ne2 : anc lk0 ≠ 2 := fun e => by
    have := hT₀.dist_anc hc hlk0 hlk0'; rw [e, hf2, hflk0] at this; omega
  by_cases hsame : anc lh0 = anc lk0
  · have swap13_aut : IsAut (swapAB ∘ swapBC ∘ swapAB) :=
      isAut_comp isAut_swapAB (isAut_comp isAut_swapBC isAut_swapAB)
    obtain ⟨f₁, hT₁, hf1_x, lh1, hlh1, hlh1', hflh1, hanc_h1, lk1, hlk1, hlk1', hflk1, hanc_k1⟩ :
        ∃ f₁, IsTree G c₁ f₁ ∧ f₁ 2 = x ∧
          ∃ lh1, 10 ≤ lh1 ∧ lh1 < 22 ∧ f₁ lh1 = h ∧ anc lh1 = 1 ∧
          ∃ lk1, 10 ≤ lk1 ∧ lk1 < 22 ∧ f₁ lk1 = k ∧ anc lk1 = 1 := by
      obtain ⟨ha0, ha4, -, -, -, -, -⟩ := anc_of_three lh0 hlh0' hlh0
      have h1or3 : anc lh0 = 1 ∨ anc lh0 = 3 := by omega
      rcases h1or3 with ha1 | ha3
      · exact ⟨f₀, hT₀, hf2, lh0, hlh0, hlh0', hflh0, ha1, lk0, hlk0, hlk0', hflk0, hsame ▸ ha1⟩
      · let σ := swapAB ∘ swapBC ∘ swapAB
        have hT' : IsTree G c₁ (f₀ ∘ σ) := hT₀.comp swap13_aut
        have hfx' : (f₀ ∘ σ) 2 = x := by
          change f₀ (swapAB (swapBC (swapAB 2))) = x; simp [swapAB, swapBC, hf2]
        have hσ_13 : ∀ l, 18 ≤ l → l < 22 → σ (l - 8) = l := by
          intro l hl hl'; interval_cases l <;> decide
        have hlh18 : 18 ≤ lh0 := by unfold anc at ha3; split_ifs at ha3 <;> omega
        have hlk18 : 18 ≤ lk0 := by
          have := hsame ▸ ha3; unfold anc at this; split_ifs at this <;> omega
        refine ⟨f₀ ∘ σ, hT', hfx', lh0 - 8, by omega, by omega,
          by change f₀ (σ (lh0 - 8)) = h; rw [hσ_13 lh0 hlh18 hlh0', hflh0],
          by unfold anc; split_ifs <;> omega,
          lk0 - 8, by omega, by omega,
          by change f₀ (σ (lk0 - 8)) = k; rw [hσ_13 lk0 hlk18 hlk0', hflk0],
          by unfold anc; split_ifs <;> omega⟩
    let f₂ := f₁ ∘ toLeaf lh1
    have hT₂ : IsTree G c₁ f₂ := hT₁.comp (isAut_toLeaf lh1 hlh1' hlh1)
    have hf2_x : f₂ 2 = x := by
      change f₁ (toLeaf lh1 2) = x
      rw [toLeaf_of_anc_ne lh1 hlh1' hlh1 2 (by decide) (by rw [hanc_h1]; decide), hf1_x]
    have hf2_10 : f₂ 10 = h := by
      change f₁ (toLeaf lh1 10) = h
      have h10 := toLeaf_first lh1 hlh1' hlh1
      have hlt14 : lh1 < 14 := by unfold anc at hanc_h1; split_ifs at hanc_h1 <;> omega
      have hdiv : (lh1 - 10) / 4 = 0 := by omega
      rw [hdiv] at h10; simpa using congrArg f₁ h10 |>.trans hflh1
    obtain ⟨lk2, hlk2, hlk2', hflk2⟩ := hT₂.cover₃ hc h1k
    have hlk2_anc : anc lk2 = 1 := by
      have hf21 : f₂ 1 = f₁ 1 := by
        change f₁ (toLeaf lh1 1) = f₁ 1
        have hfix : ∀ l < 22, 10 ≤ l → toLeaf l 1 = 1 := by decide +kernel
        rw [hfix lh1 hlh1' hlh1]
      have hd1k : G.dist (f₂ 1) k = 2 := by
        rw [hf21, ← hflk1]; have := hT₁.dist_anc hc hlk1 hlk1'; rwa [hanc_k1] at this
      have hne : anc lk2 ≠ 1 → False := fun hne => by
        obtain ⟨ha0, ha4, -, -, -, -, -⟩ := anc_of_three lk2 hlk2' hlk2
        have d1 : G.dist c₁ (f₂ 1) = 1 := hT₂.dist 1 (by decide)
        have da : G.dist c₁ (f₂ (anc lk2)) = 1 := (hT₂.dists_three hlk2 hlk2').2.2
        have eq1 := eq_of_dist_le_two hc b2 b3 d1 da h1k (by omega)
          (by rw [← hflk2]; have := hT₂.dist_anc hc hlk2 hlk2'; omega)
        exact hne (hT₂.inj 1 (by decide) (anc lk2) (by omega) eq1).symm
      by_contra hne'; exact hne hne'
    have hlk2_lt14 : lk2 < 14 := by unfold anc at hlk2_anc; split_ifs at hlk2_anc <;> omega
    have hlk2_ne10 : lk2 ≠ 10 := fun e => H.ne (hf2_10.symm.trans ((congrArg f₂ e.symm).trans hflk2))
    obtain ⟨f₃, hT₃, hf3_x, hf3_10, kk, hkk_or, hf3_kk⟩ :
        ∃ f₃, IsTree G c₁ f₃ ∧ f₃ 2 = x ∧ f₃ 10 = h ∧
          ∃ kk, (kk = 11 ∨ kk = 12) ∧ f₃ kk = k := by
      by_cases h13 : lk2 = 13
      · refine ⟨f₂ ∘ swapLeaves 5, hT₂.comp (isAut_swapLeaves 5 (by decide) (by decide)),
          by change f₂ (swapLeaves 5 2) = x; simp [swapLeaves, hf2_x],
          by change f₂ (swapLeaves 5 10) = h; simp [swapLeaves, hf2_10],
          12, Or.inr rfl, by change f₂ (swapLeaves 5 12) = k; simp [swapLeaves, ← h13, hflk2]⟩
      · exact ⟨f₂, hT₂, hf2_x, hf2_10, lk2, by omega, hflk2⟩
    exact H.false_of_same_branch_hubs hxh hxk ac1 ac2 ac3 h1h h1k h2c h3c hall h3 b2 b3 b4
      hT₃ hf3_x hf3_10 hkk_or hf3_kk
  · -- **Case 1a: `h` and `k` lie in DIFFERENT branches of `c₁` (branches `1` and `3`).**
    -- Place `h`'s branch at `1` and `k`'s branch at `2` via `exists_isTree`, then `toLeaf` to `(10, 14)`!
    have ha_h : G.Adj c₁ (f₀ (anc lh0)) := (hT₀.path_three hlh0 hlh0').1
    have ha_k : G.Adj c₁ (f₀ (anc lk0)) := (hT₀.path_three hlk0 hlk0').1
    have hne_hk_br : f₀ (anc lh0) ≠ f₀ (anc lk0) := fun e => by
      obtain ⟨-, h4h, -, -, -, -, -⟩ := anc_of_three lh0 hlh0' hlh0
      obtain ⟨-, h4k, -, -, -, -, -⟩ := anc_of_three lk0 hlk0' hlk0
      exact hsame (hT₀.inj _ (by omega) _ (by omega) e)
    obtain ⟨br3, habr3, hbr3h, hbr3k, -⟩ := exists_third_nbr (cub2 (by simp)) ha_h ha_k hne_hk_br
    obtain ⟨f₁, hT₁, hf1_1, hf1_2, -⟩ :=
      exists_isTree hc cub2 h1 h2 b2 b3 ha_h ha_k habr3 hne_hk_br hbr3h.symm hbr3k.symm
    obtain ⟨lh, hlh, hlh', hflh⟩ := hT₁.cover₃ hc h1h
    obtain ⟨lk, hlk, hlk', hflk⟩ := hT₁.cover₃ hc h1k
    have hanc_h : anc lh = 1 := by
      have dh1 : G.dist (f₁ 1) h = 2 := by rw [hf1_1, ← hflh0]; exact hT₀.dist_anc hc hlh0 hlh0'
      have dha : G.dist (f₁ (anc lh)) h = 2 := by rw [← hflh]; exact hT₁.dist_anc hc hlh hlh'
      have eq1 := eq_of_dist_le_two hc b2 b3 (hT₁.dist 1 (by decide))
        (hT₁.dists_three hlh hlh').2.2 h1h (by omega) (by omega)
      exact (hT₁.inj 1 (by decide) (anc lh) (by have := (anc_of_three lh hlh' hlh).2.1; omega) eq1).symm
    have hanc_k : anc lk = 2 := by
      have dk2 : G.dist (f₁ 2) k = 2 := by rw [hf1_2, ← hflk0]; exact hT₀.dist_anc hc hlk0 hlk0'
      have dka : G.dist (f₁ (anc lk)) k = 2 := by rw [← hflk]; exact hT₁.dist_anc hc hlk hlk'
      have eq2 := eq_of_dist_le_two hc b2 b3 (hT₁.dist 2 (by decide))
        (hT₁.dists_three hlk hlk').2.2 h1k (by omega) (by omega)
      exact (hT₁.inj 2 (by decide) (anc lk) (by have := (anc_of_three lk hlk' hlk).2.1; omega) eq2).symm
    have hlh_lt14 : lh < 14 := by unfold anc at hanc_h; split_ifs at hanc_h <;> omega
    have hlk_range : 14 ≤ lk ∧ lk < 18 := by unfold anc at hanc_k; split_ifs at hanc_k <;> omega
    let f := f₁ ∘ toLeaf lh ∘ toLeaf lk
    have hT : IsTree G c₁ f := (hT₁.comp (isAut_toLeaf lh hlh' hlh)).comp (isAut_toLeaf lk hlk' hlk)
    have hf10 : f 10 = h := by
      change f₁ (toLeaf lh (toLeaf lk 10)) = h
      rw [toLeaf_of_anc_ne lk hlk' hlk 10 (by decide) (by rw [hanc_k]; decide)]
      have h10 := toLeaf_first lh hlh' hlh
      have hdiv : (lh - 10) / 4 = 0 := by omega
      rw [hdiv] at h10; simpa using congrArg f₁ h10 |>.trans hflh
    have hf14 : f 14 = k := by
      change f₁ (toLeaf lh (toLeaf lk 14)) = k
      have h14 := toLeaf_first lk hlk' hlk
      have hdiv : (lk - 10) / 4 = 1 := by omega
      rw [hdiv] at h14; simp only [Nat.mul_one] at h14
      rw [h14, toLeaf_of_anc_ne lh hlh' hlh lk hlk' (by omega), hflk]
    have ha10_14 : G.Adj (f 10) (f 14) := by rw [hf10, hf14]; exact H.adj
    have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(10, 1), (14, 1)] l := by
      intro l hl hl'
      by_cases h10l : l = 10
      · subst h10l; rw [hf10, H.dh]; decide
      by_cases h14l : l = 14
      · subst h14l; rw [hf14, H.dk]; decide
      · rw [H.cubic (f l) (fun e => h10l (hT.inj l hl' 10 (by decide) (e.trans hf10.symm)))
          (fun e => h14l (hT.inj l hl' 14 (by decide) (e.trans hf14.symm)))]
        have hex0 : excessOf [(10, 1), (14, 1)] l = 0 := by simp [excessOf, Ne.symm h10l, Ne.symm h14l]
        rw [hex0]
    have hh_all := all_horiz_of_eq hc hT (es := [(10, 14)]) (by decide)
      (by intro e he; simp at he; subst he; exact ⟨by decide, by decide, by decide, ha10_14⟩)
      (by simp [h3])
    obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, -⟩ :=
      TreeChart.exists_labels hc hT (n := 46) (near := [(10, 1), (14, 1)]) (hor := [(10, 14)])
        (rlist := []) hdeg_f (by decide) (by decide)
        (by intro e he; simp at he; subst he; exact ha10_14)
        hh_all (by simp) (fun _ hm => by cases hm)
        (fun r dr => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr)
        (fun r dr nr => by
          have := sub_one_le_surplus (G := G) (y := c₁) (i := 3) (j := 4) rfl dr; omega)
        (by simp; decide)
    have L : TreeLabelling G c₁ f (TreeChart.E [(10, 1), (14, 1)] [(10, 14)] []) g :=
      ⟨hgt, hErange, hE, hCl, hfar⟩
    exact H.false_of_chart_extra L (by decide) (by decide) ((hgt 10 (by decide)).trans hf10)
      ((hgt 14 (by decide)).trans hf14) (extra := []) (fun _ hm => by cases hm)
      (fun _ hm => by cases hm) (by simpa using Certs46.ref_46_diff)

/-- **Helper for Case 2 (`ch ≠ ck`):** `k` has `h` and one cubic neighbour `a' ≠ h` in cone `ch`
(making `k` the unique fold of `ch`, with `h₁ = h₂ = h₃ = b₂ = b₃ = 0, b₄ = 1` at `ch`) and one
neighbour `s₂` in cone `c₃`. -/
private theorem diff_cone_nbrs {x ch ck c₃ : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (hch : G.dist ch h = 3) (hck : G.dist ck k = 3) (ach : G.Adj x ch) (ack : G.Adj x ck)
    (ac3 : G.Adj x c₃) (hhk : ch ≠ ck) (h3h : c₃ ≠ ch) (h3k : c₃ ≠ ck)
    (hall : ∀ w, G.Adj x w → w = ch ∨ w = ck ∨ w = c₃) :
    (horiz G ch 1 = 0 ∧ horiz G ch 2 = 0 ∧ horiz G ch 3 = 0 ∧ surplus G ch 2 = 0 ∧
      surplus G ch 3 = 0 ∧ surplus G ch 4 = 1) ∧
    ∃ a' s₂, a' ≠ h ∧ a' ≠ k ∧ s₂ ≠ h ∧ s₂ ≠ k ∧ a' ≠ s₂ ∧
      G.Adj k a' ∧ G.Adj k s₂ ∧ G.dist x a' = 4 ∧ G.dist x s₂ = 4 ∧
      G.dist ch a' = 3 ∧ G.dist c₃ s₂ = 3 ∧ G.dist ch s₂ = 4 := by
  classical
  have hchk := H.dist_eq_four_of_ne_cone hxh hxk ach ack hxk hck hhk
  have c3h := H.dist_eq_four_of_ne_cone hxh hxk ac3 ach hxh hch h3h
  have c3k := H.dist_eq_four_of_ne_cone hxh hxk ac3 ack hxk hck h3k
  obtain ⟨-, -, -, -, -, z3⟩ := H.wroot_zero c3h c3k
  have l3 := nbrAt_le_surplus_add_one (G := G) (x := c₃) (i := 3) (j := 4) rfl c3k
  have hch_h' : 3 ≤ G.dist h ch := by rw [SimpleGraph.dist_comm]; omega
  have hch_k' : 3 ≤ G.dist k ch := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity hch_h' hch_k'
  have hex : ∑ u ∈ layer G ch 3, (G.degree u - 3) ≤ 1 := by
    have := sum_excess_le_of_notMem H.ne.symm (fun v hv hv' => H.cubic v hv' hv)
      (S := layer G ch 3) (fun hm => by rw [mem_layer] at hm; omega)
    rw [H.dh] at this; omega
  have lch := nbrAt_le_surplus_add_one (G := G) (x := ch) (i := 3) (j := 4) rfl hchk
  have hk3 := H.symm.three_le_nbrAt hxk hxh
  let A : Finset V := (layer G x 4).filter (G.Adj k)
  let Ach : Finset V := A.filter fun r => G.dist ch r = 3
  let Ac3 : Finset V := A.filter fun r => G.dist c₃ r = 3
  have hsub : A ⊆ Ach ∪ Ac3 := by
    intro r hr
    rw [mem_filter, mem_layer] at hr
    obtain ⟨hxr, hkr⟩ := hr
    obtain ⟨y, hxy, hyr⟩ := exists_cone H.conn hxr
    simp only [Ach, Ac3, A, mem_union, mem_filter, mem_layer]
    rcases hall y hxy with rfl | rfl | rfl
    · exact Or.inl ⟨⟨hxr, hkr⟩, hyr⟩
    · have hrneh : r ≠ h := by
        rintro rfl
        obtain ⟨-, -, -, b2, b3, -⟩ := H.wroot_zero hxh hxk
        exact hhk (eq_of_cone H.conn b2 b3 H.no8 (SimpleGraph.dist_eq_one_iff_adj.mpr ach)
          (SimpleGraph.dist_eq_one_iff_adj.mpr ack) hxh hch hyr)
      exact absurd hyr (H.symm.nbr_not_in_cone_of_ne hxk hxh ack hck hxr hkr hrneh)
    · exact Or.inr ⟨⟨hxr, hkr⟩, hyr⟩
  have hAch_le : #Ach ≤ 2 := by
    have hs : Ach ⊆ (layer G ch 3).filter (G.Adj k) := fun r hr => by
      simp only [Ach, A, mem_filter, mem_layer] at hr ⊢; exact ⟨hr.2, hr.1.2⟩
    have := card_le_card hs; unfold nbrAt at lch; omega
  have hAc3_le : #Ac3 ≤ 1 := by
    have hs : Ac3 ⊆ (layer G c₃ 3).filter (G.Adj k) := fun r hr => by
      simp only [Ac3, A, mem_filter, mem_layer] at hr ⊢; exact ⟨hr.2, hr.1.2⟩
    have := card_le_card hs; unfold nbrAt at l3; omega
  have hcA := (card_le_card hsub).trans (card_union_le Ach Ac3)
  dsimp only [A] at hcA
  unfold nbrAt at hk3
  have hAch2 : #Ach = 2 := by omega
  have hAc3_1 : #Ac3 = 1 := by omega
  have hh_mem : h ∈ Ach := by
    simp only [Ach, A, mem_filter, mem_layer]; exact ⟨⟨hxh, H.adj.symm⟩, hch⟩
  obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hh_mem, hAch2]; omega : 0 < #(Ach.erase h))
  obtain ⟨s₂, hs2⟩ := Finset.card_pos.mp (by omega : 0 < #Ac3)
  simp only [Ach, Ac3, A, mem_erase, mem_filter, mem_layer] at ha' hs2
  have hn2 := two_le_nbrAt hch ha'.2.2 H.adj.symm ha'.2.1.2 (Ne.symm ha'.1)
  have hge1 := sub_one_le_surplus (rfl : 4 = 3 + 1) hchk
  have hdefs : horiz G ch 1 = 0 ∧ horiz G ch 2 = 0 ∧ horiz G ch 3 = 0 ∧ surplus G ch 2 = 0 ∧
      surplus G ch 3 = 0 ∧ surplus G ch 4 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hchs2 := H.dist_eq_four_of_ne_cone hxh hxk ach ac3 hs2.1.1 hs2.2 h3h.symm
  have hs2h : s₂ ≠ h := by rintro rfl; omega
  have ha's2 : a' ≠ s₂ := by rintro rfl; omega
  exact ⟨hdefs, a', s₂, ha'.1, ha'.2.1.2.ne.symm, hs2h, hs2.1.2.ne.symm, ha's2,
    ha'.2.1.2, hs2.1.2, ha'.2.1.1, hs2.1.1, ha'.2.2, hs2.2, hchs2⟩

/-- **Case 2 (`ch ≠ ck`):** the two hubs lie in cones of different neighbours of `x`. -/
theorem false_of_diff_cone_hubs {x ch ck : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (ach : G.Adj x ch) (ack : G.Adj x ck) (hch : G.dist ch h = 3) (hck : G.dist ck k = 3)
    (hhk : ch ≠ ck) : False := by
  have hc := H.conn
  have xc := H.cubic_of_four hxh hxk
  obtain ⟨c₃, ac3, h3h, h3k, hall⟩ := exists_third_nbr xc ach ack hhk
  have hchk := H.dist_eq_four_of_ne_cone hxh hxk ach ack hxk hck hhk
  have hckh := H.dist_eq_four_of_ne_cone hxh hxk ack ach hxh hch hhk.symm
  obtain ⟨⟨h1, h2, h3, b2, b3, b4⟩, a', s₂, ha'h, ha'k, hs2h, hs2k, ha's2, aka', aks2, xa', xs2,
      cha', c3s2, chs2⟩ :=
    H.diff_cone_nbrs hxh hxk hch hck ach ack ac3 hhk h3h h3k hall
  obtain ⟨⟨hk1, hk2, hk3, bk2, bk3, bk4⟩, B, r₂, hBk, hBh, hr2k, hr2h, hBr2, ahB, ahr2, xB, xr2,
      ckB, c3r2, ckr2⟩ :=
    H.symm.diff_cone_nbrs hxk hxh hck hch ack ach ac3 hhk.symm h3k h3h fun w hw => by
      rcases hall w hw with e | e | e <;> simp only [e, true_or, or_true]
  -- Extract the fork `P, Q, Q'` in `ck`'s tree (so `G.Adj ck P`, `P ≠ x`, `G.Adj P Q`, `G.Adj P Q'`,
  -- `Q ≠ Q'`, `G.Adj Q k`, `G.Adj Q' B`).
  have hck_cub2 : ∀ {w}, G.dist ck w ≤ 2 → G.degree w = 3 := fun hw =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  obtain ⟨pk1, pk2, hpk12, hpk1x, hpk2x, apk1, apk2, -⟩ :=
    exists_other_nbrs (hck_cub2 (by simp)) ack.symm
  obtain ⟨fk, hTk, -, hfk2, -⟩ :=
    exists_isTree hc hck_cub2 hk1 hk2 bk2 bk3 apk1 ack.symm apk2 hpk1x hpk12 hpk2x.symm
  obtain ⟨lk_k, hlkk, hlkk', hflkk⟩ := hTk.cover₃ hc hck
  obtain ⟨lk_B, hlkB, hlkB', hflkB⟩ := hTk.cover₃ hc ckB
  have hlk_ne : lk_k ≠ lk_B := fun e => hBk (hflkB.symm.trans ((congrArg fk e.symm).trans hflkk))
  obtain ⟨hanc_kB, hpar_kB⟩ := fold_parents_of_tree hTk H.no4 H.no8 hckh hlkk hlkk' hlkB hlkB'
    hlk_ne (hflkk.symm ▸ H.adj) (hflkB.symm ▸ ahB)
  let P : V := fk (anc lk_k)
  let Q : V := fk (par lk_k)
  let Q' : V := fk (par lk_B)
  have hckP : G.Adj ck P := (hTk.path_three hlkk hlkk').1
  have hPQ : G.Adj P Q := (hTk.path_three hlkk hlkk').2.1
  have hQk : G.Adj Q k := hflkk ▸ (hTk.path_three hlkk hlkk').2.2
  have hPQ' : G.Adj P Q' := by
    have := (hTk.path_three hlkB hlkB').2.1; rwa [← hanc_kB] at this
  have hQ'B : G.Adj Q' B := hflkB ▸ (hTk.path_three hlkB hlkB').2.2
  have hQQ' : Q ≠ Q' := fun e => by
    have h1 := par_lt_ten lk_k hlkk'; have h2 := par_lt_ten lk_B hlkB'
    exact hpar_kB (hTk.inj _ (by omega) _ (by omega) e)
  have hPx : P ≠ x := fun e => by
    have := hTk.dist_anc hc hlkk hlkk'; rw [hflkk] at this; change G.dist P k = 2 at this
    rw [e] at this; omega
  have hQ_ne_ck : Q ≠ ck := fun e => by
    have := (hTk.dists_three hlkk hlkk').2.1; change G.dist ck Q = 2 at this; rw [e] at this; simp at this
  have hQ'_ne_ck : Q' ≠ ck := fun e => by
    have := (hTk.dists_three hlkB hlkB').2.1; change G.dist ck Q' = 2 at this; rw [e] at this; simp at this
  -- Parent `u_r2, m_r2` of `r₂` in cone `c₃`.
  obtain ⟨m_r2, u_r2, ac3mr2, amr2ur2, aur2r2, xmr2, xur2⟩ :=
    exists_cone_path hc (SimpleGraph.dist_eq_one_iff_adj.mpr ac3) xr2 c3r2
  -- Parent `u_s2, m_s2` of `s₂` in cone `c₃`.
  obtain ⟨m_s2, u_s2, ac3ms2, ams2us2, aus2s2, xms2, xus2⟩ :=
    exists_cone_path hc (SimpleGraph.dist_eq_one_iff_adj.mpr ac3) xs2 c3s2
  -- Build `IsTree G ch f` normalized with `f 2 = x, f 6 = ck, f 7 = c₃, f 10 = h, f 12 = a',
  -- f 14 = P, f 16 = m_r2`, and `s₂`'s parent in branch 3 (if any) at `18`.
  have hch_cub2 : ∀ {w}, G.dist ch w ≤ 2 → G.degree w = 3 := fun hw =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  obtain ⟨p₁, p₂, hp12, hp1x, hp2x, ap1, ap2, -⟩ := exists_other_nbrs (hch_cub2 (by simp)) ach.symm
  obtain ⟨f₀, hT₀, -, hf0_2, -⟩ :=
    exists_isTree hc hch_cub2 h1 h2 b2 b3 ap1 ach.symm ap2 hp1x hp12 hp2x.symm
  obtain ⟨lh0, hlh0, hlh0', hflh0⟩ := hT₀.cover₃ hc hch
  obtain ⟨la0, hla0, hla0', hfla0⟩ := hT₀.cover₃ hc cha'
  have hla_ne0 : lh0 ≠ la0 := fun e => ha'h (hfla0.symm.trans ((congrArg f₀ e.symm).trans hflh0))
  obtain ⟨hanc_ha, hpar_ha⟩ := fold_parents_of_tree hT₀ H.no4 H.no8 hchk hlh0 hlh0' hla0 hla0'
    hla_ne0 (hflh0.symm ▸ H.adj.symm) (hfla0.symm ▸ aka')
  have hanc_h_ne2 : anc lh0 ≠ 2 := fun e => by
    have := hT₀.dist_anc hc hlh0 hlh0'; rw [e, hf0_2, hflh0] at this; omega
  have swap13_aut : IsAut (swapAB ∘ swapBC ∘ swapAB) :=
    isAut_comp isAut_swapAB (isAut_comp isAut_swapBC isAut_swapAB)
  obtain ⟨f₁, hT₁, hf1_x, lh1, hlh1, hlh1', hflh1, hanc_h1⟩ :
      ∃ f₁, IsTree G ch f₁ ∧ f₁ 2 = x ∧
        ∃ lh1, 10 ≤ lh1 ∧ lh1 < 22 ∧ f₁ lh1 = h ∧ anc lh1 = 1 := by
    obtain ⟨ha0, ha4, -, -, -, -, -⟩ := anc_of_three lh0 hlh0' hlh0
    have h1or3 : anc lh0 = 1 ∨ anc lh0 = 3 := by omega
    rcases h1or3 with ha1 | ha3
    · exact ⟨f₀, hT₀, hf0_2, lh0, hlh0, hlh0', hflh0, ha1⟩
    · let σ := swapAB ∘ swapBC ∘ swapAB
      have hσ_13 : ∀ l, 18 ≤ l → l < 22 → σ (l - 8) = l := by
        intro l hl hl'; interval_cases l <;> decide
      have hlh18 : 18 ≤ lh0 := by unfold anc at ha3; split_ifs at ha3 <;> omega
      refine ⟨f₀ ∘ σ, hT₀.comp swap13_aut,
        by change f₀ (swapAB (swapBC (swapAB 2))) = x; simp [swapAB, swapBC, hf0_2],
        lh0 - 8, by omega, by omega,
        by change f₀ (σ (lh0 - 8)) = h; rw [hσ_13 lh0 hlh18 hlh0', hflh0],
        by unfold anc; split_ifs <;> omega⟩
  -- Move `h` to `10` via `toLeaf lh1` (fixes branch 2 & 3), then `a'` to `12` via `swapLeaves 5`.
  let f₂ := f₁ ∘ toLeaf lh1
  have hT₂ : IsTree G ch f₂ := hT₁.comp (isAut_toLeaf lh1 hlh1' hlh1)
  have hf2_x : f₂ 2 = x := by
    change f₁ (toLeaf lh1 2) = x
    rw [toLeaf_of_anc_ne lh1 hlh1' hlh1 2 (by decide) (by rw [hanc_h1]; decide), hf1_x]
  have hf2_10 : f₂ 10 = h := by
    change f₁ (toLeaf lh1 10) = h
    have h10 := toLeaf_first lh1 hlh1' hlh1
    have hlt14 : lh1 < 14 := by unfold anc at hanc_h1; split_ifs at hanc_h1 <;> omega
    have hdiv : (lh1 - 10) / 4 = 0 := by omega
    rw [hdiv] at h10; simpa using congrArg f₁ h10 |>.trans hflh1
  obtain ⟨la2, hla2, hla2', hfla2⟩ := hT₂.cover₃ hc cha'
  have hla2_ne10 : la2 ≠ 10 := fun e => ha'h (hfla2.symm.trans ((congrArg f₂ e).trans hf2_10))
  obtain ⟨hanc_a2, hpar_a2⟩ := fold_parents_of_tree hT₂ H.no4 H.no8 hchk (by decide) (by decide)
    hla2 hla2' hla2_ne10.symm (hf2_10.symm ▸ H.adj.symm) (hfla2.symm ▸ aka')
  have hla2_1213 : la2 = 12 ∨ la2 = 13 := by
    have ha1 : anc la2 = 1 := hanc_a2.symm
    have hp4 : par la2 ≠ 4 := hpar_a2.symm
    interval_cases la2 <;> simp [anc, par] at ha1 hp4 <;> omega
  obtain ⟨f₃, hT₃, hf3_x, hf3_10, hf3_12⟩ :
      ∃ f₃, IsTree G ch f₃ ∧ f₃ 2 = x ∧ f₃ 10 = h ∧ f₃ 12 = a' := by
    rcases hla2_1213 with rfl | rfl
    · exact ⟨f₂, hT₂, hf2_x, hf2_10, hfla2⟩
    · refine ⟨f₂ ∘ swapLeaves 5, hT₂.comp (isAut_swapLeaves 5 (by decide) (by decide)),
        by change f₂ (swapLeaves 5 2) = x; simp [swapLeaves, hf2_x],
        by change f₂ (swapLeaves 5 10) = h; simp [swapLeaves, hf2_10],
        by change f₂ (swapLeaves 5 12) = a'; simp [swapLeaves, hfla2]⟩
  -- Normalize `f 6 = ck, f 7 = c₃`, `f 14 = P`, `f 16 = m_r2`.
  have hck3_67 : (f₃ 6 = ck ∧ f₃ 7 = c₃) ∨ (f₃ 6 = c₃ ∧ f₃ 7 = ck) := by
    have h6 := hT₃.adj 6 (by decide) (by decide)
    have h7 := hT₃.adj 7 (by decide) (by decide)
    have h6_ne : f₃ 6 ≠ ch := fun e => by have := hT₃.dist 6 (by decide); rw [e] at this; simp [chartLayer] at this
    have h7_ne : f₃ 7 ≠ ch := fun e => by have := hT₃.dist 7 (by decide); rw [e] at this; simp [chartLayer] at this
    have h67 : f₃ 6 ≠ f₃ 7 := fun e => by have := hT₃.inj 6 (by decide) 7 (by decide) e; omega
    change G.Adj (f₃ 2) (f₃ 6) at h6; change G.Adj (f₃ 2) (f₃ 7) at h7
    rw [hf3_x] at h6 h7
    rcases hall _ h6 with e6 | e6 | e6 <;> rcases hall _ h7 with e7 | e7 | e7
    all_goals first | exact absurd e6 h6_ne | exact absurd e7 h7_ne
                    | exact absurd (e6.trans e7.symm) h67 | exact Or.inl ⟨e6, e7⟩ | exact Or.inr ⟨e6, e7⟩
  obtain ⟨f₄, hT₄, hf4_x, hf4_10, hf4_12, hf4_6, hf4_7⟩ :
      ∃ f₄, IsTree G ch f₄ ∧ f₄ 2 = x ∧ f₄ 10 = h ∧ f₄ 12 = a' ∧ f₄ 6 = ck ∧ f₄ 7 = c₃ := by
    rcases hck3_67 with ⟨e6, e7⟩ | ⟨e6, e7⟩
    · exact ⟨f₃, hT₃, hf3_x, hf3_10, hf3_12, e6, e7⟩
    · refine ⟨f₃ ∘ swapSub 1, hT₃.comp (isAut_swapSub 1 (by decide)),
        by change f₃ (swapSub 1 2) = x; simp [swapSub, hf3_x],
        by change f₃ (swapSub 1 10) = h; simp [swapSub, hf3_10],
        by change f₃ (swapSub 1 12) = a'; simp [swapSub, hf3_12],
        by change f₃ (swapSub 1 6) = ck; simp [swapSub, e7],
        by change f₃ (swapSub 1 7) = c₃; simp [swapSub, e6]⟩
  have hP_at : f₄ 14 = P ∨ f₄ 15 = P := by
    obtain ⟨j, hj, hmj, hjm⟩ := hT₄.nbr 6 (by decide) P (hf4_6.symm ▸ hckP)
    have hj_ne2 : j ≠ 2 := fun e => by subst e; rw [hf4_x] at hjm; exact hPx hjm
    have : j = 14 ∨ j = 15 := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hj_ne2
      · interval_cases j <;> simp [par] at h <;> omega
    rcases this with rfl | rfl; exact Or.inl hjm.symm; exact Or.inr hjm.symm
  obtain ⟨f₅, hT₅, hf5_x, hf5_10, hf5_12, hf5_6, hf5_7, hf5_14⟩ :
      ∃ f₅, IsTree G ch f₅ ∧ f₅ 2 = x ∧ f₅ 10 = h ∧ f₅ 12 = a' ∧ f₅ 6 = ck ∧ f₅ 7 = c₃ ∧
        f₅ 14 = P := by
    rcases hP_at with e14 | e15
    · exact ⟨f₄, hT₄, hf4_x, hf4_10, hf4_12, hf4_6, hf4_7, e14⟩
    · refine ⟨f₄ ∘ swapLeaves 6, hT₄.comp (isAut_swapLeaves 6 (by decide) (by decide)),
        by change f₄ (swapLeaves 6 2) = x; simp [swapLeaves, hf4_x],
        by change f₄ (swapLeaves 6 10) = h; simp [swapLeaves, hf4_10],
        by change f₄ (swapLeaves 6 12) = a'; simp [swapLeaves, hf4_12],
        by change f₄ (swapLeaves 6 6) = ck; simp [swapLeaves, hf4_6],
        by change f₄ (swapLeaves 6 7) = c₃; simp [swapLeaves, hf4_7],
        by change f₄ (swapLeaves 6 14) = P; simp [swapLeaves, e15]⟩
  have hmr2_at : f₅ 16 = m_r2 ∨ f₅ 17 = m_r2 := by
    obtain ⟨j, hj, hmj, hjm⟩ := hT₅.nbr 7 (by decide) m_r2 (hf5_7.symm ▸ ac3mr2)
    have hj_ne2 : j ≠ 2 := fun e => by subst e; rw [hf5_x] at hjm; rw [← hjm] at xmr2; simp at xmr2
    have : j = 16 ∨ j = 17 := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hj_ne2
      · interval_cases j <;> simp [par] at h <;> omega
    rcases this with rfl | rfl; exact Or.inl hjm.symm; exact Or.inr hjm.symm
  obtain ⟨f₆, hT₆, hf6_x, hf6_10, hf6_12, hf6_6, hf6_7, hf6_14, hf6_16⟩ :
      ∃ f₆, IsTree G ch f₆ ∧ f₆ 2 = x ∧ f₆ 10 = h ∧ f₆ 12 = a' ∧ f₆ 6 = ck ∧ f₆ 7 = c₃ ∧
        f₆ 14 = P ∧ f₆ 16 = m_r2 := by
    rcases hmr2_at with e16 | e17
    · exact ⟨f₅, hT₅, hf5_x, hf5_10, hf5_12, hf5_6, hf5_7, hf5_14, e16⟩
    · refine ⟨f₅ ∘ swapLeaves 7, hT₅.comp (isAut_swapLeaves 7 (by decide) (by decide)),
        by change f₅ (swapLeaves 7 2) = x; simp [swapLeaves, hf5_x],
        by change f₅ (swapLeaves 7 10) = h; simp [swapLeaves, hf5_10],
        by change f₅ (swapLeaves 7 12) = a'; simp [swapLeaves, hf5_12],
        by change f₅ (swapLeaves 7 6) = ck; simp [swapLeaves, hf5_6],
        by change f₅ (swapLeaves 7 7) = c₃; simp [swapLeaves, hf5_7],
        by change f₅ (swapLeaves 7 14) = P; simp [swapLeaves, hf5_14],
        by change f₅ (swapLeaves 7 16) = m_r2; simp [swapLeaves, e17]⟩
  -- Normalize `s₂`'s parent in branch 3 of `ch` (if any) to `18`.
  obtain ⟨p_s2, hps2_adj, hps2_d⟩ := exists_parent hc ch (by omega : 0 < G.dist ch s₂)
  obtain ⟨ls, hls, hls', hfls⟩ := hT₆.cover₃ hc (by omega : G.dist ch p_s2 = 3)
  obtain ⟨f, hT, hf_x, hf_10, hf_12, hf_6, hf_7, hf_14, hf_16, hs2_br3⟩ :
      ∃ f, IsTree G ch f ∧ f 2 = x ∧ f 10 = h ∧ f 12 = a' ∧ f 6 = ck ∧ f 7 = c₃ ∧
        f 14 = P ∧ f 16 = m_r2 ∧ (18 ≤ ls → G.Adj (f 18) s₂) := by
    by_cases h18 : 18 ≤ ls
    · have hals : anc ls = 3 := by unfold anc; split_ifs <;> omega
      have hfix : ∀ i < 18, anc i ≠ 3 → toLeaf ls i = i := fun i hi hi3 =>
        toLeaf_of_anc_ne ls hls' hls i (by omega) (by rw [hals]; exact hi3)
      have h18_eq : toLeaf ls 18 = ls := by
        have := toLeaf_first ls hls' hls; have hdiv : (ls - 10) / 4 = 2 := by omega
        rw [hdiv] at this; simpa using this
      refine ⟨f₆ ∘ toLeaf ls, hT₆.comp (isAut_toLeaf ls hls' hls),
        by change f₆ (toLeaf ls 2) = x; rw [hfix 2 (by decide) (by decide), hf6_x],
        by change f₆ (toLeaf ls 10) = h; rw [hfix 10 (by decide) (by decide), hf6_10],
        by change f₆ (toLeaf ls 12) = a'; rw [hfix 12 (by decide) (by decide), hf6_12],
        by change f₆ (toLeaf ls 6) = ck; rw [hfix 6 (by decide) (by decide), hf6_6],
        by change f₆ (toLeaf ls 7) = c₃; rw [hfix 7 (by decide) (by decide), hf6_7],
        by change f₆ (toLeaf ls 14) = P; rw [hfix 14 (by decide) (by decide), hf6_14],
        by change f₆ (toLeaf ls 16) = m_r2; rw [hfix 16 (by decide) (by decide), hf6_16],
        fun _ => by change G.Adj (f₆ (toLeaf ls 18)) s₂; rw [h18_eq, hfls]; exact hps2_adj⟩
    · exact ⟨f₆, hT₆, hf6_x, hf6_10, hf6_12, hf6_6, hf6_7, hf6_14, hf6_16, fun h => absurd h h18⟩
  -- Build the 46-vertex chart `TreeChart.E [(10, 1)] [] [(10, 12)]`.
  let E0 := TreeChart.E [(10, 1)] [] [(10, 12)]
  have hdeg_f : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf [(10, 1)] l := by
    intro l hl hl'
    by_cases h10l : l = 10
    · subst h10l; rw [hf_10, H.dh]; decide
    · have hlk_ne' : f l ≠ k := fun e => by have := (hT.dists_three hl hl').1; rw [e] at this; omega
      rw [H.cubic (f l) (fun e => h10l (hT.inj l hl' 10 (by decide) (e.trans hf_10.symm))) hlk_ne']
      have hex0 : excessOf [(10, 1)] l = 0 := by simp [excessOf, Ne.symm h10l]
      rw [hex0]
  have hfold_only : ∀ r, G.dist ch r = 4 → 2 ≤ nbrAt G ch r 3 → r ∈ [(k, 10, 12)].map Prod.fst := by
    intro r dr nr
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    by_contra hrk
    have hn2 := two_le_nbrAt hch cha' H.adj.symm aka' ha'h.symm
    have := two_le_surplus (rfl : 4 = 3 + 1) hrk dr hchk nr hn2
    omega
  obtain ⟨-, g0, hgt0, hErange0, hE0, hCl0, hfar0, -⟩ :=
    TreeChart.exists_labels hc hT (n := 46) (near := [(10, 1)]) (hor := []) (rlist := [(k, 10, 12)])
      hdeg_f (by simp) (fun _ hm => by cases hm) (fun _ hm => by cases hm)
      (fun a b ha hab hb' hab_adj => by
        exfalso
        have := two_le_horiz (hT.dists_three ha (by omega)).1 (hT.dists_three (by omega) hb').1 hab_adj
        omega)
      (by simp)
      (by intro t ht; simp at ht; subst ht; dsimp only
          exact ⟨hchk, by decide, by decide, by decide, by decide, hf_10.symm ▸ H.adj.symm,
            hf_12.symm ▸ aka'⟩)
      (fun r dr => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr) hfold_only (by simp; decide)
  have L0 : TreeLabelling G ch f E0 g0 := ⟨hgt0, hErange0, hE0, hCl0, hfar0⟩
  -- `g0 22 = k` because `22` is the unique common neighbour of `10` and `12` in `E0` (outside `0..21`).
  have hg_22 : ∀ g, TreeLabelling G ch f E0 g → g 22 = k := by
    intro g L
    have a10 : G.Adj (f 10) (g 22) := by rw [← L.gt 10 (by decide)]; exact L.eadj (10, 22) (by decide)
    have a12 : G.Adj (f 12) (g 22) := by rw [← L.gt 12 (by decide)]; exact L.eadj (12, 22) (by decide)
    have d22 : G.dist ch (g 22) = 4 := by
      have hge := L.far 22 (by decide) (by decide)
      rw [L.gt 0 (by decide), hT.root] at hge
      have hle := H.diam.2 ch (g 22); omega
    have hnb := two_le_nbrAt hch cha' (hf_10 ▸ a10.symm) (hf_12 ▸ a12.symm) ha'h.symm
    have hmem := hfold_only (g 22) d22 hnb
    simpa using hmem
  have hinv_pair : ∀ a b, (a, b) ∈ [(23, 24), (25, 26), (28, 29), (30, 31), (34, 35), (36, 37), (38, 39)] →
      ∀ e ∈ E0, (swapIdx a b e.1, swapIdx a b e.2) ∈ E0 := by
    intro a b hab
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  have rim_of_parent : ∀ (g : ℕ → V) (_L : TreeLabelling G ch f E0 g) (l a b : ℕ),
      (∀ j, (l, j) ∈ E0 ∨ (j, l) ∈ E0 → j < 22 ∨ j = 22 ∨ j = a ∨ j = b) →
      10 ≤ l → l < 22 → ∀ w, w ≠ k → G.Adj (f l) w → G.dist ch w = 4 → w = g a ∨ w = g b := by
    intro g L l a b hcov hl hl' w hwk hlw dw4
    obtain ⟨j, hj, rfl⟩ := L.cl_cov l (List.mem_range.mpr (by omega)) w (by rw [L.gt l (by omega)]; exact hlw)
    rcases hcov j hj with hj22 | rfl | rfl | rfl
    · exfalso; rw [L.gt j hj22] at dw4
      have := hT.dist j hj22; have := lay_le_three j hj22; omega
    · exact absurd (hg_22 g L) hwk
    · exact Or.inl rfl
    · exact Or.inr rfl
  have cov10 : ∀ j, (10, j) ∈ E0 ∨ (j, 10) ∈ E0 → j < 22 ∨ j = 22 ∨ j = 23 ∨ j = 24 := fun j hj => by
    have : ∀ e ∈ E0, (e.1 = 10 → e.2 < 22 ∨ e.2 = 22 ∨ e.2 = 23 ∨ e.2 = 24) ∧
        (e.2 = 10 → e.1 < 22 ∨ e.1 = 22 ∨ e.1 = 23 ∨ e.1 = 24) := by decide
    rcases hj with hj | hj
    · exact (this (10, j) hj).1 rfl
    · exact (this (j, 10) hj).2 rfl
  have cov14 : ∀ j, (14, j) ∈ E0 ∨ (j, 14) ∈ E0 → j < 22 ∨ j = 22 ∨ j = 30 ∨ j = 31 := fun j hj => by
    have : ∀ e ∈ E0, (e.1 = 14 → e.2 < 22 ∨ e.2 = 22 ∨ e.2 = 30 ∨ e.2 = 31) ∧
        (e.2 = 14 → e.1 < 22 ∨ e.1 = 22 ∨ e.1 = 30 ∨ e.1 = 31) := by decide
    rcases hj with hj | hj
    · exact (this (14, j) hj).1 rfl
    · exact (this (j, 14) hj).2 rfl
  have cov16 : ∀ j, (16, j) ∈ E0 ∨ (j, 16) ∈ E0 → j < 22 ∨ j = 22 ∨ j = 34 ∨ j = 35 := fun j hj => by
    have : ∀ e ∈ E0, (e.1 = 16 → e.2 < 22 ∨ e.2 = 22 ∨ e.2 = 34 ∨ e.2 = 35) ∧
        (e.2 = 16 → e.1 < 22 ∨ e.1 = 22 ∨ e.1 = 34 ∨ e.1 = 35) := by decide
    rcases hj with hj | hj
    · exact (this (16, j) hj).1 rfl
    · exact (this (j, 16) hj).2 rfl
  have cov17 : ∀ j, (17, j) ∈ E0 ∨ (j, 17) ∈ E0 → j < 22 ∨ j = 22 ∨ j = 36 ∨ j = 37 := fun j hj => by
    have : ∀ e ∈ E0, (e.1 = 17 → e.2 < 22 ∨ e.2 = 22 ∨ e.2 = 36 ∨ e.2 = 37) ∧
        (e.2 = 17 → e.1 < 22 ∨ e.1 = 22 ∨ e.1 = 36 ∨ e.1 = 37) := by decide
    rcases hj with hj | hj
    · exact (this (17, j) hj).1 rfl
    · exact (this (j, 17) hj).2 rfl
  have cov18 : ∀ j, (18, j) ∈ E0 ∨ (j, 18) ∈ E0 → j < 22 ∨ j = 22 ∨ j = 38 ∨ j = 39 := fun j hj => by
    have : ∀ e ∈ E0, (e.1 = 18 → e.2 < 22 ∨ e.2 = 22 ∨ e.2 = 38 ∨ e.2 = 39) ∧
        (e.2 = 18 → e.1 < 22 ∨ e.1 = 22 ∨ e.1 = 38 ∨ e.1 = 39) := by decide
    rcases hj with hj | hj
    · exact (this (18, j) hj).1 rfl
    · exact (this (j, 18) hj).2 rfl
  -- Step 1: swap `23 ↔ 24` so `g1 23 = B, g1 24 = r₂`.
  have hchB := H.dist_eq_four_of_ne_cone hxh hxk ach ack xB ckB hhk
  have hchr2 := H.dist_eq_four_of_ne_cone hxh hxk ach ac3 xr2 c3r2 h3h.symm
  have hB0 := rim_of_parent g0 L0 10 23 24 cov10 (by decide) (by decide) B hBk (hf_10.symm ▸ ahB) hchB
  have hr20 := rim_of_parent g0 L0 10 23 24 cov10 (by decide) (by decide) r₂ hr2k (hf_10.symm ▸ ahr2) hchr2
  obtain ⟨g1, L1, hg1_23, hg1_24⟩ : ∃ g1, TreeLabelling G ch f E0 g1 ∧ g1 23 = B ∧ g1 24 = r₂ := by
    rcases hB0 with e1 | e1
    · refine ⟨g0, L0, e1.symm, ?_⟩
      rcases hr20 with e2 | e2
      · exact absurd (e1.trans e2.symm) hBr2
      · exact e2.symm
    · refine ⟨g0 ∘ swapIdx 23 24,
        L0.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 23 24 (by decide)),
        by change g0 (swapIdx 23 24 23) = B; rw [swapIdx_left, ← e1], ?_⟩
      rcases hr20 with e2 | e2
      · change g0 (swapIdx 23 24 24) = r₂; rw [swapIdx_right, ← e2]
      · exact absurd (e1.trans e2.symm) hBr2
  -- Step 2: swap `30 ↔ 31` so `g2 30 = Q, g2 31 = Q'`.
  have dist_ch_4_of_adj_l3 : ∀ l, 14 ≤ l → l < 18 → ∀ w, G.Adj (f l) w → w ≠ f (par l) → G.dist ch w = 4 := by
    intro l hl1 hl2 w hlw hne
    have dl : G.dist ch (f l) = 3 := (hT.dists_three (by omega) (by omega)).1
    have hle := H.diam.2 ch w
    have hge := dist_adj_le hc ch hlw.symm
    have hne2 : G.dist ch w ≠ 2 := fun e => hne (hT.up l (by omega) (by omega) w hlw e)
    have hne3 : G.dist ch w ≠ 3 := fun e => by
      have := two_le_horiz dl e hlw; omega
    omega
  have hchQ : G.dist ch Q = 4 := dist_ch_4_of_adj_l3 14 (by decide) (by decide) Q (hf_14.symm ▸ hPQ)
    (by change Q ≠ f 6; rw [hf_6]; exact hQ_ne_ck)
  have hchQ' : G.dist ch Q' = 4 := dist_ch_4_of_adj_l3 14 (by decide) (by decide) Q' (hf_14.symm ▸ hPQ')
    (by change Q' ≠ f 6; rw [hf_6]; exact hQ'_ne_ck)
  have hQ1 := rim_of_parent g1 L1 14 30 31 cov14 (by decide) (by decide) Q hQk.ne (hf_14.symm ▸ hPQ) hchQ
  have hQ'1 := rim_of_parent g1 L1 14 30 31 cov14 (by decide) (by decide) Q'
    (fun e => by
      have hd := (hTk.dists_three hlkB hlkB').2.1
      change G.dist ck Q' = 2 at hd; rw [e] at hd; omega)
    (hf_14.symm ▸ hPQ') hchQ'
  obtain ⟨g2, L2, hg2_23, hg2_24, hg2_30, hg2_31⟩ :
      ∃ g2, TreeLabelling G ch f E0 g2 ∧ g2 23 = B ∧ g2 24 = r₂ ∧ g2 30 = Q ∧ g2 31 = Q' := by
    rcases hQ1 with e1 | e1
    · refine ⟨g1, L1, hg1_23, hg1_24, e1.symm, ?_⟩
      rcases hQ'1 with e2 | e2
      · exact absurd (e1.trans e2.symm) hQQ'
      · exact e2.symm
    · refine ⟨g1 ∘ swapIdx 30 31,
        L1.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 30 31 (by decide)),
        by change g1 (swapIdx 30 31 23) = B; rw [swapIdx_eq_self (by decide) (by decide), hg1_23],
        by change g1 (swapIdx 30 31 24) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg1_24],
        by change g1 (swapIdx 30 31 30) = Q; rw [swapIdx_left, ← e1], ?_⟩
      rcases hQ'1 with e2 | e2
      · change g1 (swapIdx 30 31 31) = Q'; rw [swapIdx_right, ← e2]
      · exact absurd (e1.trans e2.symm) hQQ'
  -- Step 3: swap `34 ↔ 35` so `g3 34 = u_r2`.
  have hch_ur2 : G.dist ch u_r2 = 4 := dist_ch_4_of_adj_l3 16 (by decide) (by decide) u_r2
    (hf_16.symm ▸ amr2ur2) (by
      change u_r2 ≠ f 7; rw [hf_7]; rintro rfl
      have := SimpleGraph.dist_eq_one_iff_adj.mpr ac3; omega)
  have hur2_ne_k : u_r2 ≠ k := ne_of_apply_ne (G.dist x) (by omega)
  have hur2_2 := rim_of_parent g2 L2 16 34 35 cov16 (by decide) (by decide) u_r2 hur2_ne_k
    (hf_16.symm ▸ amr2ur2) hch_ur2
  obtain ⟨g3, L3, hg3_23, hg3_24, hg3_30, hg3_31, hg3_34⟩ :
      ∃ g3, TreeLabelling G ch f E0 g3 ∧ g3 23 = B ∧ g3 24 = r₂ ∧ g3 30 = Q ∧ g3 31 = Q' ∧
        g3 34 = u_r2 := by
    rcases hur2_2 with e | e
    · exact ⟨g2, L2, hg2_23, hg2_24, hg2_30, hg2_31, e.symm⟩
    · refine ⟨g2 ∘ swapIdx 34 35,
        L2.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 34 35 (by decide)),
        by change g2 (swapIdx 34 35 23) = B; rw [swapIdx_eq_self (by decide) (by decide), hg2_23],
        by change g2 (swapIdx 34 35 24) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg2_24],
        by change g2 (swapIdx 34 35 30) = Q; rw [swapIdx_eq_self (by decide) (by decide), hg2_30],
        by change g2 (swapIdx 34 35 31) = Q'; rw [swapIdx_eq_self (by decide) (by decide), hg2_31],
        by change g2 (swapIdx 34 35 34) = u_r2; rw [swapIdx_left, ← e]⟩
  -- Step 4: locate `s₂ = g3 js` (`js ∈ {24, 25, 26, 27, 28, 29, 38, 39}`), normalize to `{24, 25, 27, 28, 38}`.
  have hb3 := Completion.bijective_of_labelling g3 L3.erange L3.cl_cov L3.far (by omega) H.diam H.card
  obtain ⟨⟨js, hjs46⟩, hgs⟩ := hb3.2 s₂
  change g3 js = s₂ at hgs
  have hjs22 : 22 ≤ js := by
    by_contra hlt; push Not at hlt; rw [L3.gt js hlt] at hgs
    have hd := hT.dist js hlt; have hl := lay_le_three js hlt; rw [hgs] at hd; omega
  have hjs_ne22 : js ≠ 22 := fun e => hs2k (hgs.symm.trans ((congrArg g3 e).trans (hg_22 g3 L3)))
  have hjs_ne23 : js ≠ 23 := fun e => by
    have hBs2 : B = s₂ := hg3_23.symm.trans ((congrArg g3 e.symm).trans hgs)
    rw [hBs2] at ckB
    obtain ⟨-, -, -, b2x, b3x, -⟩ := H.wroot_zero hxh hxk
    exact h3k (eq_of_cone hc b2x b3x H.no8 (SimpleGraph.dist_eq_one_iff_adj.mpr ac3)
      (SimpleGraph.dist_eq_one_iff_adj.mpr ack) xs2 c3s2 ckB)
  have hdx_30_37 : ∀ j, 30 ≤ j → j < 38 → G.dist x (g3 j) = 3 := by
    intro j hj1 hj2
    have hp_l : ∃ l, 14 ≤ l ∧ l < 18 ∧ (l, j) ∈ E0 := by
      interval_cases j <;>
        first | exact ⟨14, by decide, by decide, by decide⟩
              | exact ⟨15, by decide, by decide, by decide⟩
              | exact ⟨16, by decide, by decide, by decide⟩
              | exact ⟨17, by decide, by decide, by decide⟩
    obtain ⟨l, hl1, hl2, hlj⟩ := hp_l
    have hadj_lj : G.Adj (f l) (g3 j) := by rw [← L3.gt l (by omega)]; exact L3.eadj _ hlj
    have dxl : G.dist x (f l) = 2 := by
      have hpl : par l = 6 ∨ par l = 7 := by interval_cases l <;> decide
      have a1 : G.Adj x (f (par l)) := by
        rw [← hf_x]
        rcases hpl with hp | hp <;> rw [hp]
        · exact hT.adj 6 (by decide) (by decide)
        · exact hT.adj 7 (by decide) (by decide)
      have a2 : G.Adj (f (par l)) (f l) := hT.adj l (by omega) (by omega)
      have hle := dist_le_two_of_adj hc a1 a2
      have hchl := (hT.dists_three (l := l) (by omega) (by omega)).1
      have t := dist_le_dist_add hc ch x (f l)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ach.symm] at t; omega
    have hle3 := dist_adj_le hc x hadj_lj
    have hchj := L3.far j (by omega) (by simp [cl]; omega)
    rw [L3.gt 0 (by decide), hT.root] at hchj
    have t := dist_le_dist_add hc ch x (g3 j)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ach.symm] at t; omega
  have hjs_not30 : ¬(30 ≤ js ∧ js < 38) := fun h => by
    have := hdx_30_37 js h.1 h.2; rw [hgs] at this; omega
  have hjs_cases : js = 24 ∨ js = 25 ∨ js = 26 ∨ js = 27 ∨ js = 28 ∨ js = 29 ∨ js = 38 ∨ js = 39 := by
    by_cases h38 : 38 ≤ js
    · have hls18 : 18 ≤ ls := by
        by_contra hlt; push Not at hlt
        have hex_par : ∃ l, 18 ≤ l ∧ l < 22 ∧ (l, js) ∈ E0 := by
          interval_cases js <;>
            first | exact ⟨18, by decide, by decide, by decide⟩
                  | exact ⟨19, by decide, by decide, by decide⟩
                  | exact ⟨20, by decide, by decide, by decide⟩
                  | exact ⟨21, by decide, by decide, by decide⟩
        obtain ⟨l, hl1, hl2, hlj⟩ := hex_par
        have hadj_l : G.Adj (f l) s₂ := by rw [← L3.gt l (by omega), ← hgs]; exact L3.eadj _ hlj
        have d1 : G.dist ch (f l) = 3 := (hT.dists_three (l := l) (by omega) hl2).1
        have d2 : G.dist ch p_s2 = 3 := by omega
        have hfl_eq : f l = p_s2 := by
          by_contra hne
          have hnb := two_le_nbrAt d1 d2 hadj_l.symm hps2_adj.symm hne
          have hmem := hfold_only s₂ chs2 hnb
          simp at hmem; exact hs2k hmem
        have hf1_eq : f 1 = f₆ 1 := by
          have a1 : G.dist (f 1) h = 2 := by rw [← hf_10]; exact hT.dist_anc hc (l := 10) (by decide) (by decide)
          have a2 : G.dist (f₆ 1) h = 2 := by rw [← hf6_10]; exact hT₆.dist_anc hc (l := 10) (by decide) (by decide)
          exact eq_of_dist_le_two hc b2 b3 (hT.dist 1 (by decide)) (hT₆.dist 1 (by decide)) hch
            (by omega) (by omega)
        have hf3_ne1 : f 3 ≠ f₆ 1 := by
          rw [← hf1_eq]; exact fun e => by have := hT.inj 3 (by decide) 1 (by decide) e; omega
        have hf3_ne2 : f 3 ≠ f₆ 2 := by
          rw [hf6_x, ← hf_x]; exact fun e => by have := hT.inj 3 (by decide) 2 (by decide) e; omega
        have d3p : G.dist (f 3) p_s2 = 2 := by
          rw [← hfl_eq]; have := hT.dist_anc hc (l := l) (by omega) hl2
          have hal : anc l = 3 := by unfold anc; split_ifs <;> omega
          rwa [hal] at this
        have dlsp : G.dist (f₆ (anc ls)) p_s2 = 2 := by rw [← hfls]; exact hT₆.dist_anc hc hls hls'
        have hals12 : anc ls = 1 ∨ anc ls = 2 := by unfold anc; split_ifs <;> omega
        have heq := eq_of_dist_le_two hc b2 b3 (hT.dist 3 (by decide))
          (hT₆.dists_three hls hls').2.2 d2 (by omega) (by omega)
        rcases hals12 with ha | ha <;> rw [ha] at heq
        · exact hf3_ne1 heq
        · exact hf3_ne2 heq
      rcases rim_of_parent g3 L3 18 38 39 cov18 (by decide) (by decide) s₂ hs2k (hs2_br3 hls18) chs2 with e | e
      · right; right; right; right; right; right; left
        exact congrArg Fin.val (hb3.1 (a₁ := ⟨js, hjs46⟩) (a₂ := ⟨38, by decide⟩) (hgs.trans e))
      · right; right; right; right; right; right; right
        exact congrArg Fin.val (hb3.1 (a₁ := ⟨js, hjs46⟩) (a₂ := ⟨39, by decide⟩) (hgs.trans e))
    · omega
  -- Swap `25 ↔ 26`, `28 ↔ 29`, or `38 ↔ 39` if needed so `js' ∈ {24, 25, 27, 28, 38}`.
  obtain ⟨g4, L4, hg4_23, hg4_24, hg4_30, hg4_31, hg4_34, js', hjs'_or, hgs4⟩ :
      ∃ g4, TreeLabelling G ch f E0 g4 ∧ g4 23 = B ∧ g4 24 = r₂ ∧ g4 30 = Q ∧ g4 31 = Q' ∧
        g4 34 = u_r2 ∧ ∃ js', (js' = 24 ∨ js' = 25 ∨ js' = 27 ∨ js' = 28 ∨ js' = 38) ∧ g4 js' = s₂ := by
    rcases hjs_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨g3, L3, hg3_23, hg3_24, hg3_30, hg3_31, hg3_34, 24, Or.inl rfl, hgs⟩
    · exact ⟨g3, L3, hg3_23, hg3_24, hg3_30, hg3_31, hg3_34, 25, Or.inr (Or.inl rfl), hgs⟩
    · exact ⟨g3 ∘ swapIdx 25 26,
        L3.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 25 26 (by decide)),
        by change g3 (swapIdx 25 26 23) = B; rw [swapIdx_eq_self (by decide) (by decide), hg3_23],
        by change g3 (swapIdx 25 26 24) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg3_24],
        by change g3 (swapIdx 25 26 30) = Q; rw [swapIdx_eq_self (by decide) (by decide), hg3_30],
        by change g3 (swapIdx 25 26 31) = Q'; rw [swapIdx_eq_self (by decide) (by decide), hg3_31],
        by change g3 (swapIdx 25 26 34) = u_r2; rw [swapIdx_eq_self (by decide) (by decide), hg3_34],
        25, Or.inr (Or.inl rfl), by change g3 (swapIdx 25 26 25) = s₂; rw [swapIdx_left, hgs]⟩
    · exact ⟨g3, L3, hg3_23, hg3_24, hg3_30, hg3_31, hg3_34, 27, Or.inr (Or.inr (Or.inl rfl)), hgs⟩
    · exact ⟨g3, L3, hg3_23, hg3_24, hg3_30, hg3_31, hg3_34, 28, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hgs⟩
    · exact ⟨g3 ∘ swapIdx 28 29,
        L3.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 28 29 (by decide)),
        by change g3 (swapIdx 28 29 23) = B; rw [swapIdx_eq_self (by decide) (by decide), hg3_23],
        by change g3 (swapIdx 28 29 24) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg3_24],
        by change g3 (swapIdx 28 29 30) = Q; rw [swapIdx_eq_self (by decide) (by decide), hg3_30],
        by change g3 (swapIdx 28 29 31) = Q'; rw [swapIdx_eq_self (by decide) (by decide), hg3_31],
        by change g3 (swapIdx 28 29 34) = u_r2; rw [swapIdx_eq_self (by decide) (by decide), hg3_34],
        28, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by change g3 (swapIdx 28 29 28) = s₂; rw [swapIdx_left, hgs]⟩
    · exact ⟨g3, L3, hg3_23, hg3_24, hg3_30, hg3_31, hg3_34, 38, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hgs⟩
    · exact ⟨g3 ∘ swapIdx 38 39,
        L3.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 38 39 (by decide)),
        by change g3 (swapIdx 38 39 23) = B; rw [swapIdx_eq_self (by decide) (by decide), hg3_23],
        by change g3 (swapIdx 38 39 24) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg3_24],
        by change g3 (swapIdx 38 39 30) = Q; rw [swapIdx_eq_self (by decide) (by decide), hg3_30],
        by change g3 (swapIdx 38 39 31) = Q'; rw [swapIdx_eq_self (by decide) (by decide), hg3_31],
        by change g3 (swapIdx 38 39 34) = u_r2; rw [swapIdx_eq_self (by decide) (by decide), hg3_34],
        38, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by change g3 (swapIdx 38 39 38) = s₂; rw [swapIdx_left, hgs]⟩
  -- Dispatch `js' = 24` vs `js' ∈ {25, 27, 28, 38}`.
  rcases hjs'_or with rfl | hjs'_ext
  · -- `s₂ = r₂ = g4 24`: refuted directly by `Certs46.ref_46_fork_24`!
    refine H.false_of_chart_extra L4 (by decide) (by decide) ((L4.gt 10 (by decide)).trans hf_10)
      (hg_22 g4 L4) (extra := [(22, 30), (23, 31), (24, 34), (22, 24)]) (by decide) ?_
      Certs46.ref_46_fork_24
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [hg_22 g4 L4, hg4_30]; exact hQk.symm
    · rw [hg4_23, hg4_31]; exact hQ'B.symm
    · rw [hg4_24, hg4_34]; exact aur2r2.symm
    · rw [hg_22 g4 L4, hgs4]; exact aks2
  · -- `js' ∈ {25, 27, 28, 38}`: locate `u_s2 ∈ {g4 34..g4 37}`, swap `36 ↔ 37` so `w ∈ {34, 35, 36}`!
    have hus2_loc : u_s2 = g4 34 ∨ u_s2 = g4 35 ∨ u_s2 = g4 36 ∨ u_s2 = g4 37 := by
      obtain ⟨j, hj, hmj, hjm⟩ := hT.nbr 7 (by decide) m_s2 (hf_7.symm ▸ ac3ms2)
      have hj_ne2 : j ≠ 2 := fun e => by subst e; rw [hf_x] at hjm; rw [← hjm] at xms2; simp at xms2
      have hj1617 : j = 16 ∨ j = 17 := by
        rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hj_ne2
        · interval_cases j <;> simp [par] at h <;> omega
      have hch_us2 : G.dist ch u_s2 = 4 := by
        rcases hj1617 with rfl | rfl
        · exact dist_ch_4_of_adj_l3 16 (by decide) (by decide) u_s2 (hjm.symm ▸ ams2us2)
            (by change u_s2 ≠ f 7; rw [hf_7]; rintro rfl
                have := SimpleGraph.dist_eq_one_iff_adj.mpr ac3; omega)
        · exact dist_ch_4_of_adj_l3 17 (by decide) (by decide) u_s2 (hjm.symm ▸ ams2us2)
            (by change u_s2 ≠ f 7; rw [hf_7]; rintro rfl
                have := SimpleGraph.dist_eq_one_iff_adj.mpr ac3; omega)
      have hus2_ne_k : u_s2 ≠ k := ne_of_apply_ne (G.dist x) (by omega)
      rcases hj1617 with rfl | rfl
      · rcases rim_of_parent g4 L4 16 34 35 cov16 (by decide) (by decide) u_s2 hus2_ne_k
            (hjm.symm ▸ ams2us2) hch_us2 with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · rcases rim_of_parent g4 L4 17 36 37 cov17 (by decide) (by decide) u_s2 hus2_ne_k
            (hjm.symm ▸ ams2us2) hch_us2 with e | e
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr e))
    obtain ⟨g5, L5, hg5_23, hg5_24, hg5_30, hg5_31, hg5_34, hgs5, w, hw_or, hgw5⟩ :
        ∃ g5, TreeLabelling G ch f E0 g5 ∧ g5 23 = B ∧ g5 24 = r₂ ∧ g5 30 = Q ∧ g5 31 = Q' ∧
          g5 34 = u_r2 ∧ g5 js' = s₂ ∧ ∃ w, (w = 34 ∨ w = 35 ∨ w = 36) ∧ g5 w = u_s2 := by
      rcases hus2_loc with e | e | e | e
      · exact ⟨g4, L4, hg4_23, hg4_24, hg4_30, hg4_31, hg4_34, hgs4, 34, Or.inl rfl, e.symm⟩
      · exact ⟨g4, L4, hg4_23, hg4_24, hg4_30, hg4_31, hg4_34, hgs4, 35, Or.inr (Or.inl rfl), e.symm⟩
      · exact ⟨g4, L4, hg4_23, hg4_24, hg4_30, hg4_31, hg4_34, hgs4, 36, Or.inr (Or.inr rfl), e.symm⟩
      · have hjsne : js' ≠ 36 ∧ js' ≠ 37 := by rcases hjs'_ext with rfl | rfl | rfl | rfl <;> decide
        refine ⟨g4 ∘ swapIdx 36 37,
          L4.swap (by decide) (by decide) (by decide) (by decide) (hinv_pair 36 37 (by decide)),
          by change g4 (swapIdx 36 37 23) = B; rw [swapIdx_eq_self (by decide) (by decide), hg4_23],
          by change g4 (swapIdx 36 37 24) = r₂; rw [swapIdx_eq_self (by decide) (by decide), hg4_24],
          by change g4 (swapIdx 36 37 30) = Q; rw [swapIdx_eq_self (by decide) (by decide), hg4_30],
          by change g4 (swapIdx 36 37 31) = Q'; rw [swapIdx_eq_self (by decide) (by decide), hg4_31],
          by change g4 (swapIdx 36 37 34) = u_r2; rw [swapIdx_eq_self (by decide) (by decide), hg4_34],
          by change g4 (swapIdx 36 37 js') = s₂; rw [swapIdx_eq_self hjsne.1 hjsne.2, hgs4],
          36, Or.inr (Or.inr rfl), by change g4 (swapIdx 36 37 36) = u_s2; rw [swapIdx_left, ← e]⟩
    have hfork_mem : (js', w) ∈ Certs46.forkExtSpecs := by
      rcases hjs'_ext with rfl | rfl | rfl | rfl <;> rcases hw_or with rfl | rfl | rfl <;> decide
    refine H.false_of_chart_extra L5 (by decide) (by decide) ((L5.gt 10 (by decide)).trans hf_10)
      (hg_22 g5 L5) (extra := [(22, 30), (23, 31), (24, 34), (22, js'), (js', w)]) ?_ ?_
      (Certs46.refuted_fork_ext js' w hfork_mem)
    · rcases hjs'_ext with rfl | rfl | rfl | rfl <;> rcases hw_or with rfl | rfl | rfl <;> decide
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [hg_22 g5 L5, hg5_30]; exact hQk.symm
      · rw [hg5_23, hg5_31]; exact hQ'B.symm
      · rw [hg5_24, hg5_34]; exact aur2r2.symm
      · rw [hg_22 g5 L5, hgs5]; exact aks2
      · rw [hgs5, hgw5]; exact aus2s2.symm

/-- **No W-root sees neither hub at distance three.** -/
theorem false_of_t0 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) : False := by
  obtain ⟨ch, ach, hch⟩ := exists_cone H.conn hxh
  obtain ⟨ck, ack, hck⟩ := exists_cone H.conn hxk
  by_cases hhk : ch = ck
  · subst hhk; exact H.false_of_same_cone_hubs hxh hxk ach hch hck
  · exact H.false_of_diff_cone_hubs hxh hxk ach ack hch hck hhk

/-- **Order `46` with adjacent degree-four hubs is impossible.** -/
theorem false_of_46 : False := by
  have := H.card; have := H.dh; have := H.dk
  refine false_of_sub_two H.diam H.ne (by omega) (by omega) (by omega) H.cubic H.no8 (by omega)
    fun x hxh hxk => ?_
  by_contra hne
  rw [not_or] at hne
  have := H.diam.2 x h; have := H.diam.2 x k
  rw [SimpleGraph.dist_comm] at hxh hxk
  exact H.false_of_t0 (x := x) (by omega) (by omega)

end Hyp46

/-- **Order `46` with two adjacent degree-four hubs has a `C₄` or a `C₈`.** -/
theorem false_of_46 {h k : V} (hdiam : DiamLE G 4) (hne : h ≠ k) (dh : G.degree h = 4)
    (dk : G.degree k = 4) (hcubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (hadj : G.Adj h k) (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8)
    (hcard : Fintype.card V = 46) : False :=
  (Hyp46.mk hdiam hne dh dk hcubic hadj no4 no8 hcard).false_of_46

end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj
