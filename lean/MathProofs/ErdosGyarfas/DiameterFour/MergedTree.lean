import MathProofs.ErdosGyarfas.DiameterFour.Climb
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubCore
import Mathlib.Tactic.IntervalCases

/-!
# The merged labelled tree of radius three (PR #140, orders 41 and 42)

At a far root `x` of a single-hub graph with no `C₄` and no `C₈`, layers one and two have no
inside edge and unique parents at every order from `41` (`SingleHubHex`). At orders 41 and 42
the surplus `b₃` of layer three may be one: one vertex `D₀` of layer three then has two parents,
and every other vertex of layer three has one. The vertices within distance three of `x` form
the *merged tree* `mtree`:

* `0` is the root `x` and `1, 2, 3` its neighbours; `4, 5` are the children of `1`, `6, 7` those
  of `2` and `8, 9` those of `3`, as in `ChartTree`;
* `10` is the merged vertex `D₀`, a child of both `4` and `6`; `11` is the other child of `4`,
  `12, 13` the children of `5`, `14` the other child of `6`, `15, 16` the children of `7`,
  `17, 18` those of `8` and `19, 20` those of `9`.

`mpar i` is the parent of the label `i` (of `10`, its parent `4`), `msib i` the other ordinary
child of that parent, `manc i` the branch and `mlayer i` the layer. `IsMTree G x f` says that `f`
labels this tree. The labels `0` to `20` are the closed labels of the charts of `SingleHubHex`.

* `exists_mtree`: the labelling exists when `surplus G x 3 = 1`.
* `IsMTree.cover₃`: every vertex of layer three is labelled.
* `IsMTree.rim_ten`, `IsMTree.rim_two`: the rim children of the merged vertex and of an ordinary
  vertex of layer three, when no edge lies inside layer three.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### One vertex with two parents -/

/-- A vertex with exactly one neighbour `p` in a layer: every neighbour of it in that layer is
`p`. -/
theorem eq_of_nbrAt_one {x v p : V} {i : ℕ} (h : nbrAt G x v i = 1) (hp : G.dist x p = i)
    (hpv : G.Adj v p) {w : V} (hw : G.dist x w = i) (hwv : G.Adj v w) : w = p := by
  classical
  unfold nbrAt at h
  rw [card_eq_one] at h
  obtain ⟨u, hu⟩ := h
  have hp' : p ∈ (layer G x i).filter (G.Adj v) := mem_nbrAt.mpr ⟨hp, hpv⟩
  have hw' : w ∈ (layer G x i).filter (G.Adj v) := mem_nbrAt.mpr ⟨hw, hwv⟩
  rw [hu] at hp' hw'
  exact ((mem_singleton.mp hp').trans (mem_singleton.mp hw').symm).symm

/-- A vertex with exactly two neighbours `p ≠ q` in a layer: every neighbour of it in that layer
is `p` or `q`. -/
theorem pair_of_two_nbrAt {x v p q w : V} {i : ℕ} (h : nbrAt G x v i = 2) (hp : G.dist x p = i)
    (hq : G.dist x q = i) (hpq : p ≠ q) (hpv : G.Adj v p) (hqv : G.Adj v q)
    (hw : G.dist x w = i) (hwv : G.Adj v w) : w = p ∨ w = q := by
  classical
  by_contra hne
  rw [not_or] at hne
  have hm : (insert w ({p, q} : Finset V)) ⊆ (layer G x i).filter (G.Adj v) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_nbrAt.mpr ⟨hw, hwv⟩
    · exact mem_nbrAt.mpr ⟨hp, hpv⟩
    · exact mem_nbrAt.mpr ⟨hq, hqv⟩
  have hcard := card_le_card hm
  have hpw : w ∉ ({p, q} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hne.1, hne.2⟩
  rw [card_insert_of_notMem hpw, card_pair hpq] at hcard
  unfold nbrAt at h
  omega

/-- If the surplus of layer `i + 1` is one, some vertex `r` of that layer has exactly two
neighbours in layer `i`, and every other vertex of that layer has exactly one. -/
theorem surplus_one_unique (hc : G.Connected) {x : V} {i j : ℕ} (hj : j = i + 1)
    (hs : surplus G x j = 1) :
    ∃ r, G.dist x r = j ∧ nbrAt G x r i = 2 ∧
      ∀ v, G.dist x v = j → v ≠ r → nbrAt G x v i = 1 := by
  classical
  have hs' : surplus G x (i + 1) = 1 := by rw [← hj]; exact hs
  obtain ⟨r, hr, h2⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := i) (j := i + 1) rfl (by omega)
  unfold surplus at hs'
  rw [Nat.add_sub_cancel, ← add_sum_erase _ _ (mem_layer.mpr hr)] at hs'
  have hge : 1 ≤ nbrAt G x r i - 1 := by omega
  have hzero : ∑ v ∈ (layer G x (i + 1)).erase r, (nbrAt G x v i - 1) = 0 := by omega
  have htwo : nbrAt G x r i = 2 := by omega
  refine ⟨r, hr.trans hj.symm, htwo, fun v hv hvr => ?_⟩
  have hv' : G.dist x v = i + 1 := by rw [hv, hj]
  have hmem : v ∈ (layer G x (i + 1)).erase r := mem_erase.mpr ⟨hvr, mem_layer.mpr hv'⟩
  have hz := single_le_sum (f := fun w => nbrAt G x w i - 1) (fun _ _ => Nat.zero_le _) hmem
  rw [hzero] at hz
  have h1 := one_le_nbrAt hc hv'
  omega

namespace MergedTree

/-- The layer of a label of the merged tree. -/
def mlayer (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i < 4 then 1 else if i < 10 then 2 else 3

/-- The parent of a label; `10` hangs from `4`, and also from `6`. -/
def mpar (i : ℕ) : ℕ :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 9].getD i 0

/-- The other child of the parent of an ordinary label (`12, 13`, `15, 16`, `17, 18`, `19, 20`,
and in layer two `4, 5`, `6, 7`, `8, 9`); every other label is its own sibling. -/
def msib (i : ℕ) : ℕ :=
  [0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11, 13, 12, 14, 16, 15, 18, 17, 20, 19].getD i i

/-- The branch of a label: its ancestor in layer one (`0` for the root). The merged vertex `10`
belongs to the branches `1` and `2`; its branch is `1`. -/
def manc (i : ℕ) : ℕ :=
  if i < 4 then i else if i < 10 then (i - 4) / 2 + 1
  else if i = 10 then 1 else (mpar i - 4) / 2 + 1

/-- The edges of the merged tree: from each label to its parent, and from `6` to `10`. -/
def mtree : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9),
   (4, 10), (6, 10), (4, 11), (5, 12), (5, 13), (6, 14), (7, 15), (7, 16), (8, 17), (8, 18),
   (9, 19), (9, 20)]

theorem mpar_lt : ∀ i < 21, 0 < i → mpar i < 10 := by decide

theorem mpar_pos : ∀ i < 21, 4 ≤ i → 0 < mpar i := by decide

theorem mpar_lt_four : ∀ i < 10, 4 ≤ i → mpar i < 4 := by decide

theorem par_zero : ∀ i < 21, mpar i = 0 → i < 4 := by decide

theorem mem_mtree : ∀ j < 21, 0 < j → (mpar j, j) ∈ mtree := by decide

theorem mem_mtree_six_ten : (6, 10) ∈ mtree := by decide

theorem mtree_pos : ∀ e ∈ mtree, 0 < e.2 := by decide

theorem mtree_spec : ∀ e ∈ mtree, e.1 < e.2 ∧ e.2 < 21 ∧ (e = (6, 10) ∨ e.1 = mpar e.2) := by
  decide

/-- An edge of the tree below the root goes from layer one to layer two, and an edge below
layer two goes to layer three. -/
theorem child_two : ∀ e ∈ mtree, 0 < e.1 → e.1 < 4 → 4 ≤ e.2 ∧ e.2 < 10 := by decide

theorem child_ge_ten : ∀ e ∈ mtree, 4 ≤ e.1 → e.1 < 10 → 10 ≤ e.2 := by decide

theorem lay_lt_four : ∀ i < 4, mlayer i ≤ 1 := by decide

theorem mlayer_le_three : ∀ i < 21, mlayer i ≤ 3 := by decide

theorem mlayer_par : ∀ i < 21, 0 < i → mlayer (mpar i) + 1 = mlayer i := by decide

theorem lay_zero_iff : ∀ i < 21, mlayer i = 0 ↔ i = 0 := by decide

theorem lay_one : ∀ i < 21, 0 < i → i < 4 → mlayer i = 1 := by decide

theorem lay_two : ∀ i < 21, 4 ≤ i → i < 10 → mlayer i = 2 := by decide

theorem lay_two_iff : ∀ i < 21, mlayer i = 2 ↔ 4 ≤ i ∧ i < 10 := by decide

theorem lay_three : ∀ i < 21, 10 ≤ i → mlayer i = 3 := by decide

theorem lay_three_iff : ∀ i < 21, mlayer i = 3 ↔ 10 ≤ i := by decide

theorem anc_lt : ∀ i < 21, manc i < 4 := by decide

theorem anc_lay_one : ∀ i < 21, 10 ≤ i → mlayer (manc i) = 1 := by decide

theorem par_anc : ∀ i < 21, 11 ≤ i → mpar (mpar i) = manc i := by decide

theorem par_eq_sib_two :
    ∀ i < 10, ∀ j < 10, 4 ≤ i ∧ 4 ≤ j ∧ mpar i = mpar j → i = j ∨ j = msib i := by decide

theorem par_eq_sib_three :
    ∀ i < 21, ∀ j < 21, 11 ≤ i ∧ 11 ≤ j ∧ mpar i = mpar j → i = j ∨ j = msib i := by decide

/-- The eleven labels of layer three, in chart order. -/
def parents : List ℕ := List.range' 10 11

theorem mem_parents_iff {l : ℕ} : l ∈ parents ↔ 10 ≤ l ∧ l < 21 := by
  rw [parents, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hl'⟩
    exact ⟨l - 10, by omega, by omega⟩

/-- `f` labels the merged tree of radius three at `x`. -/
structure IsMTree (G : SimpleGraph V) (x : V) (f : ℕ → V) : Prop where
  root : f 0 = x
  adj : ∀ i, 0 < i → i < 21 → G.Adj (f (mpar i)) (f i)
  adj₂ : G.Adj (f 6) (f 10)
  dist : ∀ i < 21, G.dist x (f i) = mlayer i
  nbr : ∀ i < 10, ∀ w, G.Adj (f i) w → ∃ j < 21, ((i, j) ∈ mtree ∨ (j, i) ∈ mtree) ∧ w = f j
  inj : ∀ i < 21, ∀ j < 21, f i = f j → i = j
  up : ∀ i, 11 ≤ i → i < 21 → ∀ w, G.Adj (f i) w → G.dist x w = 2 → w = f (mpar i)
  two : ∀ w, G.Adj (f 10) w → G.dist x w = 2 → w = f 4 ∨ w = f 6

/-! ### Existence -/

/-- **Existence.** At a cubic root `x` with no edge inside layers one and two, unique parents in
layer two and surplus one in layer three, the merged tree has a labelling: the vertex of layer
three with two parents is labelled `10`, below `4` in one branch and below `6` in the other. The
two branches have different roots, since a common root would close a `C₄`. -/
theorem exists_mtree (hc : G.Connected) {x : V}
    (cub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (b2 : surplus G x 2 = 0)
    (no4 : ¬HasCycleOfLength G 4) (b3 : surplus G x 3 = 1) :
    ∃ f, IsMTree G x f := by
  classical
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have hxc : G.degree x = 3 := cub (by simp)
  -- the vertex of layer three with two parents
  obtain ⟨D0, hD3, htwo, others⟩ := surplus_one_unique hc (i := 2) (j := 3) rfl b3
  obtain ⟨p, p', hpp', dp, dp', hDp, hDp'⟩ := exists_two_nbrAt htwo.ge
  obtain ⟨q, hqp, hq⟩ := exists_parent hc x (v := p) (by omega)
  obtain ⟨q', hq'p', hq'⟩ := exists_parent hc x (v := p') (by omega)
  have hq1 : G.dist x q = 1 := by omega
  have hq1' : G.dist x q' = 1 := by omega
  have hxq : G.Adj x q := SimpleGraph.dist_eq_one_iff_adj.mp hq1
  have hxq' : G.Adj x q' := SimpleGraph.dist_eq_one_iff_adj.mp hq1'
  have hqq' : q ≠ q' := by
    intro e
    rw [← e] at hq'p'
    exact no4 (hasCycleOfLength_four hqp hDp.symm hDp' hq'p'.symm
      (ne_of_apply_ne (G.dist x) (by omega)) hpp')
  -- layer two
  obtain ⟨a₂, hqa₂, ha₂q, ha₂p, clq⟩ := exists_third_nbr (cub (by omega)) hxq.symm hqp
    (ne_of_apply_ne (G.dist x) (by omega))
  obtain ⟨b₂, hq'b₂, hb₂x, hb₂p', clq'⟩ := exists_third_nbr (cub (by omega)) hxq'.symm hq'p'
    (ne_of_apply_ne (G.dist x) (by omega))
  obtain ⟨c, hxc', hcq, hcq', clx⟩ := exists_third_nbr hxc hxq hxq' hqq'
  have hc1 : G.dist x c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxc'
  obtain ⟨c₁, c₂, hc₁₂, hc₁x, hc₂x, hxcc₁, hxcc₂, clc⟩ := exists_other_nbrs (cub (by omega))
    hxc'.symm
  have da₂ : G.dist x a₂ = 2 := dist_two_of_adj hc h1 hq1 hqa₂ ha₂q
  have db₂ : G.dist x b₂ = 2 := dist_two_of_adj hc h1 hq1' hq'b₂ hb₂x
  have dc₁ : G.dist x c₁ = 2 := dist_two_of_adj hc h1 hc1 hxcc₁ hc₁x
  have dc₂ : G.dist x c₂ = 2 := dist_two_of_adj hc h1 hc1 hxcc₂ hc₂x
  -- layer three
  obtain ⟨d₁, hpd₁, hd₁q, hd₁D, clp⟩ := exists_third_nbr (cub (by omega)) hqp.symm hDp.symm
    (ne_of_apply_ne (G.dist x) (by omega))
  obtain ⟨e₁, hp'e₁, he₁q, he₁D, clp'⟩ := exists_third_nbr (cub (by omega)) hq'p'.symm hDp'.symm
    (ne_of_apply_ne (G.dist x) (by omega))
  obtain ⟨d₂, d₃, hd₂₃, hd₂q, hd₃q, ha₂d₂, ha₂d₃, cla₂⟩ := exists_other_nbrs (cub (by omega))
    hqa₂.symm
  obtain ⟨e₂, e₃, he₂₃, he₂q', he₃q', hb₂e₂, hb₂e₃, clb₂⟩ := exists_other_nbrs (cub (by omega))
    hq'b₂.symm
  obtain ⟨g₁, g₂, hg₁₂, hg₁x, hg₂x, hc₁g₁, hc₁g₂, clc₁⟩ := exists_other_nbrs (cub (by omega))
    hxcc₁.symm
  obtain ⟨g₃, g₄, hg₃₄, hg₃x, hg₄x, hc₂g₃, hc₂g₄, clc₂⟩ := exists_other_nbrs (cub (by omega))
    hxcc₂.symm
  have dd₁ : G.dist x d₁ = 3 := dist_three_of_adj hc h2 b2 hq1 dp hqp hpd₁ hd₁q
  have de₁ : G.dist x e₁ = 3 := dist_three_of_adj hc h2 b2 hq1' dp' hq'p' hp'e₁ he₁q
  have dd₂ : G.dist x d₂ = 3 := dist_three_of_adj hc h2 b2 hq1 da₂ hqa₂ ha₂d₂ hd₂q
  have dd₃ : G.dist x d₃ = 3 := dist_three_of_adj hc h2 b2 hq1 da₂ hqa₂ ha₂d₃ hd₃q
  have de₂ : G.dist x e₂ = 3 := dist_three_of_adj hc h2 b2 hq1' db₂ hq'b₂ hb₂e₂ he₂q'
  have de₃ : G.dist x e₃ = 3 := dist_three_of_adj hc h2 b2 hq1' db₂ hq'b₂ hb₂e₃ he₃q'
  have dg₁ : G.dist x g₁ = 3 := dist_three_of_adj hc h2 b2 hc1 dc₁ hxcc₁ hc₁g₁ hg₁x
  have dg₂ : G.dist x g₂ = 3 := dist_three_of_adj hc h2 b2 hc1 dc₁ hxcc₁ hc₁g₂ hg₂x
  have dg₃ : G.dist x g₃ = 3 := dist_three_of_adj hc h2 b2 hc1 dc₂ hxcc₂ hc₂g₃ hg₃x
  have dg₄ : G.dist x g₄ = 3 := dist_three_of_adj hc h2 b2 hc1 dc₂ hxcc₂ hc₂g₄ hg₄x
  let f : ℕ → V := fun i =>
    [x, q, q', c, p, a₂, p', b₂, c₁, c₂, D0, d₁, d₂, d₃, e₁, e₂, e₃, g₁, g₂, g₃, g₄].getD i x
  have hdist : ∀ i < 21, G.dist x (f i) = mlayer i := by
    intro i hi
    interval_cases i
    exacts [dx, hq1, hq1', hc1, dp, da₂, dp', db₂, dc₁, dc₂, hD3, dd₁, dd₂, dd₃, de₁, de₂, de₃,
      dg₁, dg₂, dg₃, dg₄]
  have hadj : ∀ i, 0 < i → i < 21 → G.Adj (f (mpar i)) (f i) := by
    intro i h0 hi
    interval_cases i
    exacts [hxq, hxq', hxc', hqp, hqa₂, hq'p', hq'b₂, hxcc₁, hxcc₂, hDp.symm, hpd₁, ha₂d₂,
      ha₂d₃, hp'e₁, hb₂e₂, hb₂e₃, hc₁g₁, hc₁g₂, hc₂g₃, hc₂g₄]
  have hadj₂ : G.Adj (f 6) (f 10) := hDp'.symm
  have hnbr : ∀ i < 10, ∀ w, G.Adj (f i) w →
      ∃ j < 21, ((i, j) ∈ mtree ∨ (j, i) ∈ mtree) ∧ w = f j := by
    intro i hi w hw
    interval_cases i
    · rcases clx w hw with rfl | rfl | rfl
      exacts [⟨1, by decide, Or.inl (by decide), rfl⟩, ⟨2, by decide, Or.inl (by decide), rfl⟩,
        ⟨3, by decide, Or.inl (by decide), rfl⟩]
    · rcases clq w hw with rfl | rfl | rfl
      exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨4, by decide, Or.inl (by decide), rfl⟩,
        ⟨5, by decide, Or.inl (by decide), rfl⟩]
    · rcases clq' w hw with rfl | rfl | rfl
      exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨6, by decide, Or.inl (by decide), rfl⟩,
        ⟨7, by decide, Or.inl (by decide), rfl⟩]
    · rcases clc w hw with rfl | rfl | rfl
      exacts [⟨0, by decide, Or.inr (by decide), rfl⟩, ⟨8, by decide, Or.inl (by decide), rfl⟩,
        ⟨9, by decide, Or.inl (by decide), rfl⟩]
    · rcases clp w hw with rfl | rfl | rfl
      exacts [⟨1, by decide, Or.inr (by decide), rfl⟩, ⟨10, by decide, Or.inl (by decide), rfl⟩,
        ⟨11, by decide, Or.inl (by decide), rfl⟩]
    · rcases cla₂ w hw with rfl | rfl | rfl
      exacts [⟨1, by decide, Or.inr (by decide), rfl⟩, ⟨12, by decide, Or.inl (by decide), rfl⟩,
        ⟨13, by decide, Or.inl (by decide), rfl⟩]
    · rcases clp' w hw with rfl | rfl | rfl
      exacts [⟨2, by decide, Or.inr (by decide), rfl⟩, ⟨10, by decide, Or.inl (by decide), rfl⟩,
        ⟨14, by decide, Or.inl (by decide), rfl⟩]
    · rcases clb₂ w hw with rfl | rfl | rfl
      exacts [⟨2, by decide, Or.inr (by decide), rfl⟩, ⟨15, by decide, Or.inl (by decide), rfl⟩,
        ⟨16, by decide, Or.inl (by decide), rfl⟩]
    · rcases clc₁ w hw with rfl | rfl | rfl
      exacts [⟨3, by decide, Or.inr (by decide), rfl⟩, ⟨17, by decide, Or.inl (by decide), rfl⟩,
        ⟨18, by decide, Or.inl (by decide), rfl⟩]
    · rcases clc₂ w hw with rfl | rfl | rfl
      exacts [⟨3, by decide, Or.inr (by decide), rfl⟩, ⟨19, by decide, Or.inl (by decide), rfl⟩,
        ⟨20, by decide, Or.inl (by decide), rfl⟩]
  -- the merged vertex has exactly two neighbours in layer two, and differs from every
  -- ordinary label
  have hkey : ∀ w : V, G.dist x w = 2 → G.Adj w D0 → w = p ∨ w = p' :=
    fun w pw hw => pair_of_two_nbrAt htwo dp dp' hpp' hDp hDp' pw hw.symm
  have ha₂p' : a₂ ≠ p' := fun e =>
    hqq' (eq_of_surplus_eq_zero rfl b2 da₂ hq1 hq1' hqa₂ (by rw [e]; exact hq'p'))
  have hb₂p : b₂ ≠ p := fun e =>
    hqq' (eq_of_surplus_eq_zero rfl b2 db₂ hq1' hq1 hq'b₂ (by rw [e]; exact hqp)).symm
  have hc₁p : c₁ ≠ p := fun e =>
    hcq (eq_of_surplus_eq_zero rfl b2 dc₁ hc1 hq1 hxcc₁ (by rw [e]; exact hqp))
  have hc₁p' : c₁ ≠ p' := fun e =>
    hcq' (eq_of_surplus_eq_zero rfl b2 dc₁ hc1 hq1' hxcc₁ (by rw [e]; exact hq'p'))
  have hc₂p : c₂ ≠ p := fun e =>
    hcq (eq_of_surplus_eq_zero rfl b2 dc₂ hc1 hq1 hxcc₂ (by rw [e]; exact hqp))
  have hc₂p' : c₂ ≠ p' := fun e =>
    hcq' (eq_of_surplus_eq_zero rfl b2 dc₂ hc1 hq1' hxcc₂ (by rw [e]; exact hq'p'))
  have hDne : ∀ l, 11 ≤ l → l < 21 → f l ≠ D0 := by
    intro l hl hl'
    interval_cases l
    · exact hd₁D
    · exact fun e => (hkey a₂ da₂ (by rw [← e]; exact ha₂d₂)).elim ha₂p ha₂p'
    · exact fun e => (hkey a₂ da₂ (by rw [← e]; exact ha₂d₃)).elim ha₂p ha₂p'
    · exact he₁D
    · exact fun e => (hkey b₂ db₂ (by rw [← e]; exact hb₂e₂)).elim hb₂p hb₂p'
    · exact fun e => (hkey b₂ db₂ (by rw [← e]; exact hb₂e₃)).elim hb₂p hb₂p'
    · exact fun e => (hkey c₁ dc₁ (by rw [← e]; exact hc₁g₁)).elim hc₁p hc₁p'
    · exact fun e => (hkey c₁ dc₁ (by rw [← e]; exact hc₁g₂)).elim hc₁p hc₁p'
    · exact fun e => (hkey c₂ dc₂ (by rw [← e]; exact hc₂g₃)).elim hc₂p hc₂p'
    · exact fun e => (hkey c₂ dc₂ (by rw [← e]; exact hc₂g₄)).elim hc₂p hc₂p'
  have dt2 : ∀ k < 10, 4 ≤ k → G.dist x (f k) = 2 := fun k hk hk4 =>
    (hdist k (by omega)).trans (lay_two k (by omega) hk4 hk)
  have dt3 : ∀ k < 21, 10 ≤ k → G.dist x (f k) = 3 := fun k hk hk10 =>
    (hdist k hk).trans (lay_three k hk hk10)
  have dp1 : ∀ k < 10, 4 ≤ k → G.dist x (f (mpar k)) = 1 := by
    intro k hk hk4
    have hm : mpar k < 10 := mpar_lt k (by omega) (by omega)
    have h1 := hdist (mpar k) (by omega)
    have h2 := mlayer_par k (by omega) (by omega)
    have h3 := lay_two k (by omega) hk4 hk
    omega
  have dp2 : ∀ k < 21, 11 ≤ k → G.dist x (f (mpar k)) = 2 := by
    intro k hk hk11
    have hm : mpar k < 10 := mpar_lt k hk (by omega)
    have h1 := hdist (mpar k) (by omega)
    have h2 := mlayer_par k hk (by omega)
    have h3 := lay_three k hk (by omega)
    omega
  -- unique parents
  have hord : ∀ i, 11 ≤ i → i < 21 → ∀ w, G.Adj (f i) w → G.dist x w = 2 → w = f (mpar i) := by
    intro i hi hi' w hw hw2
    have ho := others (f i) (dt3 i hi' (by omega)) (hDne i hi hi')
    exact eq_of_nbrAt_one ho (dp2 i hi' hi) (hadj i (by omega) hi').symm hw2 hw
  have htwo' : ∀ w, G.Adj (f 10) w → G.dist x w = 2 → w = f 4 ∨ w = f 6 :=
    fun w hw hw2 => hkey w hw2 hw.symm
  -- injectivity, layer by layer
  have hlay : ∀ i < 21, ∀ j < 21, f i = f j → mlayer i = mlayer j :=
    fun i hi j hj e => by rw [← hdist i hi, ← hdist j hj, e]
  have hone : ∀ i < 4, ∀ j < 4, f i = f j → i = j := by
    intro i hi j hj e
    have hl := hlay i (by omega) j (by omega) e
    interval_cases i <;> interval_cases j
    all_goals first
      | rfl
      | exact absurd hl (by decide)
      | exact absurd e hqq'
      | exact absurd e hqq'.symm
      | exact absurd e hcq
      | exact absurd e hcq.symm
      | exact absurd e hcq'
      | exact absurd e hcq'.symm
  have hup2 : ∀ i < 10, ∀ j < 10, 4 ≤ i → f i = f j → f (mpar i) = f (mpar j) := by
    intro i hi j hj hi4 e
    have hl : mlayer j = 2 := by
      rw [← hlay i (by omega) j (by omega) e]; exact lay_two i (by omega) hi4 hi
    have hj4 : 4 ≤ j ∧ j < 10 := (lay_two_iff j (by omega)).mp hl
    exact eq_of_surplus_eq_zero rfl b2 (dt2 i hi hi4) (dp1 i hi hi4) (dp1 j hj hj4.1)
      (hadj i (by omega) (by omega)) (by rw [e]; exact hadj j (by omega) (by omega))
  have hsib2 : ∀ i < 10, 4 ≤ i → f i ≠ f (msib i) := by
    intro i hi hi4
    interval_cases i
    exacts [ha₂p.symm, ha₂p, hb₂p'.symm, hb₂p', hc₁₂, hc₁₂.symm]
  have hinj2 : ∀ i < 10, ∀ j < 10, f i = f j → i = j := by
    intro i hi j hj e
    by_cases hi4 : 4 ≤ i
    · have hl : mlayer j = 2 := by
        rw [← hlay i (by omega) j (by omega) e]; exact lay_two i (by omega) hi4 hi
      have hj4 := (lay_two_iff j (by omega)).mp hl
      have hmp := hone (mpar i) (mpar_lt_four i hi hi4) (mpar j) (mpar_lt_four j hj hj4.1)
        (hup2 i hi j hj hi4 e)
      rcases par_eq_sib_two i hi j hj ⟨hi4, hj4.1, hmp⟩ with h | h
      · exact h
      · exact absurd (h ▸ e) (hsib2 i hi hi4)
    · have hl : mlayer j = mlayer i := (hlay i (by omega) j (by omega) e).symm
      have hj4 : ¬ 4 ≤ j := by
        intro hj1
        exact hi4 ((lay_two_iff i (by omega)).mp
          (by rw [← hl]; exact lay_two j (by omega) hj1 hj)).1
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : mlayer j = mlayer 0 := (hlay 0 (by decide) j (by omega) e).symm
        have hz : mlayer 0 = 0 := rfl
        exact ((lay_zero_iff j (by omega)).mp (h0.trans hz)).symm
      · exact hone i (by omega) j (by omega) e
  have hsib3 : ∀ i < 21, 12 ≤ i → i ≠ 14 → f i ≠ f (msib i) := by
    intro i hi h12 hi14
    interval_cases i
    exacts [hd₂₃, hd₂₃.symm, absurd rfl hi14, he₂₃, he₂₃.symm, hg₁₂, hg₁₂.symm, hg₃₄, hg₃₄.symm]
  have hinj3 : ∀ i < 21, ∀ j < 21, f i = f j → i = j := by
    intro i hi j hj e
    by_cases hi10 : 10 ≤ i
    · have hj10 : 10 ≤ j :=
        (lay_three_iff j hj).mp (by rw [← hlay i hi j hj e]; exact lay_three i hi hi10)
      by_cases hi10' : i = 10
      · subst hi10'
        by_cases hj10' : j = 10
        · exact hj10'.symm
        · exact absurd e (hDne j (by omega) hj).symm
      · by_cases hj10' : j = 10
        · subst hj10'
          exact absurd e.symm (hDne i (by omega) hi).symm
        · have hp : f (mpar j) = f (mpar i) :=
            hord i (by omega) hi (f (mpar j)) (by rw [e]; exact (hadj j (by omega) hj).symm)
              (dp2 j hj (by omega))
          have hmp := hinj2 (mpar i) (mpar_lt i hi (by omega)) (mpar j) (mpar_lt j hj (by omega)) hp.symm
          rcases par_eq_sib_three i hi j hj ⟨by omega, by omega, hmp⟩ with h | h
          · exact h
          · by_cases h14 : i = 14
            · have hm : msib i = i := by rw [h14]; rfl
              exact (hm ▸ h).symm
            · by_cases h11 : i = 11
              · have hm : msib i = i := by rw [h11]; rfl
                exact (hm ▸ h).symm
              · exact absurd (h ▸ e) (hsib3 i hi (by omega) h14)
    · have hj10 : ¬ 10 ≤ j := by
        intro hj1
        exact hi10 ((lay_three_iff i hi).mp
          (by rw [← hlay j hj i hi e.symm]; exact lay_three j hj hj1))
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : mlayer j = mlayer 0 := (hlay 0 (by decide) j (by omega) e).symm
        have hz : mlayer 0 = 0 := rfl
        exact ((lay_zero_iff j (by omega)).mp (h0.trans hz)).symm
      · exact hinj2 i (by omega) j (by omega) e
  exact ⟨f, rfl, hadj, hadj₂, hdist, hnbr, hinj3, hord, htwo'⟩

/-! ### Covers and rim children -/

namespace IsMTree

variable {x : V} {f : ℕ → V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem ne (hM : IsMTree G x f) {i j : ℕ} (hi : i < 21) (hj : j < 21) (h : i ≠ j) : f i ≠ f j :=
  fun e => h (hM.inj i hi j hj e)

omit [Fintype V] [DecidableRel G.Adj] in
theorem dist_three (hM : IsMTree G x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 21) :
    G.dist x (f l) = 3 := (hM.dist l hl').trans (lay_three l hl' hl)

omit [Fintype V] [DecidableRel G.Adj] in
theorem dist_par (hM : IsMTree G x f) {l : ℕ} (hl : 11 ≤ l) (hl' : l < 21) :
    G.dist x (f (mpar l)) = 2 := by
  have hm : mpar l < 10 := mpar_lt l (by omega) (by omega)
  have h1 := hM.dist (mpar l) (by omega)
  have h2 := mlayer_par l hl' (by omega)
  have h3 := lay_three l hl' (by omega)
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem dist_anc (hM : IsMTree G x f) {l : ℕ} (hl : 11 ≤ l) (hl' : l < 21) :
    G.dist x (f (manc l)) = 1 := by
  have ha : manc l < 4 := anc_lt l hl'
  have h1 : G.dist x (f (manc l)) = mlayer (manc l) := hM.dist _ (by omega)
  have h2 : mlayer (manc l) = 1 := anc_lay_one l hl' (by omega)
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem adj_par (hM : IsMTree G x f) {l : ℕ} (hl : 0 < l) (hl' : l < 21) :
    G.Adj (f (mpar l)) (f l) := hM.adj l hl hl'

omit [Fintype V] [DecidableRel G.Adj] in
theorem adj_anc (hM : IsMTree G x f) {l : ℕ} (hl : 11 ≤ l) (hl' : l < 21) :
    G.Adj (f (manc l)) (f (mpar l)) := by
  have hm : mpar l < 10 := mpar_lt l (by omega) (by omega)
  have h := hM.adj (mpar l) (mpar_pos l hl' (by omega)) (by omega)
  rw [par_anc l hl' hl] at h
  exact h

omit [Fintype V] [DecidableRel G.Adj] in
/-- Every vertex of layer one is labelled. -/
theorem cover₁ (hM : IsMTree G x f) {v : V} (hv : G.Adj x v) : ∃ i, 0 < i ∧ i < 4 ∧ f i = v := by
  rw [← hM.root] at hv
  obtain ⟨j, hj, hp, hw⟩ := hM.nbr 0 (by decide) v hv
  rcases hp with hp | hp
  · obtain ⟨h0j, -, h'⟩ := mtree_spec (0, j) hp
    rcases h' with h | h
    · exact absurd (congrArg Prod.fst h) (by decide : (0 : ℕ) ≠ 6)
    · have hz : mpar j = 0 := h.symm
      exact ⟨j, h0j, par_zero j hj hz, hw.symm⟩
  · have hn : j < 0 := (mtree_spec (j, 0) hp).1
    omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Every vertex of layer two is labelled. -/
theorem cover₂ (hM : IsMTree G x f) (hc : G.Connected) {v : V} (hv : G.dist x v = 2) :
    ∃ i, 4 ≤ i ∧ i < 10 ∧ f i = v := by
  obtain ⟨u, huv, hu⟩ := exists_parent hc x (by omega : 0 < G.dist x v)
  obtain ⟨i, hi0, hi, rfl⟩ :=
    hM.cover₁ (SimpleGraph.dist_eq_one_iff_adj.mp (by omega : G.dist x u = 1))
  obtain ⟨j, hj, hp, hw⟩ := hM.nbr i (by omega) v huv
  rcases hp with hp | hp
  · obtain ⟨-, -, h'⟩ := mtree_spec (i, j) hp
    rcases h' with h | h
    · have h6 : i = 6 := congrArg Prod.fst h
      omega
    · obtain ⟨h4, h9⟩ := child_two (i, j) hp hi0 hi
      exact ⟨j, h4, h9, hw.symm⟩
  · have hd : G.dist x v = mlayer j := by rw [hw]; exact hM.dist j (by omega)
    have hi1 : mlayer i = 1 := lay_one i (by omega) hi0 (by omega)
    have hj1 : mlayer j ≤ 1 := lay_lt_four j ((mtree_spec (j, i) hp).1.trans hi)
    omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Every vertex of layer three is labelled. -/
theorem cover₃ (hM : IsMTree G x f) (hc : G.Connected) {v : V} (hv : G.dist x v = 3) :
    ∃ l, 10 ≤ l ∧ l < 21 ∧ f l = v := by
  obtain ⟨u, huv, hu⟩ := exists_parent hc x (by omega : 0 < G.dist x v)
  obtain ⟨i, hi4, hi, rfl⟩ := hM.cover₂ hc (by omega : G.dist x u = 2)
  obtain ⟨l, hl, hp, hw⟩ := hM.nbr i (by omega) v huv
  rcases hp with hp | hp
  · exact ⟨l, child_ge_ten (i, l) hp hi4 hi, hl, hw.symm⟩
  · obtain ⟨-, hl21, h'⟩ := mtree_spec (l, i) hp
    have hm : l = mpar i := by
      rcases h' with h | h
      · have : i = 10 := congrArg Prod.snd h
        omega
      · exact h
    subst hm
    have h1 : G.dist x v = mlayer (mpar i) := by rw [hw]; exact hM.dist _ (by omega)
    have h2 := mlayer_par i (by omega) (by omega)
    have h3 := lay_two i (by omega) hi4 hi
    omega

/-- The labelled vertices are cubic: none is the hub, which is at distance four from the
root. -/
theorem cubic (hM : IsMTree G x f) (C : SingleHubCore.Core G h) (hx : G.dist h x = 4) {l : ℕ}
    (hl : l < 21) : G.degree (f l) = 3 :=
  C.cubic (f l) (C.ne_of_far hx (by rw [hM.dist l hl]; exact mlayer_le_three l hl))

/-- **Rim, the merged vertex.** With no edge inside layer three, the merged vertex has exactly
one other neighbour, in layer four. -/
theorem rim_ten (hM : IsMTree G x f) (hc : G.Connected) (hd : G.degree (f 10) = 3)
    (h3 : horiz G x 3 = 0) :
    ∃ r, G.Adj (f 10) r ∧ G.dist x r = 4 ∧
      ∀ w, G.Adj (f 10) w → w = f 4 ∨ w = f 6 ∨ w = r := by
  have a4 : G.Adj (f 4) (f 10) := hM.adj 10 (by decide) (by decide)
  have a6 : G.Adj (f 6) (f 10) := hM.adj₂
  obtain ⟨r, ar, hr4, hr6, cl⟩ :=
    exists_third_nbr hd a4.symm a6.symm (hM.ne (by decide) (by decide) (by decide))
  have d10 : G.dist x (f 10) = 3 := hM.dist_three (by decide) (by decide)
  have dr : G.dist x r = 4 := by
    have e1 := dist_adj_le hc x ar
    have e0 := dist_adj_le hc x ar.symm
    have e2 : G.dist x r ≠ 2 := fun e2 => (hM.two r ar e2).elim hr4 hr6
    have e3 : G.dist x r ≠ 3 := fun e3 => not_adj_of_horiz_eq_zero h3 d10 e3 ar
    omega
  exact ⟨r, ar, dr, cl⟩

/-- **Rim, an ordinary vertex.** With no edge inside layer three, an ordinary vertex of layer
three has exactly two other neighbours, both in layer four. -/
theorem rim_two (hM : IsMTree G x f) (hc : G.Connected) {l : ℕ} (hl : 11 ≤ l) (hl' : l < 21)
    (hd : G.degree (f l) = 3) (h3 : horiz G x 3 = 0) :
    ∃ r r', G.Adj (f l) r ∧ G.Adj (f l) r' ∧ G.dist x r = 4 ∧ G.dist x r' = 4 ∧
      ∀ w, G.Adj (f l) w → w = f (mpar l) ∨ w = r ∨ w = r' := by
  have a := hM.adj_par (by omega) hl'
  obtain ⟨r, r', -, hr, hr', ar, ar', cl⟩ := exists_other_nbrs hd a.symm
  have dl : G.dist x (f l) = 3 := hM.dist_three (by omega) hl'
  have four : ∀ {w}, G.Adj (f l) w → w ≠ f (mpar l) → G.dist x w = 4 := by
    intro w hw hne
    have e1 := dist_adj_le hc x hw
    have e0 := dist_adj_le hc x hw.symm
    have e2 : G.dist x w ≠ 2 := fun e2 => hne (hM.up l hl hl' w hw e2)
    have e3 : G.dist x w ≠ 3 := fun e3 => not_adj_of_horiz_eq_zero h3 dl e3 hw
    omega
  exact ⟨r, r', ar, ar', four ar hr, four ar' hr', cl⟩

end IsMTree

end MergedTree

end MathProofs.ErdosGyarfas.DiameterFour
