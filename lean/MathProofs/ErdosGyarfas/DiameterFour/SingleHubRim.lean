import MathProofs.ErdosGyarfas.DiameterFour.SingleHub43.Folds
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex42

/-!
# Rim folds at a far root, at any order from 41

A *fold* at a far root `x` is a vertex of layer four with two parents in layer three. The order-43
proof shows that three folds are impossible (`SingleHub43.false_of_three_folds`), from hypotheses
that fix the order at `43` or more. This file derives the same facts from `SingleHubCore.Core` and
the data of the far roots themselves, so that they apply at orders `41` and `42`:

* `FarTight G h`: every far root has no edge inside layers one and two, unique parents in layer
  two and unique parents in layer three. This holds at orders `43` to `46`
  (`SingleHubFar.Hyp.far_tight`) and, at orders `41` and `42`, as soon as no far root lies on a
  `C₆` (`farTight_of_no_far_c6`, by `SingleHubHex42.surplus_of_c6`);
* `fold_labels_of_tight`, `fold_parents_of_tight`, `false_of_three_folds_of_tight`: the parents
  of a fold lie in one branch below different vertices of layer two, two folds of one root share
  a parent, and three folds are impossible;
* `surplus_four_le_two`, `two_le_horiz_of_42`: at order `42`, every far root has at most two
  folds and an edge inside its layer three.

The written proofs of `SingleHubFar`, `SingleHubTree`, `SingleHub44` and `SingleHub43` are
reproduced with the hypotheses they actually use. The three-folds argument needs every far
root on no `C₆`, which is known only at order `42`; it is taken as an explicit hypothesis.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubRim

open SimpleGraph Finset RootedTree SingleHubFar SingleHub44

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every far root is tight: no edge inside layers one and two, unique parents in layers two and
three. -/
def FarTight (G : SimpleGraph V) [DecidableRel G.Adj] (h : V) : Prop :=
  ∀ {y : V}, G.dist h y = 4 →
    horiz G y 1 = 0 ∧ horiz G y 2 = 0 ∧ surplus G y 2 = 0 ∧ surplus G y 3 = 0

variable {h : V}

/-- A far vertex has at most one neighbour at distance three from the hub. -/
theorem far_parent_unique_of_tight (C : SingleHubCore.Core G h) (tight : FarTight G h) {x p q : V}
    (hx : G.dist h x = 4) (hxp : G.Adj x p) (hxq : G.Adj x q) (hp : G.dist h p = 3)
    (hq : G.dist h q = 3) : p = q := by
  obtain ⟨h1, h2, b2, b3⟩ := tight hx
  by_contra hpq
  obtain ⟨p₁, hp₁, ep₁⟩ := exists_parent C.conn h (v := p) (by omega)
  obtain ⟨q₁, hq₁, eq₁⟩ := exists_parent C.conn h (v := q) (by omega)
  obtain ⟨p₂, hp₂, ep₂⟩ := exists_parent C.conn h (v := p₁) (by omega)
  obtain ⟨q₂, hq₂, eq₂⟩ := exists_parent C.conn h (v := q₁) (by omega)
  have hhp₂ : G.Adj h p₂ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hhq₂ : G.Adj h q₂ := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  by_cases e₁ : p₁ = q₁
  · exact C.no4 (hasCycleOfLength_four hxp hp₁.symm (by rw [e₁]; exact hq₁) hxq.symm
      (ne_of_apply_ne (G.dist h) (by omega)) hpq)
  by_cases e₂ : p₂ = q₂
  · exact no_hexagon C.conn h1 h2 b2 b3 hxp hp₁.symm hp₂.symm (by rw [e₂]; exact hq₂) hq₁
      hxq.symm (by nodup_by neq_at (G.dist h))
  · exact C.no8 (hasCycleOfLength_eight hxp hp₁.symm hp₂.symm hhp₂.symm hhq₂ hq₂ hq₁ hxq.symm
      (by nodup_by neq_at (G.dist h)))

/-- A far vertex has two far neighbours. -/
theorem exists_far_nbrs_of_tight (C : SingleHubCore.Core G h) (tight : FarTight G h) {x : V}
    (hx : G.dist h x = 4) :
    ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ G.dist h y = 4 ∧ G.dist h z = 4 := by
  have xh : x ≠ h := by rintro rfl; simp at hx
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, -⟩ := exists_three_nbrs (C.cubic x xh)
  have d : ∀ {w}, G.Adj x w → G.dist h w = 3 ∨ G.dist h w = 4 := fun {w} hw => by
    have e := dist_adj_le C.conn h hw
    have := C.diam.2 h w
    omega
  have un : ∀ {w w'}, G.Adj x w → G.Adj x w' → G.dist h w = 3 → G.dist h w' = 3 → w = w' :=
    fun hw hw' e e' => far_parent_unique_of_tight C tight hx hw hw' e e'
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

/-- **The tree of a tight far root.** The vertices within distance three of a tight far root
form the labelled tree, with the far neighbours of the root at `1, 2`. -/
theorem exists_farTree_of_tight (C : SingleHubCore.Core G h) (tight : FarTight G h) {x : V}
    (hx : G.dist h x = 4) : ∃ f, FarTree G h x f := by
  obtain ⟨h1, h2, b2, b3⟩ := tight hx
  obtain ⟨y, z, hyz, hxy, hxz, hy, hz⟩ := exists_far_nbrs_of_tight C tight hx
  have xh : x ≠ h := by rintro rfl; simp at hx
  obtain ⟨c, hxc, hcy, hcz, clx⟩ := exists_third_nbr (C.cubic x xh) hxy hxz hyz
  obtain ⟨p, hpx, hp⟩ := exists_parent C.conn h (v := x) (by omega)
  have hc : G.dist h c = 3 := by rcases clx p hpx.symm with rfl | rfl | rfl <;> omega
  obtain ⟨f, hf, f1, f2, f3⟩ := exists_isTree C.conn
    (fun hv => C.cubic _ (C.ne_of_far hx (by omega))) h1 h2 b2 b3 hxy hxz hxc hyz hcy.symm
    hcz.symm
  exact ⟨f, hf, hx, f1 ▸ hy, f2 ▸ hz⟩

section Folds

variable {x : V} {f : ℕ → V}

/-- **Folds.** The two parents of a vertex `r` of layer four lie in branch `C`, below different
vertices of layer two: below one vertex of layer two they close a `C₄`, in one far branch a `C₆`
through its root (`no_hexagon`), and in two branches a `C₈` through `x`. -/
theorem fold_labels_of_tight (C : SingleHubCore.Core G h) (tight : FarTight G h)
    (hF : FarTree G h x f) {r : V} (hr : G.dist x r = 4) {i j : ℕ}
    (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22) (hij : i ≠ j)
    (ai : G.Adj r (f i)) (aj : G.Adj r (f j)) : anc i = 3 ∧ anc j = 3 ∧ par i ≠ par j := by
  have hf := hF.tree
  obtain ⟨-, ai4, -, pi4, pi10, -⟩ := anc_of_three i hi' hi
  obtain ⟨-, aj4, -, pj4, pj10, -⟩ := anc_of_three j hj' hj
  obtain ⟨di, dpi, dai⟩ := hf.dists_three hi hi'
  obtain ⟨dj, dpj, daj⟩ := hf.dists_three hj hj'
  obtain ⟨xai, aai, api⟩ := hf.path_three hi hi'
  obtain ⟨xaj, aaj, apj⟩ := hf.path_three hj hj'
  have nij : f i ≠ f j := fun e => hij (hf.inj i hi' j hj' e)
  by_cases hp : par i = par j
  · rw [← hp] at apj
    exact absurd (hasCycleOfLength_four ai api.symm apj aj.symm
      (ne_of_apply_ne (G.dist x) (by omega)) nij) C.no4
  have npp : f (par i) ≠ f (par j) := fun e => hp (hf.inj _ (by omega) _ (by omega) e)
  by_cases ha : anc i = anc j
  · by_cases h3 : anc i = 3
    · exact ⟨h3, ha ▸ h3, hp⟩
    exfalso
    obtain ⟨h1, h2, b2, b3⟩ := tight (hF.far_anc hi hi' h3)
    rw [← ha] at aaj
    exact no_hexagon C.conn h1 h2 b2 b3 aai api ai.symm aj apj.symm aaj.symm
      (by nodup_by neq_at (G.dist x))
  · have naa : f (anc i) ≠ f (anc j) := fun e => ha (hf.inj _ (by omega) _ (by omega) e)
    have dx : G.dist x x = 0 := SimpleGraph.dist_self
    exact absurd (hasCycleOfLength_eight xai aai api ai.symm aj apj.symm aaj.symm xaj.symm
      (by nodup_by neq_at (G.dist x))) C.no8

/-- Two different folds with the same two parents close a `C₄`. -/
theorem false_of_shared_fold (C : SingleHubCore.Core G h) (hF : FarTree G h x f) {r₁ r₂ : V}
    (hr : r₁ ≠ r₂) {i j : ℕ} (hi : i < 22) (hj : j < 22) (hij : i ≠ j)
    (a₁ : G.Adj r₁ (f i)) (a₂ : G.Adj r₁ (f j)) (b₁ : G.Adj r₂ (f i)) (b₂ : G.Adj r₂ (f j)) :
    False := by
  have hn : f i ≠ f j := fun e => hij (hF.tree.inj i hi j hj e)
  exact C.no4 (hasCycleOfLength_four a₁ b₁.symm b₂ a₂.symm hr hn)

/-- Complementary folds on the `K₂,₂` of branch `C` close a `C₈`. -/
theorem false_of_disjoint_folds (C : SingleHubCore.Core G h) (hF : FarTree G h x f)
    {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂)
    (a₁ : G.Adj r₁ (f 18)) (a₂ : G.Adj r₁ (f 20)) (b₁ : G.Adj r₂ (f 19))
    (b₂ : G.Adj r₂ (f 21)) : False := by
  have d18 := hF.tree.dist 18 (by decide)
  have d19 := hF.tree.dist 19 (by decide)
  have d20 := hF.tree.dist 20 (by decide)
  have d21 := hF.tree.dist 21 (by decide)
  have d8 := hF.tree.dist 8 (by decide)
  have d9 := hF.tree.dist 9 (by decide)
  norm_num [chartLayer] at d18 d19 d20 d21 d8 d9
  have n1819 : f 18 ≠ f 19 := fun e => by have := hF.tree.inj 18 (by decide) 19 (by decide) e; omega
  have n1820 : f 18 ≠ f 20 := fun e => by have := hF.tree.inj 18 (by decide) 20 (by decide) e; omega
  have n1821 : f 18 ≠ f 21 := fun e => by have := hF.tree.inj 18 (by decide) 21 (by decide) e; omega
  have n1920 : f 19 ≠ f 20 := fun e => by have := hF.tree.inj 19 (by decide) 20 (by decide) e; omega
  have n1921 : f 19 ≠ f 21 := fun e => by have := hF.tree.inj 19 (by decide) 21 (by decide) e; omega
  have n2021 : f 20 ≠ f 21 := fun e => by have := hF.tree.inj 20 (by decide) 21 (by decide) e; omega
  have n89 : f 8 ≠ f 9 := fun e => by have := hF.tree.inj 8 (by decide) 9 (by decide) e; omega
  exact C.no8 (hasCycleOfLength_eight a₁ (hF.tree.adj 18 (by decide) (by decide)).symm
    (hF.tree.adj 19 (by decide) (by decide)) b₁.symm b₂
    (hF.tree.adj 21 (by decide) (by decide)).symm (hF.tree.adj 20 (by decide) (by decide))
    a₂.symm (by
      change List.Nodup [r₁, f 18, f 8, f 19, r₂, f 21, f 9, f 20]
      nodup_by neq_at (G.dist x)))

/-- **A fold has two parents.** A vertex of layer four with at least two neighbours in layer
three has exactly two. -/
theorem nbrAt_le_two_of_fold (C : SingleHubCore.Core G h) (tight : FarTight G h)
    (hF : FarTree G h x f) {r : V} (dr : G.dist x r = 4) : nbrAt G x r 3 ≤ 2 := by
  by_contra hn
  obtain ⟨p, q, s, hpq, hps, hqs, dp, dq, ds, ap, aq, as⟩ :=
    exists_three_nbrAt (by omega : 3 ≤ nbrAt G x r 3)
  obtain ⟨i, hi, hi', rfl⟩ := hF.tree.cover₃ C.conn dp
  obtain ⟨j, hj, hj', rfl⟩ := hF.tree.cover₃ C.conn dq
  obtain ⟨k, hk, hk', rfl⟩ := hF.tree.cover₃ C.conn ds
  have hij : i ≠ j := fun e => hpq (congrArg f e)
  have hik : i ≠ k := fun e => hps (congrArg f e)
  have hjk : j ≠ k := fun e => hqs (congrArg f e)
  have fij := fold_labels_of_tight C tight hF dr hi hi' hj hj' hij ap aq
  have fik := fold_labels_of_tight C tight hF dr hi hi' hk hk' hik ap as
  have fjk := fold_labels_of_tight C tight hF dr hj hj' hk hk' hjk aq as
  have pi := SingleHub44.par_of_anc_three i hi' hi fij.1
  have pj := SingleHub44.par_of_anc_three j hj' hj fij.2.1
  have pk := SingleHub44.par_of_anc_three k hk' hk fik.2.1
  -- two of the three parents lie below the same vertex of layer two
  omega

/-- A second fold has one of three parent pairs after the first is normalized to `18, 20`. -/
theorem fold_parents (C : SingleHubCore.Core G h) (tight : FarTight G h) (hF : FarTree G h x f)
    {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂)
    (a18 : G.Adj r₁ (f 18)) (a20 : G.Adj r₁ (f 20)) (n₂ : 2 ≤ nbrAt G x r₂ 3) :
    (G.Adj r₂ (f 18) ∧ G.Adj r₂ (f 20)) ∨
      (G.Adj r₂ (f 18) ∧ G.Adj r₂ (f 21)) ∨
      (G.Adj r₂ (f 19) ∧ G.Adj r₂ (f 20)) := by
  obtain ⟨q₁, q₂, hq, dq₁, dq₂, b₁, b₂⟩ := exists_two_nbrAt n₂
  obtain ⟨k, hk, hk', rfl⟩ := hF.tree.cover₃ C.conn dq₁
  obtain ⟨l, hl, hl', rfl⟩ := hF.tree.cover₃ C.conn dq₂
  have hkl : k ≠ l := fun e => hq (congrArg f e)
  have hf := fold_labels_of_tight C tight hF dr₂ hk hk' hl hl' hkl b₁ b₂
  have hp := hf.2.2
  rcases SingleHub44.labels_of_anc_three k hk' hk hf.1 with rfl | rfl | rfl | rfl <;>
    rcases SingleHub44.labels_of_anc_three l hl' hl hf.2.1 with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hkl rfl).elim
    | exact (hp (by decide)).elim
    | exact Or.inl ⟨b₁, b₂⟩
    | exact Or.inl ⟨b₂, b₁⟩
    | exact Or.inr (Or.inl ⟨b₁, b₂⟩)
    | exact Or.inr (Or.inl ⟨b₂, b₁⟩)
    | exact Or.inr (Or.inr ⟨b₁, b₂⟩)
    | exact Or.inr (Or.inr ⟨b₂, b₁⟩)
    | exact (false_of_disjoint_folds C hF dr₁ dr₂ hr a18 a20 b₁ b₂).elim
    | exact (false_of_disjoint_folds C hF dr₁ dr₂ hr a18 a20 b₂ b₁).elim

/-- The crossed pairs `{18,21}` and `{19,20}` become complementary after exchanging 20 and 21. -/
theorem false_of_cross_folds (C : SingleHubCore.Core G h) (hF : FarTree G h x f) {r₁ r₂ : V}
    (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂) (a18 : G.Adj r₁ (f 18))
    (a21 : G.Adj r₁ (f 21)) (b19 : G.Adj r₂ (f 19)) (b20 : G.Adj r₂ (f 20)) : False := by
  let f' := f ∘ swapLeaves 9
  have hF' : FarTree G h x f' := hF.comp_swapLeaves (by decide) (by decide)
  apply false_of_disjoint_folds C hF' dr₁ dr₂ hr
  · change G.Adj r₁ (f (swapLeaves 9 18))
    rw [show swapLeaves 9 18 = 18 by decide]
    exact a18
  · change G.Adj r₁ (f (swapLeaves 9 20))
    rw [show swapLeaves 9 20 = 21 by decide]
    exact a21
  · change G.Adj r₂ (f (swapLeaves 9 19))
    rw [show swapLeaves 9 19 = 19 by decide]
    exact b19
  · change G.Adj r₂ (f (swapLeaves 9 21))
    rw [show swapLeaves 9 21 = 20 by decide]
    exact b20

/-- **Three folds are impossible** at a tight far root. -/
theorem false_of_three_folds (C : SingleHubCore.Core G h) (tight : FarTight G h)
    (hF : FarTree G h x f) {r₁ r₂ r₃ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4)
    (dr₃ : G.dist x r₃ = 4) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (n₁ : 2 ≤ nbrAt G x r₁ 3) (n₂ : 2 ≤ nbrAt G x r₂ 3) (n₃ : 2 ≤ nbrAt G x r₃ 3) : False := by
  obtain ⟨p₁, p₂, hp, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt n₁
  obtain ⟨i, hi, hi', rfl⟩ := hF.tree.cover₃ C.conn dp₁
  obtain ⟨j, hj, hj', rfl⟩ := hF.tree.cover₃ C.conn dp₂
  have hij : i ≠ j := fun e => hp (congrArg f e)
  have hf := fold_labels_of_tight C tight hF dr₁ hi hi' hj hj' hij a₁ a₂
  obtain ⟨σ, hσ, h1, h2, hm⟩ :=
    SingleHub44.normalize_Cn i j hi' hi hj' hj hij hf.1 hf.2.1 hf.2.2
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := SingleHub44.farTree_comp hF hσ h1 h2
  have ar : G.Adj r₁ (f' 18) ∧ G.Adj r₁ (f' 20) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj r₁ (f (σ 18)) ∧ G.Adj r₁ (f (σ 20))
      rw [e1, e2]
      exact ⟨a₁, a₂⟩
    · change G.Adj r₁ (f (σ 18)) ∧ G.Adj r₁ (f (σ 20))
      rw [e1, e2]
      exact ⟨a₂, a₁⟩
  have ar18 := ar.1
  have ar20 := ar.2
  rcases fold_parents C tight hF' dr₁ dr₂ h12 ar18 ar20 n₂ with b | b | b <;>
    rcases fold_parents C tight hF' dr₁ dr₃ h13 ar18 ar20 n₃ with c | c | c
  all_goals first
    | exact false_of_shared_fold C hF' h12 (i := 18) (j := 20) (by decide) (by decide)
        (by decide) ar18 ar20 b.1 b.2
    | exact false_of_shared_fold C hF' h13 (i := 18) (j := 20) (by decide) (by decide)
        (by decide) ar18 ar20 c.1 c.2
    | exact false_of_shared_fold C hF' h23 (i := 18) (j := 21) (by decide) (by decide)
        (by decide) b.1 b.2 c.1 c.2
    | exact false_of_shared_fold C hF' h23 (i := 19) (j := 20) (by decide) (by decide)
        (by decide) b.1 b.2 c.1 c.2
    | exact false_of_cross_folds C hF' dr₂ dr₃ h23 b.1 b.2 c.1 c.2
    | exact false_of_cross_folds C hF' dr₃ dr₂ h23.symm c.1 c.2 b.1 b.2

/-- A tight far root has at most two folds. -/
theorem surplus_four_le_two_of_tight (C : SingleHubCore.Core G h) (tight : FarTight G h) {x : V}
    (hx : G.dist h x = 4) : surplus G x 4 ≤ 2 := by
  obtain ⟨f, hF⟩ := exists_farTree_of_tight C tight hx
  by_contra hn
  obtain ⟨r₁, dr₁, n₁⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
  obtain ⟨r₂, h12, dr₂, n₂⟩ := exists_second (G := G) (y := x) (r₁ := r₁) (i := 3) (j := 4)
    rfl dr₁ (nbrAt_le_two_of_fold C tight hF dr₁) (by omega)
  obtain ⟨r₃, h31, h32, dr₃, n₃⟩ := SingleHub43.exists_third (G := G) (y := x) (r₁ := r₁) (r₂ := r₂)
    (i := 3) (j := 4) rfl h12.symm dr₁ dr₂ n₁ n₂
    (nbrAt_le_two_of_fold C tight hF dr₁) (nbrAt_le_two_of_fold C tight hF dr₂) (by omega)
  exact false_of_three_folds C tight hF dr₁ dr₂ dr₃ h12.symm h31.symm h32.symm n₁ n₂ n₃

end Folds

/-- At orders `41` and `42`, with no `C₄` and no `C₈`, every far root on no `C₆` is tight. -/
theorem farTight_of_no_far_c6 {h : V} (C : SingleHubCore.Core G h) (hbig : 41 ≤ Fintype.card V)
    (hno6 : ∀ x, G.dist h x = 4 → ¬HasCycleOfLengthThrough G x 6) : FarTight G h := by
  intro y hy
  obtain ⟨h1, h2, b2, -⟩ := C.far_tight₄₁ hbig hy
  have hb3 : surplus G y 3 = 0 := by
    by_contra h0
    exact hno6 y hy (SingleHubHex42.hasCycleOfLengthThrough_six_of_surplus C (by omega : 1 ≤ surplus G y 3))
  exact ⟨h1, h2, b2, hb3⟩

/-- **At most two folds.** With no `C₄` and no `C₈`, at any order from `41` at which no far
vertex lies on a `C₆`, every far root has at most two vertices of layer four with two
parents. -/
theorem surplus_four_le_two {h x : V} (C : SingleHubCore.Core G h) (hbig : 41 ≤ Fintype.card V)
    (hno6 : ∀ x, G.dist h x = 4 → ¬HasCycleOfLengthThrough G x 6) (hx : G.dist h x = 4) :
    surplus G x 4 ≤ 2 :=
  surplus_four_le_two_of_tight C (farTight_of_no_far_c6 C hbig hno6) hx

/-- **An edge inside layer three.** At order `42`, with no `C₄` and no `C₈`, every far root has
an edge inside its layer three: it lies on no `C₆` (`Residual.no_far_c6_of_42`), so it is tight
and has at most two folds, and the deficit count leaves `horiz₃ + b₄ = 4`. -/
theorem two_le_horiz_of_42 {h x : V} (C : SingleHubCore.Core G h) (hn : Fintype.card V = 42)
    (hno6 : ∀ x, G.dist h x = 4 → ¬HasCycleOfLengthThrough G x 6) (hx : G.dist h x = 4) :
    2 ≤ horiz G x 3 := by
  obtain ⟨-, -, hb3, hid⟩ := C.far_tight₄₁ (by omega) hx
  have hb4 := surplus_four_le_two C (by omega) hno6 hx
  have tight : FarTight G h := farTight_of_no_far_c6 C (by omega) hno6
  have hb3' : surplus G x 3 = 0 := (tight hx).2.2.2
  rw [hn] at hid
  omega

end MathProofs.ErdosGyarfas.DiameterFour.SingleHubRim
