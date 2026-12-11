import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.RootedTree
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar

/-!
# A single hub: the tree of a far root (PR #140, `single-hub/PROOF.md`)

The chart arguments for a single hub at orders `43` and `44` (`SingleHub43`, `SingleHub44`) start
at a far root `x`
(`G.dist h x = 4`) under the hypotheses `SingleHubFar.Hyp` (order at least `43`). There
`horiz₁ = horiz₂ = b₂ = b₃ = 0` (`Hyp.far_tight`), so the vertices within distance three of `x`
form the labelled tree of `RootedTree` (`Hyp.exists_farTree`), with the two far neighbours of `x`
at `1, 2` and its third neighbour, at distance three from `h`, at `3` (`FarTree`). Call the three
subtrees the branches `A`, `B` (far) and `C`.

* `Hyp.even_hub_degree`, `Hyp.one_add_two_mul_le`: the hub has a degree `D` with `3 (n - 1) + D`
  even and `1 + 2D ≤ n`. Each neighbour of the hub has a neighbour outside the closed
  neighbourhood of the hub (two inside would close a `C₄`), and two neighbours of the hub sharing
  it would close a `C₄`.
* `Hyp.not_adj_far_branch`: no edge joins two vertices of layer three of one far branch: both are
  at distance two from its root, a far vertex with no edge inside layer two.
* `Hyp.fold_labels`: the two parents of a vertex of layer four lie in branch `C`, below different
  vertices of layer two: below one vertex they close a `C₄`, in one far branch a `C₆` through its
  root (`no_hexagon`), in two branches a `C₈` through `x`.
* `Hyp.not_adj_hub_far`: the hub has no neighbour in layer three of a far branch, which would put
  it within distance three of a far vertex.
* `Hyp.false_of_chart_labels`: a labelling of the graph by a chart, with the hub at the label of a
  refuted row, is a contradiction.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset RootedTree

universe u

variable {V : Type u} {G : SimpleGraph V}

namespace SingleHubFar

/-- A labelling `f` of the tree of radius three at a far root `x` (`RootedTree.IsTree`) whose
branches `1` and `2` are far from the hub `h`. -/
structure FarTree (G : SimpleGraph V) (h x : V) (f : ℕ → V) : Prop where
  tree : IsTree G x f
  far : G.dist h x = 4
  far₁ : G.dist h (f 1) = 4
  far₂ : G.dist h (f 2) = 4

namespace FarTree

variable {h x : V} {f : ℕ → V}

theorem comp_toLeaf (hF : FarTree G h x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) :
    FarTree G h x (f ∘ toLeaf l) := by
  have e : toLeaf l 1 = 1 ∧ toLeaf l 2 = 2 := by revert hl; revert l; decide
  exact ⟨hF.tree.comp (isAut_toLeaf l hl' hl), hF.far, by simp [e.1, hF.far₁],
    by simp [e.2, hF.far₂]⟩

theorem comp_swapAB (hF : FarTree G h x f) : FarTree G h x (f ∘ swapAB) :=
  ⟨hF.tree.comp isAut_swapAB, hF.far, hF.far₂, hF.far₁⟩

theorem comp_swapLeaves (hF : FarTree G h x f) {m : ℕ} (hm : 4 ≤ m) (hm' : m < 10) :
    FarTree G h x (f ∘ swapLeaves m) := by
  have e : swapLeaves m 1 = 1 ∧ swapLeaves m 2 = 2 := by revert hm; revert m; decide
  exact ⟨hF.tree.comp (isAut_swapLeaves m hm' hm), hF.far, by simp [e.1, hF.far₁],
    by simp [e.2, hF.far₂]⟩

/-- The root of a far branch is far from the hub. -/
theorem far_anc (hF : FarTree G h x f) {i : ℕ} (hi : 10 ≤ i) (hi' : i < 22) (hA : anc i ≠ 3) :
    G.dist h (f (anc i)) = 4 := by
  have := anc_of_three i hi' hi
  rcases (show anc i = 1 ∨ anc i = 2 by omega) with e | e <;> rw [e]
  exacts [hF.far₁, hF.far₂]

end FarTree

variable [Fintype V] [DecidableRel G.Adj] {h : V}

namespace Hyp

variable (H : Hyp G h)
include H

/-- The degree sum: every vertex but the hub is cubic. -/
theorem sum_degree : ∑ v, G.degree v = 3 * (Fintype.card V - 1) + G.degree h := by
  classical
  rw [← add_sum_erase _ _ (mem_univ h),
    sum_congr rfl fun v hv => H.cubic v (ne_of_mem_erase hv), sum_const,
    card_erase_of_mem (mem_univ h), card_univ, smul_eq_mul]
  omega

/-- **Parity.** `3 (n - 1) + D` is even. -/
theorem even_hub_degree : Even (3 * (Fintype.card V - 1) + G.degree h) := by
  rw [← H.sum_degree]
  exact even_sum_degree

/-- **The hub's degree is at most `(n - 1) / 2`.** Each neighbour `u` of the hub has a neighbour
outside the closed neighbourhood of the hub (two neighbours of `u` adjacent to the hub close a
`C₄`), and no two neighbours of the hub share it (another `C₄`). -/
theorem one_add_two_mul_le : 1 + 2 * G.degree h ≤ Fintype.card V := by
  classical
  have key : ∀ u ∈ G.neighborFinset h, ∃ w, G.Adj u w ∧ w ≠ h ∧ ¬G.Adj h w := by
    intro u hu
    rw [mem_neighborFinset] at hu
    obtain ⟨a, b, hab, hah, hbh, hua, hub, -⟩ := exists_other_nbrs (H.cubic u hu.ne.symm) hu.symm
    by_cases ha : G.Adj h a
    · refine ⟨b, hub, hbh, fun hb => H.no4 ?_⟩
      exact hasCycleOfLength_four ha hua.symm hub hb.symm hu.ne hab
    · exact ⟨a, hua, hah, ha⟩
  have : Nonempty V := ⟨h⟩
  choose! φ hφ using key
  have hinj : Set.InjOn φ (G.neighborFinset h) := by
    intro u hu u' hu' e
    by_contra hne
    obtain ⟨a, ne, -⟩ := hφ u hu
    obtain ⟨a', -, -⟩ := hφ u' hu'
    rw [Finset.mem_coe, mem_neighborFinset] at hu hu'
    rw [← e] at a'
    exact H.no4 (hasCycleOfLength_four hu a a'.symm hu'.symm (Ne.symm ne) hne)
  have hdisj : Disjoint (insert h (G.neighborFinset h)) ((G.neighborFinset h).image φ) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv'
    obtain ⟨-, hne, hna⟩ := hφ u hu
    rcases mem_insert.mp hv with e | e
    · exact hne e
    · exact hna ((G.mem_neighborFinset _ _).mp e)
  have c1 : #(insert h (G.neighborFinset h)) = G.degree h + 1 := by
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
  have c2 : #((G.neighborFinset h).image φ) = G.degree h := by
    rw [card_image_of_injOn hinj, card_neighborFinset_eq_degree]
  have := card_le_univ (insert h (G.neighborFinset h) ∪ (G.neighborFinset h).image φ)
  rw [card_union_of_disjoint hdisj, c1, c2] at this
  omega

/-- **The tree of a far root.** At a far root `x` the vertices within distance three form the
labelled tree, with the far neighbours of `x` at `1, 2` and the third neighbour, at distance
three from the hub, at `3`. -/
theorem exists_farTree {x : V} (hx : G.dist h x = 4) :
    ∃ f, FarTree G h x f ∧ G.dist h (f 3) = 3 := by
  obtain ⟨h1, h2, b2, b3, -⟩ := H.far_tight hx
  obtain ⟨y, z, hyz, hxy, hxz, hy, hz⟩ := H.exists_far_nbrs hx
  have xh : x ≠ h := by
    rintro rfl
    simp at hx
  obtain ⟨c, hxc, hcy, hcz, clx⟩ := exists_third_nbr (H.cubic x xh) hxy hxz hyz
  obtain ⟨p, hpx, hp⟩ := exists_parent H.conn h (v := x) (by omega)
  have hc : G.dist h c = 3 := by
    rcases clx p hpx.symm with rfl | rfl | rfl <;> omega
  obtain ⟨f, hf, f1, f2, f3⟩ := exists_isTree H.conn
    (fun hv => H.cubic _ (H.ne_of_far hx (by omega))) h1 h2 b2 b3 hxy hxz hxc hyz hcy.symm
    hcz.symm
  exact ⟨f, ⟨hf, hx, f1 ▸ hy, f2 ▸ hz⟩, f3 ▸ hc⟩

variable {x : V} {f : ℕ → V}

/-- **No edge inside layer three of a far branch.** Both ends would be at distance two from the
far root of the branch, which has no edge inside its layer two. -/
theorem not_adj_far_branch (hF : FarTree G h x f) {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 22)
    (hj : 10 ≤ j) (hj' : j < 22) (hij : anc i = anc j) (hA : anc i ≠ 3) :
    ¬G.Adj (f i) (f j) := by
  obtain ⟨-, h2, -, -, -⟩ := H.far_tight (hF.far_anc hi hi' hA)
  have di := hF.tree.dist_anc H.conn hi hi'
  have dj := hF.tree.dist_anc H.conn hj hj'
  rw [← hij] at dj
  exact not_adj_of_horiz_eq_zero h2 di dj

/-- **The hub is not below a far branch.** A neighbour of the hub in layer three of a far branch
would put the hub within distance three of the root of the branch. -/
theorem not_adj_hub_far (hF : FarTree G h x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hA : anc l ≠ 3) : ¬G.Adj (f l) h := by
  intro hlh
  have e := hF.far_anc hl hl' hA
  have t := dist_le_dist_add H.conn (f (anc l)) (f l) h
  rw [hF.tree.dist_anc H.conn hl hl', SimpleGraph.dist_eq_one_iff_adj.mpr hlh,
    SimpleGraph.dist_comm] at t
  omega

/-- **Folds.** The two parents of a vertex `r` of layer four lie in branch `C`, below different
vertices of layer two. Below one vertex of layer two they close a `C₄`, in one far branch a `C₆`
through its root (`no_hexagon`), and in two branches a `C₈` through `x`. -/
theorem fold_labels (hF : FarTree G h x f) {r : V} (hr : G.dist x r = 4) {i j : ℕ}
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
      (ne_of_apply_ne (G.dist x) (by omega)) nij) H.no4
  have npp : f (par i) ≠ f (par j) := fun e => hp (hf.inj _ (by omega) _ (by omega) e)
  by_cases ha : anc i = anc j
  · by_cases h3 : anc i = 3
    · exact ⟨h3, ha ▸ h3, hp⟩
    exfalso
    obtain ⟨h1, h2, b2, b3, -⟩ := H.far_tight (hF.far_anc hi hi' h3)
    rw [← ha] at aaj
    exact no_hexagon H.conn h1 h2 b2 b3 aai api ai.symm aj apj.symm aaj.symm
      (by nodup_by neq_at (G.dist x))
  · have naa : f (anc i) ≠ f (anc j) := fun e => ha (hf.inj _ (by omega) _ (by omega) e)
    have dx : G.dist x x = 0 := SimpleGraph.dist_self
    exact absurd (hasCycleOfLength_eight xai aai api ai.symm aj apj.symm aaj.symm xaj.symm
      (by nodup_by neq_at (G.dist x))) H.no8

/-- **Refuting a chart row.** A labelling `g` of the graph by a chart (chart edges are edges, the
neighbours of closed labels are chart neighbours, labels outside `cl` are at distance at least four
from the root) with the hub at the label `p` of a refuted row `(p, D)`, `D` the degree of the hub,
is a contradiction: by `Completion.bijective_of_labelling` the labelling is a bijection, so the
graph is a completion of the chart. -/
theorem false_of_chart_labels {n : ℕ} (hn : Fintype.card V = n) (g : ℕ → V)
    {E : List (ℕ × ℕ)} (hErange : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < n, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p : ℕ} (hp : p < n) (hgp : g p = h)
    (href : Completion.Refuted n [(p, G.degree h)] (Completion.init n E cl p p)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam hn
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) hn hp hp
    G.irrefl (fun i hi => ?_) H.no4 H.no8 H.diam href
  rw [Completion.degOf_one]
  split_ifs with hip
  · rw [hip, hgp]
  · exact H.cubic _ fun e =>
      hip (congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨p, hp⟩) (e.trans hgp.symm)))

end Hyp

end SingleHubFar

end MathProofs.ErdosGyarfas.DiameterFour
