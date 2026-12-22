import MathProofs.ErdosGyarfas.DiameterFour.SingleHubTree
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.ChartAB.All
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.ChartAC.All
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.ChartCs.All
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.ChartCn.All
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.ChartF.All

/-!
# A single hub at order 44: the chart case analysis

This file and `CaseAC`, `CaseCs`, `CaseCn` and `CaseFolds` formalize the order-44 classification
of `single-hub/PROOF.md`. At a far root the horizontal count and the rim surplus add to two. One
horizontal edge normalizes to chart AB, AC, Cs or Cn; otherwise two folds normalize to chart F.
The generated certificates refute every placement and degree of the hub on each chart.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub44

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Independent automorphisms of two branches of the rooted tree. -/
def crossAut (i j : ℕ) : ℕ → ℕ := toLeaf i ∘ toLeaf j

/-- Normalize an edge with one end in branch C, exchanging the far branches if necessary. -/
def crossAutAC (i j : ℕ) : ℕ → ℕ :=
  crossAut i j ∘ (if anc i = 2 ∨ anc j = 2 then swapAB else id)

/-- Normalize an unordered pair of siblings to `18, 19`. -/
def sibAut (i j : ℕ) : ℕ → ℕ := if i < j then toLeaf i else toLeaf j

/-- Normalize an unordered pair in branch C with different parents to `18, 20`. -/
def nonSibAut (i j : ℕ) : ℕ → ℕ :=
  if par i < par j then
    toLeaf i ∘ (if j % 2 = 1 then swapLeaves (par j) else id)
  else
    toLeaf j ∘ (if i % 2 = 1 then swapLeaves (par i) else id)

theorem par_of_anc_three : ∀ i < 22, 10 ≤ i → anc i = 3 → par i = 8 ∨ par i = 9 := by decide

theorem labels_of_anc_three : ∀ i < 22, 10 ≤ i → anc i = 3 →
    i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by decide

/-- An edge between the two far branches normalizes to `10, 14`. -/
theorem normalize_AB (i j : ℕ) (hi' : i < 22) (hi : 10 ≤ i) (hj' : j < 22) (hj : 10 ≤ j)
    (hai : anc i ≠ 3) (haj : anc j ≠ 3) (hne : anc i ≠ anc j) :
    ∃ σ, IsAut σ ∧ σ 1 = 1 ∧ σ 2 = 2 ∧
      ((σ 10 = i ∧ σ 14 = j) ∨ (σ 10 = j ∧ σ 14 = i)) := by
  refine ⟨crossAut i j, ?_⟩
  interval_cases i <;> interval_cases j <;> simp_all [anc] <;> decide +kernel

/-- An edge between a far branch and branch C normalizes to `10, 18`. -/
theorem normalize_AC (i j : ℕ) (hi' : i < 22) (hi : 10 ≤ i) (hj' : j < 22) (hj : 10 ≤ j)
    (hne : anc i ≠ anc j) (hc : anc i = 3 ∨ anc j = 3) :
    ∃ σ, IsAut σ ∧ ((σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1)) ∧
      ((σ 10 = i ∧ σ 18 = j) ∨ (σ 10 = j ∧ σ 18 = i)) := by
  refine ⟨crossAutAC i j, ?_⟩
  interval_cases i <;> interval_cases j <;> simp_all [anc] <;> decide +kernel

/-- An edge between siblings of branch C normalizes to `18, 19`. -/
theorem normalize_Cs (i j : ℕ) (hi' : i < 22) (hi : 10 ≤ i) (hj' : j < 22) (hj : 10 ≤ j)
    (hij : i ≠ j) (hai : anc i = 3) (haj : anc j = 3) (hp : par i = par j) :
    ∃ σ, IsAut σ ∧ σ 1 = 1 ∧ σ 2 = 2 ∧
      ((σ 18 = i ∧ σ 19 = j) ∨ (σ 18 = j ∧ σ 19 = i)) := by
  refine ⟨sibAut i j, ?_⟩
  interval_cases i <;> interval_cases j <;> simp_all [anc, par] <;> decide +kernel

/-- An edge below different parents of branch C normalizes to `18, 20`. -/
theorem normalize_Cn (i j : ℕ) (hi' : i < 22) (hi : 10 ≤ i) (hj' : j < 22) (hj : 10 ≤ j)
    (hij : i ≠ j) (hai : anc i = 3) (haj : anc j = 3) (hp : par i ≠ par j) :
    ∃ σ, IsAut σ ∧ σ 1 = 1 ∧ σ 2 = 2 ∧
      ((σ 18 = i ∧ σ 20 = j) ∨ (σ 18 = j ∧ σ 20 = i)) := by
  refine ⟨nonSibAut i j, ?_⟩
  interval_cases i <;> interval_cases j <;> simp_all [anc, par] <;> decide +kernel

/-- A labelled tree has at most the one prescribed horizontal edge when `horiz = 2`. -/
theorem unique_horizontal {x : V} {f : ℕ → V} {a b : ℕ}
    (ha : G.dist x (f a) = 3) (hb : G.dist x (f b) = 3) (hab : G.Adj (f a) (f b))
    (h2 : horiz G x 3 = 2) {c d : V} (hc : G.dist x c = 3) (hd : G.dist x d = 3)
    (hcd : G.Adj c d) : (c = f a ∧ d = f b) ∨ (c = f b ∧ d = f a) := by
  classical
  have pos : ∀ {u v : V}, G.dist x v = 3 → G.Adj u v → 1 ≤ nbrAt G x u 3 := by
    intro u v hv huv
    exact card_pos.mpr ⟨v, mem_nbrAt.mpr ⟨hv, huv⟩⟩
  have key : ∀ {w : V}, G.dist x w = 3 → w ≠ f a → w ≠ f b → 0 < nbrAt G x w 3 → False := by
    intro w hw hwa hwb hn
    have L := sum_nbrAt_le_horiz (G := G) (y := x) (i := 3) (l := [f a, f b, w])
      (by nodup_by neq_at (G.dist x)) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro z (rfl | rfl | rfl)
        · exact ha
        · exact hb
        · exact hw)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at L
    have pa := pos hb hab
    have pb := pos ha hab.symm
    omega
  by_cases hca : c = f a
  · subst hca
    by_cases hdb : d = f b
    · exact Or.inl ⟨rfl, hdb⟩
    · exact absurd (pos ha hcd.symm) (fun hn => key hd hcd.ne.symm hdb hn)
  by_cases hcb : c = f b
  · subst hcb
    by_cases hda : d = f a
    · exact Or.inr ⟨rfl, hda⟩
    · exact absurd (pos hb hcd.symm) (fun hn => key hd hda hcd.ne.symm hn)
  · exact absurd (pos hd hcd) (fun hn => key hc hca hcb hn)

/-- The hub's degree is one of the nine rows at order 44. -/
theorem hub_degree_mem {h : V} (H : SingleHubFar.Hyp G h) (hn : Fintype.card V = 44) :
    G.degree h ∈ degrees := by
  have heven := H.even_hub_degree
  have hbound := H.one_add_two_mul_le
  rw [hn] at heven hbound
  obtain ⟨t, ht⟩ := heven
  have hd := H.deg
  simp only [degrees, List.mem_cons, List.not_mem_nil, or_false]
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Compose a far-tree labelling with an automorphism fixing the two far branches. -/
theorem farTree_comp {h x : V} {f : ℕ → V} (hF : FarTree G h x f) {σ : ℕ → ℕ}
    (hσ : IsAut σ) (h1 : σ 1 = 1) (h2 : σ 2 = 2) : FarTree G h x (f ∘ σ) :=
  ⟨hF.tree.comp hσ, hF.far, by simp [h1, hF.far₁], by simp [h2, hF.far₂]⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- The A/C normalization either fixes or exchanges the two far branches. -/
theorem farTree_comp_ac {h x : V} {f : ℕ → V} (hF : FarTree G h x f) {σ : ℕ → ℕ}
    (hσ : IsAut σ) (h12 : (σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1)) :
    FarTree G h x (f ∘ σ) := by
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact farTree_comp hF hσ h1 h2
  · exact ⟨hF.tree.comp hσ, hF.far, by simp [h1, hF.far₂], by simp [h2, hF.far₁]⟩

/-- Every vertex represented in the rooted tree is cubic. -/
theorem cubic_tree {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h) (hF : FarTree G h x f)
    {l : ℕ} (hl : l < 22) : G.degree (f l) = 3 := by
  apply H.cubic
  apply H.ne_of_far hF.far
  rw [hF.tree.dist l hl]
  exact lay_le_three l hl

/-- Chart AB: the horizontal edge joins the two far branches. -/
theorem false_of_AB {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h) (hF : FarTree G h x f)
    (hn : Fintype.card V = 44) (h2 : horiz G x 3 = 2) {i j : ℕ}
    (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hai : anc i ≠ 3) (haj : anc j ≠ 3) (hne : anc i ≠ anc j)
    (hij : G.Adj (f i) (f j)) : False := by
  obtain ⟨σ, hσ, h1, h2', hm⟩ := normalize_AB i j hi' hi hj' hj hai haj hne
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := farTree_comp hF hσ h1 h2'
  have hab : G.Adj (f' 10) (f' 14) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (σ 10)) (f (σ 14))
      rw [e1, e2]
      exact hij
    · change G.Adj (f (σ 10)) (f (σ 14))
      rw [e1, e2]
      exact hij.symm
  have ha := (hF'.tree.dists_three (l := 10) (by decide) (by decide)).1
  have hb := (hF'.tree.dists_three (l := 14) (by decide) (by decide)).1
  have hu : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      (c = f' 10 ∧ d = f' 14) ∨ (c = f' 14 ∧ d = f' 10) :=
    fun hc hd hcd => unique_horizontal ha hb hab h2 hc hd hcd
  have hor : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      c = f' 10 ∨ c = f' 14 := by
    intro c d hc hd hcd
    rcases hu hc hd hcd with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have flat10 : ∀ w, G.Adj (f' 10) w → G.dist x w = 3 → w = f' 14 := by
    intro w hw hd
    rcases hu ha hd hw with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e hab.ne
  have flat14 : ∀ w, G.Adj (f' 14) w → G.dist x w = 3 → w = f' 10 := by
    intro w hw hd
    rcases hu hb hd hw with ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e hab.ne.symm
    · exact e
  obtain ⟨r22, a22, d22, cl10⟩ := hF'.tree.rim_one H.conn (l := 10) (by decide) (by decide)
    (cubic_tree H hF' (by decide)) hab (by omega) flat10
  obtain ⟨r29, a29, d29, cl14⟩ := hF'.tree.rim_one H.conn (l := 14) (by decide) (by decide)
    (cubic_tree H hF' (by decide)) hab.symm (by omega) flat14
  have rim_other : ∀ {l : ℕ}, 10 ≤ l → l < 22 → l ≠ 10 → l ≠ 14 →
      ∃ r r', G.Adj (f' l) r ∧ G.Adj (f' l) r' ∧ G.dist x r = 4 ∧ G.dist x r' = 4 ∧
        ∀ w, G.Adj (f' l) w → w = f' (par l) ∨ w = r ∨ w = r' := by
    intro l hl hl' hla hlb
    exact hF'.tree.rim_two H.conn hl hl' (cubic_tree H hF' hl')
      (hF'.tree.flat_of_hor hor (by decide) (by decide) hl hl' hla hlb)
  obtain ⟨r23, r24, a23, a24, d23, d24, cl11⟩ := rim_other (l := 11) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r25, r26, a25, a26, d25, d26, cl12⟩ := rim_other (l := 12) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r27, r28, a27, a28, d27, d28, cl13⟩ := rim_other (l := 13) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r30, r31, a30, a31, d30, d31, cl15⟩ := rim_other (l := 15) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r32, r33, a32, a33, d32, d33, cl16⟩ := rim_other (l := 16) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r34, r35, a34, a35, d34, d35, cl17⟩ := rim_other (l := 17) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r36, r37, a36, a37, d36, d37, cl18⟩ := rim_other (l := 18) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r38, r39, a38, a39, d38, d39, cl19⟩ := rim_other (l := 19) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r40, r41, a40, a41, d40, d41, cl20⟩ := rim_other (l := 20) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r42, r43, a42, a43, d42, d43, cl21⟩ := rim_other (l := 21) (by decide) (by decide) (by decide) (by decide)
  let g : ℕ → V := fun i => [f' 0, f' 1, f' 2, f' 3, f' 4, f' 5, f' 6, f' 7, f' 8, f' 9,
    f' 10, f' 11, f' 12, f' 13, f' 14, f' 15, f' 16, f' 17, f' 18, f' 19, f' 20, f' 21,
    r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39,
    r40, r41, r42, r43].getD i x
  have hg : ∀ i < 22, g i = f' i := by intro i hi; interval_cases i <;> rfl
  have hErange : ∀ e ∈ ChartAB.E, e.1 < 44 ∧ e.2 < 44 := by decide
  have hE : ∀ e ∈ ChartAB.E, G.Adj (g e.1) (g e.2) := by
    intro e he
    change e ∈ tree ++ ChartAB.X at he
    rcases List.mem_append.mp he with ht | hx
    · exact hF'.tree.tree_adj hg e ht
    · simp only [ChartAB.X, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hab, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
        a36, a37, a38, a39, a40, a41, a42, a43]
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ ChartAB.E ∨ (j, i) ∈ ChartAB.E) ∧ w = g j := by
    have htreeE : ∀ j < 22, 0 < j → (par j, j) ∈ ChartAB.E := fun j hj h0 =>
      List.mem_append_left _ (mem_tree j hj h0)
    have closed0 := hF'.tree.closed (E := ChartAB.E) hg htreeE
    intro i hi w hw
    simp only [cl, List.mem_range] at hi
    by_cases hi10 : i < 10
    · exact closed0 i hi10 w hw
    have il : 10 ≤ i := by omega
    interval_cases i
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
    by_cases hi22 : i < 22
    · rw [hg i hi22, hF'.tree.dist i hi22]
    have il : 22 ≤ i := by omega
    interval_cases i
    exacts [d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
      d37, d38, d39, d40, d41, d42, d43]
  have hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    rw [show g 0 = x from hF'.tree.root, hlay i hi]
    simp only [cl, List.mem_range, not_lt] at hni
    unfold chartLayer
    split_ifs <;> omega
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hF'.far
  obtain ⟨q, hqh, hq⟩ := exists_parent H.conn x (v := h) (by omega : 0 < G.dist x h)
  obtain ⟨l, hl, hl', rfl⟩ := hF'.tree.cover₃ H.conn (by omega : G.dist x q = 3)
  have hlC : anc l = 3 := by
    by_contra hA
    exact H.not_adj_hub_far hF' hl hl' hA hqh
  have hD := hub_degree_mem H hn
  rcases labels_of_anc_three l hl' hl hlC with rfl | rfl | rfl | rfl
  · rcases cl18 h hqh with e | e | e
    · have dp := hF'.tree.dist (par 18) (par_lt 18 (by decide))
      norm_num [par, chartLayer] at dp
      rw [e] at hxh
      norm_num [par] at hxh
      omega
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 36) (by decide) e.symm
        (ChartAB.refuted 36 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 37) (by decide) e.symm
        (ChartAB.refuted 37 (G.degree h) (by decide) (by decide) hD)
  · rcases cl19 h hqh with e | e | e
    · have dp := hF'.tree.dist (par 19) (par_lt 19 (by decide))
      norm_num [par, chartLayer] at dp
      rw [e] at hxh
      norm_num [par] at hxh
      omega
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 38) (by decide) e.symm
        (ChartAB.refuted 38 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 39) (by decide) e.symm
        (ChartAB.refuted 39 (G.degree h) (by decide) (by decide) hD)
  · rcases cl20 h hqh with e | e | e
    · have dp := hF'.tree.dist (par 20) (par_lt 20 (by decide))
      norm_num [par, chartLayer] at dp
      rw [e] at hxh
      norm_num [par] at hxh
      omega
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 40) (by decide) e.symm
        (ChartAB.refuted 40 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 41) (by decide) e.symm
        (ChartAB.refuted 41 (G.degree h) (by decide) (by decide) hD)
  · rcases cl21 h hqh with e | e | e
    · have dp := hF'.tree.dist (par 21) (par_lt 21 (by decide))
      norm_num [par, chartLayer] at dp
      rw [e] at hxh
      norm_num [par] at hxh
      omega
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 42) (by decide) e.symm
        (ChartAB.refuted 42 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 43) (by decide) e.symm
        (ChartAB.refuted 43 (G.degree h) (by decide) (by decide) hD)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A vertex at distance four from the root is not any vertex of the radius-three tree. -/
theorem hub_ne_tree {h x : V} {f : ℕ → V} (hf : IsTree G x f) (hxh : G.dist x h = 4)
    {i : ℕ} (hi : i < 22) : h ≠ f i := by
  intro e
  have di := hf.dist i hi
  have dl := lay_le_three i hi
  rw [e, di] at hxh
  omega

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub44
