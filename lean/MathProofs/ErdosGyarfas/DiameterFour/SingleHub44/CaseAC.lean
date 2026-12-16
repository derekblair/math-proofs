import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.Cases

/-!
# A single hub at order 44: chart AC

The horizontal edge joins branch A (or B, after exchanging them) and branch C.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub44

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Chart AC: the horizontal edge joins a far branch and branch C. -/
theorem false_of_AC {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h) (hF : FarTree G h x f)
    (hn : Fintype.card V = 44) (h2 : horiz G x 3 = 2) {i j : ℕ}
    (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hne : anc i ≠ anc j) (hc : anc i = 3 ∨ anc j = 3)
    (hij : G.Adj (f i) (f j)) : False := by
  obtain ⟨σ, hσ, h12, hm⟩ := normalize_AC i j hi' hi hj' hj hne hc
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := farTree_comp_ac hF hσ h12
  have hab : G.Adj (f' 10) (f' 18) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (σ 10)) (f (σ 18))
      rw [e1, e2]
      exact hij
    · change G.Adj (f (σ 10)) (f (σ 18))
      rw [e1, e2]
      exact hij.symm
  have ha := (hF'.tree.dists_three (l := 10) (by decide) (by decide)).1
  have hb := (hF'.tree.dists_three (l := 18) (by decide) (by decide)).1
  have hu : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      (c = f' 10 ∧ d = f' 18) ∨ (c = f' 18 ∧ d = f' 10) :=
    fun hc hd hcd => unique_horizontal ha hb hab h2 hc hd hcd
  have hor : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      c = f' 10 ∨ c = f' 18 := by
    intro c d hc hd hcd
    rcases hu hc hd hcd with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have flat10 : ∀ w, G.Adj (f' 10) w → G.dist x w = 3 → w = f' 18 := by
    intro w hw hd
    rcases hu ha hd hw with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e hab.ne
  have flat18 : ∀ w, G.Adj (f' 18) w → G.dist x w = 3 → w = f' 10 := by
    intro w hw hd
    rcases hu hb hd hw with ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e hab.ne.symm
    · exact e
  obtain ⟨r22, a22, d22, cl10⟩ := hF'.tree.rim_one H.conn (l := 10) (by decide) (by decide)
    (cubic_tree H hF' (by decide)) hab (by omega) flat10
  obtain ⟨r37, a37, d37, cl18⟩ := hF'.tree.rim_one H.conn (l := 18) (by decide) (by decide)
    (cubic_tree H hF' (by decide)) hab.symm (by omega) flat18
  have rim_other : ∀ {l : ℕ}, 10 ≤ l → l < 22 → l ≠ 10 → l ≠ 18 →
      ∃ r r', G.Adj (f' l) r ∧ G.Adj (f' l) r' ∧ G.dist x r = 4 ∧ G.dist x r' = 4 ∧
        ∀ w, G.Adj (f' l) w → w = f' (par l) ∨ w = r ∨ w = r' := by
    intro l hl hl' hla hlb
    exact hF'.tree.rim_two H.conn hl hl' (cubic_tree H hF' hl')
      (hF'.tree.flat_of_hor hor (by decide) (by decide) hl hl' hla hlb)
  obtain ⟨r23, r24, a23, a24, d23, d24, cl11⟩ := rim_other (l := 11) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r25, r26, a25, a26, d25, d26, cl12⟩ := rim_other (l := 12) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r27, r28, a27, a28, d27, d28, cl13⟩ := rim_other (l := 13) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r29, r30, a29, a30, d29, d30, cl14⟩ := rim_other (l := 14) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r31, r32, a31, a32, d31, d32, cl15⟩ := rim_other (l := 15) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r33, r34, a33, a34, d33, d34, cl16⟩ := rim_other (l := 16) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r35, r36, a35, a36, d35, d36, cl17⟩ := rim_other (l := 17) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r38, r39, a38, a39, d38, d39, cl19⟩ := rim_other (l := 19) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r40, r41, a40, a41, d40, d41, cl20⟩ := rim_other (l := 20) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r42, r43, a42, a43, d42, d43, cl21⟩ := rim_other (l := 21) (by decide) (by decide) (by decide) (by decide)
  let g : ℕ → V := fun i => [f' 0, f' 1, f' 2, f' 3, f' 4, f' 5, f' 6, f' 7, f' 8, f' 9,
    f' 10, f' 11, f' 12, f' 13, f' 14, f' 15, f' 16, f' 17, f' 18, f' 19, f' 20, f' 21,
    r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39,
    r40, r41, r42, r43].getD i x
  have hg : ∀ i < 22, g i = f' i := by intro i hi; interval_cases i <;> rfl
  have hErange : ∀ e ∈ ChartAC.E, e.1 < 44 ∧ e.2 < 44 := by decide
  have hE : ∀ e ∈ ChartAC.E, G.Adj (g e.1) (g e.2) := by
    intro e he
    change e ∈ tree ++ ChartAC.X at he
    rcases List.mem_append.mp he with ht | hx
    · exact hF'.tree.tree_adj hg e ht
    · simp only [ChartAC.X, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hab, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
        a36, a37, a38, a39, a40, a41, a42, a43]
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ ChartAC.E ∨ (j, i) ∈ ChartAC.E) ∧ w = g j := by
    have htreeE : ∀ j < 22, 0 < j → (par j, j) ∈ ChartAC.E := fun j hj h0 =>
      List.mem_append_left _ (mem_tree j hj h0)
    have closed0 := hF'.tree.closed (E := ChartAC.E) hg htreeE
    intro i hi w hw
    simp only [cl, List.mem_range] at hi
    by_cases hi10 : i < 10
    · exact closed0 i hi10 w hw
    have il : 10 ≤ i := by omega
    interval_cases i
    · rcases cl10 w hw with rfl | rfl | rfl
      exacts [⟨4, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨22, by decide, rfl⟩]
    · rcases cl11 w hw with rfl | rfl | rfl
      exacts [⟨4, by decide, rfl⟩, ⟨23, by decide, rfl⟩, ⟨24, by decide, rfl⟩]
    · rcases cl12 w hw with rfl | rfl | rfl
      exacts [⟨5, by decide, rfl⟩, ⟨25, by decide, rfl⟩, ⟨26, by decide, rfl⟩]
    · rcases cl13 w hw with rfl | rfl | rfl
      exacts [⟨5, by decide, rfl⟩, ⟨27, by decide, rfl⟩, ⟨28, by decide, rfl⟩]
    · rcases cl14 w hw with rfl | rfl | rfl
      exacts [⟨6, by decide, rfl⟩, ⟨29, by decide, rfl⟩, ⟨30, by decide, rfl⟩]
    · rcases cl15 w hw with rfl | rfl | rfl
      exacts [⟨6, by decide, rfl⟩, ⟨31, by decide, rfl⟩, ⟨32, by decide, rfl⟩]
    · rcases cl16 w hw with rfl | rfl | rfl
      exacts [⟨7, by decide, rfl⟩, ⟨33, by decide, rfl⟩, ⟨34, by decide, rfl⟩]
    · rcases cl17 w hw with rfl | rfl | rfl
      exacts [⟨7, by decide, rfl⟩, ⟨35, by decide, rfl⟩, ⟨36, by decide, rfl⟩]
    · rcases cl18 w hw with rfl | rfl | rfl
      exacts [⟨8, by decide, rfl⟩, ⟨10, by decide, rfl⟩, ⟨37, by decide, rfl⟩]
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
    · exact (hub_ne_tree hF'.tree hxh (par_lt 18 (by decide))) e
    · exact (hub_ne_tree hF'.tree hxh (by decide)) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 37) (by decide) e.symm
        (ChartAC.refuted 37 (G.degree h) (by decide) (by decide) hD)
  · rcases cl19 h hqh with e | e | e
    · exact (hub_ne_tree hF'.tree hxh (par_lt 19 (by decide))) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 38) (by decide) e.symm
        (ChartAC.refuted 38 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 39) (by decide) e.symm
        (ChartAC.refuted 39 (G.degree h) (by decide) (by decide) hD)
  · rcases cl20 h hqh with e | e | e
    · exact (hub_ne_tree hF'.tree hxh (par_lt 20 (by decide))) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 40) (by decide) e.symm
        (ChartAC.refuted 40 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 41) (by decide) e.symm
        (ChartAC.refuted 41 (G.degree h) (by decide) (by decide) hD)
  · rcases cl21 h hqh with e | e | e
    · exact (hub_ne_tree hF'.tree hxh (par_lt 21 (by decide))) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 42) (by decide) e.symm
        (ChartAC.refuted 42 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 43) (by decide) e.symm
        (ChartAC.refuted 43 (G.degree h) (by decide) (by decide) hD)

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub44
