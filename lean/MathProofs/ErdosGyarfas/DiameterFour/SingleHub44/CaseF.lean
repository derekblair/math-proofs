import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.Cases

/-!
# A single hub at order 44: the two-fold chart

With no horizontal edge and rim surplus two, there are two folds. They share exactly one parent;
after a tree automorphism their parent pairs are `18, 20` and `18, 21`, which is chart F.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub44

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two folds with the same two parents close a C4. -/
theorem false_of_same_folds {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) {r₁ r₂ : V} (hr : r₁ ≠ r₂)
    (a₁ : G.Adj r₁ (f 18)) (a₂ : G.Adj r₁ (f 20))
    (b₁ : G.Adj r₂ (f 18)) (b₂ : G.Adj r₂ (f 20)) : False := by
  have hn : f 18 ≠ f 20 := fun e => by have := hF.tree.inj 18 (by decide) 20 (by decide) e; omega
  exact H.no4 (hasCycleOfLength_four a₁ b₁.symm b₂ a₂.symm hr hn)

/-- Complementary folds on the K2,2 of branch C close a C8. -/
theorem false_of_disjoint_folds {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4)
    (hr : r₁ ≠ r₂) (a₁ : G.Adj r₁ (f 18)) (a₂ : G.Adj r₁ (f 20))
    (b₁ : G.Adj r₂ (f 19)) (b₂ : G.Adj r₂ (f 21)) : False := by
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
  exact H.no8 (hasCycleOfLength_eight a₁ (hF.tree.adj 18 (by decide) (by decide)).symm
    (hF.tree.adj 19 (by decide) (by decide)) b₁.symm b₂
    (hF.tree.adj 21 (by decide) (by decide)).symm (hF.tree.adj 20 (by decide) (by decide))
    a₂.symm (by
      change List.Nodup [r₁, f 18, f 8, f 19, r₂, f 21, f 9, f 20]
      nodup_by neq_at (G.dist x)))

/-- Refute chart F once the two folds have parent pairs `18,20` and `18,21`. -/
theorem false_of_F_chart {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h) (hF : FarTree G h x f)
    (hn : Fintype.card V = 44) (h0 : horiz G x 3 = 0) {r₁ r₂ : V}
    (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂)
    (a118 : G.Adj r₁ (f 18)) (a120 : G.Adj r₁ (f 20))
    (a218 : G.Adj r₂ (f 18)) (a221 : G.Adj r₂ (f 21)) : False := by
  have flat : ∀ {l : ℕ}, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w ≠ 3 := by
    intro l hl hl' w hw hd
    exact not_adj_of_horiz_eq_zero h0 ((hF.tree.dist l hl').trans (lay_three l hl' hl)) hd hw
  have cl18 : ∀ w, G.Adj (f 18) w → w = f (par 18) ∨ w = r₁ ∨ w = r₂ :=
    hF.tree.rim_three (l := 18) (by decide) (by decide) (cubic_tree H hF (by decide))
      a118.symm a218.symm (by omega) (by omega) hr
  have fl20 : ∀ w, G.Adj (f 20) w → G.dist x w = 3 → w = r₁ := by
    intro w hw hd
    exact absurd hd (flat (by decide) (by decide) w hw)
  obtain ⟨r42, a42, d42, cl20⟩ := hF.tree.rim_one H.conn (l := 20) (by decide) (by decide)
    (cubic_tree H hF (by decide)) a120.symm (by omega) fl20
  have fl21 : ∀ w, G.Adj (f 21) w → G.dist x w = 3 → w = r₂ := by
    intro w hw hd
    exact absurd hd (flat (by decide) (by decide) w hw)
  obtain ⟨r43, a43, d43, cl21⟩ := hF.tree.rim_one H.conn (l := 21) (by decide) (by decide)
    (cubic_tree H hF (by decide)) a221.symm (by omega) fl21
  have rim_other : ∀ {l : ℕ}, 10 ≤ l → l < 22 → l ≠ 18 → l ≠ 20 → l ≠ 21 →
      ∃ r r', G.Adj (f l) r ∧ G.Adj (f l) r' ∧ G.dist x r = 4 ∧ G.dist x r' = 4 ∧
        ∀ w, G.Adj (f l) w → w = f (par l) ∨ w = r ∨ w = r' := by
    intro l hl hl' _ _ _
    exact hF.tree.rim_two H.conn hl hl' (cubic_tree H hF hl') (flat hl hl')
  obtain ⟨r22, r23, a22, a23, d22, d23, cl10⟩ := rim_other (l := 10) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r24, r25, a24, a25, d24, d25, cl11⟩ := rim_other (l := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r26, r27, a26, a27, d26, d27, cl12⟩ := rim_other (l := 12) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r28, r29, a28, a29, d28, d29, cl13⟩ := rim_other (l := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r30, r31, a30, a31, d30, d31, cl14⟩ := rim_other (l := 14) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r32, r33, a32, a33, d32, d33, cl15⟩ := rim_other (l := 15) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r34, r35, a34, a35, d34, d35, cl16⟩ := rim_other (l := 16) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r36, r37, a36, a37, d36, d37, cl17⟩ := rim_other (l := 17) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r40, r41, a40, a41, d40, d41, cl19⟩ := rim_other (l := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
  let g : ℕ → V := fun i => [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9,
    f 10, f 11, f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20, f 21,
    r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r₁, r₂,
    r40, r41, r42, r43].getD i x
  have hg : ∀ i < 22, g i = f i := by intro i hi; interval_cases i <;> rfl
  have hErange : ∀ e ∈ ChartF.E, e.1 < 44 ∧ e.2 < 44 := by decide
  have hE : ∀ e ∈ ChartF.E, G.Adj (g e.1) (g e.2) := by
    intro e he
    change e ∈ tree ++ ChartF.X at he
    rcases List.mem_append.mp he with ht | hx
    · exact hF.tree.tree_adj hg e ht
    · simp only [ChartF.X, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35,
        a36, a37, a118.symm, a218.symm, a40, a41, a120.symm, a42, a221.symm, a43]
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ ChartF.E ∨ (j, i) ∈ ChartF.E) ∧ w = g j := by
    have htreeE : ∀ j < 22, 0 < j → (par j, j) ∈ ChartF.E := fun j hj h0' =>
      List.mem_append_left _ (mem_tree j hj h0')
    have closed0 := hF.tree.closed (E := ChartF.E) hg htreeE
    intro i hi w hw
    simp only [cl, List.mem_range] at hi
    by_cases hi10 : i < 10
    · exact closed0 i hi10 w hw
    have il : 10 ≤ i := by omega
    interval_cases i
    · rcases cl10 w hw with rfl | rfl | rfl
      exacts [⟨4, by decide, rfl⟩, ⟨22, by decide, rfl⟩, ⟨23, by decide, rfl⟩]
    · rcases cl11 w hw with rfl | rfl | rfl
      exacts [⟨4, by decide, rfl⟩, ⟨24, by decide, rfl⟩, ⟨25, by decide, rfl⟩]
    · rcases cl12 w hw with rfl | rfl | rfl
      exacts [⟨5, by decide, rfl⟩, ⟨26, by decide, rfl⟩, ⟨27, by decide, rfl⟩]
    · rcases cl13 w hw with rfl | rfl | rfl
      exacts [⟨5, by decide, rfl⟩, ⟨28, by decide, rfl⟩, ⟨29, by decide, rfl⟩]
    · rcases cl14 w hw with rfl | rfl | rfl
      exacts [⟨6, by decide, rfl⟩, ⟨30, by decide, rfl⟩, ⟨31, by decide, rfl⟩]
    · rcases cl15 w hw with rfl | rfl | rfl
      exacts [⟨6, by decide, rfl⟩, ⟨32, by decide, rfl⟩, ⟨33, by decide, rfl⟩]
    · rcases cl16 w hw with rfl | rfl | rfl
      exacts [⟨7, by decide, rfl⟩, ⟨34, by decide, rfl⟩, ⟨35, by decide, rfl⟩]
    · rcases cl17 w hw with rfl | rfl | rfl
      exacts [⟨7, by decide, rfl⟩, ⟨36, by decide, rfl⟩, ⟨37, by decide, rfl⟩]
    · rcases cl18 w hw with rfl | rfl | rfl
      exacts [⟨8, by decide, rfl⟩, ⟨38, by decide, rfl⟩, ⟨39, by decide, rfl⟩]
    · rcases cl19 w hw with rfl | rfl | rfl
      exacts [⟨8, by decide, rfl⟩, ⟨40, by decide, rfl⟩, ⟨41, by decide, rfl⟩]
    · rcases cl20 w hw with rfl | rfl | rfl
      exacts [⟨9, by decide, rfl⟩, ⟨38, by decide, rfl⟩, ⟨42, by decide, rfl⟩]
    · rcases cl21 w hw with rfl | rfl | rfl
      exacts [⟨9, by decide, rfl⟩, ⟨39, by decide, rfl⟩, ⟨43, by decide, rfl⟩]
  have hlay : ∀ i < 44, G.dist x (g i) = chartLayer i := by
    intro i hi
    by_cases hi22 : i < 22
    · rw [hg i hi22, hF.tree.dist i hi22]
    have il : 22 ≤ i := by omega
    interval_cases i
    exacts [d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
      d37, dr₁, dr₂, d40, d41, d42, d43]
  have hfar : ∀ i < 44, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    rw [show g 0 = x from hF.tree.root, hlay i hi]
    simp only [cl, List.mem_range, not_lt] at hni
    unfold chartLayer
    split_ifs <;> omega
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hF.far
  obtain ⟨q, hqh, hq⟩ := exists_parent H.conn x (v := h) (by omega : 0 < G.dist x h)
  obtain ⟨l, hl, hl', rfl⟩ := hF.tree.cover₃ H.conn (by omega : G.dist x q = 3)
  have hlC : anc l = 3 := by
    by_contra hA
    exact H.not_adj_hub_far hF hl hl' hA hqh
  have hD := hub_degree_mem H hn
  rcases labels_of_anc_three l hl' hl hlC with rfl | rfl | rfl | rfl
  · rcases cl18 h hqh with e | e | e
    · exact (hub_ne_tree hF.tree hxh (par_lt 18 (by decide))) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 38) (by decide) e.symm
        (ChartF.refuted 38 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 39) (by decide) e.symm
        (ChartF.refuted 39 (G.degree h) (by decide) (by decide) hD)
  · rcases cl19 h hqh with e | e | e
    · exact (hub_ne_tree hF.tree hxh (par_lt 19 (by decide))) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 40) (by decide) e.symm
        (ChartF.refuted 40 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 41) (by decide) e.symm
        (ChartF.refuted 41 (G.degree h) (by decide) (by decide) hD)
  · rcases cl20 h hqh with e | e | e
    · exact (hub_ne_tree hF.tree hxh (par_lt 20 (by decide))) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 38) (by decide) e.symm
        (ChartF.refuted 38 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 42) (by decide) e.symm
        (ChartF.refuted 42 (G.degree h) (by decide) (by decide) hD)
  · rcases cl21 h hqh with e | e | e
    · exact (hub_ne_tree hF.tree hxh (par_lt 21 (by decide))) e
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 39) (by decide) e.symm
        (ChartF.refuted 39 (G.degree h) (by decide) (by decide) hD)
    · exact H.false_of_chart_labels hn g hErange hE hCl hfar (p := 43) (by decide) e.symm
        (ChartF.refuted 43 (G.degree h) (by decide) (by decide) hD)

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub44
