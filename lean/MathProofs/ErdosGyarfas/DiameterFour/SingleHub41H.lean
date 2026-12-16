import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H.Normalize
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H.Labelling
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H.Certificates

/-!
# A single hub at order 41: two edges inside layer three and one fold

At order `41`, with no `C₄` and no `C₈`, no far vertex lies on a `C₆` (`SingleHubHex41`), so every
far root is tight (`SingleHubRim.farTight_of_no_far_c6`) and satisfies `horiz₃ + b₄ = 5` with
`horiz₃` even and `b₄ ≤ 2` (`SingleHubRim.surplus_four_le_two`). Hence `horiz₃ = 4` and `b₄ = 1`:
two edges inside layer three and one rim fold in branch `C`.

After normalizing the fold to `{18, 20}`, the two horizontal edges normalize under the
`256`-element stabilizer `{treeAut code | code < 256}` (`SingleHub41H.Normalize`) to one of `49`
feasible orbit representatives, each refuted across all C-rim hub positions and all hub degrees by
a single kernel-checked hub-independent certificate (`SingleHub41H.Certificates`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H

open SimpleGraph Finset RootedTree SingleHubFar SingleHub42H

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem not_adj_far_branch_of_tight {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) {i j : ℕ}
    (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hij : anc i = anc j) (hA : anc i ≠ 3) : ¬G.Adj (f i) (f j) := by
  obtain ⟨-, h2, -, -⟩ := tight (hF.far_anc hi hi' hA)
  have di := hF.tree.dist_anc C.conn hi hi'
  have dj := hF.tree.dist_anc C.conn hj hj'
  rw [← hij] at dj
  exact not_adj_of_horiz_eq_zero h2 di dj

private theorem not_adj_hub_far_of_core {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hA : anc l ≠ 3) :
    ¬G.Adj (f l) h := by
  intro hlh
  have e := hF.far_anc hl hl' hA
  have t := dist_le_dist_add C.conn (f (anc l)) (f l) h
  rw [hF.tree.dist_anc C.conn hl hl', SimpleGraph.dist_eq_one_iff_adj.mpr hlh,
    SimpleGraph.dist_comm] at t
  omega

/-- Refute a far-root tree whose fold is at `{18, 20}` and whose two horizontal edges are one of
the `49` certified orbits. -/
theorem false_of_orbit {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) (hn : Fintype.card V = 41) (h4 : horiz G x 3 = 4)
    {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20))
    {a₁ b₁ a₂ b₂ : ℕ} (hmem : ((a₁, b₁), (a₂, b₂)) ∈ orbits)
    (hab₁ : G.Adj (f a₁) (f b₁)) (hab₂ : G.Adj (f a₂) (f b₂)) : False := by
  obtain ⟨ha₁, h₁, hb₁, ha₂, h₂, hb₂, hne⟩ := orbits_valid _ hmem
  obtain ⟨hfeas, g, -, hErange, hE, hCl, hRim, hfar⟩ :=
    exists_labels C hF h4 ha₁ h₁ hb₁ ha₂ h₂ hb₂ hne hab₁ hab₂ dr hr18 hr20
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hF.far
  obtain ⟨q, hqh, hq⟩ := exists_parent C.conn x (v := h) (by omega : 0 < G.dist x h)
  obtain ⟨l, hl, hl', rfl⟩ := hF.tree.cover₃ C.conn (by omega : G.dist x q = 3)
  have hlC : anc l = 3 := by
    by_contra hA
    exact not_adj_hub_far_of_core C hF hl hl' hA hqh
  have hl18 : 18 ≤ l := by
    interval_cases l <;> simp_all [anc]
  obtain ⟨j, hj, hgh⟩ := hRim l hl hl' h hqh hxh
  have hp : rimLabel a₁ b₁ a₂ b₂ l j ∈ hubs a₁ b₁ a₂ b₂ := mem_hubs hfeas hl18 hl' hj
  have hspec : ((a₁, b₁), (a₂, b₂)) ∈ orbitSpecs := hmem
  exact C.false_of_chart_labels_init0 hn g hErange hE hCl hfar
    (rimLabel_lt ha₁ h₁ hb₁ ha₂ h₂ hb₂ hfeas hl hl' hj) hgh.symm
    (refuted a₁ b₁ a₂ b₂ (rimLabel a₁ b₁ a₂ b₂ l j) (G.degree h) hspec hp)

/-- Apply `treeAut code` (`code < 256`) preserving the fold `{18, 20}` to map two horizontal edges
to a certified orbit. -/
private theorem false_of_mapsPair {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) (hn : Fintype.card V = 41) (h4 : horiz G x 3 = 4)
    {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20))
    (e₁ e₂ : ℕ × ℕ) (he₁ : G.Adj (f e₁.1) (f e₁.2)) (he₂ : G.Adj (f e₂.1) (f e₂.2))
    (code : ℕ) (hcode : code < 256) (rep : (ℕ × ℕ) × (ℕ × ℕ)) (hrep : rep ∈ orbits)
    (hm : mapsPair (treeAut code) rep e₁ e₂) : False := by
  let f' := f ∘ treeAut code
  have hF' : FarTree G h x f' :=
    SingleHub44.farTree_comp_ac hF (isAut_treeAut code) (presFar_treeAut code)
  have hfold' : G.Adj r (f' 18) ∧ G.Adj r (f' 20) := by
    rcases presFold_treeAut code hcode with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by change G.Adj r (f (treeAut code 18)); rw [e1]; exact hr18,
             by change G.Adj r (f (treeAut code 20)); rw [e2]; exact hr20⟩
    · exact ⟨by change G.Adj r (f (treeAut code 18)); rw [e1]; exact hr20,
             by change G.Adj r (f (treeAut code 20)); rw [e2]; exact hr18⟩
  have adj_of : ∀ {p q a b : ℕ}, G.Adj (f a) (f b) →
      mapsEdge (treeAut code) p q a b → G.Adj (f' p) (f' q) := by
    intro p q a b hab hme
    rcases hme with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change G.Adj (f (treeAut code p)) (f (treeAut code q)); rw [h1, h2]; exact hab
    · change G.Adj (f (treeAut code p)) (f (treeAut code q)); rw [h1, h2]; exact hab.symm
  rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · exact false_of_orbit C hF' hn h4 dr hfold'.1 hfold'.2 hrep (adj_of he₁ m1) (adj_of he₂ m2)
  · exact false_of_orbit C hF' hn h4 dr hfold'.1 hfold'.2 hrep (adj_of he₂ m1) (adj_of he₁ m2)

/-- Extract a second distinct ordered eligible horizontal edge `(c, d) ≠ (p₀, q₀)`. -/
private theorem exists_other_horizontal {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (h4 : horiz G x 3 = 4)
    (p₀ q₀ : ℕ) :
    ∃ c d, 10 ≤ c ∧ c < d ∧ d < 22 ∧ (c, d) ≠ (p₀, q₀) ∧
      (anc c ≠ anc d ∨ anc c = 3) ∧ G.Adj (f c) (f d) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h₁, hb₁, ha₂, h₂, hb₂, hne, hadj₁, hadj₂⟩ :=
    SingleHub42H.exists_two_horizontal C.conn hF.tree h4
  have elig : ∀ {a b}, 10 ≤ a → a < 22 → 10 ≤ b → b < 22 → G.Adj (f a) (f b) →
      anc a ≠ anc b ∨ anc a = 3 := by
    intro a b ha ha' hb hb' hab
    by_cases he : anc a = anc b
    · by_cases hC : anc a = 3
      · exact Or.inr hC
      · exact absurd hab (not_adj_far_branch_of_tight C tight hF ha ha' hb hb' he hC)
    · exact Or.inl he
  by_cases h1 : (a₁, b₁) = (p₀, q₀)
  · exact ⟨a₂, b₂, ha₂, h₂, hb₂, fun h2 => hne (h1.trans h2.symm),
      elig ha₂ (by omega) (by omega) hb₂ hadj₂, hadj₂⟩
  · exact ⟨a₁, b₁, ha₁, h₁, hb₁, h1, elig ha₁ (by omega) (by omega) hb₁ hadj₁, hadj₁⟩

private theorem anc_ne_three_of_lt_18 : ∀ k < 18, 10 ≤ k → anc k ≠ 3 := by decide

private theorem lt_18_of_anc_ne_three : ∀ k < 22, 10 ≤ k → anc k ≠ 3 → k < 18 := by decide

private theorem ab_bounds_of_anc {a b : ℕ} (ha : 10 ≤ a) (hab : a < b) (hb : b < 22)
    (_ : anc a ≠ 3) (hbB : anc b ≠ 3) (hne : anc a ≠ anc b) :
    a < 14 ∧ 14 ≤ b ∧ b < 18 := by
  unfold anc at hbB hne
  split_ifs at hbB hne <;> omega

/-- Case 1: at least one horizontal edge joins branches `A` and `B`. -/
private theorem false_of_AB_edge {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (hn : Fintype.card V = 41)
    (h4 : horiz G x 3 = 4) {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18))
    (hr20 : G.Adj r (f 20)) {a b : ℕ} (ha : 10 ≤ a) (hab : a < b) (hb : b < 22)
    (haA : anc a ≠ 3) (hbB : anc b ≠ 3) (hne : anc a ≠ anc b) (hadj : G.Adj (f a) (f b)) : False := by
  obtain ⟨ha14, hb14, hb18⟩ := ab_bounds_of_anc ha hab hb haA hbB hne
  obtain ⟨hcode, hm⟩ := normAB_ok ha ha14 hb14 hb18
  generalize normAB a b = ncode at hcode hm
  let f' := f ∘ treeAut ncode
  have hF' : FarTree G h x f' :=
    SingleHub44.farTree_comp_ac hF (isAut_treeAut _) (presFar_treeAut _)
  have hfold' : G.Adj r (f' 18) ∧ G.Adj r (f' 20) := by
    rcases presFold_treeAut _ hcode with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by change G.Adj r (f (treeAut _ 18)); rw [e1]; exact hr18,
             by change G.Adj r (f (treeAut _ 20)); rw [e2]; exact hr20⟩
    · exact ⟨by change G.Adj r (f (treeAut _ 18)); rw [e1]; exact hr20,
             by change G.Adj r (f (treeAut _ 20)); rw [e2]; exact hr18⟩
  have h1014 : G.Adj (f' 10) (f' 14) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (treeAut _ 10)) (f (treeAut _ 14)); rw [e1, e2]; exact hadj
    · change G.Adj (f (treeAut _ 10)) (f (treeAut _ 14)); rw [e1, e2]; exact hadj.symm
  obtain ⟨c, d, hc, hcd, hd, hnec, helig, hcdadj⟩ :=
    exists_other_horizontal C tight hF' h4 10 14
  obtain ⟨hcd1, hcd2, hcd3⟩ := findAB_ok hc hcd hd helig hnec
  rcases hres : findAB c d with ⟨code, rep⟩
  rw [hres] at hcd1 hcd2 hcd3
  exact false_of_mapsPair C hF' hn h4 dr hfold'.1 hfold'.2 (10, 14) (c, d) h1014 hcdadj
    code hcd1 rep hcd2 hcd3

/-- Case 2: at least one horizontal edge joins a far branch to `18` or `20`. -/
private theorem false_of_AC18_edge {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (hn : Fintype.card V = 41)
    (h4 : horiz G x 3 = 4) {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18))
    (hr20 : G.Adj r (f 20)) {a b : ℕ} (ha : 10 ≤ a) (ha' : a < 18)
    (hb : b = 18 ∨ b = 20) (hadj : G.Adj (f a) (f b)) : False := by
  obtain ⟨hcode, hm⟩ := normAC18_ok ha ha' hb
  generalize normAC18 a b = ncode at hcode hm
  let f' := f ∘ treeAut ncode
  have hF' : FarTree G h x f' :=
    SingleHub44.farTree_comp_ac hF (isAut_treeAut _) (presFar_treeAut _)
  have hfold' : G.Adj r (f' 18) ∧ G.Adj r (f' 20) := by
    rcases presFold_treeAut _ hcode with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by change G.Adj r (f (treeAut _ 18)); rw [e1]; exact hr18,
             by change G.Adj r (f (treeAut _ 20)); rw [e2]; exact hr20⟩
    · exact ⟨by change G.Adj r (f (treeAut _ 18)); rw [e1]; exact hr20,
             by change G.Adj r (f (treeAut _ 20)); rw [e2]; exact hr18⟩
  have h1018 : G.Adj (f' 10) (f' 18) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (treeAut _ 10)) (f (treeAut _ 18)); rw [e1, e2]; exact hadj
    · change G.Adj (f (treeAut _ 10)) (f (treeAut _ 18)); rw [e1, e2]; exact hadj.symm
  obtain ⟨c, d, hc, hcd, hd, hnec, helig, hcdadj⟩ :=
    exists_other_horizontal C tight hF' h4 10 18
  by_cases hC2 : anc c = 3 ∨ anc d = 3
  · have hfeas := feasible_of_fold C hF' (by decide) (by decide) (by decide) hc hcd hd
      (Ne.symm hnec) h1018 hcdadj dr hfold'.1 hfold'.2
    obtain ⟨hcd1, hcd2, hcd3⟩ := findAC18_ok hc hcd hd hC2 hnec hfeas
    rcases hres : findAC18 c d with ⟨code, rep⟩
    rw [hres] at hcd1 hcd2 hcd3
    exact false_of_mapsPair C hF' hn h4 dr hfold'.1 hfold'.2 (10, 18) (c, d) h1018 hcdadj
      code hcd1 rep hcd2 hcd3
  · rw [not_or] at hC2
    exact false_of_AB_edge C tight hF' hn h4 dr hfold'.1 hfold'.2 hc hcd hd hC2.1 hC2.2
      (helig.resolve_right hC2.1) hcdadj

/-- Case 3: at least one horizontal edge joins a far branch to `19` or `21`. -/
private theorem false_of_AC19_edge {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (hn : Fintype.card V = 41)
    (h4 : horiz G x 3 = 4) {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18))
    (hr20 : G.Adj r (f 20)) {a b : ℕ} (ha : 10 ≤ a) (ha' : a < 18)
    (hb : b = 19 ∨ b = 21) (hadj : G.Adj (f a) (f b)) : False := by
  obtain ⟨hcode, hm⟩ := normAC19_ok ha ha' hb
  generalize normAC19 a b = ncode at hcode hm
  let f' := f ∘ treeAut ncode
  have hF' : FarTree G h x f' :=
    SingleHub44.farTree_comp_ac hF (isAut_treeAut _) (presFar_treeAut _)
  have hfold' : G.Adj r (f' 18) ∧ G.Adj r (f' 20) := by
    rcases presFold_treeAut _ hcode with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by change G.Adj r (f (treeAut _ 18)); rw [e1]; exact hr18,
             by change G.Adj r (f (treeAut _ 20)); rw [e2]; exact hr20⟩
    · exact ⟨by change G.Adj r (f (treeAut _ 18)); rw [e1]; exact hr20,
             by change G.Adj r (f (treeAut _ 20)); rw [e2]; exact hr18⟩
  have h1019 : G.Adj (f' 10) (f' 19) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (treeAut _ 10)) (f (treeAut _ 19)); rw [e1, e2]; exact hadj
    · change G.Adj (f (treeAut _ 10)) (f (treeAut _ 19)); rw [e1, e2]; exact hadj.symm
  obtain ⟨c, d, hc, hcd, hd, hnec, helig, hcdadj⟩ :=
    exists_other_horizontal C tight hF' h4 10 19
  by_cases hC2 : anc c = 3 ∨ anc d = 3
  · by_cases h18 : anc c ≠ 3 ∧ (d = 18 ∨ d = 20)
    · have hc18 : c < 18 := lt_18_of_anc_ne_three c (by omega) hc h18.1
      exact false_of_AC18_edge C tight hF' hn h4 dr hfold'.1 hfold'.2 hc hc18 h18.2 hcdadj
    · obtain ⟨hcd1, hcd2, hcd3⟩ := findAC19_ok hc hcd hd hC2 hnec h18
      rcases hres : findAC19 c d with ⟨code, rep⟩
      rw [hres] at hcd1 hcd2 hcd3
      exact false_of_mapsPair C hF' hn h4 dr hfold'.1 hfold'.2 (10, 19) (c, d) h1019 hcdadj
        code hcd1 rep hcd2 hcd3
  · rw [not_or] at hC2
    exact false_of_AB_edge C tight hF' hn h4 dr hfold'.1 hfold'.2 hc hcd hd hC2.1 hC2.2
      (helig.resolve_right hC2.1) hcdadj

/-- **Order 41, two horizontal edges and one fold.** A tight far root at order `41` cannot have
`horiz₃ = 4` and `b₄ = 1`. -/
theorem false_of_two_horiz_fold {h x : V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hn : Fintype.card V = 41)
    (hx : G.dist h x = 4) (h4 : horiz G x 3 = 4) (hb4 : surplus G x 4 = 1) : False := by
  obtain ⟨f, hF⟩ := SingleHubRim.exists_farTree_of_tight C tight hx
  obtain ⟨r, dr, nr⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
  obtain ⟨p₁, p₂, hp, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt nr
  obtain ⟨i₁, hi₁, hi₁', rfl⟩ := hF.tree.cover₃ C.conn dp₁
  obtain ⟨j₁, hj₁, hj₁', rfl⟩ := hF.tree.cover₃ C.conn dp₂
  have hij₁ : i₁ ≠ j₁ := fun e => hp (congrArg f e)
  have hf := SingleHubRim.fold_labels_of_tight C tight hF dr hi₁ hi₁' hj₁ hj₁' hij₁ a₁ a₂
  obtain ⟨σ, hσ, h1, h2', hm⟩ :=
    SingleHub44.normalize_Cn i₁ j₁ hi₁' hi₁ hj₁' hj₁ hij₁ hf.1 hf.2.1 hf.2.2
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := SingleHub44.farTree_comp hF hσ h1 h2'
  have ar : G.Adj r (f' 18) ∧ G.Adj r (f' 20) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨by change G.Adj r (f (σ 18)); rw [e1]; exact a₁,
             by change G.Adj r (f (σ 20)); rw [e2]; exact a₂⟩
    · exact ⟨by change G.Adj r (f (σ 18)); rw [e1]; exact a₂,
             by change G.Adj r (f (σ 20)); rw [e2]; exact a₁⟩
  obtain ⟨u₁, v₁, u₂, v₂, hu₁, huv₁, hv₁, hu₂, huv₂, hv₂, hne, hadj₁, hadj₂⟩ :=
    SingleHub42H.exists_two_horizontal C.conn hF'.tree h4
  have elig : ∀ {a b}, 10 ≤ a → a < b → b < 22 → G.Adj (f' a) (f' b) →
      anc a ≠ anc b ∨ anc a = 3 := by
    intro a b ha hab hb habadj
    by_cases he : anc a = anc b
    · by_cases hC : anc a = 3
      · exact Or.inr hC
      · exact absurd habadj (not_adj_far_branch_of_tight C tight hF' ha (by omega) (by omega) hb he hC)
    · exact Or.inl he
  have dispatch_edge : ∀ {a b}, 10 ≤ a → a < b → b < 22 → G.Adj (f' a) (f' b) →
      (18 ≤ a ∧ 18 ≤ b) ∨ False := by
    intro a b ha hab hb habadj
    have hel := elig ha hab hb habadj
    by_cases ha18 : 18 ≤ a
    · exact Or.inl ⟨ha18, by omega⟩
    · right
      have ha18' : a < 18 := by omega
      by_cases hb18 : 18 ≤ b
      · have hb_cases : (b = 18 ∨ b = 20) ∨ (b = 19 ∨ b = 21) := by omega
        rcases hb_cases with hb18' | hb19'
        · exact false_of_AC18_edge C tight hF' hn h4 dr ar.1 ar.2 ha ha18' hb18' habadj
        · exact false_of_AC19_edge C tight hF' hn h4 dr ar.1 ar.2 ha ha18' hb19' habadj
      · have haA : anc a ≠ 3 := anc_ne_three_of_lt_18 a ha18' ha
        have hbB : anc b ≠ 3 := anc_ne_three_of_lt_18 b (by omega) (by omega)
        exact false_of_AB_edge C tight hF' hn h4 dr ar.1 ar.2 ha hab hb haA hbB
          (hel.resolve_right haA) habadj
  rcases dispatch_edge hu₁ huv₁ hv₁ hadj₁ with ⟨hu18, _⟩ | hbot
  · rcases dispatch_edge hu₂ huv₂ hv₂ hadj₂ with ⟨hu28, _⟩ | hbot
    · have hfeas := feasible_of_fold C hF' hu₁ huv₁ hv₁ hu₂ huv₂ hv₂ hne hadj₁ hadj₂ dr ar.1 ar.2
      obtain ⟨hc1, hc2, hc3⟩ := findC_ok hu18 huv₁ hv₁ hu28 huv₂ hv₂ hne hfeas
      rcases hres : findC u₁ v₁ u₂ v₂ with ⟨code, rep⟩
      rw [hres] at hc1 hc2 hc3
      exact false_of_mapsPair C hF' hn h4 dr ar.1 ar.2 (u₁, v₁) (u₂, v₂) hadj₁ hadj₂
        code hc1 rep hc2 hc3
    · exact hbot
  · exact hbot

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H
