import MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H.Normalize
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H.Labelling
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H.Certificates

/-!
# A single hub at order 42: two edges inside layer three and no folds

At order `42`, with no `C₄` and no `C₈`, every far root is tight (`SingleHubHex42`,
`SingleHubRim`) and has `horiz₃ = 4` and `b₄ = 0` (`SingleHub42F`).

This module refutes `horiz₃ = 4`: the two edges inside layer three normalize under the `1024`
rooted-tree automorphisms preserving branch `C` (`SingleHub42H.Normalize`) to one of `29` orbit
representatives (`orbitSpecs`), each refuted across all C-rim hub positions and all odd hub
degrees `5, 7, …, 19` by kernel-checked completion certificates (`SingleHub42H.Certificates`,
`1,400` rows).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The eight odd degrees available to the hub at order `42`. -/
private theorem hub_degree_mem {h : V} (C : SingleHubCore.Core G h) (hn : Fintype.card V = 42) :
    G.degree h ∈ degrees := by
  have heven := C.even_hub_degree
  have hbound := C.one_add_two_mul_le
  rw [hn] at heven hbound
  obtain ⟨k, hk⟩ := heven
  have hd := C.deg
  simp only [degrees, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- No edge joins two vertices of layer three of one far branch at a tight far root. -/
private theorem not_adj_far_branch_of_tight {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) {i j : ℕ}
    (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hij : anc i = anc j) (hA : anc i ≠ 3) : ¬G.Adj (f i) (f j) := by
  obtain ⟨-, h2, -, -⟩ := tight (hF.far_anc hi hi' hA)
  have di := hF.tree.dist_anc C.conn hi hi'
  have dj := hF.tree.dist_anc C.conn hj hj'
  rw [← hij] at dj
  exact not_adj_of_horiz_eq_zero h2 di dj

/-- The hub has no neighbour in layer three of a far branch. -/
private theorem not_adj_hub_far_of_core {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hA : anc l ≠ 3) :
    ¬G.Adj (f l) h := by
  intro hlh
  have e := hF.far_anc hl hl' hA
  have t := dist_le_dist_add C.conn (f (anc l)) (f l) h
  rw [hF.tree.dist_anc C.conn hl hl', SimpleGraph.dist_eq_one_iff_adj.mpr hlh,
    SimpleGraph.dist_comm] at t
  omega

/-- Refute a far-root tree whose two horizontal edges are one of the `29` certified orbits. -/
theorem false_of_orbit {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) (hn : Fintype.card V = 42) (h4 : horiz G x 3 = 4)
    {a₁ b₁ a₂ b₂ : ℕ} (hmem : ((a₁, b₁), (a₂, b₂)) ∈ orbits)
    (hab₁ : G.Adj (f a₁) (f b₁)) (hab₂ : G.Adj (f a₂) (f b₂)) : False := by
  obtain ⟨ha₁, h₁, hb₁, ha₂, h₂, hb₂, hne⟩ := orbits_valid _ hmem
  obtain ⟨g, -, hErange, hE, hCl, hRim, hfar⟩ :=
    exists_labels C hF h4 ha₁ h₁ hb₁ ha₂ h₂ hb₂ hne hab₁ hab₂
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hF.far
  obtain ⟨q, hqh, hq⟩ := exists_parent C.conn x (v := h) (by omega : 0 < G.dist x h)
  obtain ⟨l, hl, hl', rfl⟩ := hF.tree.cover₃ C.conn (by omega : G.dist x q = 3)
  have hlC : anc l = 3 := by
    by_contra hA
    exact not_adj_hub_far_of_core C hF hl hl' hA hqh
  have hl18 : 18 ≤ l := by
    interval_cases l <;> simp_all [anc]
  obtain ⟨j, hj, hgh⟩ := hRim l hl hl' h hqh hxh
  have hp : rimLabel a₁ b₁ a₂ b₂ l j ∈ hubs a₁ b₁ a₂ b₂ := mem_hubs hl18 hl' hj
  have hspec : ((a₁, b₁), (a₂, b₂)) ∈ orbitSpecs := hmem
  exact C.false_of_chart_labels hn g hErange hE hCl hfar
    (rimLabel_lt ha₁ h₁ hb₁ ha₂ h₂ hb₂ hl hl' hj) hgh.symm
    (refuted a₁ b₁ a₂ b₂ (rimLabel a₁ b₁ a₂ b₂ l j) (G.degree h) hspec hp (hub_degree_mem C hn))

/-- Apply an element `treeAut code` to map two given horizontal edges to a certified orbit. -/
private theorem false_of_mapsPair {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) (hn : Fintype.card V = 42) (h4 : horiz G x 3 = 4)
    {e₁ e₂ : ℕ × ℕ} (he₁ : G.Adj (f e₁.1) (f e₁.2)) (he₂ : G.Adj (f e₂.1) (f e₂.2))
    (code : ℕ) (r : (ℕ × ℕ) × (ℕ × ℕ)) (hr : r ∈ orbits)
    (hm : mapsPair (treeAut code) r e₁ e₂) : False := by
  let f' := f ∘ treeAut code
  have hF' : FarTree G h x f' :=
    SingleHub44.farTree_comp_ac hF (isAut_treeAut code) (presFar_treeAut code)
  have adj_of : ∀ {p q a b : ℕ}, G.Adj (f a) (f b) →
      mapsEdge (treeAut code) p q a b → G.Adj (f' p) (f' q) := by
    intro p q a b hab hme
    rcases hme with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change G.Adj (f (treeAut code p)) (f (treeAut code q)); rw [h1, h2]; exact hab
    · change G.Adj (f (treeAut code p)) (f (treeAut code q)); rw [h1, h2]; exact hab.symm
  rcases hm with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · exact false_of_orbit C hF' hn h4 hr (adj_of he₁ m1) (adj_of he₂ m2)
  · exact false_of_orbit C hF' hn h4 hr (adj_of he₂ m1) (adj_of he₁ m2)

/-- Given one horizontal edge `(p₀, q₀)` in a `horiz₃ = 4` tree, extract a second distinct
ordered eligible horizontal edge `(c, d) ≠ (p₀, q₀)`. -/
private theorem exists_other_horizontal {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (h4 : horiz G x 3 = 4)
    (p₀ q₀ : ℕ) :
    ∃ c d, 10 ≤ c ∧ c < d ∧ d < 22 ∧ (c, d) ≠ (p₀, q₀) ∧
      (anc c ≠ anc d ∨ anc c = 3) ∧ G.Adj (f c) (f d) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h₁, hb₁, ha₂, h₂, hb₂, hne, hadj₁, hadj₂⟩ :=
    exists_two_horizontal C.conn hF.tree h4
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

/-- Case 1: at least one horizontal edge joins branches `A` and `B`. -/
private theorem false_of_AB_edge {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (hn : Fintype.card V = 42)
    (h4 : horiz G x 3 = 4) {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hai : anc i ≠ 3) (haj : anc j ≠ 3) (hne : anc i ≠ anc j) (hij : G.Adj (f i) (f j)) : False := by
  obtain ⟨σ, hσ, h1, h2, hm⟩ := SingleHub44.normalize_AB i j hi' hi hj' hj hai haj hne
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := SingleHub44.farTree_comp hF hσ h1 h2
  have h1014 : G.Adj (f' 10) (f' 14) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (σ 10)) (f (σ 14)); rw [e1, e2]; exact hij
    · change G.Adj (f (σ 10)) (f (σ 14)); rw [e1, e2]; exact hij.symm
  obtain ⟨c, d, hc, hcd, hd, hnec, helig, hcdadj⟩ :=
    exists_other_horizontal C tight hF' h4 10 14
  have hok := findAB_ok hc hcd hd helig hnec
  exact false_of_mapsPair C hF' hn h4 h1014 hcdadj (findAB c d).1 (findAB c d).2 hok.1 hok.2

/-- Case 2: at least one horizontal edge joins a far branch and branch `C`. -/
private theorem false_of_AC_edge {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (hn : Fintype.card V = 42)
    (h4 : horiz G x 3 = 4) {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hne : anc i ≠ anc j) (hC : anc i = 3 ∨ anc j = 3) (hij : G.Adj (f i) (f j)) : False := by
  obtain ⟨σ, hσ, h12, hm⟩ := SingleHub44.normalize_AC i j hi' hi hj' hj hne hC
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := SingleHub44.farTree_comp_ac hF hσ h12
  have h1018 : G.Adj (f' 10) (f' 18) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (σ 10)) (f (σ 18)); rw [e1, e2]; exact hij
    · change G.Adj (f (σ 10)) (f (σ 18)); rw [e1, e2]; exact hij.symm
  obtain ⟨c, d, hc, hcd, hd, hnec, helig, hcdadj⟩ :=
    exists_other_horizontal C tight hF' h4 10 18
  by_cases hC2 : anc c = 3 ∨ anc d = 3
  · have hok := findAC_ok hc hcd hd hC2 hnec
    exact false_of_mapsPair C hF' hn h4 h1018 hcdadj (findAC c d).1 (findAC c d).2 hok.1 hok.2
  · rw [not_or] at hC2
    have hne2 : anc c ≠ anc d := helig.resolve_right hC2.1
    exact false_of_AB_edge C tight hF' hn h4 hc (by omega) (by omega) hd hC2.1 hC2.2 hne2 hcdadj

/-- Case 3: at least one horizontal edge joins two siblings of branch `C`. -/
private theorem false_of_Cs_edge {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (hn : Fintype.card V = 42)
    (h4 : horiz G x 3 = 4) {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hijne : i ≠ j) (hai : anc i = 3) (haj : anc j = 3) (hp : par i = par j)
    (hij : G.Adj (f i) (f j)) : False := by
  obtain ⟨σ, hσ, h1, h2, hm⟩ := SingleHub44.normalize_Cs i j hi' hi hj' hj hijne hai haj hp
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := SingleHub44.farTree_comp hF hσ h1 h2
  have h1819 : G.Adj (f' 18) (f' 19) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (σ 18)) (f (σ 19)); rw [e1, e2]; exact hij
    · change G.Adj (f (σ 18)) (f (σ 19)); rw [e1, e2]; exact hij.symm
  obtain ⟨c, d, hc, hcd, hd, hnec, helig, hcdadj⟩ :=
    exists_other_horizontal C tight hF' h4 18 19
  by_cases hC2 : anc c = 3 ∧ anc d = 3
  · have hok := findCs_ok hc hcd hd hC2.1 hC2.2 hnec
    exact false_of_mapsPair C hF' hn h4 h1819 hcdadj (findCs c d).1 (findCs c d).2 hok.1 hok.2
  · by_cases hOne : anc c = 3 ∨ anc d = 3
    · have hne2 : anc c ≠ anc d := by
        intro e; exact hC2 (by rcases hOne with h | h <;> exact ⟨by omega, by omega⟩)
      exact false_of_AC_edge C tight hF' hn h4 hc (by omega) (by omega) hd hne2 hOne hcdadj
    · rw [not_or] at hOne
      have hne2 : anc c ≠ anc d := helig.resolve_right hOne.1
      exact false_of_AB_edge C tight hF' hn h4 hc (by omega) (by omega) hd hOne.1 hOne.2 hne2 hcdadj

/-- Case 4: a horizontal edge joins two non-siblings of branch `C`. -/
private theorem false_of_Cn_edge {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hF : FarTree G h x f) (hn : Fintype.card V = 42)
    (h4 : horiz G x 3 = 4) {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22)
    (hijne : i ≠ j) (hai : anc i = 3) (haj : anc j = 3) (hp : par i ≠ par j)
    (hij : G.Adj (f i) (f j)) : False := by
  obtain ⟨σ, hσ, h1, h2, hm⟩ := SingleHub44.normalize_Cn i j hi' hi hj' hj hijne hai haj hp
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := SingleHub44.farTree_comp hF hσ h1 h2
  have h1820 : G.Adj (f' 18) (f' 20) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj (f (σ 18)) (f (σ 20)); rw [e1, e2]; exact hij
    · change G.Adj (f (σ 18)) (f (σ 20)); rw [e1, e2]; exact hij.symm
  obtain ⟨c, d, hc, hcd, hd, hnec, helig, hcdadj⟩ :=
    exists_other_horizontal C tight hF' h4 18 20
  by_cases hC2 : anc c = 3 ∧ anc d = 3
  · by_cases hpc : par c = par d
    · exact false_of_Cs_edge C tight hF' hn h4 hc (by omega) (by omega) hd
        (by omega) hC2.1 hC2.2 hpc hcdadj
    · have hok := findCn_ok hc hcd hd hC2.1 hC2.2 hpc hnec
      exact false_of_mapsPair C hF' hn h4 h1820 hcdadj (findCn c d).1 (findCn c d).2 hok.1 hok.2
  · by_cases hOne : anc c = 3 ∨ anc d = 3
    · have hne2 : anc c ≠ anc d := by
        intro e; exact hC2 (by rcases hOne with h | h <;> exact ⟨by omega, by omega⟩)
      exact false_of_AC_edge C tight hF' hn h4 hc (by omega) (by omega) hd hne2 hOne hcdadj
    · rw [not_or] at hOne
      have hne2 : anc c ≠ anc d := helig.resolve_right hOne.1
      exact false_of_AB_edge C tight hF' hn h4 hc (by omega) (by omega) hd hOne.1 hOne.2 hne2 hcdadj

/-- **Order 42, two horizontal edges in layer three, no folds.** A tight far root at order `42`
cannot have `horiz₃ = 4`. -/
theorem false_of_two_horiz_tight {h x : V} (C : SingleHubCore.Core G h)
    (tight : SingleHubRim.FarTight G h) (hn : Fintype.card V = 42)
    (hx : G.dist h x = 4) (h4 : horiz G x 3 = 4) : False := by
  obtain ⟨f, hF⟩ := SingleHubRim.exists_farTree_of_tight C tight hx
  obtain ⟨u, v, du, dv, huv⟩ := exists_adj_of_horiz_pos (G := G) (y := x) (i := 3) (by omega)
  obtain ⟨i, hi, hi', rfl⟩ := hF.tree.cover₃ C.conn du
  obtain ⟨j, hj, hj', rfl⟩ := hF.tree.cover₃ C.conn dv
  have hij : i ≠ j := fun e => huv.ne (congrArg f e)
  by_cases ha : anc i = anc j
  · by_cases hC : anc i = 3
    · have haj : anc j = 3 := ha.symm.trans hC
      by_cases hp : par i = par j
      · exact false_of_Cs_edge C tight hF hn h4 hi hi' hj hj' hij hC haj hp huv
      · exact false_of_Cn_edge C tight hF hn h4 hi hi' hj hj' hij hC haj hp huv
    · exact not_adj_far_branch_of_tight C tight hF hi hi' hj hj' ha hC huv
  · by_cases hC : anc i = 3 ∨ anc j = 3
    · exact false_of_AC_edge C tight hF hn h4 hi hi' hj hj' ha hC huv
    · rw [not_or] at hC
      exact false_of_AB_edge C tight hF hn h4 hi hi' hj hj' hC.1 hC.2 ha huv

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H
