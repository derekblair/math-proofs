module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain

/-
  `CCKP43/Defs.lean`: Core definitions (`StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet`),
  Mathlib bridges (`lineGraph.edist ≤ 2`, `Subgraph.IsMatching`), matching vertex set &
  mate involution (`MVerts`, `mate`), list-based simple paths, cycle gluing (`list_to_isCycle`,
  `glue_path_cycle`), and cycle degree ≥ 2 (`isCycle_exists_two_adj`).
-/

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

/-! ### 1. Core Graph, Strong-Clique, and Matching Definitions -/

/-- Two edges `e₁, e₂ : Sym2 V` are strongly adjacent (distance ≤ 2 in `L(G)`). -/
def StrongAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b : V, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)

/-- A finite edge set `C : Finset (Sym2 V)` is a strong clique of `G`. -/
def IsStrongCliqueSet {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ C, e ∈ G.edgeSet) ∧
  (∀ e₁ ∈ C, ∀ e₂ ∈ C, StrongAdj G e₁ e₂)

/-- A finite edge set `M : Finset (Sym2 V)` is an (ordinary) matching of `G`:
    every element is an edge of `G`, and edges sharing a vertex are equal. -/
def IsMatchingSet {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ v : V, v ∈ e₁ → v ∈ e₂ → e₁ = e₂)

/-! ### 2. Mathlib Line-Graph & Subgraph.IsMatching Bridges -/

private lemma strongAdj_of_edist_le_two {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) (hed : G.lineGraph.edist e₁ e₂ ≤ 2) :
    StrongAdj G e₁.1 e₂.1 := by
  have hne_top : G.lineGraph.edist e₁ e₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hw_le : w.length ≤ 2 := Nat.cast_le.mp (hw ▸ hed)
  cases w with
  | nil =>
    rcases e₁ with ⟨⟨u, v⟩, _⟩
    exact ⟨u, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v, Or.inl rfl⟩
  | @cons _ e₃ _ hadj1 w2 =>
    cases w2 with
    | nil =>
      rcases lineGraph_adj_iff_exists.mp hadj1 with ⟨_, v, hv1, hv2⟩
      exact ⟨v, v, hv1, hv2, Or.inl rfl⟩
    | @cons _ e₄ _ hadj2 w3 =>
      cases w3 with
      | nil =>
        rcases lineGraph_adj_iff_exists.mp hadj1 with ⟨_, a, ha1, ha3⟩
        rcases lineGraph_adj_iff_exists.mp hadj2 with ⟨_, b, hb3, hb2⟩
        by_cases hab : a = b
        · exact ⟨a, b, ha1, hb2, Or.inl hab⟩
        · refine ⟨a, b, ha1, hb2, Or.inr ?_⟩
          rcases e₃ with ⟨⟨x, y⟩, hxy⟩
          have hadj_xy : G.Adj x y := hxy
          rcases Sym2.mem_iff.mp ha3 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hb3 with rfl | rfl
          · exact absurd rfl hab
          · exact hadj_xy
          · exact hadj_xy.symm
          · exact absurd rfl hab
      | cons _ _ =>
        simp only [Walk.length_cons] at hw_le
        omega

/-- Exact equivalence between `StrongAdj` and Mathlib's `SimpleGraph.lineGraph` `edist ≤ 2`. -/
theorem strongAdj_iff_lineGraph_edist_le_two {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) :
    StrongAdj G e₁.1 e₂.1 ↔ G.lineGraph.edist e₁ e₂ ≤ 2 := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl | hab⟩
    · by_cases heq : e₁ = e₂
      · subst heq; simp
      · have hadj : G.lineGraph.Adj e₁ e₂ :=
          lineGraph_adj_iff_exists.mpr ⟨heq, a, ha, hb⟩
        exact hadj.toWalk.edist_le.trans (by simp)
    · let e₃ : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
      have ha3 : a ∈ e₃.1 := Sym2.mem_mk_left a b
      have hb3 : b ∈ e₃.1 := Sym2.mem_mk_right a b
      by_cases h13 : e₁ = e₃
      · have hb1 : b ∈ e₁.1 := h13 ▸ hb3
        by_cases h12 : e₁ = e₂
        · subst h12; simp
        · have hadj : G.lineGraph.Adj e₁ e₂ :=
            lineGraph_adj_iff_exists.mpr ⟨h12, b, hb1, hb⟩
          exact hadj.toWalk.edist_le.trans (by simp)
      · by_cases h32 : e₃ = e₂
        · have ha2 : a ∈ e₂.1 := h32 ▸ ha3
          by_cases h12 : e₁ = e₂
          · subst h12; simp
          · have hadj : G.lineGraph.Adj e₁ e₂ :=
              lineGraph_adj_iff_exists.mpr ⟨h12, a, ha, ha2⟩
            exact hadj.toWalk.edist_le.trans (by simp)
        · have hadj13 : G.lineGraph.Adj e₁ e₃ :=
            lineGraph_adj_iff_exists.mpr ⟨h13, a, ha, ha3⟩
          have hadj32 : G.lineGraph.Adj e₃ e₂ :=
            lineGraph_adj_iff_exists.mpr ⟨h32, b, hb3, hb⟩
          let hw : G.lineGraph.Walk e₁ e₂ :=
            Walk.cons hadj13 (Walk.cons hadj32 Walk.nil)
          exact hw.edist_le.trans (by simp [hw])
  · exact strongAdj_of_edist_le_two G e₁ e₂

/-- Bridge from Mathlib's `SimpleGraph.Subgraph.IsMatching` to `IsMatchingSet`. -/
theorem isMatchingSet_of_subgraph_isMatching {V : Type*} {G : SimpleGraph V}
    {S : G.Subgraph} (hS : S.IsMatching) {M : Finset (Sym2 V)}
    (hsub : ∀ e ∈ M, e ∈ S.edgeSet) :
    IsMatchingSet G M := by
  refine ⟨fun e he => S.edgeSet_subset (hsub e he), ?_⟩
  intro e₁ he₁ e₂ he₂ v hv₁ hv₂
  obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hv₂
  have hadj₁ : S.Adj v w₁ := by
    have := hsub e₁ he₁
    rw [hw₁, Subgraph.mem_edgeSet] at this
    exact this
  have hadj₂ : S.Adj v w₂ := by
    have := hsub e₂ he₂
    rw [hw₂, Subgraph.mem_edgeSet] at this
    exact this
  rw [hw₁, hw₂, hS.eq_of_adj_left hadj₁ hadj₂]

/-- Vertex set `V(M)` covered by a finite edge set `M`. -/
noncomputable def MVerts {V : Type*} (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

lemma mem_MVerts_iff {V : Type*} {M : Finset (Sym2 V)} {v : V} :
    v ∈ MVerts M ↔ ∃ e ∈ M, v ∈ e := by
  simp only [MVerts, Finset.mem_biUnion, Sym2.mem_toFinset]

/-- Converse bridge: any `IsMatchingSet G M` induces a `G.Subgraph` satisfying `Subgraph.IsMatching`
    with exact edge set `(M : Set (Sym2 V))`. -/
theorem exists_subgraph_isMatching_of_isMatchingSet {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) :
    ∃ S : G.Subgraph, S.IsMatching ∧ S.edgeSet = (M : Set (Sym2 V)) := by
  refine ⟨{
    verts := (MVerts M : Set V)
    Adj := fun u v => s(u, v) ∈ M
    adj_sub := fun h => hM.1 _ h
    edge_vert := fun h => mem_MVerts_iff.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩
    symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  }, ?_, ?_⟩
  · intro v hv
    obtain ⟨e, he, hve⟩ := mem_MVerts_iff.mp (Finset.mem_coe.mp hv)
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
    refine ⟨w, by simpa [← hw] using he, fun u hu => ?_⟩
    have heq := hM.2 s(v, u) hu e he v (Sym2.mem_mk_left v u) hve
    rw [hw, Sym2.eq_iff] at heq
    rcases heq with ⟨_, hwu⟩ | ⟨_, hvu⟩
    · exact hwu
    · exact False.elim (G.ne_of_adj (hM.1 _ hu) hvu.symm)
  · ext e
    induction e using Sym2.ind with
    | _ u v => simp [Subgraph.mem_edgeSet]

/-! ### 3. Matching Mate Involution and Subset / Strong-Adjacency Helpers -/

/-- Total mate function on `V`: for `v ∈ MVerts M`, `mate M v` is its unique `M`-partner. -/
noncomputable def mate {V : Type*} (M : Finset (Sym2 V)) (v : V) : V :=
  if h : ∃ w, s(v, w) ∈ M then Classical.choose h else v

lemma mate_spec {V : Type*} {M : Finset (Sym2 V)}
    {v : V} (hv : v ∈ MVerts M) :
    s(v, mate M v) ∈ M := by
  obtain ⟨e, he, hve⟩ := mem_MVerts_iff.mp hv
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
  have hex : ∃ w', s(v, w') ∈ M := ⟨w, hw ▸ he⟩
  unfold mate
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma mate_adj {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {v : V} (hv : v ∈ MVerts M) :
    G.Adj v (mate M v) :=
  G.mem_edgeSet.mp (hM.1 _ (mate_spec hv))

lemma mate_ne {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {v : V} (hv : v ∈ MVerts M) :
    mate M v ≠ v :=
  (G.ne_of_adj (mate_adj hM hv)).symm

lemma mate_mem_MVerts {V : Type*} {M : Finset (Sym2 V)}
    {v : V} (hv : v ∈ MVerts M) :
    mate M v ∈ MVerts M :=
  mem_MVerts_iff.mpr ⟨s(v, mate M v), mate_spec hv, Sym2.mem_mk_right _ _⟩

lemma mate_eq_iff {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {u v : V} :
    s(u, v) ∈ M ↔ u ∈ MVerts M ∧ mate M u = v := by
  constructor
  · intro huv
    have hu : u ∈ MVerts M := mem_MVerts_iff.mpr ⟨_, huv, Sym2.mem_mk_left u v⟩
    refine ⟨hu, ?_⟩
    have heq := hM.2 _ (mate_spec hu) _ huv u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact False.elim (mate_ne hM hu h)
  · rintro ⟨hu, rfl⟩
    exact mate_spec hu

lemma mate_mate {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {v : V} (hv : v ∈ MVerts M) :
    mate M (mate M v) = v := by
  have hspec : s(mate M v, v) ∈ M := by
    rw [Sym2.eq_swap]
    exact mate_spec hv
  exact ((mate_eq_iff hM).mp hspec).2

lemma mate_injOn {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) :
    Set.InjOn (mate M) (MVerts M : Set V) := by
  intro u hu v hv heq
  calc
    u = mate M (mate M u) := (mate_mate hM hu).symm
    _ = mate M (mate M v) := by rw [heq]
    _ = v := mate_mate hM hv

lemma same_edge_iff {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {u v : V} (hu : u ∈ MVerts M) (hv : v ∈ MVerts M) :
    s(u, mate M u) = s(v, mate M v) ↔ u = v ∨ u = mate M v := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, mate_mate hM hv⟩

lemma mate_of_subset {V : Type*} {G : SimpleGraph V} {M M' : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hsub : M' ⊆ M) {v : V} (hv : v ∈ MVerts M') :
    mate M' v = mate M v := by
  have hspec : s(v, mate M' v) ∈ M := hsub (mate_spec hv)
  exact ((mate_eq_iff hM).mp hspec).2.symm

lemma IsMatchingSet.subset {V : Type*} {G : SimpleGraph V} {M M' : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hsub : M' ⊆ M) : IsMatchingSet G M' :=
  ⟨fun e he => hM.1 e (hsub he), fun e₁ he₁ e₂ he₂ => hM.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

lemma IsStrongCliqueSet.subset {V : Type*} {G : SimpleGraph V} {C C' : Finset (Sym2 V)}
    (hC : IsStrongCliqueSet G C) (hsub : C' ⊆ C) : IsStrongCliqueSet G C' :=
  ⟨fun e he => hC.1 e (hsub he), fun e₁ he₁ e₂ he₂ => hC.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

lemma mem_MVerts_erase_iff {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {x v : V} (hx : x ∈ MVerts M) :
    v ∈ MVerts (M.erase s(x, mate M x)) ↔ v ∈ MVerts M ∧ v ≠ x ∧ v ≠ mate M x := by
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := mem_MVerts_iff.mp hv
    rw [Finset.mem_erase] at he
    refine ⟨mem_MVerts_iff.mpr ⟨e, he.2, hve⟩, ?_, ?_⟩
    · rintro rfl
      exact he.1 (hM.2 e he.2 _ (mate_spec hx) v hve (Sym2.mem_mk_left _ _))
    · rintro rfl
      exact he.1 (hM.2 e he.2 _ (mate_spec hx) (mate M x) hve (Sym2.mem_mk_right _ _))
  · rintro ⟨hv, hnx, hnx'⟩
    obtain ⟨e, he, hve⟩ := mem_MVerts_iff.mp hv
    refine mem_MVerts_iff.mpr ⟨e, Finset.mem_erase.mpr ⟨?_, he⟩, hve⟩
    intro heq
    rw [heq, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact hnx rfl
    · exact hnx' rfl

lemma strongAdj_matching_edges {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    {u v : V} (hu : u ∈ MVerts M) (hv : v ∈ MVerts M)
    (hne : s(u, mate M u) ≠ s(v, mate M v)) :
    G.Adj u v ∨ G.Adj u (mate M v) ∨ G.Adj (mate M u) v ∨ G.Adj (mate M u) (mate M v) := by
  obtain ⟨a, b, ha, hb, hab⟩ :=
    hS.2 s(u, mate M u) (mate_spec hu) s(v, mate M v) (mate_spec hv)
  rcases hab with rfl | hadj
  · exact False.elim (hne (hM.2 _ (mate_spec hu) _ (mate_spec hv) a ha hb))
  · rw [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr (Or.inl hadj))
    · exact Or.inr (Or.inr (Or.inr hadj))


end

end KGen.CCKP43M
