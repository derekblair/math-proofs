/-
  `CCKP43/Defs.lean`: Core definitions (`StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet`),
  Mathlib bridges (`lineGraph.edist ≤ 2`, `Subgraph.IsMatching`), matching vertex set &
  mate involution (`MVerts`, `mate`), list-based simple paths, cycle gluing (`list_to_isCycle`,
  `glue_path_cycle`), and cycle degree ≥ 2 (`isCycle_exists_two_adj`).
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain

namespace CCKP43

open scoped Classical
open SimpleGraph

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

/-! ### 4. List-Based Simple Paths, Cycle Gluing, and Cycle Degree ≥ 2 -/

/-- The list of consecutive edges along a vertex list. -/
def pathEdges {V : Type*} : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: t => s(u, v) :: pathEdges (v :: t)

lemma pathEdges_append_cons {V : Type*} :
    ∀ (P : List V) (hP : P ≠ []) (y : V) (Q : List V),
      pathEdges (P ++ y :: Q) = pathEdges P ++ s(P.getLast hP, y) :: pathEdges (y :: Q)
  | [], hP, _, _ => absurd rfl hP
  | [a], _, y, Q => by simp [pathEdges]
  | a :: b :: t, _, y, Q => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := pathEdges_append_cons (b :: t) hbt y Q
    change s(a, b) :: pathEdges (b :: t ++ y :: Q) =
      s(a, b) :: pathEdges (b :: t) ++ s((b :: t).getLast hbt, y) :: pathEdges (y :: Q)
    rw [ih]
    rfl

lemma mem_of_mem_pathEdges {V : Type*} {P : List V} {e : Sym2 V} {w : V}
    (he : e ∈ pathEdges P) (hw : w ∈ e) : w ∈ P := by
  match P with
  | [] => simp [pathEdges] at he
  | [_] => simp [pathEdges] at he
  | u :: v :: t =>
    simp only [pathEdges, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem u (mem_of_mem_pathEdges he' hw)

lemma mem_pathEdges_endpoints {V : Type*} :
    ∀ {P : List V} {a b : V}, P.Nodup → P.head? = some a → s(a, b) ∈ pathEdges P →
      ∃ t, P = a :: b :: t
  | [], _, _, _, hhead, _ => by simp at hhead
  | [_], _, _, _, _, he => by simp [pathEdges] at he
  | x :: y :: t, a, b, hnd, hhead, he => by
    simp only [List.head?, Option.some.injEq] at hhead
    obtain rfl : x = a := hhead
    change s(x, b) ∈ s(x, y) :: pathEdges (y :: t) at he
    rw [List.mem_cons] at he
    rcases he with heq | he'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨hxy, _⟩
      · exact ⟨t, rfl⟩
      · exfalso
        rw [List.nodup_cons] at hnd
        exact hnd.1 (hxy ▸ List.mem_cons_self)
    · exfalso
      rw [List.nodup_cons] at hnd
      exact hnd.1 (mem_of_mem_pathEdges he' (Sym2.mem_mk_left x b))

lemma mem_pathEdges_of_last {V : Type*} :
    ∀ {P : List V} {r : V} {e : Sym2 V},
      P.Nodup → P.getLast? = some r → e ∈ pathEdges P → r ∈ e →
      ∃ h : pathEdges P ≠ [], e = (pathEdges P).getLast h
  | [], _, _, _, hlast, _, _ => by simp at hlast
  | [_], _, _, _, _, he, _ => by simp [pathEdges] at he
  | [x, y], r, e, _, _, he, _ => by
    simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    exact ⟨List.cons_ne_nil _ _, he⟩
  | x :: y :: z :: t, r, e, hnd, hlast, he, hr => by
    have hlast_yz : (y :: z :: t).getLast? = some r := by
      simpa [List.getLast?] using hlast
    have hr_mem_zt : r ∈ z :: t := by
      have hzt : z :: t ≠ [] := List.cons_ne_nil z t
      have hlast_zt : (z :: t).getLast? = some r := by
        simpa [List.getLast?] using hlast_yz
      rw [List.getLast?_eq_some_getLast hzt, Option.some.injEq] at hlast_zt
      rw [← hlast_zt]
      exact List.getLast_mem hzt
    change e ∈ s(x, y) :: pathEdges (y :: z :: t) at he
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · exfalso
      rw [Sym2.mem_iff] at hr
      rw [List.nodup_cons] at hnd
      have hnd2 := List.nodup_cons.mp hnd.2
      rcases hr with rfl | rfl
      · exact hnd.1 (List.mem_cons_of_mem y hr_mem_zt)
      · exact hnd2.1 hr_mem_zt
    · obtain ⟨hne, heq⟩ := mem_pathEdges_of_last hnd.of_cons hlast_yz he' hr
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      simpa [pathEdges, List.getLast_cons hne] using heq

/-- Definitional last element of a non-empty list `a :: t`. -/
def listEnd {V : Type*} : V → List V → V
  | a, [] => a
  | _, b :: rest => listEnd b rest

lemma listEnd_eq_getLast {V : Type*} :
    ∀ (a : V) (t : List V), listEnd a t = (a :: t).getLast (List.cons_ne_nil a t)
  | _, [] => rfl
  | _, b :: rest => listEnd_eq_getLast b rest

/-- Convert a vertex list forming an `Adj`-chain into a `SimpleGraph.Walk`. -/
def listToWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V), (a :: t).IsChain G.Adj → G.Walk a (listEnd a t)
  | _, [], _ => Walk.nil
  | a, b :: rest, h =>
    have hab : G.Adj a b := (List.isChain_cons_cons.mp h).1
    have ht : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp h).2
    Walk.cons hab (listToWalk b rest ht)

@[simp]
lemma listToWalk_support {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : (a :: t).IsChain G.Adj),
      (listToWalk a t h).support = a :: t
  | a, [], _ => rfl
  | a, b :: rest, h => by
    dsimp [listToWalk, listEnd]
    rw [listToWalk_support b rest (List.isChain_cons_cons.mp h).2]

@[simp]
lemma listToWalk_length {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (t : List V) (h : (a :: t).IsChain G.Adj),
      (listToWalk a t h).length = t.length
  | a, [], _ => rfl
  | a, b :: rest, h => by
    dsimp [listToWalk, listEnd]
    rw [listToWalk_length b rest (List.isChain_cons_cons.mp h).2]

lemma listToWalk_isPath {V : Type*} {G : SimpleGraph V} (a : V) (t : List V)
    (h : (a :: t).IsChain G.Adj) (hnd : (a :: t).Nodup) :
    (listToWalk a t h).IsPath := by
  rw [Walk.isPath_def, listToWalk_support]
  exact hnd

/-- Bridge from a cyclic `List V` to Mathlib's `SimpleGraph.Walk.IsCycle`. -/
theorem list_to_isCycle {V : Type*} {G : SimpleGraph V} (L : List V)
    (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hchain : L.IsChain G.Adj)
    (hclose : G.Adj (L.getLast (by intro h; simp [h] at h3))
                    (L.head (by intro h; simp [h] at h3))) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L.length := by
  match L with
  | [] => simp at h3
  | [_] => simp at h3
  | [_, _] => simp at h3
  | u :: v :: w :: rest =>
    have huv : G.Adj u v := (List.isChain_cons_cons.mp hchain).1
    have hvt : (v :: w :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
    have hnd_u : u ∉ v :: w :: rest := (List.nodup_cons.mp hnd).1
    have hnd_vt : (v :: w :: rest).Nodup := (List.nodup_cons.mp hnd).2
    let q := listToWalk v (w :: rest) hvt
    have hq_path : q.IsPath := listToWalk_isPath v (w :: rest) hvt hnd_vt
    have hclose' : G.Adj (listEnd v (w :: rest)) u := by
      rw [listEnd_eq_getLast]
      exact hclose
    let q' := q.concat hclose'
    have hq'_path : q'.IsPath := (Walk.concat_isPath_iff hclose').mpr ⟨hq_path, by
      dsimp [q]
      rw [listToWalk_support]
      exact hnd_u⟩
    have hnot_edge : s(u, v) ∉ q'.edges := by
      simp only [q', Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (hmem | heq)
      · exact hnd_u (by
          have hs := q.fst_mem_support_of_mem_edges hmem
          dsimp [q] at hs
          rwa [listToWalk_support] at hs)
      · have hvr : v = listEnd v (w :: rest) ∨ v = u := by
          have hmem_uv : v ∈ s(u, v) := Sym2.mem_mk_right u v
          rw [heq, Sym2.mem_iff] at hmem_uv
          exact hmem_uv
        rcases hvr with hvr | hvu
        · rw [listEnd_eq_getLast] at hvr
          have hmem_wt : (w :: rest).getLast (List.cons_ne_nil w rest) ∈ w :: rest :=
            List.getLast_mem (List.cons_ne_nil w rest)
          have hlast_eq : (v :: w :: rest).getLast (List.cons_ne_nil v (w :: rest)) =
              (w :: rest).getLast (List.cons_ne_nil w rest) := rfl
          rw [hlast_eq] at hvr
          exact (List.nodup_cons.mp hnd_vt).1 (hvr ▸ hmem_wt)
        · exact hnd_u (hvu ▸ List.mem_cons_self)
    refine ⟨u, Walk.cons huv q', (Walk.cons_isCycle_iff q' huv).mpr ⟨hq'_path, hnot_edge⟩, ?_⟩
    simp [q', q, Walk.length_concat]

/-- Glue a simple path `P` (head `x`, last `r`) and a vertex-disjoint simple path `Q`
    (with closing edges `r ~ Q.head` and `Q.getLast ~ x`) into a `Walk.IsCycle`. -/
theorem glue_path_cycle {V : Type*} {G : SimpleGraph V} {x r : V} (P Q : List V)
    (h3 : 3 ≤ P.length + Q.length)
    (hP_head : P.head? = some x) (hP_last : P.getLast? = some r)
    (hP_nd : P.Nodup) (hP_chain : P.IsChain G.Adj)
    (hQ_ne : Q ≠ []) (hQ_nd : Q.Nodup) (hQ_chain : Q.IsChain G.Adj)
    (hdisj : ∀ q ∈ Q, q ∉ P)
    (hrq : G.Adj r (Q.head hQ_ne)) (hqx : G.Adj (Q.getLast hQ_ne) x) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = P.length + Q.length := by
  have hP_ne : P ≠ [] := by
    intro h
    simp [h] at hP_head
  have hlen : 3 ≤ (P ++ Q).length := by simpa [List.length_append] using h3
  have hnd : (P ++ Q).Nodup :=
    List.nodup_append.mpr ⟨hP_nd, hQ_nd, fun a ha b hb => by
      rintro rfl
      exact hdisj a hb ha⟩
  have hchain : (P ++ Q).IsChain G.Adj := by
    refine hP_chain.append hQ_chain ?_
    intro a ha b hb
    rw [hP_last, Option.mem_some_iff] at ha
    rw [List.head?_eq_some_head hQ_ne, Option.mem_some_iff] at hb
    subst ha hb
    exact hrq
  have hlast_eq : (P ++ Q).getLast (by intro h; simp [h] at hlen) = Q.getLast hQ_ne :=
    List.getLast_append_of_right_ne_nil P Q hQ_ne
  have hhead_eq : (P ++ Q).head (by intro h; simp [h] at hlen) = x := by
    rw [List.head_append_of_ne_nil hP_ne]
    have h1 := List.head?_eq_some_head hP_ne
    rw [hP_head, Option.some.injEq] at h1
    exact h1.symm
  have hclose : G.Adj ((P ++ Q).getLast (by intro h; simp [h] at hlen))
      ((P ++ Q).head (by intro h; simp [h] at hlen)) := by
    rw [hlast_eq, hhead_eq]
    exact hqx
  obtain ⟨u, p, hp, hplen⟩ := list_to_isCycle (P ++ Q) hlen hnd hchain hclose
  exact ⟨u, p, hp, by simpa [List.length_append] using hplen⟩

/-- Every vertex on a `Walk.IsCycle` has at least two distinct neighbors in `G`. -/
theorem isCycle_exists_two_adj {V : Type*} {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) {w : V} (hw : w ∈ p.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj w a ∧ G.Adj w b := by
  have h3 := hp.three_le_length
  obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hi_lt : ∃ j < p.length, p.getVert j = p.getVert i := by
    rcases lt_or_eq_of_le hi_le with hlt | rfl
    · exact ⟨i, hlt, rfl⟩
    · exact ⟨0, by omega, by simp⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := hi_lt
  rw [← hj_eq]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · refine ⟨p.getVert 1, p.getVert (p.length - 1), ?_, ?_, ?_⟩
    · intro heq
      have hinj := hp.getVert_injOn' (by simp; omega) (by simp) heq
      omega
    · exact p.adj_getVert_succ (by omega)
    · have h_end := p.adj_getVert_succ (i := p.length - 1) (by omega)
      rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h_end
      rw [p.getVert_zero]
      exact h_end.symm
  · refine ⟨p.getVert (j - 1), p.getVert (j + 1),
      hp.getVert_sub_one_ne_getVert_add_one (by omega), ?_, ?_⟩
    · have h1 := p.adj_getVert_succ (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at h1
      exact h1.symm
    · exact p.adj_getVert_succ hj_lt

#print axioms StrongAdj
#print axioms IsStrongCliqueSet
#print axioms IsMatchingSet
#print axioms strongAdj_iff_lineGraph_edist_le_two
#print axioms isMatchingSet_of_subgraph_isMatching
#print axioms exists_subgraph_isMatching_of_isMatchingSet
#print axioms list_to_isCycle
#print axioms glue_path_cycle
#print axioms isCycle_exists_two_adj

end CCKP43
