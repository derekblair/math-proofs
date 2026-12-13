import MathProofs.ErdosGyarfas.DiameterFour.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Ducoffe–Dumitru structural theory: basic minimality and Section 3.1 (PR #140)

Formalizes the foundational definitions and Section 3.1 of Ducoffe–Dumitru,
*Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1:

* `IsCounterexample`, `IsMinCounterexample`, and `exists_min_counterexample`: well-founded
  reduction of any Erdős–Gyárfás counterexample of order `≤ N` to a lexicographically minimal
  counterexample minimizing `(|V|, |E|)`;
* `IsTwoDegenerate` and **Lemma 3.1** (`edges_le_two_mul_sub_three_of_two_degenerate`,
  `edges_le_of_two_degenerate`): edge upper bounds for `2`-degenerate graphs;
* **Lemma 3.2** (`no_high_high_adj`, `exists_low_adj_of_low`, `adj_high_mem_low`,
  `four_le_card_low_nbrs_of_high`, `no_proper_subgraph_min_deg_three`,
  `two_degenerate_induce_compl`): all five Royle reductions;
* **Theorem 3.3** (`edges_le_two_mul_sub_two`): `|E(G)| ≤ 2|V(G)| - 2`;
* **Proposition 3.4** (`two_mul_card_le_three_mul_low`): `|L| ≥ 2n / 3`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Finset

universe u v

/-! ### Cycle transport along graph embeddings and isomorphisms -/

section CycleTransport

variable {V : Type u} {W : Type v}

/-- A simple cycle maps forward along any graph embedding `G ↪g H`. -/
theorem hasCycleOfLength_of_emb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {n : ℕ}
    (h : HasCycleOfLength G n) : HasCycleOfLength H n := by
  obtain ⟨u, c, hc, hl⟩ := h
  refine ⟨f u, c.map f.toHom, ?_, by simp [hl]⟩
  exact hc.map f.injective

/-- A dyadic cycle maps forward along any graph embedding `G ↪g H`. -/
theorem hasDyadicCycle_of_emb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (h : HasDyadicCycle G) : HasDyadicCycle H := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hasCycleOfLength_of_emb f hk⟩

/-- Graph isomorphisms preserve simple cycles of length `n`. -/
theorem hasCycleOfLength_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n : ℕ} :
    HasCycleOfLength G n ↔ HasCycleOfLength H n :=
  ⟨hasCycleOfLength_of_emb e.toEmbedding, hasCycleOfLength_of_emb e.symm.toEmbedding⟩

/-- Graph isomorphisms preserve dyadic cycles. -/
theorem hasDyadicCycle_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasDyadicCycle G ↔ HasDyadicCycle H :=
  ⟨hasDyadicCycle_of_emb e.toEmbedding, hasDyadicCycle_of_emb e.symm.toEmbedding⟩

/-- An induced subgraph embeds into the ambient graph, so it inherits dyadic-cycle-freeness. -/
theorem not_hasDyadicCycle_induce {G : SimpleGraph V} (hno : ¬HasDyadicCycle G) (s : Set V) :
    ¬HasDyadicCycle (G.induce s) := fun h =>
  hno (hasDyadicCycle_of_emb (SimpleGraph.Embedding.induce s) h)

/-- Pulling back a graph along a bijection `e : W ≃ V` gives an isomorphic graph. -/
def comapIso (G : SimpleGraph V) (e : W ≃ V) : G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

end CycleTransport

/-! ### Counterexamples and lexicographic minimality -/

section Minimality

/-- An **Erdős–Gyárfás counterexample**: a nonempty finite simple graph with minimum degree at
least three and no cycle of power-of-two length. -/
structure IsCounterexample {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop where
  nonempty : Nonempty V
  min_deg : ∀ v : V, 3 ≤ G.degree v
  no_dyadic : ¬HasDyadicCycle G

/-- Counterexamples transfer across graph isomorphisms. -/
theorem IsCounterexample.of_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hG : IsCounterexample G) : IsCounterexample H where
  nonempty := hG.nonempty.map e
  min_deg w := by
    have := hG.min_deg (e.symm w)
    rw [e.symm.degree_eq] at this
    exact this
  no_dyadic := by rw [← hasDyadicCycle_iff_of_iso e]; exact hG.no_dyadic

/-- Every counterexample has at least `4` vertices. -/
theorem IsCounterexample.four_le_card {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsCounterexample G) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := hG.nonempty
  have h1 := hG.min_deg v
  have h2 := G.degree_lt_card_verts v
  omega

/-- A **minimal counterexample** (Ducoffe–Dumitru §1): a counterexample minimizing the pair
`(|V(G)|, |E(G)|)` lexicographically over all finite simple graphs. Minimality is stated over
`Fin k` so that it is universe-polymorphic while implying minimality over arbitrary finite vertex
types (`IsMinCounterexample.le_of_counterexample`). -/
structure IsMinCounterexample {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop extends IsCounterexample G where
  minimal : ∀ (k : ℕ) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj],
    IsCounterexample H →
      Fintype.card V < k ∨ (Fintype.card V = k ∧ #G.edgeFinset ≤ #H.edgeFinset)

/-- Transfer `IsMinCounterexample` across a graph isomorphism. -/
theorem IsMinCounterexample.of_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hG : IsMinCounterexample G) : IsMinCounterexample H where
  toIsCounterexample := hG.toIsCounterexample.of_iso e
  minimal k K _ hK := by
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
    have hedges : #G.edgeFinset = #H.edgeFinset := by
      have : Fintype.card G.edgeSet = Fintype.card H.edgeSet :=
        Fintype.card_congr e.mapEdgeSet
      simpa only [← Set.toFinset_card, SimpleGraph.edgeFinset] using this
    rw [← hcard, ← hedges]
    exact hG.minimal k K hK

/-- A minimal counterexample minimizes `(|V|, |E|)` lexicographically against any counterexample in
any universe. -/
theorem IsMinCounterexample.le_of_counterexample {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : IsMinCounterexample G) (hH : IsCounterexample H) :
    Fintype.card V < Fintype.card W ∨
      (Fintype.card V = Fintype.card W ∧ #G.edgeFinset ≤ #H.edgeFinset) := by
  classical
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e
  have iso : H' ≃g H := comapIso H e
  have hH' : IsCounterexample H' := hH.of_iso iso.symm
  have hmin := hG.minimal (Fintype.card W) H' hH'
  have hedges : #H'.edgeFinset = #H.edgeFinset := by
    have : Fintype.card H'.edgeSet = Fintype.card H.edgeSet :=
      Fintype.card_congr iso.mapEdgeSet
    simpa only [← Set.toFinset_card, SimpleGraph.edgeFinset] using this
  rwa [hedges] at hmin

theorem IsMinCounterexample.not_counterexample_of_card_lt {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : IsMinCounterexample G)
    (hlt : Fintype.card W < Fintype.card V) : ¬IsCounterexample H := fun hH => by
  rcases hG.le_of_counterexample hH with h | ⟨h, _⟩ <;> omega

theorem IsMinCounterexample.not_counterexample_of_edges_lt {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : IsMinCounterexample G)
    (hcard : Fintype.card W = Fintype.card V) (hlt : #H.edgeFinset < #G.edgeFinset) :
    ¬IsCounterexample H := fun hH => by
  rcases hG.le_of_counterexample hH with h | ⟨_, h⟩ <;> omega

/-- **Well-founded existence of a minimal counterexample.** If any counterexample of order `n`
exists, there is a lexicographically minimal counterexample on `Fin k` with `k ≤ n`. -/
theorem exists_min_counterexample {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsCounterexample G) :
    ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj),
      k ≤ Fintype.card V ∧ IsMinCounterexample H := by
  classical
  have hex : ∃ n : ℕ, ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), IsCounterexample H := by
    let e := (Fintype.equivFin V).symm
    exact ⟨Fintype.card V, G.comap e, inferInstance, hG.of_iso (comapIso G e).symm⟩
  let k := Nat.find hex
  have hk_spec : ∃ (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj), IsCounterexample H :=
    Nat.find_spec hex
  have hk_le : k ≤ Fintype.card V := by
    let e := (Fintype.equivFin V).symm
    exact Nat.find_min' hex ⟨G.comap e, inferInstance, hG.of_iso (comapIso G e).symm⟩
  have hex_m : ∃ m : ℕ, ∃ (H : SimpleGraph (Fin k)) (_ : DecidableRel H.Adj),
      IsCounterexample H ∧ #H.edgeFinset = m := by
    obtain ⟨H, inst, hH⟩ := hk_spec
    exact ⟨#H.edgeFinset, H, inst, hH, rfl⟩
  let m := Nat.find hex_m
  obtain ⟨H, inst, hH, hm⟩ := Nat.find_spec hex_m
  refine ⟨k, H, inst, hk_le, ⟨hH, fun k' K instK hK => ?_⟩⟩
  have hle : k ≤ k' := Nat.find_min' hex ⟨K, instK, hK⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact Or.inl (by simpa using hlt)
  · refine Or.inr ⟨by simp, ?_⟩
    rw [hm]
    exact Nat.find_min' hex_m ⟨K, instK, hK, rfl⟩

end Minimality

/-! ### `2`-degeneracy and Lemma 3.1 -/

section TwoDegenerate

variable {V : Type u}

/-- A finite simple graph `G` is **`2`-degenerate** if every nonempty vertex subset `S` contains a
vertex with at most `2` neighbours inside `S`. -/
def IsTwoDegenerate (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(S.filter (G.Adj v)) ≤ 2

/-- Characterization of `2`-degeneracy: no nonempty vertex subset induces minimum degree `≥ 3`. -/
theorem isTwoDegenerate_iff_no_min_deg_three {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsTwoDegenerate G ↔
      ¬∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, 3 ≤ #(S.filter (G.Adj v)) := by
  constructor
  · rintro h ⟨S, hS, h3⟩
    obtain ⟨v, hv, hle⟩ := h S hS
    have := h3 v hv
    omega
  · intro h S hS
    by_contra hall
    push Not at hall
    exact h ⟨S, hS, fun v hv => hall v hv⟩

/-- Any induced subgraph of a `2`-degenerate graph is `2`-degenerate. -/
theorem IsTwoDegenerate.induce {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsTwoDegenerate G) (s : Set V) :
    IsTwoDegenerate (G.induce s) := by
  intro T hT
  let S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS : S.Nonempty := hT.map
  obtain ⟨v, hv, hle⟩ := hG S hS
  obtain ⟨⟨v', hv'⟩, hvT, rfl⟩ := Finset.mem_map.mp hv
  simp only [Function.Embedding.coeFn_mk] at hle
  refine ⟨⟨v', hv'⟩, hvT, ?_⟩
  have hcard : #(T.filter ((G.induce s).Adj ⟨v', hv'⟩)) = #(S.filter (G.Adj v')) := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, hx.2⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hy.1
      exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hy.2⟩, rfl⟩
  rw [hcard]; exact hle

/-- Transfer `IsTwoDegenerate` across a graph isomorphism. -/
theorem IsTwoDegenerate.of_iso {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (hG : IsTwoDegenerate G) :
    IsTwoDegenerate H := by
  intro T hT
  let S : Finset V := T.map e.symm.toEquiv.toEmbedding
  obtain ⟨v, hv, hle⟩ := hG S hT.map
  obtain ⟨w, hwT, rfl⟩ := Finset.mem_map.mp hv
  simp only [Equiv.toEmbedding_apply] at hle
  refine ⟨w, hwT, ?_⟩
  have hcard : #(T.filter (H.Adj w)) = #(S.filter (G.Adj (e.symm w))) := by
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, ?_⟩
      exact e.symm.map_rel_iff.mpr hx.2
    · intro x _ y _ hxy
      exact e.symm.injective hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hy.1
      exact ⟨x, Finset.mem_filter.mpr ⟨hxT, e.symm.map_rel_iff.mp hy.2⟩, rfl⟩
  rw [hcard]; exact hle

/-- **Peeling edge bound for `2`-degenerate graphs.** Every `2`-degenerate graph on `n ≥ 2` vertices
has at most `2n - 3` edges. -/
theorem edges_le_two_mul_sub_three_of_two_degenerate :
    ∀ {n : ℕ} {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → 2 ≤ n → IsTwoDegenerate G → #G.edgeFinset ≤ 2 * n - 3
  | 0, _, _, _, _, _, h2, _ => by omega
  | 1, _, _, _, _, _, h2, _ => by omega
  | 2, V, _, G, _, hcard, _, _ => by
    have hsum : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : V, G.degree v ≤ 1 := fun v => by
      have := G.degree_lt_card_verts v; omega
    have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => hdeg v
    simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at hle
    omega
  | n + 3, V, _, G, _, hcard, _, hdeg2 => by
    classical
    have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
    obtain ⟨v, -, hv⟩ := hdeg2 Finset.univ hne
    have hdv : G.degree v ≤ 2 := by
      have : #(Finset.univ.filter (G.Adj v)) = G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      omega
    let s : Set V := {v}ᶜ
    have hcard_s : Fintype.card s = n + 2 := by
      have hc := Fintype.card_subtype_compl (fun x : V => x = v)
      have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
      rw [h1] at hc
      change Fintype.card {x : V // ¬x = v} = n + 2
      omega
    have h2s : IsTwoDegenerate (G.induce s) := hdeg2.induce s
    have hih := edges_le_two_mul_sub_three_of_two_degenerate hcard_s (by omega) h2s
    have hdel : #(G.induce s).edgeFinset = #G.edgeFinset - G.degree v := by
      rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
    have hdv_le : G.degree v ≤ #G.edgeFinset := by
      rw [← G.card_incidenceFinset_eq_degree v]
      exact Finset.card_le_card fun e he =>
        G.mem_edgeFinset.mpr (G.incidenceSet_subset v (G.mem_incidenceFinset.mp he))
    omega

/-- **Lemma 3.1** (Ducoffe–Dumitru, arXiv:2609.28594v1). If `G` is a `2`-degenerate graph with `κ`
connected components and `ι` isolated vertices, then `|E(G)| + 3κ ≤ 2|V(G)| + ι`. -/
theorem edges_le_of_two_degenerate [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsTwoDegenerate G) :
    #G.edgeFinset + 3 * Nat.card G.ConnectedComponent ≤
      2 * Fintype.card V + #(Finset.univ.filter fun v : V => G.degree v = 0) := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  -- Partition vertices and edges by connected components
  let iso : Finset V := Finset.univ.filter fun v : V => G.degree v = 0
  let compV (c : G.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v : V => G.connectedComponentMk v = c
  -- Every vertex lies in a unique component
  have hVsum : ∑ c : G.ConnectedComponent, #(compV c) = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp [compV]
    · intro c₁ _ c₂ _ hne
      show Disjoint (compV c₁) (compV c₂)
      rw [Finset.disjoint_left]
      intro v h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  -- Component edges
  let compE (c : G.ConnectedComponent) : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e => ∃ u ∈ compV c, u ∈ e
  have hEsum : ∑ c : G.ConnectedComponent, #(compE c) = #G.edgeFinset := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compE, Finset.mem_filter, compV]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he
        induction e using Sym2.ind with
        | _ a b =>
          exact ⟨G.connectedComponentMk a, he, a, rfl, Sym2.mem_mk_left a b⟩
    · intro c₁ _ c₂ _ hne
      show Disjoint (compE c₁) (compE c₂)
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [compE, Finset.mem_filter, compV, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨he, u, rfl, hue⟩ := h1
      obtain ⟨-, w, rfl, hwe⟩ := h2
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he
        have hEq : G.connectedComponentMk a = G.connectedComponentMk b :=
          ConnectedComponent.eq.mpr hab.reachable
        rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · exact hne rfl
        · exact hne hEq
        · exact hne hEq.symm
        · exact hne rfl
  -- Count isolated vertices as singleton components
  let isoC : Finset G.ConnectedComponent := Finset.univ.filter fun c => #(compV c) = 1
  have hiso_eq : #iso = #isoC := by
    refine Finset.card_bij (fun v _ => G.connectedComponentMk v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsub : compV (G.connectedComponentMk v) = {v} := by
        ext w
        simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          ConnectedComponent.eq]
        constructor
        · intro hr
          obtain ⟨p⟩ := hr.symm
          cases p with
          | nil => rfl
          | @cons _ u _ hadj _ =>
            have : 0 < G.degree v := by
              have hpos : 0 < #(G.neighborFinset v) :=
                Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hadj⟩
              rw [G.card_neighborFinset_eq_degree] at hpos
              exact hpos
            have : G.degree v = 0 := hv.2
            omega
        · rintro rfl; exact Reachable.rfl
      rw [hsub, Finset.card_singleton]
    · intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_filter] at hv₁
      obtain ⟨p⟩ := ConnectedComponent.eq.mp heq
      cases p with
      | nil => rfl
      | cons hadj _ =>
        have hpos : 0 < G.degree v₁ := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
        have : G.degree v₁ = 0 := hv₁.2
        omega
    · intro c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc.2
      have hvmem : v ∈ compV c := by rw [hv]; exact Finset.mem_singleton_self v
      have hvc : G.connectedComponentMk v = c := (Finset.mem_filter.mp hvmem).2
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvc⟩
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hadj : G.Adj v w := (G.mem_neighborFinset _ _).mp hw
      have hwmem : w ∈ compV c := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hvc⟩
      rw [hv, Finset.mem_singleton] at hwmem
      exact hadj.ne.symm hwmem
  -- Per-component bound: #(compE c) + 3 ≤ 2 * #(compV c) + (if c ∈ isoC then 1 else 0)
  have hcomp : ∀ c : G.ConnectedComponent,
      #(compE c) + 3 ≤ 2 * #(compV c) + (if c ∈ isoC then 1 else 0) := by
    intro c
    have hpos : 1 ≤ #(compV c) := by
      obtain ⟨v, rfl⟩ := c.exists_rep
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    by_cases h1 : #(compV c) = 1
    · have hciso : c ∈ isoC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hE0 : #(compE c) = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [compE, Finset.mem_filter] at he
        obtain ⟨heG, u, hu, hue⟩ := he
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hux : u = x := Finset.mem_singleton.mp (hx ▸ hu)
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeFinset.mp heG
          have hca : a ∈ compV c := by
            rcases Sym2.mem_iff.mp hue with rfl | rfl
            · exact hu
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (ConnectedComponent.eq.mpr hab.reachable).trans (Finset.mem_filter.mp hu).2⟩
          have hcb : b ∈ compV c := by
            rcases Sym2.mem_iff.mp hue with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (ConnectedComponent.eq.mpr hab.symm.reachable).trans (Finset.mem_filter.mp hu).2⟩
            · exact hu
          rw [hx, Finset.mem_singleton] at hca hcb
          exact hab.ne (hca.trans hcb.symm)
      simp [hciso, h1, hE0]
    · have hge2 : 2 ≤ #(compV c) := by omega
      have hnotiso : c ∉ isoC := fun h => h1 (Finset.mem_filter.mp h).2
      simp only [hnotiso, ↓reduceIte, add_zero]
      let s : Set V := (compV c : Set V)
      have hcard_s : Fintype.card s = #(compV c) := Fintype.card_coe (compV c)
      have h2s : IsTwoDegenerate (G.induce s) := hG.induce s
      have hbound := edges_le_two_mul_sub_three_of_two_degenerate hcard_s hge2 h2s
      -- Bijection between (G.induce s).edgeFinset and compE c
      have heqE : #(compE c) = #(G.induce s).edgeFinset := by
        symm
        refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a.1 b.1 := (G.induce s).mem_edgeFinset.mp he
            exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hab, a.1, a.2,
              Sym2.mem_mk_left a.1 b.1⟩
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective Subtype.val_injective h
        · intro e he
          simp only [compE, Finset.mem_filter] at he
          obtain ⟨heG, u, hu, hue⟩ := he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := G.mem_edgeFinset.mp heG
            have ha : a ∈ s := by
              change a ∈ compV c
              rcases Sym2.mem_iff.mp hue with rfl | rfl
              · exact hu
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (ConnectedComponent.eq.mpr hab.reachable).trans (Finset.mem_filter.mp hu).2⟩
            have hb : b ∈ s := by
              change b ∈ compV c
              rcases Sym2.mem_iff.mp hue with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (ConnectedComponent.eq.mpr hab.symm.reachable).trans (Finset.mem_filter.mp hu).2⟩
              · exact hu
            exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), (G.induce s).mem_edgeFinset.mpr hab, rfl⟩
      omega
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcomp c
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Nat.cast_id] at hsum
  rw [hEsum, hVsum, ← hiso_eq] at hsum
  dsimp only [iso] at hsum
  omega

end TwoDegenerate

/-! ### Vertex degree partition and Lemma 3.2 (Royle reductions) -/

section RoyleReductions

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `L = {v : d(v) = 3}`, the degree-three vertices of `G`. -/
def lowVerts : Finset V := Finset.univ.filter fun v => G.degree v = 3

/-- `H = {v : d(v) ≥ 4}`, the high-degree vertices of `G`. -/
def highVerts : Finset V := Finset.univ.filter fun v => 4 ≤ G.degree v

/-- `L_i = {v ∈ L : |N(v) ∩ H| = i}`. -/
def lowVertsOf (i : ℕ) : Finset V :=
  (lowVerts G).filter fun v => #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) = i

variable {G}

theorem mem_lowVerts {v : V} : v ∈ lowVerts G ↔ G.degree v = 3 := by
  simp [lowVerts]

theorem mem_highVerts {v : V} : v ∈ highVerts G ↔ 4 ≤ G.degree v := by
  simp [highVerts]

theorem mem_lowVertsOf {i : ℕ} {v : V} :
    v ∈ lowVertsOf G i ↔
      G.degree v = 3 ∧ #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) = i := by
  simp [lowVertsOf, lowVerts]

theorem card_high_nbrs_eq [DecidableEq V] (v : V) :
    #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) =
      #(G.neighborFinset v ∩ highVerts G) := by
  congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, mem_highVerts]

theorem disjoint_lowVerts_highVerts : Disjoint (lowVerts G) (highVerts G) := by
  rw [Finset.disjoint_left]
  intro v hl hh
  rw [mem_lowVerts] at hl
  rw [mem_highVerts] at hh
  omega

theorem card_lowVerts_add_highVerts (hmin : ∀ v : V, 3 ≤ G.degree v) :
    #(lowVerts G) + #(highVerts G) = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint disjoint_lowVerts_highVerts]
  have hunion : lowVerts G ∪ highVerts G = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_lowVerts, mem_highVerts, Finset.mem_univ, iff_true]
    have := hmin v; omega
  rw [hunion, Finset.card_univ]

/-- **Lemma 3.2(1) (`R₁`).** In a minimal counterexample, no edge joins two vertices of `H`. -/
theorem IsMinCounterexample.no_high_high_adj (hG : IsMinCounterexample G) {u v : V}
    (hu : u ∈ highVerts G) (hv : v ∈ highVerts G) : ¬G.Adj u v := by
  classical
  intro huv
  let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hno : ¬HasDyadicCycle G' := fun h => hG.no_dyadic (h.mono hle)
  have hdeg : ∀ w : V, 3 ≤ G'.degree w := by
    intro w
    by_cases hwu : w = u
    · subst hwu
      have : G.neighborFinset w \ {v} ⊆ G'.neighborFinset w := by
        intro x hx
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hx
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨hx.1, ?_⟩
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
        intro hmem _
        rcases Sym2.eq_iff.mp hmem with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hx.2 h2
        · exact hx.1.ne h2.symm
      have hcard := Finset.card_le_card this
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((G.mem_neighborFinset _ _).mpr huv)), Finset.card_singleton,
        G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hcard
      have := mem_highVerts.mp hu; omega
    · by_cases hwv : w = v
      · subst hwv
        have : G.neighborFinset w \ {u} ⊆ G'.neighborFinset w := by
          intro x hx
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨hx.1, ?_⟩
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
          intro hmem _
          rcases Sym2.eq_iff.mp hmem with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hx.1.ne h2.symm
          · exact hx.2 h2
        have hcard := Finset.card_le_card this
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((G.mem_neighborFinset _ _).mpr huv.symm)), Finset.card_singleton,
          G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hcard
        have := mem_highVerts.mp hv; omega
      · have heq : G.neighborFinset w ⊆ G'.neighborFinset w := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx ⊢
          refine ⟨hx, ?_⟩
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, not_and]
          intro hmem _
          rcases Sym2.eq_iff.mp hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hwu rfl
          · exact hwv rfl
        have hcard := Finset.card_le_card heq
        rw [G.card_neighborFinset_eq_degree, G'.card_neighborFinset_eq_degree] at hcard
        have := hG.min_deg w; omega
  have hedges : #G'.edgeFinset < #G.edgeFinset := by
    refine Finset.card_lt_card
      ⟨fun e he => G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (G'.mem_edgeFinset.mp he)), ?_⟩
    intro hsub
    have hmem : s(u, v) ∈ G'.edgeFinset := hsub (G.mem_edgeFinset.mpr huv)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 rfl
  exact hG.not_counterexample_of_edges_lt rfl hedges ⟨hG.nonempty, hdeg, hno⟩

/-- **Lemma 3.2(3).** Every neighbour of a vertex in `H` lies in `L`. -/
theorem IsMinCounterexample.adj_high_mem_low (hG : IsMinCounterexample G) {u v : V}
    (hu : u ∈ highVerts G) (huv : G.Adj u v) : v ∈ lowVerts G := by
  rw [mem_lowVerts]
  have hge := hG.min_deg v
  by_contra hne
  exact hG.no_high_high_adj hu (mem_highVerts.mpr (by omega)) huv

/-- **Lemma 3.2(4).** Every vertex in `H` has at least four neighbours in `L`. -/
theorem IsMinCounterexample.four_le_card_low_nbrs_of_high (hG : IsMinCounterexample G) {u : V}
    (hu : u ∈ highVerts G) : 4 ≤ #(Finset.univ.filter fun v => G.Adj u v ∧ G.degree v = 3) := by
  classical
  have hsub : G.neighborFinset u ⊆ Finset.univ.filter fun v => G.Adj u v ∧ G.degree v = 3 := by
    intro v hv
    have huv := (G.mem_neighborFinset _ _).mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, mem_lowVerts.mp (hG.adj_high_mem_low hu huv)⟩
  have hle := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hle
  have := mem_highVerts.mp hu
  omega

/-- **Lemma 3.2(5).** A minimal counterexample contains no proper induced subgraph (on a proper
nonempty vertex subset) of minimum degree at least three. -/
theorem IsMinCounterexample.no_proper_induced_min_deg_three (hG : IsMinCounterexample G)
    {S : Finset V} (hSne : S.Nonempty) (hSlt : S ⊂ Finset.univ) :
    ¬∀ v ∈ S, 3 ≤ #(S.filter (G.Adj v)) := by
  classical
  intro h3
  let s : Set V := (S : Set V)
  let H : SimpleGraph s := G.induce s
  have hne : Nonempty s := by obtain ⟨v, hv⟩ := hSne; exact ⟨⟨v, hv⟩⟩
  have hdeg : ∀ v : s, 3 ≤ H.degree v := by
    intro ⟨v, hv⟩
    have hcard : H.degree ⟨v, hv⟩ = #(S.filter (G.Adj v)) := by
      rw [← H.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        exact Finset.mem_filter.mpr ⟨x.2, hx⟩
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨⟨y, hy.1⟩, (H.mem_neighborFinset _ _).mpr hy.2, rfl⟩
    rw [hcard]
    exact h3 v hv
  have hno : ¬HasDyadicCycle H := not_hasDyadicCycle_induce hG.no_dyadic s
  have hlt : Fintype.card s < Fintype.card V := by
    have hcs : Fintype.card s = #S := Fintype.card_coe S
    rw [hcs, ← Finset.card_univ]
    exact Finset.card_lt_card hSlt
  exact hG.not_counterexample_of_card_lt hlt ⟨hne, hdeg, hno⟩

/-- **Lemma 3.2(5) (spanning subgraphs).** A minimal counterexample contains no proper spanning
subgraph of minimum degree at least three. -/
theorem IsMinCounterexample.no_proper_subgraph_min_deg_three (hG : IsMinCounterexample G)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hHlt : H < G) :
    ¬∀ v : V, 3 ≤ H.degree v := by
  intro h3
  have hle : H ≤ G := le_of_lt hHlt
  have hno : ¬HasDyadicCycle H := fun h => hG.no_dyadic (h.mono hle)
  have hedges : #H.edgeFinset < #G.edgeFinset := by
    refine Finset.card_lt_card
      ⟨fun e he => G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (H.mem_edgeFinset.mp he)), ?_⟩
    intro hsub
    apply hHlt.ne
    ext u v
    exact ⟨fun h => hle h, fun h => by
      have : s(u, v) ∈ H.edgeFinset := hsub (G.mem_edgeFinset.mpr h)
      exact H.mem_edgeFinset.mp this⟩
  exact hG.not_counterexample_of_edges_lt rfl hedges ⟨hG.nonempty, h3, hno⟩

/-- **Lemma 3.2(2) (`R₂`).** Every degree-three vertex of a minimal counterexample has a
degree-three neighbour. -/
theorem IsMinCounterexample.exists_low_adj_of_low (hG : IsMinCounterexample G) {v : V}
    (_hv : v ∈ lowVerts G) : ∃ u ∈ lowVerts G, G.Adj v u := by
  classical
  by_contra hno
  push Not at hno
  let S : Finset V := Finset.univ.erase v
  have hcardV : 4 ≤ Fintype.card V := hG.four_le_card
  have hSne : S.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
  have hSlt : S ⊂ Finset.univ := Finset.erase_ssubset (Finset.mem_univ v)
  refine hG.no_proper_induced_min_deg_three hSne hSlt fun u hu => ?_
  have hcard : #(S.filter (G.Adj u)) = #(G.neighborFinset u \ {v}) := by
    congr 1; ext w
    simp [S, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hcard]
  by_cases hadj : G.Adj v u
  · have huH : u ∈ highVerts G := by
      have hge := hG.min_deg u
      rw [mem_highVerts]
      by_contra hlt
      exact hno u (mem_lowVerts.mpr (by omega)) hadj
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((G.mem_neighborFinset _ _).mpr hadj.symm)), Finset.card_singleton,
      G.card_neighborFinset_eq_degree]
    have := mem_highVerts.mp huH; omega
  · have hnot : v ∉ G.neighborFinset u := fun h => hadj ((G.mem_neighborFinset _ _).mp h).symm
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot,
      G.card_neighborFinset_eq_degree]
    exact hG.min_deg u

/-- Deleting any vertex `v` from a minimal counterexample yields a `2`-degenerate graph. -/
theorem IsMinCounterexample.two_degenerate_induce_compl (hG : IsMinCounterexample G) (v : V) :
    IsTwoDegenerate (G.induce ({v}ᶜ : Set V)) := by
  classical
  rw [isTwoDegenerate_iff_no_min_deg_three]
  rintro ⟨T, hTne, hT3⟩
  let S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSne : S.Nonempty := hTne.map
  have hv_not : v ∉ S := by
    intro hvS
    obtain ⟨⟨x, hx⟩, _, hxv⟩ := Finset.mem_map.mp hvS
    exact hx hxv
  have hSlt : S ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hv_not (h ▸ Finset.mem_univ v)⟩
  refine hG.no_proper_induced_min_deg_three hSne hSlt fun u hu => ?_
  obtain ⟨⟨u', hu'⟩, huT, rfl⟩ := Finset.mem_map.mp hu
  simp only [Function.Embedding.coeFn_mk]
  have hcard : #(S.filter (G.Adj u')) = #(T.filter ((G.induce ({v}ᶜ : Set V)).Adj ⟨u', hu'⟩)) := by
    symm
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, hx.2⟩
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hy.1
      exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hy.2⟩, rfl⟩
  rw [hcard]
  exact hT3 ⟨u', hu'⟩ huT

/-- Every minimal counterexample has at least one degree-three vertex. -/
theorem IsMinCounterexample.exists_low_vertex (hG : IsMinCounterexample G) :
    (lowVerts G).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨v⟩ := hG.nonempty
  have hvH : v ∈ highVerts G := by
    have hge := hG.min_deg v
    rw [mem_highVerts]
    by_contra hlt
    have : v ∈ lowVerts G := mem_lowVerts.mpr (by omega)
    rw [h] at this; exact Finset.notMem_empty v this
  have hpos : 0 < #(G.neighborFinset v) := by
    rw [G.card_neighborFinset_eq_degree]; have := hG.min_deg v; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have huL := hG.adj_high_mem_low hvH ((G.mem_neighborFinset _ _).mp hu)
  rw [h] at huL
  exact Finset.notMem_empty u huL

/-- Every degree-three vertex has at most two neighbours in `H` (from `R₂`). -/
theorem IsMinCounterexample.card_high_nbrs_le_two_of_low (hG : IsMinCounterexample G) {v : V}
    (hv : v ∈ lowVerts G) :
    #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) ≤ 2 := by
  classical
  rw [card_high_nbrs_eq]
  obtain ⟨u, huL, hvu⟩ := hG.exists_low_adj_of_low hv
  have hsub : G.neighborFinset v ∩ highVerts G ⊆ (G.neighborFinset v).erase u := by
    intro w hw
    rw [Finset.mem_inter] at hw
    refine Finset.mem_erase.mpr ⟨?_, hw.1⟩
    rintro rfl
    exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts huL hw.2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvu),
    G.card_neighborFinset_eq_degree, mem_lowVerts.mp hv] at hle
  omega

/-- Partition of `L` into `L₀ ∪ L₁ ∪ L₂`. -/
theorem IsMinCounterexample.card_lowVerts_eq_sum (hG : IsMinCounterexample G) :
    #(lowVerts G) = #(lowVertsOf G 0) + #(lowVertsOf G 1) + #(lowVertsOf G 2) := by
  classical
  have hd01 : Disjoint (lowVertsOf G 0) (lowVertsOf G 1) := by
    rw [Finset.disjoint_left]; intro v h0 h1
    rw [mem_lowVertsOf] at h0 h1; omega
  have hd012 : Disjoint (lowVertsOf G 0 ∪ lowVertsOf G 1) (lowVertsOf G 2) := by
    rw [Finset.disjoint_left]; intro v h01 h2
    rcases Finset.mem_union.mp h01 with h0 | h1 <;> rw [mem_lowVertsOf] at * <;> omega
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012]
  congr 1; ext v
  simp only [Finset.mem_union, mem_lowVertsOf, mem_lowVerts]
  constructor
  · intro hv
    have hle := hG.card_high_nbrs_le_two_of_low (mem_lowVerts.mpr hv)
    omega
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

/-- Double-counting inequality (1) of Ducoffe–Dumitru §3.1:
`4 * |H| ≤ |L₁| + 2 * |L₂|`. -/
theorem IsMinCounterexample.four_mul_high_le_lowVertsOf (hG : IsMinCounterexample G) :
    4 * #(highVerts G) ≤ #(lowVertsOf G 1) + 2 * #(lowVertsOf G 2) := by
  classical
  -- Double count pairs (u, v) ∈ H × L with G.Adj u v
  have hdouble :
      ∑ u ∈ highVerts G, #(Finset.univ.filter fun v => G.Adj u v ∧ G.degree v = 3) =
        ∑ v ∈ lowVerts G, #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) := by
    have lhs : ∑ u ∈ highVerts G, #(Finset.univ.filter fun v => G.Adj u v ∧ G.degree v = 3) =
        #((highVerts G ×ˢ lowVerts G).filter fun p => G.Adj p.1 p.2) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
      symm
      calc ∑ v ∈ lowVerts G, (if G.Adj u v then 1 else 0)
          = ∑ v ∈ Finset.univ, if v ∈ lowVerts G then (if G.Adj u v then 1 else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ v ∈ Finset.univ, if G.Adj u v ∧ G.degree v = 3 then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases h1 : G.Adj u v <;> by_cases h2 : G.degree v = 3 <;> simp [h1, h2, mem_lowVerts]
    have rhs : ∑ v ∈ lowVerts G, #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) =
        #((lowVerts G ×ˢ highVerts G).filter fun p => G.Adj p.1 p.2) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
      symm
      calc ∑ u ∈ highVerts G, (if G.Adj v u then 1 else 0)
          = ∑ u ∈ Finset.univ, if u ∈ highVerts G then (if G.Adj v u then 1 else 0) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ u ∈ Finset.univ, if G.Adj v u ∧ 4 ≤ G.degree u then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases h1 : G.Adj v u <;> by_cases h2 : 4 ≤ G.degree u <;> simp [h1, h2, mem_highVerts]
    rw [lhs, rhs]
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩,
        rfl⟩
  have hlo : 4 * #(highVerts G) ≤
      ∑ u ∈ highVerts G, #(Finset.univ.filter fun v => G.Adj u v ∧ G.degree v = 3) := by
    calc 4 * #(highVerts G) = ∑ _u ∈ highVerts G, 4 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ highVerts G, #(Finset.univ.filter fun v => G.Adj u v ∧ G.degree v = 3) :=
          Finset.sum_le_sum fun u hu => hG.four_le_card_low_nbrs_of_high hu
  have hhi : ∑ v ∈ lowVerts G, #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) =
      #(lowVertsOf G 1) + 2 * #(lowVertsOf G 2) := by
    have hd01 : Disjoint (lowVertsOf G 0) (lowVertsOf G 1) := by
      rw [Finset.disjoint_left]; intro v h0 h1; rw [mem_lowVertsOf] at h0 h1; omega
    have hd012 : Disjoint (lowVertsOf G 0 ∪ lowVertsOf G 1) (lowVertsOf G 2) := by
      rw [Finset.disjoint_left]; intro v h01 h2
      rcases Finset.mem_union.mp h01 with h0 | h1 <;> rw [mem_lowVertsOf] at * <;> omega
    have hunion : lowVerts G = lowVertsOf G 0 ∪ lowVertsOf G 1 ∪ lowVertsOf G 2 := by
      ext v; simp only [Finset.mem_union, mem_lowVertsOf, mem_lowVerts]
      constructor
      · intro hv; have := hG.card_high_nbrs_le_two_of_low (mem_lowVerts.mpr hv); omega
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    rw [hunion, Finset.sum_union hd012, Finset.sum_union hd01]
    have s0 : ∑ v ∈ lowVertsOf G 0, #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) = 0 :=
      Finset.sum_eq_zero fun v hv => (mem_lowVertsOf.mp hv).2
    have s1 : ∑ v ∈ lowVertsOf G 1, #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) =
        #(lowVertsOf G 1) := by
      rw [Finset.sum_congr rfl fun v hv => (mem_lowVertsOf.mp hv).2, Finset.sum_const, smul_eq_mul,
        mul_one]
    have s2 : ∑ v ∈ lowVertsOf G 2, #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) =
        2 * #(lowVertsOf G 2) := by
      rw [Finset.sum_congr rfl fun v hv => (mem_lowVertsOf.mp hv).2, Finset.sum_const, smul_eq_mul,
        mul_comm]
    omega
  omega

/-- **Theorem 3.3** (Ducoffe–Dumitru, arXiv:2609.28594v1). Every minimal counterexample of order
`n` has at most `2n - 2` edges. -/
theorem IsMinCounterexample.edges_le_two_mul_sub_two (hG : IsMinCounterexample G) :
    #G.edgeFinset ≤ 2 * Fintype.card V - 2 := by
  classical
  obtain ⟨v, hv⟩ := hG.exists_low_vertex
  have hdv : G.degree v = 3 := mem_lowVerts.mp hv
  have h4 := hG.four_le_card
  let s : Set V := {v}ᶜ
  have hcard_s : Fintype.card s = Fintype.card V - 1 := by
    have hc := Fintype.card_subtype_compl (fun x : V => x = v)
    have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    rw [h1] at hc
    exact hc
  have h2s : IsTwoDegenerate (G.induce s) := hG.two_degenerate_induce_compl v
  have hbound := edges_le_two_mul_sub_three_of_two_degenerate hcard_s (by omega) h2s
  have hdel : #(G.induce s).edgeFinset = #G.edgeFinset - G.degree v := by
    rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  have hdv_le : G.degree v ≤ #G.edgeFinset := by
    rw [← G.card_incidenceFinset_eq_degree v]
    exact Finset.card_le_card fun e he =>
      G.mem_edgeFinset.mpr (G.incidenceSet_subset v (G.mem_incidenceFinset.mp he))
  omega

/-- **Proposition 3.4** (Ducoffe–Dumitru, arXiv:2609.28594v1). Every minimal counterexample of
order `n` has at least `2n / 3` vertices of degree three (`2 * n ≤ 3 * |L|`). -/
theorem IsMinCounterexample.two_mul_card_le_three_mul_low (hG : IsMinCounterexample G) :
    2 * Fintype.card V ≤ 3 * #(lowVerts G) := by
  have h1 := hG.four_mul_high_le_lowVertsOf
  have h2 := hG.card_lowVerts_eq_sum
  have h3 := card_lowVerts_add_highVerts hG.min_deg
  omega

end RoyleReductions

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
