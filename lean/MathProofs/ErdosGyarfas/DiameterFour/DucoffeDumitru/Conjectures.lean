import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Connectivity

/-!
# Ducoffe–Dumitru Section 4: equivalent reformulations of the Erdős–Gyárfás conjecture (PR #140)

Formalizes Section 4 of Ducoffe–Dumitru,
*Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1:

* `ErdosGyarfasConjecture`, `Conjecture41`, and **Theorem 4.2** (`conjecture41_iff_erdosGyarfas`):
  allowing at most one vertex of degree at most two (with at least one vertex of degree at least
  three) is equivalent to the Erdős–Gyárfás conjecture;
* `BipartiteErdosGyarfas`, `Conjecture43`, and **Theorem 4.4**
  (`conjecture43_iff_bipartite_erdosGyarfas`): rainbow dyadic cycles in edge-colored graphs whose
  vertices each see at least three colors and whose color classes induce cliques of size at least
  three are equivalent to the Erdős–Gyárfás conjecture for bipartite graphs.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Finset

universe u

/-! ### Section 4.1: Conjecture 4.1 and Theorem 4.2 -/

/-- The **Erdős–Gyárfás conjecture**: every nonempty finite simple graph with minimum degree at
least three contains a cycle of power-of-two length. -/
def ErdosGyarfasConjecture : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, 3 ≤ G.degree v) → HasDyadicCycle G

/-- **Conjecture 4.1** (Ducoffe–Dumitru, arXiv:2609.28594v1): every finite simple graph with at
most one vertex of degree at most two and at least one vertex of degree at least three contains a
cycle of power-of-two length. -/
def Conjecture41 : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    #(Finset.univ.filter fun v : V => G.degree v ≤ 2) ≤ 1 →
      (∃ v : V, 3 ≤ G.degree v) → HasDyadicCycle G

private theorem conjecture41_of_erdosGyarfas_aux (hEG : ErdosGyarfasConjecture.{u}) :
    ∀ (n : ℕ) (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      #(Finset.univ.filter fun v : V => G.degree v ≤ 2) ≤ 1 →
      (∃ v : V, 3 ≤ G.degree v) → HasDyadicCycle G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ hcard hle1 ⟨v₃, hv₃⟩
    classical
    by_cases h0 : #(Finset.univ.filter fun v : V => G.degree v ≤ 2) = 0
    · have : Nonempty V := ⟨v₃⟩
      refine hEG V G fun v => ?_
      by_contra hlt
      have hv_mem : v ∈ Finset.univ.filter fun v : V => G.degree v ≤ 2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hpos := Finset.card_pos.mpr ⟨v, hv_mem⟩
      omega
    · have h1 : #(Finset.univ.filter fun v : V => G.degree v ≤ 2) = 1 := by omega
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
      have hv_mem : v ∈ Finset.univ.filter fun w : V => G.degree w ≤ 2 := by rw [hv_eq]; simp
      have hdv : G.degree v ≤ 2 := (Finset.mem_filter.mp hv_mem).2
      have hother : ∀ w : V, w ≠ v → 3 ≤ G.degree w := by
        intro w hne
        by_contra hlt
        have hw_mem : w ∈ Finset.univ.filter fun x : V => G.degree x ≤ 2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [hv_eq, Finset.mem_singleton] at hw_mem
        exact hne hw_mem
      have hcard_del : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
        have hc := Fintype.card_subtype_compl (fun x : V => x = v)
        have h1' : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
        rw [h1'] at hc
        change Fintype.card {x : V // ¬x = v} = n - 1
        omega
      have hv₃_ne : v₃ ≠ v := by rintro rfl; omega
      have hn_pos : 1 ≤ n := by
        have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₃⟩; omega
      -- Helper: degree of x ≠ v in G - v
      let G' := G.induce ({v}ᶜ : Set V)
      have hdeg_G' : ∀ x : ({v}ᶜ : Set V),
          G'.degree x = if G.Adj v x.1 then G.degree x.1 - 1 else G.degree x.1 := by
        intro x
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        have hcard_sdiff : #(G'.neighborFinset x) = #(G.neighborFinset x.1 \ {v}) := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy
            exact Finset.mem_sdiff.mpr
              ⟨(G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp hy),
                Finset.notMem_singleton.mpr y.2⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro u hu
            rw [Finset.mem_sdiff, Finset.mem_singleton, SimpleGraph.mem_neighborFinset] at hu
            exact ⟨⟨u, hu.2⟩, (G'.mem_neighborFinset _ _).mpr hu.1, rfl⟩
        rw [hcard_sdiff]
        split_ifs with hadj
        · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
            ((G.mem_neighborFinset _ _).mpr hadj.symm)), Finset.card_singleton]
        · have hnot : v ∉ G.neighborFinset x.1 := fun h => hadj ((G.mem_neighborFinset _ _).mp h).symm
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot]
      -- Case split on G.degree v ∈ {0, 1, 2}
      have hcases : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 := by omega
      rcases hcases with hd0 | hd1 | hd2
      · -- d(v) = 0: G - v has minimum degree ≥ 3 and is nonempty!
        have : Nonempty ({v}ᶜ : Set V) := ⟨⟨v₃, hv₃_ne⟩⟩
        have hmin' : ∀ x : ({v}ᶜ : Set V), 3 ≤ G'.degree x := by
          intro x
          have hno : ¬G.Adj v x.1 := by
            intro hadj
            have hpos : 0 < G.degree v := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨x.1, (G.mem_neighborFinset _ _).mpr hadj⟩
            omega
          rw [hdeg_G' x]
          simp [hno]
          exact hother x.1 x.2
        exact hasDyadicCycle_of_emb (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)) (hEG _ G' hmin')
      · -- d(v) = 1: G - v has at most one vertex of degree ≤ 2 (unique neighbour u of v) and a
        -- vertex of degree ≥ 3 (any neighbour w ≠ v of u)!
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [G.card_neighborFinset_eq_degree]; exact hd1)
        have hvu : G.Adj v u := (G.mem_neighborFinset _ _).mp (by rw [hu_eq]; simp)
        have hu_ne : u ≠ v := hvu.ne.symm
        have hsub : (Finset.univ.filter fun x : ({v}ᶜ : Set V) => G'.degree x ≤ 2) ⊆
            {⟨u, hu_ne⟩} := by
          intro x hx
          have hdx : G'.degree x ≤ 2 := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_singleton]
          by_contra hxu
          have hno : ¬G.Adj v x.1 := by
            intro hadj
            have : x.1 ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
            rw [hu_eq, Finset.mem_singleton] at this
            exact hxu (Subtype.ext this)
          rw [hdeg_G' x] at hdx
          simp only [hno, ↓reduceIte] at hdx
          have := hother x.1 x.2
          omega
        have hle1' : #(Finset.univ.filter fun x : ({v}ᶜ : Set V) => G'.degree x ≤ 2) ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by simp)
        -- Find a vertex of degree ≥ 3 in G': u has degree ≥ 3 in G, so ≥ 2 neighbours ≠ v!
        have hu3 : 3 ≤ G.degree u := hother u hu_ne
        have hpos_w : 0 < #((G.neighborFinset u).erase v) := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvu.symm),
            G.card_neighborFinset_eq_degree]
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos_w
        have hwv : w ≠ v := Finset.ne_of_mem_erase hw
        have huw : G.Adj u w := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw)
        have hwu : w ≠ u := huw.ne.symm
        have hno_vw : ¬G.Adj v w := by
          intro hadj
          have : w ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
          rw [hu_eq, Finset.mem_singleton] at this
          exact hwu this
        have hw3' : 3 ≤ G'.degree ⟨w, hwv⟩ := by
          rw [hdeg_G' ⟨w, hwv⟩]
          simp only [hno_vw, ↓reduceIte]
          exact hother w hwv
        have hdyad' : HasDyadicCycle G' :=
          ih (n - 1) (by omega) ({v}ᶜ : Set V) G' hcard_del hle1' ⟨⟨w, hwv⟩, hw3'⟩
        exact hasDyadicCycle_of_emb (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)) hdyad'
      · -- d(v) = 2: glue two copies of G at v via glueAt G v!
        let H := glueAt G v
        have : Nonempty (GlueVert V v) := ⟨none⟩
        have hminH : ∀ x : GlueVert V v, 3 ≤ H.degree x := by
          intro x
          cases x with
          | none => rw [degree_glueAt_none, hd2]; omega
          | some x => cases x with
            | inl y => rw [degree_glueAt_inl]; exact hother y.1 y.2
            | inr y => rw [degree_glueAt_inr]; exact hother y.1 y.2
        have hdyadH : HasDyadicCycle H := hEG (GlueVert V v) H hminH
        by_contra hno
        exact not_hasDyadicCycle_glueAt hno hdyadH

/-- **Theorem 4.2** (Ducoffe–Dumitru, arXiv:2609.28594v1). Conjecture 4.1 is equivalent to the
Erdős–Gyárfás conjecture. -/
theorem conjecture41_iff_erdosGyarfas : Conjecture41.{u} ↔ ErdosGyarfasConjecture.{u} := by
  constructor
  · intro h41 V _ _ G _ hmin
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h0 : #(Finset.univ.filter fun v : V => G.degree v ≤ 2) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have := (Finset.mem_filter.mp hv).2
      have := hmin v
      omega
    exact h41 V G (by omega) ⟨v₀, hmin v₀⟩
  · intro hEG V _ G _ hle1 hex
    exact conjecture41_of_erdosGyarfas_aux hEG (Fintype.card V) V G rfl hle1 hex

/-! ### Section 4.2: edge-colored graphs, Conjecture 4.3, and Theorem 4.4 -/

/-- A simple graph `G` is **bipartite** if it admits a proper `2`-colouring `V → Bool`. -/
def IsBipartite {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : V → Bool, ∀ u v : V, G.Adj u v → f u ≠ f v

/-- The **Erdős–Gyárfás conjecture for bipartite graphs**. -/
def BipartiteErdosGyarfas : Prop :=
  ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBipartite G → (∀ v : V, 3 ≤ G.degree v) → HasDyadicCycle G

/-- `G` contains a **rainbow cycle** of length `n` under edge colouring `col : Sym2 V → C`. -/
def HasRainbowCycleOfLength {V C : Type u} (G : SimpleGraph V) (col : Sym2 V → C) (n : ℕ) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n ∧ (c.edges.map col).Nodup

/-- `G` contains a rainbow cycle of power-of-two length. -/
def HasRainbowDyadicCycle {V C : Type u} (G : SimpleGraph V) (col : Sym2 V → C) : Prop :=
  ∃ k : ℕ, HasRainbowCycleOfLength G col (2 ^ k)

/-- **Conjecture 4.3** (Ducoffe–Dumitru, arXiv:2609.28594v1): let `(G, col)` be a nonempty finite
edge-colored graph such that every vertex is incident to at least three distinct colours and the
edges of every used colour induce a clique of size at least three. Then `(G, col)` contains a
rainbow dyadic cycle. -/
def Conjecture43 : Prop :=
  ∀ (V C : Type u) [Fintype V] [Nonempty V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : Sym2 V → C),
    (∀ v : V, 3 ≤ #(Finset.univ.filter fun c : C => ∃ u : V, G.Adj v u ∧ col s(v, u) = c)) →
    (∀ c : C, (∃ u v : V, G.Adj u v ∧ col s(u, v) = c) →
      3 ≤ #(Finset.univ.filter fun v : V => ∃ u : V, G.Adj v u ∧ col s(v, u) = c) ∧
      ∀ u v : V, u ≠ v →
        (∃ w : V, G.Adj u w ∧ col s(u, w) = c) →
        (∃ w : V, G.Adj v w ∧ col s(v, w) = c) →
        G.Adj u v ∧ col s(u, v) = c) →
    HasRainbowDyadicCycle G col

/-- Helper: compress an alternating simple path between `Sum.inl a` and `Sum.inl b` in a bipartite
graph `B` on `V ⊕ C'` into a path in `G`. -/
private def compressBipWalk {V C' : Type u} {G : SimpleGraph V} {col : Sym2 V → C'}
    {B : SimpleGraph (V ⊕ C')}
    (hB_no_inl : ∀ x y : V, ¬B.Adj (Sum.inl x) (Sum.inl y))
    (hB_no_inr : ∀ x y : C', ¬B.Adj (Sum.inr x) (Sum.inr y))
    (hstep : ∀ {v₁ v₂ : V} {c : C'}, v₁ ≠ v₂ → B.Adj (Sum.inl v₁) (Sum.inr c) →
      B.Adj (Sum.inr c) (Sum.inl v₂) → G.Adj v₁ v₂ ∧ col s(v₁, v₂) = c) :
    ∀ {a b : V} (p : B.Walk (Sum.inl a) (Sum.inl b)), p.IsPath → G.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := Sum.inl _) h1 _, _ => False.elim (hB_no_inl _ _ h1)
  | _, _, .cons (v := Sum.inr _) _ (.cons (v := Sum.inr _) h2 _), _ => False.elim (hB_no_inr _ _ h2)
  | a, _, .cons (v := Sum.inr _) h1 (.cons (v := Sum.inl v₂) h2 r), hp =>
    have ha_ne : a ≠ v₂ := by
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact fun heq => hnd.1.2 (by rw [heq]; exact Walk.start_mem_support r)
    .cons (hstep ha_ne h1 h2).1 (compressBipWalk hB_no_inl hB_no_inr hstep r hp.of_cons.of_cons)

private theorem compressBipWalk_spec {V C' : Type u} {G : SimpleGraph V} {col : Sym2 V → C'}
    {B : SimpleGraph (V ⊕ C')}
    (hB_no_inl : ∀ x y : V, ¬B.Adj (Sum.inl x) (Sum.inl y))
    (hB_no_inr : ∀ x y : C', ¬B.Adj (Sum.inr x) (Sum.inr y))
    (hstep : ∀ {v₁ v₂ : V} {c : C'}, v₁ ≠ v₂ → B.Adj (Sum.inl v₁) (Sum.inr c) →
      B.Adj (Sum.inr c) (Sum.inl v₂) → G.Adj v₁ v₂ ∧ col s(v₁, v₂) = c) :
    ∀ {a b : V} (p : B.Walk (Sum.inl a) (Sum.inl b)) (hp : p.IsPath),
      2 * (compressBipWalk hB_no_inl hB_no_inr hstep p hp).length = p.length ∧
      (compressBipWalk hB_no_inl hB_no_inr hstep p hp).IsPath ∧
      (∀ v, v ∈ (compressBipWalk hB_no_inl hB_no_inr hstep p hp).support → Sum.inl v ∈ p.support) ∧
      ((compressBipWalk hB_no_inl hB_no_inr hstep p hp).edges.map col).Nodup ∧
      (∀ c, c ∈ (compressBipWalk hB_no_inl hB_no_inr hstep p hp).edges.map col → Sum.inr c ∈ p.support)
  | _, _, .nil, _ => by
    simp only [compressBipWalk]
    exact ⟨rfl, Walk.IsPath.nil, fun v hv => by
      simp only [Walk.support_nil, List.mem_singleton] at hv; simp [hv],
      List.nodup_nil, fun _ hc => by simp at hc⟩
  | _, _, .cons (v := Sum.inl _) h1 _, _ => False.elim (hB_no_inl _ _ h1)
  | _, _, .cons (v := Sum.inr _) _ (.cons (v := Sum.inr _) h2 _), _ => False.elim (hB_no_inr _ _ h2)
  | a, _, .cons (v := Sum.inr c) h1 (.cons (v := Sum.inl v₂) h2 r), hp => by
    have hr_p : r.IsPath := hp.of_cons.of_cons
    have ih := compressBipWalk_spec hB_no_inl hB_no_inr hstep r hr_p
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    have ha_ne : a ≠ v₂ := fun heq => hnd.1.2 (by rw [heq]; exact Walk.start_mem_support r)
    have hcol : col s(a, v₂) = c := (hstep ha_ne h1 h2).2
    have ha_not_r : a ∉ (compressBipWalk hB_no_inl hB_no_inr hstep r hr_p).support := fun hm =>
      hnd.1.2 (ih.2.2.1 a hm)
    have hc_not_r : c ∉ (compressBipWalk hB_no_inl hB_no_inr hstep r hr_p).edges.map col := fun hm =>
      hnd.2.1 (ih.2.2.2.2 c hm)
    simp only [compressBipWalk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Walk.length_cons]; omega
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨ha_not_r, ih.2.1.support_nodup⟩
    · intro v hv
      simp only [Walk.support_cons, List.mem_cons] at hv ⊢
      rcases hv with rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (ih.2.2.1 v hv'))
    · simp only [Walk.edges_cons, List.map_cons, List.nodup_cons, hcol]
      exact ⟨hc_not_r, ih.2.2.2.1⟩
    · intro c' hc'
      simp only [Walk.edges_cons, List.map_cons, List.mem_cons, hcol] at hc'
      simp only [Walk.support_cons, List.mem_cons]
      rcases hc' with rfl | hc''
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ih.2.2.2.2 c' hc''))

/-- Lift a walk in a rainbow-edge-colored half-square `GX` on `{v // f v = false}` to a walk of
twice the length in the ambient bipartite graph `B` by inserting `col s(x₁, x₂)`. -/
private def liftRainbowWalk {V : Type u} {B : SimpleGraph V} {f : V → Bool}
    {GX : SimpleGraph {v : V // f v = false}}
    (col : Sym2 {v : V // f v = false} → {v : V // f v = true})
    (hcol_adj : ∀ {x₁ x₂ : {v : V // f v = false}}, GX.Adj x₁ x₂ →
      B.Adj x₁.1 (col s(x₁, x₂)).1 ∧ B.Adj (col s(x₁, x₂)).1 x₂.1) :
    ∀ {a b : {v : V // f v = false}}, GX.Walk a b → B.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h q =>
    .cons (hcol_adj h).1 (.cons (hcol_adj h).2 (liftRainbowWalk col hcol_adj q))

private theorem liftRainbowWalk_spec {V : Type u} {B : SimpleGraph V} {f : V → Bool}
    {GX : SimpleGraph {v : V // f v = false}}
    (col : Sym2 {v : V // f v = false} → {v : V // f v = true})
    (hcol_adj : ∀ {x₁ x₂ : {v : V // f v = false}}, GX.Adj x₁ x₂ →
      B.Adj x₁.1 (col s(x₁, x₂)).1 ∧ B.Adj (col s(x₁, x₂)).1 x₂.1)
    {a b : {v : V // f v = false}} (p : GX.Walk a b) :
    (liftRainbowWalk col hcol_adj p).length = 2 * p.length ∧
    ∀ z ∈ (liftRainbowWalk col hcol_adj p).support,
      (∃ x ∈ p.support, z = x.1) ∨ (∃ y ∈ p.edges.map col, z = y.1) := by
  induction p with
  | nil =>
    refine ⟨rfl, fun z hz => ?_⟩
    simp only [liftRainbowWalk, Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl ⟨_, by simp, hz⟩
  | @cons x₁ x₂ c h q ih =>
    refine ⟨by simp [liftRainbowWalk, ih.1]; omega, fun z hz => ?_⟩
    simp only [liftRainbowWalk, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz'
    · exact Or.inl ⟨x₁, by simp, rfl⟩
    · exact Or.inr ⟨col s(x₁, x₂), by simp, rfl⟩
    · rcases ih.2 z hz' with ⟨w, hw, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

private theorem liftRainbowWalk_isPath {V : Type u} {B : SimpleGraph V} {f : V → Bool}
    {GX : SimpleGraph {v : V // f v = false}}
    (col : Sym2 {v : V // f v = false} → {v : V // f v = true})
    (hcol_adj : ∀ {x₁ x₂ : {v : V // f v = false}}, GX.Adj x₁ x₂ →
      B.Adj x₁.1 (col s(x₁, x₂)).1 ∧ B.Adj (col s(x₁, x₂)).1 x₂.1)
    {a b : {v : V // f v = false}} {p : GX.Walk a b} (hp : p.IsPath)
    (hrain : (p.edges.map col).Nodup) :
    (liftRainbowWalk col hcol_adj p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons x₁ x₂ c h q ih =>
    have hq_p : q.IsPath := hp.of_cons
    have hq_r : (q.edges.map col).Nodup := (List.nodup_cons.mp (by simpa using hrain)).2
    have hq_lifted := ih hq_p hq_r
    have hx₁_not : x₁ ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hy_not : col s(x₁, x₂) ∉ q.edges.map col := (List.nodup_cons.mp (by simpa using hrain)).1
    have hXY : ∀ (x : {v : V // f v = false}) (y : {v : V // f v = true}), x.1 ≠ y.1 := fun x y heq => by
      have h1 := x.2; have h2 := y.2; rw [heq] at h1; simp [h1] at h2
    have hx₁_not_q : x₁.1 ∉ (liftRainbowWalk col hcol_adj q).support := by
      intro hm
      rcases (liftRainbowWalk_spec col hcol_adj q).2 _ hm with ⟨w, hw, heq⟩ | ⟨y, _, heq⟩
      · exact hx₁_not (Subtype.ext heq ▸ hw)
      · exact hXY x₁ y heq
    have hy_not_q : (col s(x₁, x₂)).1 ∉ (liftRainbowWalk col hcol_adj q).support := by
      intro hm
      rcases (liftRainbowWalk_spec col hcol_adj q).2 _ hm with ⟨w, _, heq⟩ | ⟨y, hy, heq⟩
      · exact hXY w (col s(x₁, x₂)) heq.symm
      · exact hy_not (Subtype.ext heq ▸ hy)
    rw [Walk.isPath_def] at hq_lifted ⊢
    simp only [liftRainbowWalk, Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hXY x₁ _, hx₁_not_q⟩, hy_not_q, hq_lifted⟩

/-- **Theorem 4.4** (Ducoffe–Dumitru, arXiv:2609.28594v1). Conjecture 4.3 is equivalent to the
Erdős–Gyárfás conjecture for bipartite graphs. -/
theorem conjecture43_iff_bipartite_erdosGyarfas :
    Conjecture43.{u} ↔ BipartiteErdosGyarfas.{u} := by
  constructor
  · -- Conjecture 4.3 → Bipartite Erdős–Gyárfás (half-square reduction)
    intro h43 V _ _ B _ ⟨f, hf⟩ hmin
    classical
    by_cases hc4 : HasCycleOfLength B 4
    · exact hc4.hasDyadicCycle_of_four
    -- B is C₄-free; split into partite sets X (f = false) and Y (f = true)
    let X := {v : V // f v = false}
    let Y := {v : V // f v = true}
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hXne : Nonempty X := by
      cases hv₀ : f v₀
      · exact ⟨⟨v₀, hv₀⟩⟩
      · have hpos : 0 < #(B.neighborFinset v₀) := by
          rw [B.card_neighborFinset_eq_degree]; have := hmin v₀; omega
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
        have hadj := (B.mem_neighborFinset _ _).mp hu₀
        have hfu : f u₀ = false := by have := hf v₀ u₀ hadj; rw [hv₀] at this; cases h : f u₀ <;> simp_all
        exact ⟨⟨u₀, hfu⟩⟩
    -- Half-square GX on X
    let GX : SimpleGraph X :=
      { Adj x₁ x₂ := x₁ ≠ x₂ ∧ ∃ y : Y, B.Adj x₁.1 y.1 ∧ B.Adj x₂.1 y.1
        symm := ⟨fun _ _ ⟨hne, y, h1, h2⟩ => ⟨hne.symm, y, h2, h1⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    -- Common neighbour in Y is unique (by C₄-freeness)
    have huniq_y : ∀ {x₁ x₂ : X} {y₁ y₂ : Y}, x₁ ≠ x₂ →
        B.Adj x₁.1 y₁.1 → B.Adj x₂.1 y₁.1 → B.Adj x₁.1 y₂.1 → B.Adj x₂.1 y₂.1 → y₁ = y₂ := by
      intro x₁ x₂ y₁ y₂ hne h11 h21 h12 h22
      by_contra hyne
      exact hc4 (hasCycleOfLength_four h11 h21.symm h22 h12.symm
        (fun h => hne (Subtype.ext h)) (fun h => hyne (Subtype.ext h)))
    have hYne : Nonempty Y := by
      obtain ⟨x₀⟩ := hXne
      have hpos : 0 < #(B.neighborFinset x₀.1) := by
        rw [B.card_neighborFinset_eq_degree]; have := hmin x₀.1; omega
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
      have hadj := (B.mem_neighborFinset _ _).mp hy₀
      have hfy : f y₀ = true := by have := hf x₀.1 y₀ hadj; rw [x₀.2] at this; cases h : f y₀ <;> simp_all
      exact ⟨⟨y₀, hfy⟩⟩
    obtain ⟨y_def⟩ := hYne
    -- Edge colouring col : Sym2 X → Y sending each edge of GX to its unique common neighbour in Y
    let col : Sym2 X → Y := Sym2.lift
      ⟨fun x₁ x₂ => if h : ∃ y : Y, x₁ ≠ x₂ ∧ B.Adj x₁.1 y.1 ∧ B.Adj x₂.1 y.1
        then Classical.choose h else y_def,
      by
        intro x₁ x₂
        by_cases h : ∃ y : Y, x₁ ≠ x₂ ∧ B.Adj x₁.1 y.1 ∧ B.Adj x₂.1 y.1
        · have h' : ∃ y : Y, x₂ ≠ x₁ ∧ B.Adj x₂.1 y.1 ∧ B.Adj x₁.1 y.1 := by
            obtain ⟨y, hne, h1, h2⟩ := h; exact ⟨y, hne.symm, h2, h1⟩
          simp only [h, h', ↓reduceDIte]
          have s1 := Classical.choose_spec h
          have s2 := Classical.choose_spec h'
          exact huniq_y s1.1 s1.2.1 s1.2.2 s2.2.2 s2.2.1
        · have h' : ¬∃ y : Y, x₂ ≠ x₁ ∧ B.Adj x₂.1 y.1 ∧ B.Adj x₁.1 y.1 := fun ⟨y, hne, h1, h2⟩ =>
            h ⟨y, hne.symm, h2, h1⟩
          simp only [h, h', ↓reduceDIte]⟩
    have hcol_eq : ∀ {x₁ x₂ : X} {y : Y}, x₁ ≠ x₂ → B.Adj x₁.1 y.1 → B.Adj x₂.1 y.1 →
        col s(x₁, x₂) = y := by
      intro x₁ x₂ y hne h1 h2
      have hex : ∃ y' : Y, x₁ ≠ x₂ ∧ B.Adj x₁.1 y'.1 ∧ B.Adj x₂.1 y'.1 := ⟨y, hne, h1, h2⟩
      change (if h : ∃ y' : Y, x₁ ≠ x₂ ∧ B.Adj x₁.1 y'.1 ∧ B.Adj x₂.1 y'.1
        then Classical.choose h else y_def) = y
      simp only [hex, ↓reduceDIte]
      have hs := Classical.choose_spec hex
      exact huniq_y hne hs.2.1 hs.2.2 h1 h2
    have hcol_adj : ∀ {x₁ x₂ : X}, GX.Adj x₁ x₂ →
        B.Adj x₁.1 (col s(x₁, x₂)).1 ∧ B.Adj (col s(x₁, x₂)).1 x₂.1 := by
      intro x₁ x₂ ⟨hne, y, h1, h2⟩
      rw [hcol_eq hne h1 h2]
      exact ⟨h1, h2.symm⟩
    -- Helper: vertex x ∈ X is incident to color y in GX iff B.Adj x.1 y.1
    have hinc_iff : ∀ (x : X) (y : Y),
        (∃ x' : X, GX.Adj x x' ∧ col s(x, x') = y) ↔ B.Adj x.1 y.1 := by
      intro x y
      constructor
      · rintro ⟨x', hxx', rfl⟩
        exact (hcol_adj hxx').1
      · intro hxy
        -- y has degree ≥ 3 in B, so some neighbour u ≠ x.1 of y lies in X
        have hpos : 0 < #((B.neighborFinset y.1).erase x.1) := by
          rw [Finset.card_erase_of_mem ((B.mem_neighborFinset _ _).mpr hxy.symm),
            B.card_neighborFinset_eq_degree]
          have := hmin y.1; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have hux : u ≠ x.1 := Finset.ne_of_mem_erase hu
        have hyu : B.Adj y.1 u := (B.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hu)
        have hfu : f u = false := by
          have := hf y.1 u hyu; rw [y.2] at this; cases h : f u <;> simp_all
        let x' : X := ⟨u, hfu⟩
        have hne : x ≠ x' := fun h => hux (congrArg Subtype.val h).symm
        exact ⟨x', ⟨hne, y, hxy, hyu.symm⟩, hcol_eq hne hxy hyu.symm⟩
    -- Check hypotheses of Conjecture 4.3 on (GX, col)
    have hcolors : ∀ x : X,
        3 ≤ #(Finset.univ.filter fun y : Y => ∃ x' : X, GX.Adj x x' ∧ col s(x, x') = y) := by
      intro x
      have hcard : #(Finset.univ.filter fun y : Y => ∃ x' : X, GX.Adj x x' ∧ col s(x, x') = y) =
          B.degree x.1 := by
        rw [← B.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          exact (B.mem_neighborFinset _ _).mpr ((hinc_iff x y).mp (Finset.mem_filter.mp hy).2)
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro u hu
          have hxu := (B.mem_neighborFinset _ _).mp hu
          have hfu : f u = true := by
            have := hf x.1 u hxu; rw [x.2] at this; cases h : f u <;> simp_all
          exact ⟨⟨u, hfu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinc_iff x ⟨u, hfu⟩).mpr hxu⟩, rfl⟩
      rw [hcard]; exact hmin x.1
    have hcliques : ∀ y : Y, (∃ x₁ x₂ : X, GX.Adj x₁ x₂ ∧ col s(x₁, x₂) = y) →
        3 ≤ #(Finset.univ.filter fun x : X => ∃ x' : X, GX.Adj x x' ∧ col s(x, x') = y) ∧
        ∀ x₁ x₂ : X, x₁ ≠ x₂ →
          (∃ w : X, GX.Adj x₁ w ∧ col s(x₁, w) = y) →
          (∃ w : X, GX.Adj x₂ w ∧ col s(x₂, w) = y) →
          GX.Adj x₁ x₂ ∧ col s(x₁, x₂) = y := by
      intro y _
      refine ⟨?_, fun x₁ x₂ hne h1 h2 => ?_⟩
      · have hcard : #(Finset.univ.filter fun x : X => ∃ x' : X, GX.Adj x x' ∧ col s(x, x') = y) =
            B.degree y.1 := by
          rw [← B.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            exact (B.mem_neighborFinset _ _).mpr ((hinc_iff x y).mp (Finset.mem_filter.mp hx).2).symm
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro u hu
            have hyu := (B.mem_neighborFinset _ _).mp hu
            have hfu : f u = false := by
              have := hf y.1 u hyu; rw [y.2] at this; cases h : f u <;> simp_all
            exact ⟨⟨u, hfu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinc_iff ⟨u, hfu⟩ y).mpr hyu.symm⟩, rfl⟩
        rw [hcard]; exact hmin y.1
      · have h1' := (hinc_iff x₁ y).mp h1
        have h2' := (hinc_iff x₂ y).mp h2
        exact ⟨⟨hne, y, h1', h2'⟩, hcol_eq hne h1' h2'⟩
    -- Apply Conjecture 4.3 to get a rainbow cycle of length 2^k in (GX, col), then lift to 2^(k+1) in B!
    obtain ⟨k, u, c, hcyc, hlen, hrain⟩ := h43 X Y GX col hcolors hcliques
    cases c with
    | nil => exact (hcyc.ne_nil rfl).elim
    | @cons _ v _ h q =>
      have hq_path : q.IsPath := (Walk.cons_isCycle_iff q h).mp hcyc |>.1
      have hq_rain : (q.edges.map col).Nodup := (List.nodup_cons.mp (by simpa using hrain)).2
      have hy_not_q : col s(u, v) ∉ q.edges.map col := (List.nodup_cons.mp (by simpa using hrain)).1
      have hq_lifted := liftRainbowWalk_isPath col hcol_adj hq_path hq_rain
      have hXY : ∀ (x : X) (y : Y), x.1 ≠ y.1 := fun x y heq => by
        have h1 := x.2; have h2 := y.2; rw [heq] at h1; simp [h1] at h2
      have hy_not_sup : (col s(u, v)).1 ∉ (liftRainbowWalk col hcol_adj q).support := by
        intro hm
        rcases (liftRainbowWalk_spec col hcol_adj q).2 _ hm with ⟨w, _, heq⟩ | ⟨y, hy, heq⟩
        · exact hXY w (col s(u, v)) heq.symm
        · exact hy_not_q (Subtype.ext heq ▸ hy)
      refine ⟨k + 1, u.1, liftRainbowWalk col hcol_adj (.cons h q), ?_, ?_⟩
      · change (Walk.cons (hcol_adj h).1 (Walk.cons (hcol_adj h).2 (liftRainbowWalk col hcol_adj q))).IsCycle
        rw [Walk.cons_isCycle_iff]
        refine ⟨?_, ?_⟩
        · rw [Walk.isPath_def] at hq_lifted ⊢
          simp only [Walk.support_cons, List.nodup_cons]
          exact ⟨hy_not_sup, hq_lifted⟩
        · simp only [Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hXY u (col s(u, v)) h1
            · exact h.1 (Subtype.ext h1)
          · intro hmem
            exact hy_not_sup (Walk.snd_mem_support_of_mem_edges (liftRainbowWalk col hcol_adj q) hmem)
      · rw [(liftRainbowWalk_spec col hcol_adj (.cons h q)).1, hlen, pow_succ']
  · -- Bipartite Erdős–Gyárfás → Conjecture 4.3 (vertex–colour incidence bipartite graph B)
    intro hBip V C _ _ _ _ G _ col hcolors hcliques
    classical
    let C' := {c : C // ∃ u v : V, G.Adj u v ∧ col s(u, v) = c}
    let B : SimpleGraph (V ⊕ C') :=
      { Adj
        | Sum.inl v, Sum.inr c => ∃ u : V, G.Adj v u ∧ col s(v, u) = c.1
        | Sum.inr c, Sum.inl v => ∃ u : V, G.Adj v u ∧ col s(v, u) = c.1
        | Sum.inl _, Sum.inl _ => False
        | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
        loopless := ⟨fun a h => by cases a <;> exact h⟩ }
    have hB_bip : IsBipartite B := ⟨Sum.isLeft, fun a b h => by
      cases a <;> cases b <;> first | exact h.elim | simp⟩
    have hB_no_inl : ∀ x y : V, ¬B.Adj (Sum.inl x) (Sum.inl y) := fun _ _ h => h
    have hB_no_inr : ∀ x y : C', ¬B.Adj (Sum.inr x) (Sum.inr y) := fun _ _ h => h
    have hB_left : ∀ {a b : V ⊕ C'}, B.Adj a b →
        (∃ v c, a = Sum.inl v ∧ b = Sum.inr c) ∨ (∃ c v, a = Sum.inr c ∧ b = Sum.inl v) := by
      intro a b h
      cases a with
      | inl v => cases b with
        | inl _ => exact h.elim
        | inr c => exact Or.inl ⟨v, c, rfl, rfl⟩
      | inr c => cases b with
        | inl v => exact Or.inr ⟨c, v, rfl, rfl⟩
        | inr _ => exact h.elim
    have hB_min : ∀ x : V ⊕ C', 3 ≤ B.degree x := by
      intro x
      cases x with
      | inl v =>
        have hcard : B.degree (Sum.inl v) =
            #(Finset.univ.filter fun c : C => ∃ u : V, G.Adj v u ∧ col s(v, u) = c) := by
          rw [← B.card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij
            (fun c hc =>
              let h := (Finset.mem_filter.mp hc).2
              Sum.inr (⟨c, v, Classical.choose h, (Classical.choose_spec h).1,
                (Classical.choose_spec h).2⟩ : C')) ?_ ?_ ?_
          · intro c hc
            exact (B.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hc).2
          · intro c₁ _ c₂ _ heq
            exact congrArg Subtype.val (Sum.inr.inj heq)
          · intro y hy
            cases y with
            | inl _ => exact ((B.mem_neighborFinset _ _).mp hy).elim
            | inr c =>
              refine ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.mem_neighborFinset _ _).mp hy⟩,
                congrArg Sum.inr (Subtype.ext rfl)⟩
        rw [hcard]; exact hcolors v
      | inr c =>
        have hcard : B.degree (Sum.inr c) =
            #(Finset.univ.filter fun v : V => ∃ u : V, G.Adj v u ∧ col s(v, u) = c.1) := by
          rw [← B.card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij (fun v _ => (Sum.inl v : V ⊕ C')) ?_ ?_ ?_
          · intro v hv
            exact (B.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2
          · intro v₁ _ v₂ _ heq
            exact Sum.inl.inj heq
          · intro y hy
            cases y with
            | inr _ => exact ((B.mem_neighborFinset _ _).mp hy).elim
            | inl v =>
              exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.mem_neighborFinset _ _).mp hy⟩, rfl⟩
        rw [hcard]; exact (hcliques c.1 c.2).1
    have hstep : ∀ {v₁ v₂ : V} {c : C'}, v₁ ≠ v₂ → B.Adj (Sum.inl v₁) (Sum.inr c) →
        B.Adj (Sum.inr c) (Sum.inl v₂) → G.Adj v₁ v₂ ∧ col s(v₁, v₂) = c.1 :=
      fun {_ _ c} hne h1 h2 => (hcliques c.1 c.2).2 _ _ hne h1 h2
    -- B has no C₄ (since two distinct colours would force col s(x, y) to take two values!)
    have hnoC4 : ¬HasCycleOfLength B 4 := by
      rintro ⟨u, p, hcyc, hlen⟩
      cases p with
      | nil => simp at hlen
      | @cons _ b _ h1 p1 =>
        cases p1 with
        | nil => simp at hlen
        | @cons _ c _ h2 p2 =>
          cases p2 with
          | nil => simp at hlen
          | @cons _ d _ h3 p3 =>
            cases p3 with
            | nil => simp at hlen
            | @cons _ e _ h4 p4 =>
              cases p4 with
              | cons _ _ => simp at hlen
              | nil =>
                have hnd := (Walk.cons_isCycle_iff _ h1).mp hcyc |>.1.support_nodup
                simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                  List.not_mem_nil, or_false, not_or] at hnd
                cases u with
                | inl x =>
                  rcases hB_left h1 with ⟨_, c₁, _, rfl⟩ | ⟨_, _, h, _⟩
                  · rcases hB_left h2 with ⟨_, _, h, _⟩ | ⟨_, y, _, rfl⟩
                    · simp at h
                    · rcases hB_left h3 with ⟨_, c₂, _, rfl⟩ | ⟨_, _, h, _⟩
                      · have hxy : x ≠ y := fun heq => hnd.2.1.2 (congrArg Sum.inl heq.symm)
                        have hc12 : c₁ ≠ c₂ := fun heq => hnd.1.2.1 (congrArg Sum.inr heq)
                        have e1 := (hstep hxy h1 h2).2
                        have e2 := (hstep hxy h4.symm h3.symm).2
                        exact hc12 (Subtype.ext (e1.symm.trans e2))
                      · simp at h
                  · simp at h
                | inr c₁ =>
                  rcases hB_left h1 with ⟨_, _, h, _⟩ | ⟨_, x, _, rfl⟩
                  · simp at h
                  · rcases hB_left h2 with ⟨_, c₂, _, rfl⟩ | ⟨_, _, h, _⟩
                    · rcases hB_left h3 with ⟨_, _, h, _⟩ | ⟨_, y, _, rfl⟩
                      · simp at h
                      · have hxy : x ≠ y := fun heq => hnd.1.2.1 (congrArg Sum.inl heq)
                        have hc12 : c₁ ≠ c₂ := fun heq => hnd.2.1.2 (congrArg Sum.inr heq.symm)
                        have e1 := (hstep hxy h1.symm h4.symm).2
                        have e2 := (hstep hxy h2 h3).2
                        exact hc12 (Subtype.ext (e1.symm.trans e2))
                    · simp at h
    -- Apply Bipartite Erdős–Gyárfás to B!
    have : Nonempty (V ⊕ C') := Nonempty.map Sum.inl ‹Nonempty V›
    obtain ⟨q, u, p, hcyc, hlen⟩ := hBip (V ⊕ C') B hB_bip hB_min
    -- Rotate p to start at some Sum.inl v₀
    have hex_inl : ∃ v₀ : V, Sum.inl v₀ ∈ p.support := by
      cases p with
      | nil => exact (hcyc.ne_nil rfl).elim
      | @cons _ b _ h _ =>
        rcases hB_left h with ⟨v, _, rfl, _⟩ | ⟨_, v, _, rfl⟩
        · exact ⟨v, by simp⟩
        · exact ⟨v, by simp [Walk.support_cons]⟩
    obtain ⟨v₀, hv₀⟩ := hex_inl
    let p' := p.rotate (Sum.inl v₀) hv₀
    have hp'_cyc : p'.IsCycle := hcyc.rotate hv₀
    have hp'_len : p'.length = 2 ^ q := by rw [Walk.length_rotate, hlen]
    -- Since p' is a simple cycle in C₄-free B, 2^q ≥ 8, so q ≥ 3
    have hq3 : 3 ≤ q := by
      have h3 := hp'_cyc.three_le_length
      rw [hp'_len] at h3
      cases q with
      | zero => simp at h3
      | succ q1 => cases q1 with
        | zero => simp at h3
        | succ q2 => cases q2 with
          | zero => exfalso; exact hnoC4 ⟨Sum.inl v₀, p', hp'_cyc, by simpa using hp'_len⟩
          | succ _ => omega
    -- Peel first two edges of p': inl v₀ — inr c₀ — inl v₁ — r — inl v₀
    cases hp'_eq : p' with
    | nil => exact (hp'_cyc.ne_nil hp'_eq).elim
    | @cons _ mid _ h1 q1 =>
      rw [hp'_eq] at hp'_cyc hp'_len
      cases mid with
      | inl _ => rcases hB_left h1 with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ <;> simp at h
      | inr c₀ =>
        cases q1 with
        | @cons _ next _ h2 r =>
          cases next with
          | inr _ => rcases hB_left h2 with ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ <;> simp at h
          | inl v₁ =>
            have hq1_path : (Walk.cons h2 r).IsPath := (Walk.cons_isCycle_iff _ h1).mp hp'_cyc |>.1
            have hr_path : r.IsPath := hq1_path.of_cons
            have hc₀_not_r : Sum.inr c₀ ∉ r.support :=
              (List.nodup_cons.mp hq1_path.support_nodup).1
            have hv₀_ne_v₁ : v₀ ≠ v₁ := by
              have hlen_r : 2 ≤ r.length := by
                have : 8 ≤ 2 ^ q := by
                  have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq3
                  simpa using this
                simp only [Walk.length_cons] at hp'_len; omega
              intro heq; subst heq
              cases r with
              | nil => simp at hlen_r
              | cons _ r' =>
                have hnd := hr_path.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (Walk.end_mem_support r')
            let col' : Sym2 V → C' := fun e =>
              if h : ∃ u v : V, G.Adj u v ∧ col s(u, v) = col e then ⟨col e, h⟩ else c₀
            have hstep' : ∀ {a b : V} {c : C'}, a ≠ b → B.Adj (Sum.inl a) (Sum.inr c) →
                B.Adj (Sum.inr c) (Sum.inl b) → G.Adj a b ∧ col' s(a, b) = c := by
              intro a b c hne ha hb
              obtain ⟨hab, hcol⟩ := hstep hne ha hb
              refine ⟨hab, ?_⟩
              dsimp [col']
              have hex : ∃ u v : V, G.Adj u v ∧ col s(u, v) = col s(a, b) := ⟨a, b, hab, rfl⟩
              simp only [hex, ↓reduceDIte]
              exact Subtype.ext hcol
            have hspec := compressBipWalk_spec hB_no_inl hB_no_inr hstep' r hr_path
            let rG := compressBipWalk hB_no_inl hB_no_inr hstep' r hr_path
            have hstep0 := hstep' hv₀_ne_v₁ h1 h2
            -- Build the rainbow cycle of length 2^(q - 1) in (G, col)
            refine ⟨q - 1, v₀, .cons hstep0.1 rG, ?_, ?_, ?_⟩
            · rw [Walk.cons_isCycle_iff]
              refine ⟨hspec.2.1, fun hmem => ?_⟩
              have hc₀_in : c₀ ∈ rG.edges.map col' := by
                rw [← hstep0.2]
                exact List.mem_map.mpr ⟨s(v₀, v₁), hmem, rfl⟩
              exact hc₀_not_r (hspec.2.2.2.2 c₀ hc₀_in)
            · simp only [Walk.length_cons] at hp'_len ⊢
              have hlen_eq : 2 * rG.length = r.length := hspec.1
              have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by
                have hq_eq : q = (q - 1) + 1 := by omega
                conv_lhs => rw [hq_eq, pow_succ']
              rw [h2q] at hp'_len
              omega
            · -- Rainbow: (cons hstep0.1 rG).edges.map col is Nodup because its lift to col' is Nodup!
              have hnodup' : ((Walk.cons hstep0.1 rG).edges.map col').Nodup := by
                simp only [Walk.edges_cons, List.map_cons, List.nodup_cons, hstep0.2]
                exact ⟨fun hm => hc₀_not_r (hspec.2.2.2.2 c₀ hm), hspec.2.2.2.1⟩
              -- For every edge e ∈ (cons hstep0.1 rG).edges, (col' e).1 = col e!
              have hmap_eq : (Walk.cons hstep0.1 rG).edges.map col =
                  ((Walk.cons hstep0.1 rG).edges.map col').map Subtype.val := by
                rw [List.map_map]
                refine List.map_congr_left fun e he => ?_
                induction e using Sym2.ind with
                | _ a b =>
                  have hab : G.Adj a b := Walk.adj_of_mem_edges _ he
                  dsimp [col']
                  have hex : ∃ u v : V, G.Adj u v ∧ col s(u, v) = col s(a, b) := ⟨a, b, hab, rfl⟩
                  simp [hex]
              rw [hmap_eq]
              exact hnodup'.map Subtype.val_injective

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
