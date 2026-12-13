import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Ducoffe–Dumitru Section 2: connectivity, 1-clique-sums, and biconnectivity (PR #140)

Formalizes Section 2 of Ducoffe–Dumitru,
*Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1:

* **Lemma 2.1** (`edge_in_dyadic_plus_one_cycle`): every edge of a minimal counterexample lies on
  a simple cycle of length `2^k + 1` (`k ≥ 1`), proved via edge contraction;
* **Corollary 2.2** (`connected`, `not_isBridge`, `isEdgeConnected_two`): every minimal
  counterexample is connected, bridgeless, and `2`-edge-connected;
* `glueAt`: reusable `1`-clique-sum of two copies of a graph at a vertex `c`, preserving
  dyadic-cycle-freeness (used in both Theorem 2.3 and Section 4's Theorem 4.2);
* **Theorem 2.3** (`cut_vertex_structure`): a non-biconnected minimal counterexample has a unique
  cut-vertex `c` of degree `4` whose deletion yields two equal-order, equal-edge connected
  components `A, B`, with `c` having exactly two degree-`3` neighbours in each and both blocks
  `G[A ∪ {c}]`, `G[B ∪ {c}]` `2`-degenerate;
* **Corollary 2.4** (`biconnected_of_even`): every minimal counterexample of even order is
  biconnected.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Finset

universe u

/-! ### Lemma 2.1: edge contraction and cycles of length `2^k + 1` -/

section EdgeContraction

variable {V : Type u} {G : SimpleGraph V}

/-- Lift a walk in the edge-contracted graph `G'` on `{w : V // w ≠ v}` whose support avoids the
contracted vertex `u₀` directly to a walk of the same length in `G`. -/
private def liftContractedWalk {u v : V} (huv : G.Adj u v)
    (G' : SimpleGraph {w : V // w ≠ v})
    (hG'_adj : ∀ {x y : {w : V // w ≠ v}}, G'.Adj x y →
      x.1 ≠ u → y.1 ≠ u → G.Adj x.1 y.1) :
    ∀ {a b : {w : V // w ≠ v}} (p : G'.Walk a b),
      (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∉ p.support → G.Walk a.1 b.1
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := b) h q, hnot =>
    have ha : a.1 ≠ u := fun heq => hnot (by
      rw [Walk.support_cons, List.mem_cons]
      have ha_eq : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) = a := Subtype.ext heq.symm
      exact Or.inl ha_eq)
    have hb : b.1 ≠ u := fun heq => hnot (by
      rw [Walk.support_cons, List.mem_cons]
      have hb_eq : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) = b := Subtype.ext heq.symm
      exact Or.inr (hb_eq ▸ Walk.start_mem_support q))
    have hq_not : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∉ q.support := fun hmem =>
      hnot (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hmem)
    .cons (hG'_adj h ha hb) (liftContractedWalk huv G' hG'_adj q hq_not)

private theorem liftContractedWalk_support {u v : V} (huv : G.Adj u v)
    (G' : SimpleGraph {w : V // w ≠ v})
    (hG'_adj : ∀ {x y : {w : V // w ≠ v}}, G'.Adj x y → x.1 ≠ u → y.1 ≠ u → G.Adj x.1 y.1)
    {a b : {w : V // w ≠ v}} (p : G'.Walk a b)
    (hnot : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∉ p.support) :
    (liftContractedWalk huv G' hG'_adj p hnot).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [liftContractedWalk, Walk.support_cons, List.map_cons]
    congr 1
    exact ih _

private theorem liftContractedWalk_length {u v : V} (huv : G.Adj u v)
    (G' : SimpleGraph {w : V // w ≠ v})
    (hG'_adj : ∀ {x y : {w : V // w ≠ v}}, G'.Adj x y → x.1 ≠ u → y.1 ≠ u → G.Adj x.1 y.1)
    {a b : {w : V // w ≠ v}} (p : G'.Walk a b)
    (hnot : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∉ p.support) :
    (liftContractedWalk huv G' hG'_adj p hnot).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [liftContractedWalk, Walk.length_cons]
    rw [ih]

private theorem liftContractedWalk_isPath {u v : V} (huv : G.Adj u v)
    (G' : SimpleGraph {w : V // w ≠ v})
    (hG'_adj : ∀ {x y : {w : V // w ≠ v}}, G'.Adj x y → x.1 ≠ u → y.1 ≠ u → G.Adj x.1 y.1)
    {a b : {w : V // w ≠ v}} {p : G'.Walk a b} (hp : p.IsPath)
    (hnot : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∉ p.support) :
    (liftContractedWalk huv G' hG'_adj p hnot).IsPath := by
  rw [Walk.isPath_def, liftContractedWalk_support]
  exact hp.support_nodup.map Subtype.val_injective

/-- **Lemma 2.1** (Ducoffe–Dumitru, arXiv:2609.28594v1). In a minimal counterexample, every edge
`s(u, v)` is contained in a simple cycle of length `2^k + 1` for some `k ≥ 1`. -/
theorem IsMinCounterexample.edge_in_dyadic_plus_one_cycle [Fintype V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {u v : V} (huv : G.Adj u v) :
    ∃ (k : ℕ) (c : G.Walk u u), 1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges := by
  classical
  -- Case 1: u and v share a common neighbour w (triangle, k = 1)
  by_cases htri : ∃ w : V, G.Adj u w ∧ G.Adj v w
  · obtain ⟨w, huw, hvw⟩ := htri
    refine ⟨1, .cons huv (.cons hvw (.cons huw.symm .nil)), le_rfl, ?_, rfl, by simp⟩
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, List.nodup_nil, or_false, not_or]
      exact ⟨⟨hvw.ne, huv.ne.symm⟩, huw.ne.symm, not_false, trivial⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or]
      refine ⟨?_, ?_⟩
      · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv.ne h1
        · exact huw.ne h1
      · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huw.ne h1
        · exact hvw.ne h2
  -- Case 2: u and v have no common neighbour; contract edge uv onto u₀ = ⟨u, huv.ne⟩
  · push Not at htri
    let W := {w : V // w ≠ v}
    let u₀ : W := ⟨u, huv.ne⟩
    let G' : SimpleGraph W :=
      { Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x = u₀ ∧ G.Adj v y.1) ∨ (y = u₀ ∧ G.Adj v x.1))
        symm := ⟨fun x y ⟨hne, h⟩ => ⟨hne.symm, by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, h⟩)
          · exact Or.inr (Or.inl ⟨rfl, h⟩)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    have hG'_adj : ∀ {x y : W}, G'.Adj x y → x.1 ≠ u → y.1 ≠ u → G.Adj x.1 y.1 := by
      intro x y ⟨_, h⟩ hx hy
      rcases h with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h
      · exact (hx rfl).elim
      · exact (hy rfl).elim
    -- Minimum degree ≥ 3 in G'
    have hdeg' : ∀ x : W, 3 ≤ G'.degree x := by
      intro x
      by_cases hxu : x = u₀
      · subst hxu
        -- Neighbors of u₀ in G' biject with (N(u) \ {v}) ∪ (N(v) \ {u})
        let Nu := (G.neighborFinset u).erase v
        let Nv := (G.neighborFinset v).erase u
        have hdisj : Disjoint Nu Nv := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact htri w ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw1))
            ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw2))
        have hcard_eq : G'.degree u₀ = #(Nu ∪ Nv) := by
          rw [← G'.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy
            obtain ⟨hne, h⟩ := (G'.mem_neighborFinset _ _).mp hy
            rcases h with h | ⟨_, h⟩ | ⟨hyu, _⟩
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
                ⟨y.2, (G.mem_neighborFinset _ _).mpr h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨fun heq => hne (Subtype.ext heq.symm), (G.mem_neighborFinset _ _).mpr h⟩)
            · exact (hne hyu.symm).elim
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro w hw
            rcases Finset.mem_union.mp hw with hw1 | hw2
            · rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1
              refine ⟨⟨w, hw1.1⟩, (G'.mem_neighborFinset _ _).mpr
                ⟨fun h => hw1.2.ne (congrArg Subtype.val h), Or.inl hw1.2⟩, rfl⟩
            · rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw2
              refine ⟨⟨w, hw2.2.ne.symm⟩, (G'.mem_neighborFinset _ _).mpr
                ⟨fun h => hw2.1 (congrArg Subtype.val h.symm), Or.inr (Or.inl ⟨rfl, hw2.2⟩)⟩, rfl⟩
        rw [hcard_eq, Finset.card_union_of_disjoint hdisj,
          Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv),
          Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv.symm),
          G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
        have hu3 := hG.min_deg u
        have hv3 := hG.min_deg v
        omega
      · -- x ≠ u₀: N_{G'}(x) bijects with N_G(x.1)
        have hcard_eq : G'.degree x = G.degree x.1 := by
          rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          symm
          refine Finset.card_bij
            (fun w _ => if hw : w = v then u₀ else ⟨w, hw⟩) ?_ ?_ ?_
          · intro w hw
            have hxw : G.Adj x.1 w := (G.mem_neighborFinset _ _).mp hw
            rw [SimpleGraph.mem_neighborFinset]
            split_ifs with h
            · subst h; exact ⟨hxu, Or.inr (Or.inr ⟨rfl, hxw.symm⟩)⟩
            · exact ⟨fun heq => hxw.ne (congrArg Subtype.val heq), Or.inl hxw⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have hxw₁ : G.Adj x.1 w₁ := (G.mem_neighborFinset _ _).mp hw₁
            have hxw₂ : G.Adj x.1 w₂ := (G.mem_neighborFinset _ _).mp hw₂
            by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v
            · exact h1.trans h2.symm
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hw2u : w₂ = u := (congrArg Subtype.val heq).symm
              subst h1; subst hw2u
              exact (htri x.1 hxw₂.symm hxw₁.symm).elim
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hw1u : w₁ = u := congrArg Subtype.val heq
              subst h2; subst hw1u
              exact (htri x.1 hxw₁.symm hxw₂.symm).elim
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact congrArg Subtype.val heq
          · intro y hy
            obtain ⟨hne, h⟩ := (G'.mem_neighborFinset _ _).mp hy
            rcases h with h | ⟨hx0, _⟩ | ⟨rfl, h⟩
            · refine ⟨y.1, (G.mem_neighborFinset _ _).mpr h, ?_⟩
              simp [y.2]
            · exact (hxu hx0).elim
            · refine ⟨v, (G.mem_neighborFinset _ _).mpr h.symm, by simp⟩
        rw [hcard_eq]
        exact hG.min_deg x.1
    -- Since |W| = |V| - 1 < |V|, G' must contain a dyadic cycle!
    have hcardW : Fintype.card W < Fintype.card V := by
      have hc := Fintype.card_subtype_compl (fun x : V => x = v)
      have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
      rw [h1] at hc
      have h4 := hG.four_le_card
      change Fintype.card {x : V // ¬x = v} < Fintype.card V
      omega
    have hdyad' : HasDyadicCycle G' := by
      by_contra hno'
      exact hG.not_counterexample_of_card_lt hcardW ⟨⟨u₀⟩, hdeg', hno'⟩
    obtain ⟨k, w₀, c, hcyc, hlen⟩ := hdyad'
    have h3 : 3 ≤ 2 ^ k := by rw [← hlen]; exact hcyc.three_le_length
    have hk2 : 2 ≤ k := by
      cases k with
      | zero => simp at h3
      | succ k' =>
        cases k' with
        | zero => simp at h3
        | succ _ => omega
    -- u₀ must lie on c (otherwise c lifts directly to a 2^k-cycle in G)
    have hu₀_mem : u₀ ∈ c.support := by
      by_contra hnot
      cases c with
      | nil => exact hcyc.ne_nil rfl
      | @cons _ b _ h q =>
        have hq_path : q.IsPath := (Walk.cons_isCycle_iff q h).mp hcyc |>.1
        have he_not : s(w₀, b) ∉ q.edges := (Walk.cons_isCycle_iff q h).mp hcyc |>.2
        have hw₀_ne : w₀.1 ≠ u := fun heq => hnot (by
          rw [Walk.support_cons, List.mem_cons]; exact Or.inl (Subtype.ext heq.symm))
        have hb_ne : b.1 ≠ u := fun heq => hnot (by
          rw [Walk.support_cons, List.mem_cons]
          have hb_eq : u₀ = b := Subtype.ext heq.symm
          exact Or.inr (hb_eq ▸ Walk.start_mem_support q))
        have hq_not : u₀ ∉ q.support := fun hm =>
          hnot (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
        let qG := liftContractedWalk huv G' hG'_adj q hq_not
        have hqG_path : qG.IsPath := liftContractedWalk_isPath huv G' hG'_adj hq_path hq_not
        have hcycG : (Walk.cons (hG'_adj h hw₀_ne hb_ne) qG).IsCycle := by
          rw [Walk.cons_isCycle_iff]
          refine ⟨hqG_path, fun hmem => he_not ?_⟩
          -- edges of qG are images of edges of q under Sym2.map Subtype.val
          have hedges_eq : ∀ {x y : W} (p : G'.Walk x y) (hn : u₀ ∉ p.support),
              (liftContractedWalk huv G' hG'_adj p hn).edges =
                p.edges.map (Sym2.map Subtype.val) := by
            intro x y p hn
            induction p with
            | nil => rfl
            | cons h' r ih =>
              simp only [liftContractedWalk, Walk.edges_cons, List.map_cons]
              congr 1; exact ih _
          rw [hedges_eq q hq_not, List.mem_map] at hmem
          obtain ⟨e, heq, hmap⟩ := hmem
          have : e = s(w₀, b) := Sym2.map.injective Subtype.val_injective hmap
          exact this ▸ heq
        exact hG.no_dyadic ⟨k, w₀.1, .cons (hG'_adj h hw₀_ne hb_ne) qG, hcycG, by
          dsimp only [qG]
          rw [Walk.length_cons, liftContractedWalk_length]
          simpa [Walk.length_cons] using hlen⟩
    -- Rotate c to start at u₀
    let c' := c.rotate u₀ hu₀_mem
    have hc'_cyc : c'.IsCycle := hcyc.rotate hu₀_mem
    have hc'_len : c'.length = 2 ^ k := by rw [Walk.length_rotate, hlen]
    cases hc'_eq : c' with
    | nil => exact (hc'_cyc.ne_nil hc'_eq).elim
    | @cons _ a _ h1 q =>
      rw [hc'_eq] at hc'_cyc hc'_len
      have hq_path : q.IsPath := (Walk.cons_isCycle_iff q h1).mp hc'_cyc |>.1
      have hq_len : q.length = 2 ^ k - 1 := by simp only [Walk.length_cons] at hc'_len; omega
      -- Split the last edge of q via q.reverse
      cases hqr : q.reverse with
      | nil =>
        have : q.reverse.length = 0 := by rw [hqr]; rfl
        rw [Walk.length_reverse] at this
        omega
      | @cons _ b _ h2 r =>
        have hr_path : r.IsPath := by
          have : q.reverse.IsPath := hq_path.reverse
          rw [hqr] at this
          exact this.of_cons
        have hu₀_not_r : u₀ ∉ r.support := by
          have hnd := hq_path.reverse.support_nodup
          rw [hqr, Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hr_len : r.length = 2 ^ k - 2 := by
          have := congrArg Walk.length hqr
          rw [Walk.length_reverse, Walk.length_cons] at this
          omega
        -- Lift r to a simple path rG : G.Walk b.1 a.1 avoiding u and v
        let rG : G.Walk b.1 a.1 := liftContractedWalk huv G' hG'_adj r hu₀_not_r
        have hrG_path : rG.IsPath := liftContractedWalk_isPath huv G' hG'_adj hr_path hu₀_not_r
        have hrG_len : rG.length = 2 ^ k - 2 := by
          dsimp only [rG]; rw [liftContractedWalk_length, hr_len]
        have hu_not_rG : u ∉ rG.support := by
          rw [liftContractedWalk_support, List.mem_map]
          rintro ⟨x, hx, hxu⟩
          have hx_eq : x = u₀ := Subtype.ext hxu
          exact hu₀_not_r (hx_eq ▸ hx)
        have hv_not_rG : v ∉ rG.support := by
          rw [liftContractedWalk_support, List.mem_map]
          rintro ⟨x, _, hxv⟩
          exact x.2 hxv
        have hab : a.1 ≠ b.1 := by
          intro heq
          have ha_mem : a ∈ r.support := Walk.end_mem_support r
          have hb_start : b = a := Subtype.ext heq.symm
          have hr_nil : r.Nil := by
            cases r with
            | nil => exact Walk.Nil.nil
            | cons h' r' =>
              exfalso
              have hnd := hr_path.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (hb_start ▸ Walk.end_mem_support r')
          have : r.length = 0 := Walk.length_eq_zero_iff.mpr hr_nil
          omega
        -- Helper: closing rG with a single vertex z ∉ rG.support adjacent to b.1 and a.1 gives a 2^k-cycle
        have close_same : ∀ (z : V), z ∉ rG.support → G.Adj z b.1 → G.Adj z a.1 → False := by
          intro z hz hzb hza
          have hcycZ : (Walk.cons hzb (rG.concat hza.symm)).IsCycle := by
            rw [Walk.cons_isCycle_iff]
            refine ⟨?_, ?_⟩
            · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
              refine ⟨hrG_path.support_nodup, List.nodup_singleton z, fun x hx y hy hxy => ?_⟩
              rw [List.mem_singleton] at hy; subst hy; subst hxy
              exact hz hx
            · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
              refine ⟨fun hmem => hz (Walk.fst_mem_support_of_mem_edges rG hmem), fun heq => ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨hza', _⟩ | ⟨_, hba'⟩
              · exact hza.ne hza'
              · exact hab hba'.symm
          refine hG.no_dyadic ⟨k, z, .cons hzb (rG.concat hza.symm), hcycZ, ?_⟩
          rw [Walk.length_cons, Walk.length_concat, hrG_len]
          omega
        -- Helper: closing rG with u - v gives a (2^k + 1)-cycle containing s(u, v)
        have close_uv : ∀ {p : V} {q' : V} (w : G.Walk p q'),
            w.IsPath → w.length = 2 ^ k - 2 → u ∉ w.support → v ∉ w.support →
            G.Adj v p → G.Adj u q' →
            ∃ (c : G.Walk u u), c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(u, v) ∈ c.edges := by
          intro p q' w hw_path hw_len hu_not hv_not hvp huq
          refine ⟨.cons huv (.cons hvp (w.concat huq.symm)), ?_, ?_, by simp⟩
          · rw [Walk.cons_isCycle_iff]
            refine ⟨?_, ?_⟩
            · rw [Walk.isPath_def, Walk.support_cons, Walk.support_concat, List.nodup_cons,
                List.mem_append, List.mem_singleton, not_or, List.nodup_append]
              refine ⟨⟨hv_not, huv.ne.symm⟩, hw_path.support_nodup, List.nodup_singleton u,
                fun x hx y hy hxy => ?_⟩
              rw [List.mem_singleton] at hy; subst hy; subst hxy
              exact hu_not hx
            · simp only [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
                List.mem_append, List.not_mem_nil, or_false, not_or]
              refine ⟨?_, ?_, ?_⟩
              · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact huv.ne h1
                · exact hu_not (h1 ▸ Walk.start_mem_support w)
              · intro hmem; exact hu_not (Walk.fst_mem_support_of_mem_edges w hmem)
              · intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hu_not (h1 ▸ Walk.end_mem_support w)
                · exact hv_not (h2 ▸ Walk.end_mem_support w)
          · rw [Walk.length_cons, Walk.length_cons, Walk.length_concat, hw_len]
            omega
        -- Extract adjacency of a.1 and b.1 to u or v in G
        have ha_adj : G.Adj u a.1 ∨ G.Adj v a.1 := by
          rcases h1.2 with h | ⟨_, h⟩ | ⟨hau, _⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact (h1.1 hau.symm).elim
        have hb_adj : G.Adj u b.1 ∨ G.Adj v b.1 := by
          rcases h2.2 with h | ⟨_, h⟩ | ⟨hbu, _⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact (h2.1 hbu.symm).elim
        rcases ha_adj with hua | hva <;> rcases hb_adj with hub | hvb
        · exact (close_same u hu_not_rG hub hua).elim
        · obtain ⟨cG, hcycG, hlenG, hedgeG⟩ :=
            close_uv rG hrG_path hrG_len hu_not_rG hv_not_rG hvb hua
          exact ⟨k, cG, by omega, hcycG, hlenG, hedgeG⟩
        · have hu_not_rev : u ∉ rG.reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]; exact hu_not_rG
          have hv_not_rev : v ∉ rG.reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]; exact hv_not_rG
          obtain ⟨cG, hcycG, hlenG, hedgeG⟩ :=
            close_uv rG.reverse hrG_path.reverse (by rw [Walk.length_reverse, hrG_len])
              hu_not_rev hv_not_rev hva hub
          exact ⟨k, cG, by omega, hcycG, hlenG, hedgeG⟩
        · exact (close_same v hv_not_rG hvb hva).elim

/-! ### Corollary 2.2: connectedness and 2-edge-connectivity -/

/-- Every minimal counterexample is connected. -/
theorem IsMinCounterexample.connected [Fintype V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) : G.Connected := by
  classical
  have : Nonempty V := hG.nonempty
  refine ⟨fun u v => ?_⟩
  by_contra hnot
  let C := G.connectedComponentMk u
  let S : Finset V := Finset.univ.filter fun w => G.connectedComponentMk w = C
  have hSne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hv_not : v ∉ S := by
    intro hvS
    exact hnot (ConnectedComponent.eq.mp (Finset.mem_filter.mp hvS).2.symm)
  have hSlt : S ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hv_not (h ▸ Finset.mem_univ v)⟩
  refine hG.no_proper_induced_min_deg_three hSne hSlt fun w hw => ?_
  have hsub : G.neighborFinset w ⊆ S.filter (G.Adj w) := by
    intro x hx
    have hwx := (G.mem_neighborFinset _ _).mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hwx⟩
    exact (ConnectedComponent.eq.mpr hwx.symm.reachable).trans (Finset.mem_filter.mp hw).2
  have hle := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hle
  have := hG.min_deg w
  omega

/-- Every minimal counterexample is bridgeless. -/
theorem IsMinCounterexample.not_isBridge [Fintype V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) (e : Sym2 V) :
    ¬G.IsBridge e := by
  intro hb
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hb.reachable_iff_adj.mp (hG.connected u v)
    obtain ⟨_, c, _, hcyc, _, hmem⟩ := hG.edge_in_dyadic_plus_one_cycle huv
    exact hb.notMem_edges_of_isCycle hcyc hmem

/-- **Corollary 2.2** (Ducoffe–Dumitru, arXiv:2609.28594v1). Every minimal counterexample is
`2`-edge-connected (`G.IsEdgeConnected 2`, i.e., deleting any single edge leaves it connected). -/
theorem IsMinCounterexample.isEdgeConnected_two [Fintype V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) :
    G.IsEdgeConnected 2 := by
  rw [SimpleGraph.isEdgeConnected_two]
  intro e u v
  obtain ⟨p⟩ := hG.connected u v
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y z hxy _ ih =>
    have hreach_xy : (G.deleteEdges {e}).Reachable x y := by
      have hnb : ¬G.IsBridge s(x, y) := hG.not_isBridge s(x, y)
      have h2 : G.IsEdgeReachable 2 x y := by
        rwa [SimpleGraph.isBridge_iff_not_isEdgeReachable_two hxy, not_not] at hnb
      exact SimpleGraph.isEdgeReachable_two.mp h2 e
    exact hreach_xy.trans ih

end EdgeContraction

/-! ### Reusable `1`-clique-sum (`glueAt`) -/

section GlueAt

variable {V : Type u}

/-- Vertex type of the `1`-clique-sum of two copies of `G` glued at `c`:
`none` is the glued copy of `c`, `some (.inl x)` and `some (.inr x)` are the two copies of
`x ≠ c`. -/
abbrev GlueVert (V : Type u) (c : V) : Type u :=
  Option ({x : V // x ≠ c} ⊕ {x : V // x ≠ c})

/-- Projection of `GlueVert V c` back to `V`. -/
def glueProj {c : V} : GlueVert V c → V
  | none => c
  | some (Sum.inl x) => x.1
  | some (Sum.inr x) => x.1

/-- The `1`-clique-sum of two copies of `G` glued along the vertex `c`. -/
def glueAt (G : SimpleGraph V) (c : V) : SimpleGraph (GlueVert V c) where
  Adj
  | none, none => False
  | none, some (Sum.inl x) => G.Adj c x.1
  | none, some (Sum.inr x) => G.Adj c x.1
  | some (Sum.inl x), none => G.Adj x.1 c
  | some (Sum.inr x), none => G.Adj x.1 c
  | some (Sum.inl x), some (Sum.inl y) => G.Adj x.1 y.1
  | some (Sum.inr x), some (Sum.inr y) => G.Adj x.1 y.1
  | some (Sum.inl _), some (Sum.inr _) => False
  | some (Sum.inr _), some (Sum.inl _) => False
  symm := ⟨fun a b h => by
    cases a with
    | none =>
      cases b with
      | none => exact h
      | some b => cases b <;> exact h.symm
    | some a =>
      cases b with
      | none => cases a <;> exact h.symm
      | some b => cases a <;> cases b <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun a h => by
    cases a with
    | none => exact h
    | some a => cases a <;> exact G.irrefl h⟩

instance instDecidableRelGlueAt (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) :
    DecidableRel (glueAt G c).Adj := fun a b => by
  cases a with
  | none =>
    cases b with
    | none => exact isFalse id
    | some b => cases b <;> dsimp [glueAt] <;> infer_instance
  | some a =>
    cases b with
    | none => cases a <;> dsimp [glueAt] <;> infer_instance
    | some b => cases a <;> cases b <;> dsimp [glueAt] <;> first | exact isFalse id | infer_instance

/-- Left-copy graph embedding `G ↪g glueAt G c`. -/
def glueLeftEmb [DecidableEq V] (G : SimpleGraph V) (c : V) : G ↪g glueAt G c where
  toFun v := if h : v = c then none else some (Sum.inl ⟨v, h⟩)
  inj' u v heq := by
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp [hu, hv] at heq
    · simp [hu, hv] at heq
    · simp only [hu, hv, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq] at heq
      exact heq
  map_rel_iff' {u v} := by
    by_cases hu : u = c <;> by_cases hv : v = c
    · subst hu; subst hv; simp [glueAt]
    · subst hu; simp [hv, glueAt]
    · subst hv; simp [hu, glueAt]
    · simp [hu, hv, glueAt]

/-- Cardinality of `GlueVert V c` is `2 * (|V| - 1) + 1`. -/
theorem card_glueVert [Fintype V] [DecidableEq V] (c : V) :
    Fintype.card (GlueVert V c) = 2 * (Fintype.card V - 1) + 1 := by
  have hc := Fintype.card_subtype_compl (fun x : V => x = c)
  have h1 : Fintype.card {x : V // x = c} = 1 := Fintype.card_unique
  rw [h1] at hc
  simp only [GlueVert, Fintype.card_option, Fintype.card_sum]
  change Fintype.card {x : V // ¬x = c} + Fintype.card {x : V // ¬x = c} + 1 = _
  omega

/-- Degree of the glued vertex `none` in `glueAt G c` is `2 * G.degree c`. -/
theorem degree_glueAt_none [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V) : (glueAt G c).degree none = 2 * G.degree c := by
  rw [← (glueAt G c).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  let L := (glueAt G c).neighborFinset none
  let L1 := L.filter fun w => ∃ x, w = some (Sum.inl x)
  let L2 := L.filter fun w => ∃ x, w = some (Sum.inr x)
  have hdisj : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨_, x, rfl⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, y, hy⟩ := Finset.mem_filter.mp h2
    simp at hy
  have hunion : L1 ∪ L2 = L := by
    ext w
    simp only [L1, L2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw
      have hadj : (glueAt G c).Adj none w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      cases w with
      | none => exact hadj.elim
      | some w => cases w with
        | inl x => exact Or.inl ⟨hw, x, rfl⟩
        | inr x => exact Or.inr ⟨hw, x, rfl⟩
  have hc1 : #L1 = #(G.neighborFinset c) := by
    refine Finset.card_bij (fun w _ => glueProj w) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hL, x, rfl⟩ := Finset.mem_filter.mp hw
      have hadj : (glueAt G c).Adj none (some (Sum.inl x)) :=
        (SimpleGraph.mem_neighborFinset (glueAt G c) none _).mp hL
      exact (G.mem_neighborFinset _ _).mpr hadj
    · intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨_, x₁, rfl⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨_, x₂, rfl⟩ := Finset.mem_filter.mp hw₂
      exact congrArg (some ∘ Sum.inl) (Subtype.ext heq)
    · intro u hu
      have hcu : G.Adj c u := (G.mem_neighborFinset _ _).mp hu
      refine ⟨some (Sum.inl ⟨u, hcu.ne.symm⟩),
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcu, ⟨u, hcu.ne.symm⟩, rfl⟩,
        rfl⟩
  have hc2 : #L2 = #(G.neighborFinset c) := by
    refine Finset.card_bij (fun w _ => glueProj w) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hL, x, rfl⟩ := Finset.mem_filter.mp hw
      have hadj : (glueAt G c).Adj none (some (Sum.inr x)) :=
        (SimpleGraph.mem_neighborFinset (glueAt G c) none _).mp hL
      exact (G.mem_neighborFinset _ _).mpr hadj
    · intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨_, x₁, rfl⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨_, x₂, rfl⟩ := Finset.mem_filter.mp hw₂
      exact congrArg (some ∘ Sum.inr) (Subtype.ext heq)
    · intro u hu
      have hcu : G.Adj c u := (G.mem_neighborFinset _ _).mp hu
      refine ⟨some (Sum.inr ⟨u, hcu.ne.symm⟩),
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcu, ⟨u, hcu.ne.symm⟩, rfl⟩,
        rfl⟩
  change #L = 2 * #(G.neighborFinset c)
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega

/-- Degree of a non-glued left vertex `some (.inl x)` in `glueAt G c` equals `G.degree x.1`. -/
theorem degree_glueAt_inl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V) (x : {v : V // v ≠ c}) : (glueAt G c).degree (some (Sum.inl x)) = G.degree x.1 := by
  rw [← (glueAt G c).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => glueProj w) ?_ ?_ ?_
  · intro w hw
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    cases w with
    | none => exact (G.mem_neighborFinset _ _).mpr hadj
    | some w => cases w with
      | inl y => exact (G.mem_neighborFinset _ _).mpr hadj
      | inr y => exact hadj.elim
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw₁
    have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw₂
    cases w₁ with
    | none => cases w₂ with
      | none => rfl
      | some w₂ => cases w₂ with
        | inl y => exact (y.2 heq.symm).elim
        | inr y => exact h2.elim
    | some w₁ => cases w₁ with
      | inl y₁ => cases w₂ with
        | none => exact (y₁.2 heq).elim
        | some w₂ => cases w₂ with
          | inl y₂ => exact congrArg (some ∘ Sum.inl) (Subtype.ext heq)
          | inr y₂ => exact h2.elim
      | inr y₁ => exact h1.elim
  · intro u hu
    have hxu := (G.mem_neighborFinset _ _).mp hu
    by_cases huc : u = c
    · subst huc; exact ⟨none, (SimpleGraph.mem_neighborFinset _ _ _).mpr hxu, rfl⟩
    · exact ⟨some (Sum.inl ⟨u, huc⟩), (SimpleGraph.mem_neighborFinset _ _ _).mpr hxu, rfl⟩

/-- Degree of a non-glued right vertex `some (.inr x)` in `glueAt G c` equals `G.degree x.1`. -/
theorem degree_glueAt_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V) (x : {v : V // v ≠ c}) : (glueAt G c).degree (some (Sum.inr x)) = G.degree x.1 := by
  rw [← (glueAt G c).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => glueProj w) ?_ ?_ ?_
  · intro w hw
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    cases w with
    | none => exact (G.mem_neighborFinset _ _).mpr hadj
    | some w => cases w with
      | inl y => exact hadj.elim
      | inr y => exact (G.mem_neighborFinset _ _).mpr hadj
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw₁
    have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hw₂
    cases w₁ with
    | none => cases w₂ with
      | none => rfl
      | some w₂ => cases w₂ with
        | inl y => exact h2.elim
        | inr y => exact (y.2 heq.symm).elim
    | some w₁ => cases w₁ with
      | inl y₁ => exact h1.elim
      | inr y₁ => cases w₂ with
        | none => exact (y₁.2 heq).elim
        | some w₂ => cases w₂ with
          | inl y₂ => exact h2.elim
          | inr y₂ => exact congrArg (some ∘ Sum.inr) (Subtype.ext heq)
  · intro u hu
    have hxu := (G.mem_neighborFinset _ _).mp hu
    by_cases huc : u = c
    · subst huc; exact ⟨none, (SimpleGraph.mem_neighborFinset _ _ _).mpr hxu, rfl⟩
    · exact ⟨some (Sum.inr ⟨u, huc⟩), (SimpleGraph.mem_neighborFinset _ _ _).mpr hxu, rfl⟩

/-- The edge count of `glueAt G c` is `2 * |E(G)|`. -/
theorem card_edgeFinset_glueAt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V) : #(glueAt G c).edgeFinset = 2 * #G.edgeFinset := by
  have h1 := (glueAt G c).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  -- Compute ∑ w, (glueAt G c).degree w = 2 * ∑ v, G.degree v
  have hsum : ∑ w : GlueVert V c, (glueAt G c).degree w = 2 * ∑ v : V, G.degree v := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, degree_glueAt_none]
    have hl : ∑ x : {v : V // v ≠ c}, (glueAt G c).degree (some (Sum.inl x)) =
        ∑ x : {v : V // v ≠ c}, G.degree x.1 :=
      Finset.sum_congr rfl fun x _ => degree_glueAt_inl G c x
    have hr : ∑ x : {v : V // v ≠ c}, (glueAt G c).degree (some (Sum.inr x)) =
        ∑ x : {v : V // v ≠ c}, G.degree x.1 :=
      Finset.sum_congr rfl fun x _ => degree_glueAt_inr G c x
    have hsplit : ∑ v : V, G.degree v = G.degree c + ∑ x : {v : V // v ≠ c}, G.degree x.1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      congr 1
      symm
      refine Finset.sum_nbij (fun x : {v : V // v ≠ c} => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
      · intro x _ y _ h; exact Subtype.ext h
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_erase] at hv
        exact ⟨⟨v, hv.1⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    rw [hl, hr, hsplit]
    omega
  omega

/-- Any walk in `glueAt G c` avoiding `none` stays entirely on the left or entirely on the right. -/
private theorem glueAt_walk_same_side {G : SimpleGraph V} {c : V}
    {a b : GlueVert V c} (p : (glueAt G c).Walk a b) (hnot : none ∉ p.support) :
    (∀ w ∈ p.support, ∃ x, w = some (Sum.inl x)) ∨
      (∀ w ∈ p.support, ∃ x, w = some (Sum.inr x)) := by
  induction p with
  | @nil a =>
    cases a with
    | none => exact (hnot (by simp)).elim
    | some a => cases a with
      | inl x => exact Or.inl fun w hw => by simp at hw; exact ⟨x, hw⟩
      | inr x => exact Or.inr fun w hw => by simp at hw; exact ⟨x, hw⟩
  | @cons a b d h q ih =>
    have ha_ne : a ≠ none := fun heq => hnot (by simp [heq])
    have hq_not : none ∉ q.support := fun hm => hnot (by simp [hm])
    have hb_ne : b ≠ none := fun heq => hq_not (heq ▸ Walk.start_mem_support q)
    rcases ih hq_not with hL | hR
    · obtain ⟨y, rfl⟩ := hL b (Walk.start_mem_support q)
      cases a with
      | none => exact (ha_ne rfl).elim
      | some a => cases a with
        | inl x =>
          refine Or.inl fun w hw => ?_
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact ⟨x, rfl⟩
          · exact hL w hw'
        | inr _ => exact h.elim
    · obtain ⟨y, rfl⟩ := hR b (Walk.start_mem_support q)
      cases a with
      | none => exact (ha_ne rfl).elim
      | some a => cases a with
        | inl _ => exact h.elim
        | inr x =>
          refine Or.inr fun w hw => ?_
          rw [Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact ⟨x, rfl⟩
          · exact hR w hw'

/-- Projection `glueProj` is a graph homomorphism `glueAt G c →g G`. -/
def glueProjHom (G : SimpleGraph V) (c : V) : glueAt G c →g G where
  toFun := glueProj
  map_rel' {a b} h := by
    cases a with
    | none => cases b with
      | none => exact h.elim
      | some b => cases b <;> exact h
    | some a => cases b with
      | none => cases a <;> exact h
      | some b => cases a <;> cases b <;> first | exact h | exact h.elim

/-- Every simple cycle of `glueAt G c` projects to a simple cycle of the same length in `G`. -/
theorem hasCycleOfLength_of_glueAt {G : SimpleGraph V} {c : V} {n : ℕ}
    (hc : HasCycleOfLength (glueAt G c) n) : HasCycleOfLength G n := by
  classical
  obtain ⟨u, p, hcyc, hlen⟩ := hc
  by_cases hnone : none ∈ p.support
  · -- Rotate cycle to start at none
    let p' := p.rotate none hnone
    have hp'_cyc : p'.IsCycle := hcyc.rotate hnone
    have hp'_len : p'.length = n := by rw [Walk.length_rotate, hlen]
    cases hp'_eq : p' with
    | nil => exact (hp'_cyc.ne_nil hp'_eq).elim
    | @cons _ b _ h q =>
      rw [hp'_eq] at hp'_cyc hp'_len
      have hq_path : q.IsPath := (Walk.cons_isCycle_iff q h).mp hp'_cyc |>.1
      have he_not : s(none, b) ∉ q.edges := (Walk.cons_isCycle_iff q h).mp hp'_cyc |>.2
      cases hqr : q.reverse with
      | nil =>
        have h3 := hp'_cyc.three_le_length
        have hlen0 : q.reverse.length = 0 := by rw [hqr]; rfl
        rw [Walk.length_reverse] at hlen0
        simp only [Walk.length_cons] at h3; omega
      | @cons _ d _ h2 r =>
        have hr_not : none ∉ r.support := by
          have hnd := hq_path.reverse.support_nodup
          rw [hqr, Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hside := glueAt_walk_same_side r hr_not
        have hinj : Set.InjOn glueProj {w | w ∈ q.support} := by
          intro w₁ hw₁ w₂ hw₂ heq
          have hmem : ∀ w ∈ q.support, w = none ∨ w ∈ r.support := by
            intro w hw
            have hrev : w ∈ q.reverse.support := by
              rw [Walk.support_reverse, List.mem_reverse]; exact hw
            rw [hqr, Walk.support_cons, List.mem_cons] at hrev
            exact hrev
          rcases hmem w₁ hw₁ with rfl | hr₁ <;> rcases hmem w₂ hw₂ with rfl | hr₂
          · rfl
          · rcases hside with hL | hR
            · obtain ⟨x, rfl⟩ := hL w₂ hr₂; exact (x.2 heq.symm).elim
            · obtain ⟨x, rfl⟩ := hR w₂ hr₂; exact (x.2 heq.symm).elim
          · rcases hside with hL | hR
            · obtain ⟨x, rfl⟩ := hL w₁ hr₁; exact (x.2 heq).elim
            · obtain ⟨x, rfl⟩ := hR w₁ hr₁; exact (x.2 heq).elim
          · rcases hside with hL | hR
            · obtain ⟨x₁, rfl⟩ := hL w₁ hr₁; obtain ⟨x₂, rfl⟩ := hL w₂ hr₂
              exact congrArg (some ∘ Sum.inl) (Subtype.ext heq)
            · obtain ⟨x₁, rfl⟩ := hR w₁ hr₁; obtain ⟨x₂, rfl⟩ := hR w₂ hr₂
              exact congrArg (some ∘ Sum.inr) (Subtype.ext heq)
        refine ⟨(glueProjHom G c) none, (Walk.cons h q).map (glueProjHom G c), ?_,
          by rw [Walk.length_map, hp'_len]⟩
        change (Walk.cons ((glueProjHom G c).map_rel h) (q.map (glueProjHom G c))).IsCycle
        rw [Walk.cons_isCycle_iff]
        refine ⟨?_, ?_⟩
        · rw [Walk.isPath_def, Walk.support_map]
          exact hq_path.support_nodup.map_on hinj
        · rw [Walk.edges_map, List.mem_map]
          rintro ⟨e, heq_mem, hmap⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hx : x ∈ q.support := Walk.fst_mem_support_of_mem_edges q heq_mem
            have hy : y ∈ q.support := Walk.snd_mem_support_of_mem_edges q heq_mem
            have hnone_mem : none ∈ q.support := Walk.end_mem_support q
            have hb_mem : b ∈ q.support := Walk.start_mem_support q
            rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hx' : x = none := hinj hx hnone_mem h1
              have hy' : y = b := hinj hy hb_mem h2
              rw [hx', hy'] at heq_mem
              exact he_not heq_mem
            · have hx' : x = b := hinj hx hb_mem h1
              have hy' : y = none := hinj hy hnone_mem h2
              rw [hx', hy', Sym2.eq_swap] at heq_mem
              exact he_not heq_mem
  · have hside := glueAt_walk_same_side p hnone
    have hinj : Set.InjOn glueProj {w | w ∈ p.support} := by
      intro w₁ hw₁ w₂ hw₂ heq
      rcases hside with hL | hR
      · obtain ⟨x₁, rfl⟩ := hL w₁ hw₁; obtain ⟨x₂, rfl⟩ := hL w₂ hw₂
        exact congrArg (some ∘ Sum.inl) (Subtype.ext heq)
      · obtain ⟨x₁, rfl⟩ := hR w₁ hw₁; obtain ⟨x₂, rfl⟩ := hR w₂ hw₂
        exact congrArg (some ∘ Sum.inr) (Subtype.ext heq)
    cases p with
    | nil => exact (hcyc.ne_nil rfl).elim
    | @cons _ b _ h q =>
      have hq_path : q.IsPath := (Walk.cons_isCycle_iff q h).mp hcyc |>.1
      have he_not : s(u, b) ∉ q.edges := (Walk.cons_isCycle_iff q h).mp hcyc |>.2
      have hq_sub : ∀ w ∈ q.support, w ∈ (Walk.cons h q).support := fun w hw =>
        List.mem_cons_of_mem _ hw
      refine ⟨(glueProjHom G c) u, (Walk.cons h q).map (glueProjHom G c), ?_,
        by rw [Walk.length_map, hlen]⟩
      change (Walk.cons ((glueProjHom G c).map_rel h) (q.map (glueProjHom G c))).IsCycle
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_map]
        exact hq_path.support_nodup.map_on fun x hx y hy hxy => hinj (hq_sub x hx) (hq_sub y hy) hxy
      · rw [Walk.edges_map, List.mem_map]
        rintro ⟨e, heq_mem, hmap⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hx : x ∈ (Walk.cons h q).support := hq_sub x (Walk.fst_mem_support_of_mem_edges q heq_mem)
          have hy : y ∈ (Walk.cons h q).support := hq_sub y (Walk.snd_mem_support_of_mem_edges q heq_mem)
          have hu_mem : u ∈ (Walk.cons h q).support := Walk.start_mem_support _
          have hb_mem : b ∈ (Walk.cons h q).support := hq_sub b (Walk.start_mem_support q)
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hx' : x = u := hinj hx hu_mem h1
            have hy' : y = b := hinj hy hb_mem h2
            rw [hx', hy'] at heq_mem
            exact he_not heq_mem
          · have hx' : x = b := hinj hx hb_mem h1
            have hy' : y = u := hinj hy hu_mem h2
            rw [hx', hy', Sym2.eq_swap] at heq_mem
            exact he_not heq_mem

/-- `glueAt G c` preserves dyadic-cycle-freeness. -/
theorem not_hasDyadicCycle_glueAt {G : SimpleGraph V} {c : V} (hno : ¬HasDyadicCycle G) :
    ¬HasDyadicCycle (glueAt G c) := by
  rintro ⟨k, hk⟩
  exact hno ⟨k, hasCycleOfLength_of_glueAt hk⟩

end GlueAt

/-! ### Theorem 2.3 and Corollary 2.4: cut-vertex structure and biconnectivity -/

section Biconnectivity

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex `c` is a **cut-vertex** of `G` if `G - c` is not connected. -/
def IsCutVertex (G : SimpleGraph V) (c : V) : Prop :=
  ¬(G.induce ({c}ᶜ : Set V)).Connected

/-- `G` is **biconnected** (2-vertex-connected) if it is connected and has no cut-vertex. -/
def IsBiconnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ c : V, ¬IsCutVertex G c

/-- **Theorem 2.3** (Ducoffe–Dumitru, arXiv:2609.28594v1). If `c` is a cut-vertex of a minimal
counterexample `G`, then:
1. `c` is the unique cut-vertex of `G`;
2. `G - c` has exactly two connected components `A, B` (partitioning `V \ {c}` with no edges
   between `A` and `B`, each connected in `G`);
3. `c` has degree `4`, with exactly two neighbours in `A` and two neighbours in `B`, all of
   degree `3`;
4. `|A| = |B|` (so `|V| = 2|A| + 1` is odd);
5. `|E(G[A])| = |E(G[B])|`;
6. both blocks `G[A ∪ {c}]` and `G[B ∪ {c}]` are `2`-degenerate. -/
theorem IsMinCounterexample.cut_vertex_structure [DecidableEq V] (hG : IsMinCounterexample G)
    {c : V} (hc : IsCutVertex G c) :
    ∃ (A B : Finset V),
      Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧
      A ∪ B = Finset.univ.erase c ∧
      (G.induce (A : Set V)).Connected ∧
      (G.induce (B : Set V)).Connected ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) ∧
      G.degree c = 4 ∧
      #(A.filter (G.Adj c)) = 2 ∧
      #(B.filter (G.Adj c)) = 2 ∧
      (∀ v, G.Adj c v → G.degree v = 3) ∧
      #A = #B ∧
      #(G.induce (A : Set V)).edgeFinset = #(G.induce (B : Set V)).edgeFinset ∧
      IsTwoDegenerate (G.induce ((insert c A : Finset V) : Set V)) ∧
      IsTwoDegenerate (G.induce ((insert c B : Finset V) : Set V)) ∧
      (∀ c' : V, IsCutVertex G c' → c' = c) := by
  classical
  let Gc := G.induce ({c}ᶜ : Set V)
  let : Fintype Gc.ConnectedComponent := Fintype.ofFinite _
  -- Helper: vertex finset of a component K of G - c
  let compV (K : Gc.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => ∃ hv : v ≠ c, Gc.connectedComponentMk ⟨v, hv⟩ = K
  have hcomp_ne : ∀ K : Gc.ConnectedComponent, (compV K).Nonempty := by
    intro K
    obtain ⟨⟨v, hv⟩, rfl⟩ := K.exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
  have hcomp_not_c : ∀ K : Gc.ConnectedComponent, c ∉ compV K := by
    intro K hmem
    obtain ⟨hv, _⟩ := (Finset.mem_filter.mp hmem).2
    exact hv rfl
  have hcomp_disj : ∀ K₁ K₂ : Gc.ConnectedComponent, K₁ ≠ K₂ → Disjoint (compV K₁) (compV K₂) := by
    intro K₁ K₂ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨hv₁, heq₁⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hv₂, heq₂⟩ := (Finset.mem_filter.mp h2).2
    exact hne (heq₁.symm.trans heq₂)
  have hcomp_noadj : ∀ K₁ K₂ : Gc.ConnectedComponent, K₁ ≠ K₂ →
      ∀ u ∈ compV K₁, ∀ v ∈ compV K₂, ¬G.Adj u v := by
    intro K₁ K₂ hne u hu v hv hadj
    obtain ⟨hu', heq₁⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hv', heq₂⟩ := (Finset.mem_filter.mp hv).2
    have hgc : Gc.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ := hadj
    exact hne (heq₁.symm.trans ((ConnectedComponent.eq.mpr hgc.reachable).trans heq₂))
  have hcomp_conn : ∀ K : Gc.ConnectedComponent, (G.induce (compV K : Set V)).Connected := by
    intro K
    obtain ⟨u₀, hu₀⟩ := hcomp_ne K
    have : Nonempty (compV K : Set V) := ⟨⟨u₀, hu₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    obtain ⟨hu', heq₁⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hv', heq₂⟩ := (Finset.mem_filter.mp hv).2
    have hreach : Gc.Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ :=
      ConnectedComponent.eq.mp (heq₁.trans heq₂.symm)
    obtain ⟨p⟩ := hreach
    have hlift : ∀ {x y : ({c}ᶜ : Set V)} (q : Gc.Walk x y)
        (hx : x.1 ∈ compV K) (hy : y.1 ∈ compV K),
        (G.induce (compV K : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact Reachable.rfl
      | @cons x z y h r ih =>
        intro hx hy
        have hxK : Gc.connectedComponentMk x = K := by
          obtain ⟨hx', hxK⟩ := (Finset.mem_filter.mp hx).2; exact hxK
        have hz : z.1 ∈ compV K := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, z.2, (ConnectedComponent.eq.mpr h.symm.reachable).trans hxK⟩
        exact (SimpleGraph.Adj.reachable (show (G.induce (compV K : Set V)).Adj ⟨x.1, hx⟩ ⟨z.1, hz⟩ from h)).trans
          (ih hz hy)
    exact hlift p hu hv
  -- G - c has at least 2 connected components (since ¬Gc.Connected and |V| ≥ 4)
  have htwo_comp : 2 ≤ Fintype.card Gc.ConnectedComponent := by
    have h4 := hG.four_le_card
    have hGc_ne : Nonempty ({c}ᶜ : Set V) := by
      have hc_card := Fintype.card_subtype_compl (fun x : V => x = c)
      have h1 : Fintype.card {x : V // x = c} = 1 := Fintype.card_unique
      rw [h1] at hc_card
      exact Fintype.card_pos_iff.mp (by
        change 0 < Fintype.card {x : V // ¬x = c}; omega)
    by_contra hlt
    have hle1 : Fintype.card Gc.ConnectedComponent ≤ 1 := by omega
    have : Subsingleton Gc.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hle1
    refine hc ⟨fun x y => ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩
  -- For every component K, c has at least 2 neighbours in compV K (0 => disconnected, 1 => bridge!)
  have hc_ge_two : ∀ K : Gc.ConnectedComponent, 2 ≤ #((compV K).filter (G.Adj c)) := by
    intro K
    by_contra hlt
    -- If 0 neighbours in compV K: compV K has no edge to V \ compV K, contradicting G.Connected
    -- If 1 neighbour a: edge s(c, a) is a bridge, contradicting G.IsEdgeConnected 2!
    obtain ⟨u, hu⟩ := hcomp_ne K
    -- Pick a vertex w in another component K' ≠ K
    have hex_other : ∃ K' : Gc.ConnectedComponent, K' ≠ K := by
      by_contra hno; push Not at hno
      have : Fintype.card Gc.ConnectedComponent ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b => (hno a).trans (hno b).symm
      omega
    obtain ⟨K', hK'ne⟩ := hex_other
    obtain ⟨w, hw⟩ := hcomp_ne K'
    by_cases h0 : #((compV K).filter (G.Adj c)) = 0
    · obtain ⟨p⟩ := hG.connected u w
      -- Any walk from compV K to V \ compV K must leave compV K via an edge; no such edge exists!
      have hstay : ∀ x ∈ p.support, x ∈ compV K := by
        have hstep : ∀ {a b : V}, a ∈ compV K → G.Adj a b → b ∈ compV K := by
          intro a b ha hab
          by_cases hbc : b = c
          · rw [hbc] at hab
            have hmem : a ∈ (compV K).filter (G.Adj c) := Finset.mem_filter.mpr ⟨ha, hab.symm⟩
            have hpos := Finset.card_pos.mpr ⟨a, hmem⟩
            omega
          · obtain ⟨ha', haK⟩ := (Finset.mem_filter.mp ha).2
            have hgc : Gc.Adj ⟨a, ha'⟩ ⟨b, hbc⟩ := hab
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc,
              (ConnectedComponent.eq.mpr hgc.symm.reachable).trans haK⟩
        have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ compV K → ∀ x ∈ q.support, x ∈ compV K := by
          intro a b q
          induction q with
          | nil => intro ha x hx; simp at hx; exact hx ▸ ha
          | cons hab r ih =>
            intro ha x hx
            rw [Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact ha
            · exact ih (hstep ha hab) x hx'
        exact hwalk p hu
      have hwK : w ∈ compV K := hstay w (Walk.end_mem_support p)
      exact Finset.disjoint_left.mp (hcomp_disj K K' hK'ne.symm) hwK hw
    · have h1 : #((compV K).filter (G.Adj c)) = 1 := by omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      have ha_mem : a ∈ (compV K).filter (G.Adj c) := by rw [ha_eq]; simp
      have haK : a ∈ compV K := (Finset.mem_filter.mp ha_mem).1
      have hca : G.Adj c a := (Finset.mem_filter.mp ha_mem).2
      -- Deleting edge s(c, a) disconnects u ∈ compV K from w ∈ compV K', contradicting Cor 2.2!
      have hreach := SimpleGraph.isEdgeConnected_two.mp hG.isEdgeConnected_two s(c, a) u w
      obtain ⟨p⟩ := hreach
      have hstep : ∀ {x y : V}, x ∈ compV K → (G.deleteEdges {s(c, a)}).Adj x y → y ∈ compV K := by
        intro x y hx hxy
        have hGxy : G.Adj x y := (SimpleGraph.deleteEdges_le _) hxy
        by_cases hyc : y = c
        · rw [hyc] at hxy hGxy
          have hx_fil : x ∈ (compV K).filter (G.Adj c) := Finset.mem_filter.mpr ⟨hx, hGxy.symm⟩
          rw [ha_eq, Finset.mem_singleton] at hx_fil
          rw [hx_fil] at hxy
          exfalso
          have hmem : s(a, c) ∈ (G.deleteEdges {s(c, a)}).edgeSet := hxy
          rw [SimpleGraph.edgeSet_deleteEdges] at hmem
          exact hmem.2 Sym2.eq_swap
        · obtain ⟨hx', hxK⟩ := (Finset.mem_filter.mp hx).2
          have hgc : Gc.Adj ⟨x, hx'⟩ ⟨y, hyc⟩ := hGxy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc,
            (ConnectedComponent.eq.mpr hgc.symm.reachable).trans hxK⟩
      have hwalk : ∀ {x y : V} (q : (G.deleteEdges {s(c, a)}).Walk x y),
          x ∈ compV K → ∀ z ∈ q.support, z ∈ compV K := by
        intro x y q
        induction q with
        | nil => intro hx z hz; simp at hz; exact hz ▸ hx
        | cons hxy r ih =>
          intro hx z hz
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hx
          · exact ih (hstep hx hxy) z hz'
      have hwK : w ∈ compV K := hwalk p hu w (Walk.end_mem_support p)
      exact Finset.disjoint_left.mp (hcomp_disj K K' hK'ne.symm) hwK hw
  -- For every component K, c has AT MOST 2 neighbours in compV K (else G[compV K ∪ {c}] is a smaller counterexample!)
  have hc_le_two : ∀ K : Gc.ConnectedComponent, #((compV K).filter (G.Adj c)) ≤ 2 := by
    intro K
    by_contra hgt
    have h3 : 3 ≤ #((compV K).filter (G.Adj c)) := by omega
    let S := insert c (compV K)
    have hSne : S.Nonempty := ⟨c, Finset.mem_insert_self _ _⟩
    -- S is a proper subset of univ (misses any other component K' ≠ K)
    have hex_other : ∃ K' : Gc.ConnectedComponent, K' ≠ K := by
      by_contra hno; push Not at hno
      have : Fintype.card Gc.ConnectedComponent ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b => (hno a).trans (hno b).symm
      omega
    obtain ⟨K', hK'ne⟩ := hex_other
    obtain ⟨w, hw⟩ := hcomp_ne K'
    have hw_not_S : w ∉ S := by
      intro hwS
      rcases Finset.mem_insert.mp hwS with rfl | hwK
      · exact hcomp_not_c K' hw
      · exact Finset.disjoint_left.mp (hcomp_disj K K' hK'ne.symm) hwK hw
    have hSlt : S ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hw_not_S (h ▸ Finset.mem_univ w)⟩
    refine hG.no_proper_induced_min_deg_three hSne hSlt fun v hv => ?_
    rcases Finset.mem_insert.mp hv with hv_eq | hvK
    · rw [hv_eq]
      have hsub : (compV K).filter (G.Adj c) ⊆ S.filter (G.Adj c) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp hx).2⟩
      exact le_trans h3 (Finset.card_le_card hsub)
    · have hsub : G.neighborFinset v ⊆ S.filter (G.Adj v) := by
        intro u hu
        have hvu := (G.mem_neighborFinset _ _).mp hu
        refine Finset.mem_filter.mpr ⟨?_, hvu⟩
        by_cases huc : u = c
        · exact huc ▸ Finset.mem_insert_self _ _
        · obtain ⟨hv', hv'K⟩ := (Finset.mem_filter.mp hvK).2
          have hgc : Gc.Adj ⟨v, hv'⟩ ⟨u, huc⟩ := hvu
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc,
            (ConnectedComponent.eq.mpr hgc.symm.reachable).trans hv'K⟩)
      have hle := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hle
      exact le_trans (hG.min_deg v) hle
  -- Every component K has exactly 2 neighbours of c!
  have hc_eq_two : ∀ K : Gc.ConnectedComponent, #((compV K).filter (G.Adj c)) = 2 := fun K =>
    le_antisymm (hc_le_two K) (hc_ge_two K)
  -- There are EXACTLY 2 components (if ≥ 3, deleting one leaves c with ≥ 4 ≥ 3 neighbours!)
  have hcard_comp : Fintype.card Gc.ConnectedComponent = 2 := by
    by_contra hne
    have hge3 : 3 ≤ Fintype.card Gc.ConnectedComponent := by omega
    obtain ⟨K₀⟩ := (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Gc.ConnectedComponent))
    let S := Finset.univ \ compV K₀
    have hSne : S.Nonempty := ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcomp_not_c K₀⟩⟩
    obtain ⟨u₀, hu₀⟩ := hcomp_ne K₀
    have hSlt : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ u₀)).2 hu₀⟩
    refine hG.no_proper_induced_min_deg_three hSne hSlt fun v hv => ?_
    have hv_not : v ∉ compV K₀ := (Finset.mem_sdiff.mp hv).2
    by_cases hvc : v = c
    · rw [hvc]
      -- Pick two distinct components K₁, K₂ ≠ K₀
      have hpos1 : 0 < #(Finset.univ.erase K₀) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ K₀), Finset.card_univ]; omega
      obtain ⟨K₁, hK₁⟩ := Finset.card_pos.mp hpos1
      have hK₁ne : K₁ ≠ K₀ := Finset.ne_of_mem_erase hK₁
      have hpos2 : 0 < #((Finset.univ.erase K₀).erase K₁) := by
        rw [Finset.card_erase_of_mem hK₁, Finset.card_erase_of_mem (Finset.mem_univ K₀),
          Finset.card_univ]; omega
      obtain ⟨K₂, hK₂⟩ := Finset.card_pos.mp hpos2
      have hK₂ne1 : K₂ ≠ K₁ := Finset.ne_of_mem_erase hK₂
      have hK₂ne0 : K₂ ≠ K₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hK₂)
      have hsub : (compV K₁).filter (G.Adj c) ∪ (compV K₂).filter (G.Adj c) ⊆ S.filter (G.Adj c) := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h0 =>
            Finset.disjoint_left.mp (hcomp_disj K₁ K₀ hK₁ne) (Finset.mem_filter.mp h1).1 h0⟩,
            (Finset.mem_filter.mp h1).2⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h0 =>
            Finset.disjoint_left.mp (hcomp_disj K₂ K₀ hK₂ne0) (Finset.mem_filter.mp h2).1 h0⟩,
            (Finset.mem_filter.mp h2).2⟩
      have hdisj12 : Disjoint ((compV K₁).filter (G.Adj c)) ((compV K₂).filter (G.Adj c)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (hcomp_disj K₁ K₂ hK₂ne1.symm)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj12, hc_eq_two K₁, hc_eq_two K₂] at hle
      omega
    · have hsub : G.neighborFinset v ⊆ S.filter (G.Adj v) := by
        intro u hu
        have hvu := (G.mem_neighborFinset _ _).mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu0 => ?_⟩, hvu⟩
        obtain ⟨hu', huK0⟩ := (Finset.mem_filter.mp hu0).2
        have hgc : Gc.Adj ⟨u, hu'⟩ ⟨v, hvc⟩ := hvu.symm
        exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc,
          (ConnectedComponent.eq.mpr hgc.symm.reachable).trans huK0⟩)
      have hle := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hle
      exact le_trans (hG.min_deg v) hle
  -- Extract the two components K₁ ≠ K₂ and let A = compV K₁, B = compV K₂
  obtain ⟨K₁, K₂, hK12, hunivK⟩ := Finset.card_eq_two.mp
    (show #(Finset.univ : Finset Gc.ConnectedComponent) = 2 by rwa [Finset.card_univ])
  let A := compV K₁
  let B := compV K₂
  have hdisjAB : Disjoint A B := hcomp_disj K₁ K₂ hK12
  have hunionAB : A ∪ B = Finset.univ.erase c := by
    ext v
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, A, B, compV,
      Finset.mem_filter, true_and]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hmem : Gc.connectedComponentMk ⟨v, hv⟩ ∈ ({K₁, K₂} : Finset Gc.ConnectedComponent) := by
        rw [← hunivK]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
  have hdegc : G.degree c = 4 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hEq : G.neighborFinset c = A.filter (G.Adj c) ∪ B.filter (G.Adj c) := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hcv
        have hv : v ∈ A ∪ B := by rw [hunionAB]; exact Finset.mem_erase.mpr ⟨hcv.ne.symm, Finset.mem_univ _⟩
        rcases Finset.mem_union.mp hv with hA | hB
        · exact Or.inl ⟨hA, hcv⟩
        · exact Or.inr ⟨hB, hcv⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    rw [hEq, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB),
      hc_eq_two K₁, hc_eq_two K₂]
  have hc_nbrs_low : ∀ v, G.Adj c v → G.degree v = 3 := fun v hcv =>
    mem_lowVerts.mp (hG.adj_high_mem_low (mem_highVerts.mpr (by omega)) hcv)
  -- Block 2-degeneracy: any induced subgraph of A ∪ {c} (or B ∪ {c}) is a proper subset of V!
  have hblock2 : ∀ (X Y : Finset V), Disjoint X Y → Y.Nonempty → X ∪ Y = Finset.univ.erase c →
      IsTwoDegenerate (G.induce ((insert c X : Finset V) : Set V)) := by
    intro X Y hdisj hYne hunion
    rw [isTwoDegenerate_iff_no_min_deg_three]
    rintro ⟨T, hTne, hT3⟩
    let S : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSne : S.Nonempty := hTne.map
    obtain ⟨y, hy⟩ := hYne
    have hy_not_S : y ∉ S := by
      intro hyS
      obtain ⟨⟨x, hx⟩, _, hxy⟩ := Finset.mem_map.mp hyS
      simp only [Function.Embedding.coeFn_mk] at hxy; subst hxy
      have hy_in : x ∈ Finset.univ.erase c := hunion ▸ Finset.mem_union_right X hy
      rcases Finset.mem_insert.mp hx with rfl | hxX
      · exact (Finset.mem_erase.mp hy_in).1 rfl
      · exact Finset.disjoint_left.mp hdisj hxX hy
    have hSlt : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hy_not_S (h ▸ Finset.mem_univ y)⟩
    refine hG.no_proper_induced_min_deg_three hSne hSlt fun v hv => ?_
    obtain ⟨⟨v', hv'⟩, hvT, rfl⟩ := Finset.mem_map.mp hv
    simp only [Function.Embedding.coeFn_mk]
    have hcard : #(S.filter (G.Adj v')) =
        #(T.filter ((G.induce ((insert c X : Finset V) : Set V)).Adj ⟨v', hv'⟩)) := by
      symm
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, hx.2⟩
      · intro x _ y _ h; exact Subtype.ext h
      · intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hy.1
        exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hy.2⟩, rfl⟩
    rw [hcard]; exact hT3 ⟨v', hv'⟩ hvT
  -- Gluing two copies of G[X ∪ {c}] at c yields a counterexample of order 2|X|+1 and edges 2(|E(X)|+2)
  have hglue_ce : ∀ (X Y : Finset V), Disjoint X Y → X ∪ Y = Finset.univ.erase c →
      (∀ x ∈ X, ∀ y ∈ Y, ¬G.Adj x y) → #(X.filter (G.Adj c)) = 2 →
      #Y ≤ #X ∧ (#X = #Y → #(G.induce (Y : Set V)).edgeFinset ≤ #(G.induce (X : Set V)).edgeFinset) := by
    intro X Y hdisj hunion hnoadj hcX2
    let BX := insert c X
    let GB : SimpleGraph BX := G.induce (BX : Set V)
    let cB : BX := ⟨c, Finset.mem_insert_self _ _⟩
    let H := glueAt GB cB
    have hH_ne : Nonempty (GlueVert BX cB) := ⟨none⟩
    have hc_not_X : c ∉ X := fun h => by
      have : c ∈ Finset.univ.erase c := hunion ▸ Finset.mem_union_left Y h
      exact (Finset.mem_erase.mp this).1 rfl
    have hcard_BX : Fintype.card BX = #X + 1 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hc_not_X]
    have hdeg_cB : GB.degree cB = 2 := by
      rw [← GB.card_neighborFinset_eq_degree]
      have hcard : #(GB.neighborFinset cB) = #(X.filter (G.Adj c)) := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          have hcw : G.Adj c w.1 := (GB.mem_neighborFinset _ _).mp hw
          refine Finset.mem_filter.mpr ⟨?_, hcw⟩
          rcases Finset.mem_insert.mp w.2 with heq | hx
          · exact (hcw.ne heq.symm).elim
          · exact hx
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact ⟨⟨x, Finset.mem_insert_of_mem hx.1⟩, (GB.mem_neighborFinset _ _).mpr hx.2, rfl⟩
      rw [hcard, hcX2]
    have hdeg_other : ∀ x : {v : BX // v ≠ cB}, GB.degree x.1 = G.degree x.1.1 := by
      intro x
      have hxX : x.1.1 ∈ X := by
        rcases Finset.mem_insert.mp x.1.2 with heq | hx
        · exact (x.2 (Subtype.ext heq)).elim
        · exact hx
      rw [← GB.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact (G.mem_neighborFinset _ _).mpr ((GB.mem_neighborFinset _ _).mp hw)
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro u hu
        have hxu : G.Adj x.1.1 u := (G.mem_neighborFinset _ _).mp hu
        have huBX : u ∈ BX := by
          by_cases huc : u = c
          · exact huc ▸ Finset.mem_insert_self _ _
          · have huXY : u ∈ X ∪ Y := hunion.symm ▸ Finset.mem_erase.mpr ⟨huc, Finset.mem_univ _⟩
            rcases Finset.mem_union.mp huXY with huX | huY
            · exact Finset.mem_insert_of_mem huX
            · exact (hnoadj x.1.1 hxX u huY hxu).elim
        exact ⟨⟨u, huBX⟩, (GB.mem_neighborFinset _ _).mpr hxu, rfl⟩
    have hH_deg : ∀ w : GlueVert BX cB, 3 ≤ H.degree w := by
      intro w
      cases w with
      | none => rw [degree_glueAt_none, hdeg_cB]; omega
      | some w => cases w with
        | inl x => rw [degree_glueAt_inl, hdeg_other x]; exact hG.min_deg x.1.1
        | inr x => rw [degree_glueAt_inr, hdeg_other x]; exact hG.min_deg x.1.1
    have hH_no : ¬HasDyadicCycle H :=
      not_hasDyadicCycle_glueAt (not_hasDyadicCycle_induce hG.no_dyadic (BX : Set V))
    have hH_ce : IsCounterexample H := ⟨hH_ne, hH_deg, hH_no⟩
    have hcard_V : Fintype.card V = #X + #Y + 1 := by
      have h1 : #(X ∪ Y) = Fintype.card V - 1 := by
        rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisj] at h1
      have h4 := hG.four_le_card
      omega
    have hcard_H : Fintype.card (GlueVert BX cB) = 2 * #X + 1 := by
      rw [card_glueVert, hcard_BX]; omega
    have hmin := hG.le_of_counterexample hH_ce
    have hYX : #Y ≤ #X := by rcases hmin with hlt | ⟨heq, _⟩ <;> omega
    refine ⟨hYX, fun hXY => ?_⟩
    have hcard_eq : Fintype.card V = Fintype.card (GlueVert BX cB) := by omega
    have hE_le : #G.edgeFinset ≤ #H.edgeFinset := by
      rcases hmin with hlt | ⟨_, hle⟩
      · omega
      · exact hle
    rw [card_edgeFinset_glueAt] at hE_le
    -- Express #GB.edgeFinset = #(G.induce X).edgeFinset + 2 and #G.edgeFinset = #(G.induce X) + #(G.induce Y) + 4
    have hGB_edges : #GB.edgeFinset = #(G.induce (X : Set V)).edgeFinset + 2 := by
      have hdel := GB.card_edgeFinset_induce_compl_singleton cB
      rw [GB.card_edgeFinset_deleteIncidenceSet cB, hdeg_cB] at hdel
      have hdv_le : 2 ≤ #GB.edgeFinset := by
        rw [← hdeg_cB, ← GB.card_incidenceFinset_eq_degree cB]
        exact Finset.card_le_card fun e he =>
          GB.mem_edgeFinset.mpr (GB.incidenceSet_subset cB (GB.mem_incidenceFinset.mp he))
      -- GB.induce {cB}ᶜ is isomorphic to G.induce X
      have hiso : GB.induce ({cB}ᶜ : Set BX) ≃g G.induce (X : Set V) :=
        { toFun x := ⟨x.1.1, by
            rcases Finset.mem_insert.mp x.1.2 with heq | hx
            · exact (x.2 (Subtype.ext heq)).elim
            · exact hx⟩
          invFun x := ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun h => by
            have hxc : x.1 = c := congrArg Subtype.val h
            exact hc_not_X (hxc ▸ x.2)⟩
          left_inv x := Subtype.ext (Subtype.ext rfl)
          right_inv x := Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      have hcard_iso : #(GB.induce ({cB}ᶜ : Set BX)).edgeFinset = #(G.induce (X : Set V)).edgeFinset := by
        have : Fintype.card (GB.induce ({cB}ᶜ : Set BX)).edgeSet =
            Fintype.card (G.induce (X : Set V)).edgeSet := Fintype.card_congr hiso.mapEdgeSet
        simpa only [← Set.toFinset_card, SimpleGraph.edgeFinset] using this
      omega
    have hG_edges : #G.edgeFinset =
        #(G.induce (X : Set V)).edgeFinset + #(G.induce (Y : Set V)).edgeFinset + 4 := by
      -- Deleting c removes 4 edges; remaining graph G.induce {c}ᶜ is disjoint union of G[X] and G[Y]
      have hdel := G.card_edgeFinset_induce_compl_singleton c
      rw [G.card_edgeFinset_deleteIncidenceSet c, hdegc] at hdel
      have h4le : 4 ≤ #G.edgeFinset := by
        rw [← hdegc, ← G.card_incidenceFinset_eq_degree c]
        exact Finset.card_le_card fun e he =>
          G.mem_edgeFinset.mpr (G.incidenceSet_subset c (G.mem_incidenceFinset.mp he))
      -- Partition (G.induce {c}ᶜ).edgeFinset into edges in X and edges in Y
      let EX := (G.induce ({c}ᶜ : Set V)).edgeFinset.filter fun e => ∀ v ∈ e, v.1 ∈ X
      let EY := (G.induce ({c}ᶜ : Set V)).edgeFinset.filter fun e => ∀ v ∈ e, v.1 ∈ Y
      have hdisjE : Disjoint EX EY := by
        rw [Finset.disjoint_left]; intro e h1 h2
        induction e using Sym2.ind with
        | _ a b =>
          exact Finset.disjoint_left.mp hdisj
            ((Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left a b))
            ((Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a b))
      have hunionE : EX ∪ EY = (G.induce ({c}ᶜ : Set V)).edgeFinset := by
        ext e
        simp only [EX, EY, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a.1 b.1 := (G.induce ({c}ᶜ : Set V)).mem_edgeFinset.mp he
            have haXY : a.1 ∈ X ∪ Y := hunion.symm ▸ Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
            have hbXY : b.1 ∈ X ∪ Y := hunion.symm ▸ Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩
            rcases Finset.mem_union.mp haXY with haX | haY <;>
              rcases Finset.mem_union.mp hbXY with hbX | hbY
            · refine Or.inl ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
            · exact (hnoadj a.1 haX b.1 hbY hab).elim
            · exact (hnoadj b.1 hbX a.1 haY hab.symm).elim
            · refine Or.inr ⟨he, fun v hv => ?_⟩
              rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      have hcEX : #EX = #(G.induce (X : Set V)).edgeFinset := by
        symm
        refine Finset.card_bij
          (fun e _ => e.map fun x => ⟨x.1, fun h => hc_not_X (h ▸ x.2)⟩) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            refine Finset.mem_filter.mpr ⟨(G.induce ({c}ᶜ : Set V)).mem_edgeFinset.mpr
              ((G.induce (X : Set V)).mem_edgeFinset.mp he), fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact a.2
            · exact b.2
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective
            (f := fun x : (X : Set V) => (⟨x.1, fun hx => hc_not_X (hx ▸ x.2)⟩ : ({c}ᶜ : Set V)))
            (fun x y hxy => Subtype.ext (congrArg (fun z : ({c}ᶜ : Set V) => z.1) hxy)) h
        · intro e he
          obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ a b =>
            have haX : a.1 ∈ X := hall a (Sym2.mem_mk_left a b)
            have hbX : b.1 ∈ X := hall b (Sym2.mem_mk_right a b)
            exact ⟨s(⟨a.1, haX⟩, ⟨b.1, hbX⟩),
              (G.induce (X : Set V)).mem_edgeFinset.mpr ((G.induce ({c}ᶜ : Set V)).mem_edgeFinset.mp heG),
              rfl⟩
      have hc_not_Y : c ∉ Y := fun h => by
        have : c ∈ Finset.univ.erase c := hunion ▸ Finset.mem_union_right X h
        exact (Finset.mem_erase.mp this).1 rfl
      have hcEY : #EY = #(G.induce (Y : Set V)).edgeFinset := by
        symm
        refine Finset.card_bij
          (fun e _ => e.map fun y => ⟨y.1, fun h => hc_not_Y (h ▸ y.2)⟩) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            refine Finset.mem_filter.mpr ⟨(G.induce ({c}ᶜ : Set V)).mem_edgeFinset.mpr
              ((G.induce (Y : Set V)).mem_edgeFinset.mp he), fun v hv => ?_⟩
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact a.2
            · exact b.2
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective
            (f := fun y : (Y : Set V) => (⟨y.1, fun hy => hc_not_Y (hy ▸ y.2)⟩ : ({c}ᶜ : Set V)))
            (fun x y hxy => Subtype.ext (congrArg (fun z : ({c}ᶜ : Set V) => z.1) hxy)) h
        · intro e he
          obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ a b =>
            have haY : a.1 ∈ Y := hall a (Sym2.mem_mk_left a b)
            have hbY : b.1 ∈ Y := hall b (Sym2.mem_mk_right a b)
            exact ⟨s(⟨a.1, haY⟩, ⟨b.1, hbY⟩),
              (G.induce (Y : Set V)).mem_edgeFinset.mpr ((G.induce ({c}ᶜ : Set V)).mem_edgeFinset.mp heG),
              rfl⟩
      rw [← hunionE, Finset.card_union_of_disjoint hdisjE, hcEX, hcEY] at hdel
      omega
    omega
  have h1 := hglue_ce A B hdisjAB hunionAB (hcomp_noadj K₁ K₂ hK12) (hc_eq_two K₁)
  have h2 := hglue_ce B A hdisjAB.symm (by rw [Finset.union_comm]; exact hunionAB)
    (fun b hb a ha h => hcomp_noadj K₁ K₂ hK12 a ha b hb h.symm) (hc_eq_two K₂)
  have hcard_AB : #A = #B := le_antisymm h2.1 h1.1
  have hedges_AB : #(G.induce (A : Set V)).edgeFinset = #(G.induce (B : Set V)).edgeFinset :=
    le_antisymm (h2.2 hcard_AB.symm) (h1.2 hcard_AB)
  -- Helper: any cut-vertex c' partitions V \ {c'} into two equal-size parts of size (|V| - 1)/2
  -- Uniqueness of c: if c' ≠ c is another cut-vertex, say c' ∈ A, then B ∪ {c} is connected in
  -- G - c', hence contained in one of the two equal-size components of G - c', impossible since
  -- |B ∪ {c}| = |B| + 1 = (|V| + 1)/2 > (|V| - 1)/2!
  have huniq : ∀ c' : V, IsCutVertex G c' → c' = c := by
    intro c' hc'
    by_contra hne
    -- Apply the same component-size bound at c' (cannot recurse directly, so prove |A'| = |B'|
    -- directly via the same argument on G - c', or note we only need: every component of G - c'
    -- has size ≤ (|V| - 1)/2!)
    -- Actually, look how short the direct argument is:
    -- Since c' ≠ c, c' ∈ A ∪ B. WLOG say c' ∈ X and Y is the other side (|Y| = |A| = |B|).
    -- In G - c', Y ∪ {c} is connected (Y is connected and c has a neighbour in Y)!
    -- So Y ∪ {c} lies in a single connected component K' of G - c'.
    -- Therefore any OTHER component K'' of G - c' is disjoint from Y ∪ {c}, hence K'' ⊆ X \ {c'}.
    -- Thus |K''| ≤ |X| - 1 = |Y| - 1 < |Y| + 1 ≤ |K'|.
    -- Now glue two copies of G[K'' ∪ {c'}] at c': wait, c' has ≥ 2 neighbours in K'' (by Cor 2.2!)
    -- and ≤ 2 neighbours in K'' (by minimality!), so c' has EXACTLY 2 neighbours in K''!
    -- Gluing two copies of G[K'' ∪ {c'}] at c' gives a counterexample of order 2|K''| + 1
    -- ≤ 2(|X| - 1) + 1 = 2|X| - 1 < 2|X| + 1 = |V|, contradicting minimality!!
    have hside_c' : ∃ (X Y : Finset V),
        c' ∈ X ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ.erase c ∧
        (G.induce (Y : Set V)).Connected ∧ #(Y.filter (G.Adj c)) = 2 ∧ #X = #Y := by
      have hc'mem : c' ∈ A ∪ B := hunionAB.symm ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp hc'mem with hA | hB
      · exact ⟨A, B, hA, hdisjAB, hunionAB, hcomp_conn K₂, hc_eq_two K₂, hcard_AB⟩
      · exact ⟨B, A, hB, hdisjAB.symm, by rw [Finset.union_comm]; exact hunionAB,
          hcomp_conn K₁, hc_eq_two K₁, hcard_AB.symm⟩
    obtain ⟨X, Y, hc'X, hdisjXY, hunionXY, hYconn, hcY2, hXY⟩ := hside_c'
    let Gc' := G.induce ({c'}ᶜ : Set V)
    let : Fintype Gc'.ConnectedComponent := Fintype.ofFinite _
    let compV' (K : Gc'.ConnectedComponent) : Finset V :=
      Finset.univ.filter fun v => ∃ hv : v ≠ c', Gc'.connectedComponentMk ⟨v, hv⟩ = K
    have hY_not_c' : c' ∉ Y := fun h => Finset.disjoint_left.mp hdisjXY hc'X h
    have hc_not_c' : c ≠ c' := Ne.symm hne
    -- All vertices of Y ∪ {c} lie in the component K_c of ⟨c, hc_not_c'⟩ in G - c'
    let Kc : Gc'.ConnectedComponent := Gc'.connectedComponentMk ⟨c, hc_not_c'⟩
    have hYc_sub : insert c Y ⊆ compV' Kc := by
      -- Pick a neighbour y₀ of c in Y
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #(Y.filter (G.Adj c)))
      have hy₀Y : y₀ ∈ Y := (Finset.mem_filter.mp hy₀).1
      have hcy₀ : G.Adj c y₀ := (Finset.mem_filter.mp hy₀).2
      have hy₀_ne : y₀ ≠ c' := fun h => hY_not_c' (h ▸ hy₀Y)
      have hy₀_in : Gc'.connectedComponentMk ⟨y₀, hy₀_ne⟩ = Kc :=
        ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (show Gc'.Adj ⟨y₀, hy₀_ne⟩ ⟨c, hc_not_c'⟩ from hcy₀.symm))
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvY
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_not_c', rfl⟩
      · have hv_ne : v ≠ c' := fun h => hY_not_c' (h ▸ hvY)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne, ?_⟩
        obtain ⟨p⟩ := hYconn ⟨v, hvY⟩ ⟨y₀, hy₀Y⟩
        let emb : G.induce (Y : Set V) →g Gc' :=
          { toFun z := ⟨z.1, fun h => hY_not_c' (h ▸ z.2)⟩
            map_rel' h := h }
        exact (ConnectedComponent.eq.mpr (p.map emb).reachable).trans hy₀_in
    -- Since c' is a cut-vertex, there exists another component K'' ≠ Kc of G - c'
    have hex_K'' : ∃ K'' : Gc'.ConnectedComponent, K'' ≠ Kc := by
      by_contra hno; push Not at hno
      have : Nonempty ({c'}ᶜ : Set V) := ⟨⟨c, hc_not_c'⟩⟩
      refine hc' ⟨fun x y => ConnectedComponent.eq.mp ((hno _).trans (hno _).symm)⟩
    obtain ⟨K'', hK''ne⟩ := hex_K''
    have hK''_sub : compV' K'' ⊆ X.erase c' := by
      intro v hv
      obtain ⟨hv_ne, hvK⟩ := (Finset.mem_filter.mp hv).2
      have hv_not_Yc : v ∉ insert c Y := fun h => by
        have hvKc := (Finset.mem_filter.mp (hYc_sub h)).2
        obtain ⟨_, heq⟩ := hvKc
        exact hK''ne (hvK.symm.trans heq)
      have hvc : v ≠ c := fun h => hv_not_Yc (h ▸ Finset.mem_insert_self _ _)
      have hv_not_Y : v ∉ Y := fun h => hv_not_Yc (Finset.mem_insert_of_mem h)
      have hvXY : v ∈ X ∪ Y := hunionXY.symm ▸ Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ _⟩
      exact Finset.mem_erase.mpr ⟨hv_ne, (Finset.mem_union.mp hvXY).resolve_right hv_not_Y⟩
    have hK''_card : #(compV' K'') ≤ #X - 1 := by
      calc #(compV' K'') ≤ #(X.erase c') := Finset.card_le_card hK''_sub
        _ = #X - 1 := Finset.card_erase_of_mem hc'X
    -- c' has ≥ 2 neighbours in compV' K'' (Cor 2.2) and ≤ 2 neighbours in compV' K'' (minimality)
    have hK''_ne : (compV' K'').Nonempty := by
      obtain ⟨⟨v, hv⟩, rfl⟩ := K''.exists_rep
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩
    have hK''_c'2 : #((compV' K'').filter (G.Adj c')) = 2 := by
      have hge2 : 2 ≤ #((compV' K'').filter (G.Adj c')) := by
        by_contra hlt
        obtain ⟨u, hu⟩ := hK''_ne
        by_cases h0 : #((compV' K'').filter (G.Adj c')) = 0
        · obtain ⟨p⟩ := hG.connected u c
          have hstep : ∀ {a b : V}, a ∈ compV' K'' → G.Adj a b → b ∈ compV' K'' := by
            intro a b ha hab
            by_cases hbc' : b = c'
            · rw [hbc'] at hab
              have := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hab.symm⟩⟩
              omega
            · obtain ⟨ha', haK⟩ := (Finset.mem_filter.mp ha).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc',
                (ConnectedComponent.eq.mpr (show Gc'.Adj ⟨a, ha'⟩ ⟨b, hbc'⟩ from hab).symm.reachable).trans haK⟩
          have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ compV' K'' → ∀ z ∈ q.support, z ∈ compV' K'' := by
            intro a b q; induction q with
            | nil => intro ha z hz; simp at hz; exact hz ▸ ha
            | cons hab r ih =>
              intro ha z hz; rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact ha
              · exact ih (hstep ha hab) z hz'
          have hc_in := hwalk p hu c (Walk.end_mem_support p)
          exact hK''ne ((Finset.mem_filter.mp hc_in).2.choose_spec.symm)
        · have h1 : #((compV' K'').filter (G.Adj c')) = 1 := by omega
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
          have hreach := SimpleGraph.isEdgeConnected_two.mp hG.isEdgeConnected_two s(c', a) u c
          obtain ⟨p⟩ := hreach
          have hstep : ∀ {x y : V}, x ∈ compV' K'' →
              (G.deleteEdges {s(c', a)}).Adj x y → y ∈ compV' K'' := by
            intro x y hx hxy
            have hGxy : G.Adj x y := (SimpleGraph.deleteEdges_le _) hxy
            by_cases hyc' : y = c'
            · rw [hyc'] at hxy hGxy
              have hx_fil : x ∈ (compV' K'').filter (G.Adj c') := Finset.mem_filter.mpr ⟨hx, hGxy.symm⟩
              rw [ha_eq, Finset.mem_singleton] at hx_fil
              rw [hx_fil] at hxy
              exfalso
              have hmem : s(a, c') ∈ (G.deleteEdges {s(c', a)}).edgeSet := hxy
              rw [SimpleGraph.edgeSet_deleteEdges] at hmem
              exact hmem.2 Sym2.eq_swap
            · obtain ⟨hx', hxK⟩ := (Finset.mem_filter.mp hx).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc',
                (ConnectedComponent.eq.mpr (show Gc'.Adj ⟨x, hx'⟩ ⟨y, hyc'⟩ from hGxy).symm.reachable).trans hxK⟩
          have hwalk : ∀ {x y : V} (q : (G.deleteEdges {s(c', a)}).Walk x y),
              x ∈ compV' K'' → ∀ z ∈ q.support, z ∈ compV' K'' := by
            intro x y q; induction q with
            | nil => intro hx z hz; simp at hz; exact hz ▸ hx
            | cons hxy r ih =>
              intro hx z hz; rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact hx
              · exact ih (hstep hx hxy) z hz'
          have hc_in := hwalk p hu c (Walk.end_mem_support p)
          exact hK''ne ((Finset.mem_filter.mp hc_in).2.choose_spec.symm)
      have hle2 : #((compV' K'').filter (G.Adj c')) ≤ 2 := by
        by_contra hgt
        let S := insert c' (compV' K'')
        have hc_not_S : c ∉ S := by
          intro hcS
          rcases Finset.mem_insert.mp hcS with rfl | hcK
          · exact hne rfl
          · exact hK''ne ((Finset.mem_filter.mp hcK).2.choose_spec.symm)
        have hSlt : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => hc_not_S (h ▸ Finset.mem_univ c)⟩
        refine hG.no_proper_induced_min_deg_three ⟨c', Finset.mem_insert_self _ _⟩ hSlt fun v hv => ?_
        rcases Finset.mem_insert.mp hv with hv_eq | hvK
        · rw [hv_eq]
          have hsub : (compV' K'').filter (G.Adj c') ⊆ S.filter (G.Adj c') := fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1,
              (Finset.mem_filter.mp hx).2⟩
          have := Finset.card_le_card hsub
          dsimp only [S] at this
          omega
        · have hsub : G.neighborFinset v ⊆ S.filter (G.Adj v) := by
            intro u hu
            have hvu := (G.mem_neighborFinset _ _).mp hu
            refine Finset.mem_filter.mpr ⟨?_, hvu⟩
            by_cases huc' : u = c'
            · exact huc' ▸ Finset.mem_insert_self _ _
            · obtain ⟨hv', hv'K⟩ := (Finset.mem_filter.mp hvK).2
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc',
                (ConnectedComponent.eq.mpr (show Gc'.Adj ⟨v, hv'⟩ ⟨u, huc'⟩ from hvu).symm.reachable).trans hv'K⟩)
          have := Finset.card_le_card hsub
          rw [G.card_neighborFinset_eq_degree] at this
          exact le_trans (hG.min_deg v) this
      omega
    -- Glue two copies of G[compV' K'' ∪ {c'}] at c': smaller counterexample!
    let BK := insert c' (compV' K'')
    let GB := G.induce (BK : Set V)
    let cB : BK := ⟨c', Finset.mem_insert_self _ _⟩
    let H := glueAt GB cB
    have hc'_not_K'' : c' ∉ compV' K'' := fun h => (Finset.mem_filter.mp h).2.choose rfl
    have hdeg_cB : GB.degree cB = 2 := by
      rw [← GB.card_neighborFinset_eq_degree]
      have hcard : #(GB.neighborFinset cB) = #((compV' K'').filter (G.Adj c')) := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          have hcw : G.Adj c' w.1 := (GB.mem_neighborFinset _ _).mp hw
          refine Finset.mem_filter.mpr ⟨?_, hcw⟩
          rcases Finset.mem_insert.mp w.2 with heq | hx
          · exact (hcw.ne heq.symm).elim
          · exact hx
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact ⟨⟨x, Finset.mem_insert_of_mem hx.1⟩, (GB.mem_neighborFinset _ _).mpr hx.2, rfl⟩
      rw [hcard, hK''_c'2]
    have hdeg_other : ∀ x : {v : BK // v ≠ cB}, GB.degree x.1 = G.degree x.1.1 := by
      intro x
      have hxK : x.1.1 ∈ compV' K'' := by
        rcases Finset.mem_insert.mp x.1.2 with heq | hx
        · exact (x.2 (Subtype.ext heq)).elim
        · exact hx
      rw [← GB.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact (G.mem_neighborFinset _ _).mpr ((GB.mem_neighborFinset _ _).mp hw)
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro u hu
        have hxu : G.Adj x.1.1 u := (G.mem_neighborFinset _ _).mp hu
        have huBK : u ∈ BK := by
          by_cases huc' : u = c'
          · exact huc' ▸ Finset.mem_insert_self _ _
          · obtain ⟨hx', hx'K⟩ := (Finset.mem_filter.mp hxK).2
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc',
              (ConnectedComponent.eq.mpr (show Gc'.Adj ⟨x.1.1, hx'⟩ ⟨u, huc'⟩ from hxu).symm.reachable).trans hx'K⟩)
        exact ⟨⟨u, huBK⟩, (GB.mem_neighborFinset _ _).mpr hxu, rfl⟩
    have hH_deg : ∀ w : GlueVert BK cB, 3 ≤ H.degree w := by
      intro w
      cases w with
      | none => rw [degree_glueAt_none, hdeg_cB]; omega
      | some w => cases w with
        | inl x => rw [degree_glueAt_inl, hdeg_other x]; exact hG.min_deg x.1.1
        | inr x => rw [degree_glueAt_inr, hdeg_other x]; exact hG.min_deg x.1.1
    have hH_no : ¬HasDyadicCycle H :=
      not_hasDyadicCycle_glueAt (not_hasDyadicCycle_induce hG.no_dyadic (BK : Set V))
    have hcard_V : Fintype.card V = 2 * #X + 1 := by
      have h1 : #(X ∪ Y) = Fintype.card V - 1 := by
        rw [hunionXY, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisjXY] at h1
      have := hG.four_le_card; omega
    have hcard_H : Fintype.card (GlueVert BK cB) < Fintype.card V := by
      rw [card_glueVert, Fintype.card_coe, Finset.card_insert_of_notMem hc'_not_K'']
      have hXpos : 1 ≤ #X := Finset.card_pos.mpr ⟨c', hc'X⟩
      omega
    exact hG.not_counterexample_of_card_lt hcard_H ⟨⟨none⟩, hH_deg, hH_no⟩
  exact ⟨A, B, hdisjAB, hcomp_ne K₁, hcomp_ne K₂, hunionAB, hcomp_conn K₁, hcomp_conn K₂,
    hcomp_noadj K₁ K₂ hK12, hdegc, hc_eq_two K₁, hc_eq_two K₂, hc_nbrs_low, hcard_AB, hedges_AB,
    hblock2 A B hdisjAB (hcomp_ne K₂) hunionAB,
    hblock2 B A hdisjAB.symm (hcomp_ne K₁) (by rw [Finset.union_comm]; exact hunionAB), huniq⟩

/-- **Corollary 2.4** (Ducoffe–Dumitru, arXiv:2609.28594v1). Every minimal counterexample of even
order is biconnected. -/
theorem IsMinCounterexample.biconnected_of_even (hG : IsMinCounterexample G)
    (heven : Even (Fintype.card V)) : IsBiconnected G := by
  classical
  refine ⟨hG.connected, fun c hc => ?_⟩
  obtain ⟨A, B, hdisj, _, _, hunion, _, _, _, _, _, _, _, hAB, _, _, _, _⟩ :=
    hG.cut_vertex_structure hc
  have h1 : #(A ∪ B) = Fintype.card V - 1 := by
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h4 := hG.four_le_card
  obtain ⟨m, hm⟩ := heven
  omega

end Biconnectivity

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
