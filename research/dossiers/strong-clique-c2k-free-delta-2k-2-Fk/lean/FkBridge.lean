/-
  Mathlib Fidelity Bridge for `FkDisproof.lean`:
  Connects the constructive definitions in `FkDisproof.lean` (`finDeg`, `MaxDegreeLe`,
  `StrongAdj`, `IsStrongClique`, `HasCycle`, `fkEdges`) to Mathlib's standard definitions:
  - `SimpleGraph.degree` and `SimpleGraph.maxDegree`
  - `SimpleGraph.edgeSet` and `SimpleGraph.lineGraph` (`G.lineGraph.edist ≤ 2`)
  - `SimpleGraph.Walk.IsCycle`

  Axiom profile: explicitly `[propext, Classical.choice, Quot.sound]` from Mathlib
  (isolated here so `FkDisproof.lean` stays strictly `[propext, Quot.sound]`).
-/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import FkDisproof

set_option Elab.async false

namespace STRC6

open SimpleGraph

/-! ### 1. Degree & Max-Degree Bridge -/

/-- `finDeg G v` equals Mathlib's `G.degree v = #(G.neighborFinset v)`. -/
theorem finDeg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    finDeg G v = G.degree v := by
  unfold finDeg SimpleGraph.degree
  let L := (List.finRange n).filter fun w => decide (G.Adj v w)
  have hnd : L.Nodup := (List.nodup_finRange n).filter _
  let S : Finset (Fin n) := ⟨Multiset.ofList L, hnd⟩
  have hScard : S.card = L.length := rfl
  have hSeq : S = G.neighborFinset v := by
    ext w
    rw [mem_neighborFinset]
    simp only [S, L, Finset.mem_def, Multiset.mem_coe, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
  rw [← hScard, hSeq]

/-- `MaxDegreeLe G Δ` is equivalent to every vertex having Mathlib degree `G.degree v ≤ Δ`. -/
theorem maxDegreeLe_iff_forall_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) : MaxDegreeLe G Δ ↔ ∀ v : Fin n, G.degree v ≤ Δ := by
  constructor
  · intro h v
    rw [← finDeg_eq_degree]
    exact h v
  · intro h v
    rw [finDeg_eq_degree]
    exact h v

/-- `MaxDegreeLe G Δ` is equivalent to Mathlib's `G.maxDegree ≤ Δ`. -/
theorem maxDegreeLe_iff_maxDegree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) : MaxDegreeLe G Δ ↔ G.maxDegree ≤ Δ := by
  rw [maxDegreeLe_iff_forall_degree_le]
  exact ⟨G.maxDegree_le_of_forall_degree_le Δ, fun h v => (G.degree_le_maxDegree v).trans h⟩

/-- Exact Mathlib max-degree equality for `F_k` (`k ≥ 3`): `(Fk k).maxDegree = 2 * k - 2`. -/
theorem fk_maxDegree_eq {k : ℕ} (hk : 3 ≤ k) : (Fk k).maxDegree = 2 * k - 2 := by
  have hle : (Fk k).maxDegree ≤ 2 * k - 2 :=
    (maxDegreeLe_iff_maxDegree_le (Fk k) (2 * k - 2)).mp (fk_maxDeg hk)
  obtain ⟨v, hv⟩ := fk_deg_attained hk
  have hv_deg : (Fk k).degree v = 2 * k - 2 := by
    rw [← finDeg_eq_degree]
    exact hv
  have hge : 2 * k - 2 ≤ (Fk k).maxDegree := hv_deg ▸ (Fk k).degree_le_maxDegree v
  exact le_antisymm hle hge

/-! ### 2. Full Edge Set, Line-Graph Distance ≤ 2 & Strong Clique Bridge -/

/-- `fkEdges k` is the full edge set `(Fk k).edgeSet`. -/
theorem fk_mem_edgeSet_iff {k : ℕ} (e : Sym2 (Fin (5 * k - 7))) :
    e ∈ fkEdges k ↔ e ∈ (Fk k).edgeSet := by
  change e ∈ (fkEdges k).val ↔ _
  rw [mem_fkEdges_val_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    exact (Fk k).mem_edgeSet.mpr ((mem_fkPairsList_iff k (a, b)).mp hp).2
  · intro he
    rcases e with ⟨a, b⟩
    have hadj : (Fk k).Adj a b := (Fk k).mem_edgeSet.mp he
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact ⟨(a, b), (mem_fkPairsList_iff k (a, b)).mpr ⟨hlt, hadj⟩, rfl⟩
    · exact absurd ((Fk k).ne_of_adj hadj) (fun h => h (Fin.ext heq))
    · refine ⟨(b, a), (mem_fkPairsList_iff k (b, a)).mpr ⟨hgt, ?_⟩, Sym2.eq_swap⟩
      exact (fk_adj_iff k b a).mpr (((fk_adj_iff k a b).mp hadj).symm ▸ (fkAdjBool_symm k b a))

/-- `StrongAdj G e₁ e₂` is equivalent to `G.lineGraph.edist e₁ e₂ ≤ 2` for edges `e₁, e₂ ∈ G.edgeSet`. -/
theorem strongAdj_iff_lineGraph_edist_le_two {V : Type*} (G : SimpleGraph V)
    (e₁ e₂ : G.edgeSet) :
    StrongAdj G e₁.1 e₂.1 ↔ G.lineGraph.edist e₁ e₂ ≤ 2 := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl | hab⟩
    · by_cases heq : e₁ = e₂
      · subst heq; simp
      · have hadj : G.lineGraph.Adj e₁ e₂ :=
          lineGraph_adj_iff_exists.mpr ⟨heq, a, ha, hb⟩
        exact (hadj.toWalk.edist_le).trans (by simp)
    · let e₃ : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
      have ha3 : a ∈ e₃.1 := Sym2.mem_mk_left a b
      have hb3 : b ∈ e₃.1 := Sym2.mem_mk_right a b
      by_cases h13 : e₁ = e₃
      · have hb1 : b ∈ e₁.1 := h13 ▸ hb3
        by_cases h12 : e₁ = e₂
        · subst h12; simp
        · have hadj : G.lineGraph.Adj e₁ e₂ :=
            lineGraph_adj_iff_exists.mpr ⟨h12, b, hb1, hb⟩
          exact (hadj.toWalk.edist_le).trans (by simp)
      · by_cases h32 : e₃ = e₂
        · have ha2 : a ∈ e₂.1 := h32 ▸ ha3
          by_cases h12 : e₁ = e₂
          · subst h12; simp
          · have hadj : G.lineGraph.Adj e₁ e₂ :=
              lineGraph_adj_iff_exists.mpr ⟨h12, a, ha, ha2⟩
            exact (hadj.toWalk.edist_le).trans (by simp)
        · have hadj13 : G.lineGraph.Adj e₁ e₃ :=
            lineGraph_adj_iff_exists.mpr ⟨h13, a, ha, ha3⟩
          have hadj32 : G.lineGraph.Adj e₃ e₂ :=
            lineGraph_adj_iff_exists.mpr ⟨h32, b, hb3, hb⟩
          let hw : G.lineGraph.Walk e₁ e₂ :=
            Walk.cons hadj13 (Walk.cons hadj32 Walk.nil)
          exact hw.edist_le.trans (by simp [hw])
  · intro hed
    have hne_top : G.lineGraph.edist e₁ e₂ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hw_le : w.length ≤ 2 := by
      have : (w.length : ℕ∞) ≤ (2 : ℕ) := hw ▸ hed
      exact Nat.cast_le.mp this
    cases w with
    | nil =>
      rcases e₁ with ⟨⟨u, v⟩, huv⟩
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

/-- Mathlib `Finset`/`lineGraph.edist` formulation of a strong clique of size `≥ T`. -/
def IsStrongCliqueMathlib {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ) : Prop :=
  T ≤ C.card ∧
  (∀ e ∈ C, e ∈ G.edgeSet) ∧
  (∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C),
    ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)

/-- `IsStrongClique` in `FkDisproof.lean` is equivalent to `IsStrongCliqueMathlib`. -/
theorem isStrongClique_iff_mathlib {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ) :
    IsStrongClique G C T ↔ IsStrongCliqueMathlib G C T := by
  constructor
  · rintro ⟨hcard, hsub, hstr⟩
    have hsub' : ∀ e ∈ C, e ∈ G.edgeSet := by
      intro e he
      rcases hsub e he with ⟨a, b, rfl, hab⟩
      exact G.mem_edgeSet.mpr hab
    refine ⟨hcard, hsub', fun e₁ _ e₂ _ he₁ he₂ => ?_⟩
    exact (strongAdj_iff_lineGraph_edist_le_two G ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).mp
      (hstr e₁ (by simpa using ‹e₁ ∈ C›) e₂ (by simpa using ‹e₂ ∈ C›))
  · rintro ⟨hcard, hsub, hdist⟩
    refine ⟨hcard, ?_, ?_⟩
    · intro e he
      have he' : e ∈ C := he
      have hedge : e ∈ G.edgeSet := hsub e he'
      rcases e with ⟨a, b⟩
      exact ⟨a, b, rfl, G.mem_edgeSet.mp hedge⟩
    · intro e₁ he₁ e₂ he₂
      have he₁' : e₁ ∈ C := he₁
      have he₂' : e₂ ∈ C := he₂
      exact (strongAdj_iff_lineGraph_edist_le_two G ⟨e₁, hsub e₁ he₁'⟩ ⟨e₂, hsub e₂ he₂'⟩).mpr
        (hdist e₁ he₁' e₂ he₂' (hsub e₁ he₁') (hsub e₂ he₂'))

/-! ### 3. `HasCycle ↔ Walk.IsCycle` Fidelity Bridge -/

private def cycleWalkAux {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L)
    (f : Fin L → V)
    (hf_adj : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∀ (d j : ℕ), j + d = L → G.Walk (f ⟨j % L, Nat.mod_lt _ hL⟩) (f ⟨0, hL⟩)
  | 0, j, hjd =>
    have heq : j % L = 0 := by rw [show j = L by omega, Nat.mod_self]
    Walk.nil.copy (congrArg f (Fin.ext heq.symm)) rfl
  | d + 1, j, hjd =>
    let step : G.Adj (f ⟨j % L, Nat.mod_lt _ hL⟩) (f ⟨(j + 1) % L, Nat.mod_lt _ hL⟩) :=
      Eq.mp (congrArg (G.Adj (f ⟨j % L, Nat.mod_lt _ hL⟩))
        (congrArg f (Fin.ext (Nat.mod_add_mod j L 1))))
        (hf_adj ⟨j % L, Nat.mod_lt _ hL⟩)
    Walk.cons step (cycleWalkAux hL f hf_adj d (j + 1) (by omega))

private lemma cycleWalkAux_length {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L)
    (f : Fin L → V)
    (hf_adj : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∀ (d j : ℕ) (h : j + d = L), (cycleWalkAux hL f hf_adj d j h).length = d
  | 0, j, h => by simp [cycleWalkAux]
  | d + 1, j, h => by
    dsimp [cycleWalkAux]
    rw [cycleWalkAux_length hL f hf_adj d (j + 1) (by omega)]

private lemma cycleWalkAux_getVert {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L)
    (f : Fin L → V)
    (hf_adj : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∀ (d j : ℕ) (h : j + d = L) (r : ℕ), r ≤ d →
      (cycleWalkAux hL f hf_adj d j h).getVert r = f ⟨(j + r) % L, Nat.mod_lt _ hL⟩
  | 0, j, h, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0
    simp [cycleWalkAux]
  | d + 1, j, h, 0, _ => by
    simp [cycleWalkAux]
  | d + 1, j, h, r + 1, hr => by
    dsimp [cycleWalkAux]
    rw [cycleWalkAux_getVert hL f hf_adj d (j + 1) (by omega) r (by omega)]
    congr 1
    exact Fin.ext (by rw [show j + 1 + r = j + (r + 1) by omega])

private lemma cycleWalkAux_mem_edges {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L)
    (f : Fin L → V)
    (hf_adj : ∀ i : Fin L, G.Adj (f i) (f ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩)) :
    ∀ (d j : ℕ) (h : j + d = L) (e : Sym2 V),
      e ∈ (cycleWalkAux hL f hf_adj d j h).edges →
      ∃ i : ℕ, j ≤ i ∧ i < L ∧
        e = s(f ⟨i % L, Nat.mod_lt _ hL⟩, f ⟨(i + 1) % L, Nat.mod_lt _ hL⟩)
  | 0, j, h, e, he => by
    simp [cycleWalkAux] at he
  | d + 1, j, h, e, he => by
    dsimp [cycleWalkAux] at he
    rw [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨j, le_rfl, by omega, rfl⟩
    · obtain ⟨i, hij, hiL, rfl⟩ :=
        cycleWalkAux_mem_edges hL f hf_adj d (j + 1) (by omega) e he
      exact ⟨i, by omega, hiL, rfl⟩

/-- Fidelity bridge between `HasCycle` and Mathlib's `SimpleGraph.Walk.IsCycle`. -/
theorem hasCycle_iff_exists_walk_isCycle {V : Type*} (G : SimpleGraph V) (L : ℕ) :
    HasCycle G L ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L := by
  constructor
  · rintro ⟨hL, f, hf_inj, hf_adj⟩
    have hL0 : 0 < L := by omega
    have h1L : 1 < L := by omega
    let tailW := cycleWalkAux hL0 f hf_adj (L - 1) 1 (by omega)
    have hadj0 : G.Adj (f ⟨0, hL0⟩) (f ⟨1 % L, Nat.mod_lt _ hL0⟩) := by
      convert hf_adj ⟨0, hL0⟩ using 2
    let p : G.Walk (f ⟨0, hL0⟩) (f ⟨0, hL0⟩) := Walk.cons hadj0 tailW
    have htail_len : tailW.length = L - 1 :=
      cycleWalkAux_length hL0 f hf_adj (L - 1) 1 (by omega)
    have hp_len : p.length = L := by
      dsimp [p]
      rw [htail_len]
      omega
    have htail_path : tailW.IsPath := by
      rw [← Walk.IsPath.getVert_injOn_iff]
      intro a ha b hb hab
      simp only [Set.mem_ofPred_eq, htail_len] at ha hb
      rw [cycleWalkAux_getVert hL0 f hf_adj (L - 1) 1 (by omega) a ha,
          cycleWalkAux_getVert hL0 f hf_adj (L - 1) 1 (by omega) b hb] at hab
      have hidx := congrArg Fin.val (hf_inj hab)
      dsimp at hidx
      rcases lt_or_eq_of_le ha with ha_lt | ha_eq <;>
      rcases lt_or_eq_of_le hb with hb_lt | hb_eq
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
      · subst hb_eq
        rw [Nat.mod_eq_of_lt (by omega), show 1 + (L - 1) = L by omega, Nat.mod_self] at hidx
        omega
      · subst ha_eq
        rw [show 1 + (L - 1) = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx
        omega
      · omega
    have hnot_mem : s(f ⟨0, hL0⟩, f ⟨1 % L, Nat.mod_lt _ hL0⟩) ∉ tailW.edges := by
      intro hmem
      obtain ⟨i, hi1, hiL, heq⟩ :=
        cycleWalkAux_mem_edges hL0 f hf_adj (L - 1) 1 (by omega) _ hmem
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (hf_inj h1)
        dsimp at hv
        rw [Nat.mod_eq_of_lt hiL] at hv
        omega
      · have hv1 := congrArg Fin.val (hf_inj h1)
        have hv2 := congrArg Fin.val (hf_inj h2)
        dsimp at hv1 hv2
        rw [Nat.mod_eq_of_lt h1L, Nat.mod_eq_of_lt hiL] at hv2
        have hi_eq : i = 1 := by omega
        subst hi_eq
        rw [Nat.mod_eq_of_lt (by omega)] at hv1
        omega
    refine ⟨f ⟨0, hL0⟩, p, (Walk.cons_isCycle_iff tailW hadj0).mpr ⟨htail_path, hnot_mem⟩, hp_len⟩
  · rintro ⟨u, p, hp, rfl⟩
    refine ⟨hp.three_le_length, fun i => p.getVert i.1, ?_, ?_⟩
    · intro a b hab
      have ha : a.1 ≤ p.length - 1 := by have := a.2; omega
      have hb : b.1 ≤ p.length - 1 := by have := b.2; omega
      exact Fin.ext (hp.getVert_injOn' ha hb hab)
    · intro i
      have hi : i.1 < p.length := i.2
      by_cases hwrap : i.1 + 1 < p.length
      · have hmod : (i.1 + 1) % p.length = i.1 + 1 := Nat.mod_eq_of_lt hwrap
        dsimp only
        rw [hmod]
        exact p.adj_getVert_succ hi
      · have hlast : i.1 + 1 = p.length := by omega
        have hmod : (i.1 + 1) % p.length = 0 := by rw [hlast, Nat.mod_self]
        have h1 := p.adj_getVert_succ hi
        rw [hlast, p.getVert_length] at h1
        dsimp only
        rwa [hmod, p.getVert_zero]

/-- `F_k` has no `Walk.IsCycle` of length `≥ 2k` for every `k ≥ 3`. -/
theorem fk_no_cycle_ge_2k_mathlib {k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ (u : Fin (5 * k - 7)) (p : (Fk k).Walk u u), p.IsCycle ∧ 2 * k ≤ p.length := by
  rintro ⟨u, p, hp, hlen⟩
  have hc : HasCycle (Fk k) p.length :=
    (hasCycle_iff_exists_walk_isCycle (Fk k) p.length).mpr ⟨u, p, hp, rfl⟩
  exact fk_cge_free hk hlen hc

/-! ### 4. Bundled Mathlib Gap Theorem for `F_k` at `Δ = 2k - 2` -/

/-- General disproof & `+ (k - 2)` strong-clique gap for Conjecture 7 / Conjecture 5
    at `Δ = 2k - 2` for all `k ≥ 3`, stated directly using Mathlib's `SimpleGraph.maxDegree`,
    `SimpleGraph.edgeSet`, `SimpleGraph.lineGraph` (`edist ≤ 2`), and `SimpleGraph.Walk.IsCycle`. -/
theorem fk_conj7_gap_mathlib {k : ℕ} (hk : 3 ≤ k) :
    ∃ (G : SimpleGraph (Fin (5 * k - 7))) (_ : DecidableRel G.Adj)
      (C : Finset (Sym2 (Fin (5 * k - 7)))),
      G.maxDegree = 2 * k - 2 ∧
      (¬ ∃ (u : Fin (5 * k - 7)) (p : G.Walk u u), p.IsCycle ∧ 2 * k ≤ p.length) ∧
      (¬ ∃ (u : Fin (5 * k - 7)) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k) ∧
      (∀ e, e ∈ C ↔ e ∈ G.edgeSet) ∧
      IsStrongCliqueMathlib G C (2 * k ^ 2 - 2 * k - 1) ∧
      C.card = 2 * k ^ 2 - 2 * k - 1 ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) + (k - 2) = C.card ∧
      (2 * k ^ 2 - 3 * k + 2) + (k - 3) = C.card ∧
      (2 * k - 1) * ((2 * k - 2) - k + 1) < C.card := by
  refine ⟨Fk k, inferInstance, fkEdges k, fk_maxDegree_eq hk,
    fk_no_cycle_ge_2k_mathlib hk, ?_, fk_mem_edgeSet_iff, ?_, ?_⟩
  · rw [← hasCycle_iff_exists_walk_isCycle]
    exact fk_c2k_free hk
  · exact (isStrongClique_iff_mathlib (Fk k) (fkEdges k) _).mp (fk_strongClique hk)
  · rcases fk_refutes_conj7 hk with ⟨h1, _, h3, h4, h5⟩
    exact ⟨h1, h3, h4, h5⟩

#print axioms finDeg_eq_degree
#print axioms maxDegreeLe_iff_forall_degree_le
#print axioms maxDegreeLe_iff_maxDegree_le
#print axioms fk_maxDegree_eq
#print axioms fk_mem_edgeSet_iff
#print axioms strongAdj_iff_lineGraph_edist_le_two
#print axioms isStrongClique_iff_mathlib
#print axioms hasCycle_iff_exists_walk_isCycle
#print axioms fk_no_cycle_ge_2k_mathlib
#print axioms fk_conj7_gap_mathlib

end STRC6
