import MathProofs.Sheehan.Thomason

/-!
# Port-Cut Path Covers, Loopless Multigraph Completions, and Splicing

This module builds the reusable graph-level bridge between `SimpleGraph V` and `Multigraph`:

1. `SimpleGraph.IsHamiltonCycleEdges` and `SimpleGraph.IsFourRegular`: clean, orientation-free
   edge-set definitions on `SimpleGraph V`, with `card_ge_three_of_isHamiltonCycleEdges`.
2. `PerfMatch n` and `MatchConnected`: perfect matchings on `Fin n` (as fixed-point-free
   involutions) and connected alternating union `MatchConnected μ ν`, plus relabeling by
   `Equiv.Perm (Fin n)`.
3. `Multigraph.IsPathCover`: spanning `m`-path cover of a multigraph with `2m` labeled ports
   `p : Fin (2 * m) → V`, natively supporting coincident ports (degree-0 singleton paths).
   Proves exact port-component characterization (`reachable_ports_iff`), uniqueness of matching
   (`unique_matching`), and forced pairing of coincident ports (`pair_of_coincident`).
4. `Multigraph.completeSide`: loopless multigraph completion adding `m` individually labeled
   artificial edges along a loop-free matching `M : PerfMatch (2 * m)`. Proves the exact
   equivalence between Hamilton cycles using all `m` artificial edges (or any nonempty subset `L`
   of artificial edges) and spanning path covers whose port matching connects with `M|_L`.
5. `splice_pathCovers` and `restrict_isHamiltonCycleEdges`: general bidirectional splicing
   between a global Hamilton cycle crossing a vertex partition `(X, Xᶜ)` in `2r` cut edges and
   compatible spanning `r`-path covers on `X` and `Xᶜ` (coincident ports allowed).
-/

open Finset
open scoped Classical

namespace Sheehan

/-! ### SimpleGraph Hamilton cycles and 4-regularity -/

section SimpleGraphBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Hamilton cycle in a simple graph `G`, represented by its undirected edge set `C`. -/
def IsHamiltonCycleEdges (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ C, e ∈ G.edgeSet) ∧
  (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Connected ∧
  (∀ v : V, (C.filter fun e => v ∈ e).card = 2)

/-- Edge-incidence degree of `v` in a `Finset (Sym2 V)`. -/
def edgeSetDeg (C : Finset (Sym2 V)) (v : V) : ℕ :=
  (C.filter fun e => v ∈ e).card

/-- A simple graph is 4-regular when every vertex has degree 4. -/
def IsFourRegularSimple (G : SimpleGraph V) : Prop :=
  ∀ v : V, G.degree v = 4

/-- The edge multigraph of a `SimpleGraph V` on an edge subset `E₀ ⊆ G.edgeSet`. -/
def simpleSubMultigraph (G : SimpleGraph V) (E₀ : Finset (Sym2 V))
    (hsub : ∀ e ∈ E₀, e ∈ G.edgeSet) : Multigraph V {e : Sym2 V // e ∈ E₀} where
  ends e := e.1
  loopless e := G.not_isDiag_of_mem_edgeSet (hsub e.1 e.2)

omit [Fintype V] in
lemma simpleSubMultigraph_deg (G : SimpleGraph V) (E₀ : Finset (Sym2 V))
    (hsub : ∀ e ∈ E₀, e ∈ G.edgeSet) (S : Finset {e : Sym2 V // e ∈ E₀}) (v : V) :
    (simpleSubMultigraph G E₀ hsub).deg S v =
      edgeSetDeg (S.map ⟨Subtype.val, Subtype.val_injective⟩) v := by
  unfold Multigraph.deg Multigraph.incEdges edgeSetDeg
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heS, hv⟩
    exact mem_filter.mpr ⟨mem_map.mpr ⟨e, heS, rfl⟩, hv⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e₀ he₀
    rcases mem_filter.mp he₀ with ⟨hm, hv⟩
    rcases mem_map.mp hm with ⟨e, heS, rfl⟩
    exact ⟨e, mem_filter.mpr ⟨heS, hv⟩, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma simpleSubMultigraph_toSimpleGraph (G : SimpleGraph V) (E₀ : Finset (Sym2 V))
    (hsub : ∀ e ∈ E₀, e ∈ G.edgeSet) (S : Finset {e : Sym2 V // e ∈ E₀}) :
    (simpleSubMultigraph G E₀ hsub).toSimpleGraph S =
      SimpleGraph.fromEdgeSet ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (Sym2 V)) : Set (Sym2 V)) := by
  ext u v
  simp only [Multigraph.toSimpleGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e, heS, hend⟩
    change e.1 = s(u, v) at hend
    refine ⟨⟨e, heS, hend⟩, ?_⟩
    intro huv; subst huv
    exact G.not_isDiag_of_mem_edgeSet (hsub e.1 e.2) (hend ▸ Sym2.mk_isDiag_iff.mpr rfl)
  · rintro ⟨⟨e, heS, hend⟩, _⟩
    exact ⟨e, heS, hend⟩

omit [Fintype V] in
lemma isHamiltonCycleEdges_iff_multigraph (G : SimpleGraph V) (E₀ : Finset (Sym2 V))
    (hsub : ∀ e ∈ E₀, e ∈ G.edgeSet) (S : Finset {e : Sym2 V // e ∈ E₀}) :
    IsHamiltonCycleEdges G (S.map ⟨Subtype.val, Subtype.val_injective⟩) ↔
      (simpleSubMultigraph G E₀ hsub).IsHamiltonCycle S := by
  unfold IsHamiltonCycleEdges Multigraph.IsHamiltonCycle
  rw [simpleSubMultigraph_toSimpleGraph]
  have hmem : ∀ e ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, e ∈ G.edgeSet := by
    intro e he
    rcases mem_map.mp he with ⟨x, _, rfl⟩
    exact hsub x.1 x.2
  constructor
  · rintro ⟨_, hconn, hdeg⟩
    refine ⟨hconn, fun v => ?_⟩
    rw [simpleSubMultigraph_deg]; exact hdeg v
  · rintro ⟨hconn, hdeg⟩
    refine ⟨hmem, hconn, fun v => ?_⟩
    have := hdeg v
    rw [simpleSubMultigraph_deg] at this
    exact this

/-- Every simple graph admitting a Hamilton cycle has at least 3 vertices. -/
theorem card_ge_three_of_isHamiltonCycleEdges (G : SimpleGraph V) {C : Finset (Sym2 V)}
    (hC : IsHamiltonCycleEdges G C) : 3 ≤ Fintype.card V := by
  obtain ⟨v⟩ := hC.2.1.nonempty
  have hdeg2 : (C.filter fun e => v ∈ e).card = 2 := hC.2.2 v
  obtain ⟨e₁, e₂, h12, hpair⟩ := Finset.card_eq_two.mp hdeg2
  have he₁ : e₁ ∈ C.filter fun e => v ∈ e := by rw [hpair]; simp
  have he₂ : e₂ ∈ C.filter fun e => v ∈ e := by rw [hpair]; simp
  rcases mem_filter.mp he₁ with ⟨he₁C, hv₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂C, hv₂⟩
  have hnd₁ : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet (hC.1 e₁ he₁C)
  have hnd₂ : ¬ e₂.IsDiag := G.not_isDiag_of_mem_edgeSet (hC.1 e₂ he₂C)
  let M : Multigraph V {e : Sym2 V // e ∈ C} := simpleSubMultigraph G C hC.1
  let u₁ := M.other ⟨e₁, he₁C⟩ v hv₁
  let u₂ := M.other ⟨e₂, he₂C⟩ v hv₂
  have hu₁v : u₁ ≠ v := M.other_ne ⟨e₁, he₁C⟩ v hv₁
  have hu₂v : u₂ ≠ v := M.other_ne ⟨e₂, he₂C⟩ v hv₂
  have hu₁₂ : u₁ ≠ u₂ := by
    intro hEq
    have h1 : e₁ = s(v, u₁) := M.ends_eq_mk_other ⟨e₁, he₁C⟩ v hv₁
    have h2 : e₂ = s(v, u₂) := M.ends_eq_mk_other ⟨e₂, he₂C⟩ v hv₂
    exact h12 (h1.trans (hEq ▸ h2.symm))
  have hsub : ({v, u₁, u₂} : Finset V) ⊆ univ := subset_univ _
  have hle := card_le_card hsub
  rw [card_univ] at hle
  have hc3 : ({v, u₁, u₂} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hu₁v.symm, hu₂v.symm]), card_pair hu₁₂]
  omega

/-- Edge-incidence count in `G.edgeFinset` equals `G.degree v`. -/
lemma edgeSetDeg_edgeFinset (G : SimpleGraph V) (v : V) :
    edgeSetDeg G.edgeFinset v = G.degree v := by
  unfold edgeSetDeg SimpleGraph.degree
  refine Finset.card_bij
    (fun e he =>
      let hmem := (mem_filter.mp he)
      let heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp hmem.1
      (Multigraph.ofSimpleGraph G).other ⟨e, heG⟩ v hmem.2)
    ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heE, hv⟩
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heE
    have hend : e = s(v, (Multigraph.ofSimpleGraph G).other ⟨e, heG⟩ v hv) :=
      (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨e, heG⟩ v hv
    rw [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.mem_edgeSet, ← hend]
    exact heG
  · intro e₁ he₁ e₂ he₂ hEq
    rcases mem_filter.mp he₁ with ⟨heE₁, hv₁⟩
    rcases mem_filter.mp he₂ with ⟨heE₂, hv₂⟩
    have h1 := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨e₁, SimpleGraph.mem_edgeFinset.mp heE₁⟩ v hv₁
    have h2 := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨e₂, SimpleGraph.mem_edgeFinset.mp heE₂⟩ v hv₂
    change e₁ = s(v, _) at h1
    change e₂ = s(v, _) at h2
    rw [h1, h2, hEq]
  · intro u hu
    have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hmem : s(v, u) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    refine ⟨s(v, u), mem_filter.mpr ⟨hmem, by simp⟩, ?_⟩
    exact (Multigraph.ofSimpleGraph G).other_eq_of_ends_eq
      (e := ⟨s(v, u), by rw [SimpleGraph.mem_edgeSet]; exact hadj⟩) rfl (Sym2.mem_mk_left v u)

end SimpleGraphBasics

/-! ### Perfect matchings on `Fin n` and alternating connectivity -/

/-- A perfect matching on `Fin n`, represented as a fixed-point-free involution. -/
@[ext]
structure PerfMatch (n : ℕ) where
  mate : Fin n → Fin n
  invol : ∀ i, mate (mate i) = i
  ne_self : ∀ i, mate i ≠ i

namespace PerfMatch

instance (n : ℕ) : DecidableEq (PerfMatch n) := fun a b =>
  decidable_of_iff (a.mate = b.mate) ⟨fun h => PerfMatch.ext h, fun h => congrArg PerfMatch.mate h⟩

noncomputable instance (n : ℕ) : Fintype (PerfMatch n) :=
  Fintype.ofInjective (fun μ : PerfMatch n => μ.mate) (fun _ _ h => PerfMatch.ext h)

/-- The set of undirected pairs `{s(i, μ.mate i) | i : Fin n}` of a perfect matching. -/
def pairs {n : ℕ} (μ : PerfMatch n) : Finset (Sym2 (Fin n)) :=
  univ.image fun i => s(i, μ.mate i)

lemma mem_pairs_iff {n : ℕ} (μ : PerfMatch n) (i j : Fin n) :
    s(i, j) ∈ μ.pairs ↔ μ.mate i = j := by
  simp only [pairs, mem_image, mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨h1, h2⟩⟩
    · rfl
    · rw [← h2, μ.invol k, h1]
  · rintro rfl; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

lemma card_pairs {m : ℕ} (μ : PerfMatch (2 * m)) : μ.pairs.card = m := by
  have h2 : 2 * μ.pairs.card = 2 * m := by
    have hsum : ∑ e ∈ μ.pairs, (univ.filter fun i : Fin (2 * m) => s(i, μ.mate i) = e).card =
        Fintype.card (Fin (2 * m)) := by
      rw [← card_biUnion]
      · congr 1
        ext i
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
        exact ⟨s(i, μ.mate i), mem_image_of_mem _ (mem_univ i), rfl⟩
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hfib : ∀ e ∈ μ.pairs, (univ.filter fun i : Fin (2 * m) => s(i, μ.mate i) = e).card = 2 := by
      intro e he
      rcases mem_image.mp he with ⟨a, _, rfl⟩
      have hset : (univ.filter fun i : Fin (2 * m) => s(i, μ.mate i) = s(a, μ.mate a)) = {a, μ.mate a} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, μ.invol a⟩
      rw [hset, card_pair (μ.ne_self a).symm]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm, Fintype.card_fin] at hsum
    exact hsum
  omega

/-- Conjugate a perfect matching by a permutation `σ : Equiv.Perm (Fin n)`. -/
def permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : PerfMatch n) : PerfMatch n where
  mate i := σ (μ.mate (σ.symm i))
  invol i := by simp [μ.invol]
  ne_self i h := μ.ne_self (σ.symm i) (by simpa using congrArg σ.symm h)

lemma permute_invol_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : PerfMatch n) :
    (μ.permute σ).permute σ.symm = μ := by
  apply PerfMatch.ext; funext i; simp [permute]

/-- The simple graph on `Fin n` formed by the union of two perfect matchings `μ` and `ν`. -/
def unionGraph {n : ℕ} (μ ν : PerfMatch n) : SimpleGraph (Fin n) where
  Adj i j := μ.mate i = j ∨ ν.mate i = j
  symm := ⟨fun i j h => by
    rcases h with rfl | rfl
    · exact Or.inl (μ.invol i)
    · exact Or.inr (ν.invol i)⟩
  loopless := ⟨fun i h => by
    rcases h with h | h
    · exact μ.ne_self i h
    · exact ν.ne_self i h⟩

/-- Two perfect matchings on `Fin n` are compatible (`MatchConnected`) when their union is a
single connected alternating cycle on `Fin n`. -/
abbrev MatchConnected {n : ℕ} (μ ν : PerfMatch n) : Prop :=
  (unionGraph μ ν).Connected

lemma matchConnected_symm {n : ℕ} {μ ν : PerfMatch n} (h : MatchConnected μ ν) :
    MatchConnected ν μ := by
  have heq : unionGraph ν μ = unionGraph μ ν := by
    ext i j; simp [unionGraph, or_comm]
  rw [MatchConnected, heq]
  exact h

lemma matchConnected_permute_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ ν : PerfMatch n) :
    MatchConnected (μ.permute σ) (ν.permute σ) ↔ MatchConnected μ ν := by
  have hiso : unionGraph μ ν ≃g unionGraph (μ.permute σ) (ν.permute σ) :=
    { toEquiv := σ
      map_rel_iff' := by
        intro i j
        change (σ (μ.mate (σ.symm (σ i))) = σ j ∨ σ (ν.mate (σ.symm (σ i))) = σ j) ↔
          (μ.mate i = j ∨ ν.mate i = j)
        simp }
  exact ⟨fun h => hiso.symm.connected_iff.mp h, fun h => hiso.connected_iff.mp h⟩

lemma matchConnected_fin2 (μ ν : PerfMatch 2) : MatchConnected μ ν := by
  refine ⟨fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; exact .refl _
  · have hmate : μ.mate i = j := by
      have hne := μ.ne_self i
      omega
    exact SimpleGraph.Adj.reachable (Or.inl hmate)

/-- On 4 labels, two perfect matchings form a single 4-cycle iff they are distinct. -/
theorem matchConnected_fin4_iff (μ ν : PerfMatch 4) :
    MatchConnected μ ν ↔ μ ≠ ν := by
  constructor
  · intro hconn hEq
    subst hEq
    have hcomp : ∀ i j : Fin 4, (unionGraph μ μ).Reachable i j → j = i ∨ j = μ.mate i := by
      intro i j ⟨w⟩
      induction w with
      | nil => exact Or.inl rfl
      | @cons a b c hab _ ih =>
        have hba : b = μ.mate a := by
          rcases hab with h | h <;> exact h.symm
        rcases ih with rfl | rfl
        · exact Or.inr hba
        · exact Or.inl (by rw [hba, μ.invol])
    have hall : (univ : Finset (Fin 4)) ⊆ {0, μ.mate 0} := by
      intro j _
      rcases hcomp 0 j (hconn 0 j) with rfl | rfl <;> simp
    have hle := card_le_card hall
    have hcard4 : (univ : Finset (Fin 4)).card = 4 := by simp
    have hcard2 : ({0, μ.mate 0} : Finset (Fin 4)).card ≤ 2 := card_le_two
    omega
  · intro hne
    have hex : ∃ a : Fin 4, μ.mate a ≠ ν.mate a := by
      by_contra hall
      push Not at hall
      exact hne (PerfMatch.ext (funext hall))
    obtain ⟨a, ha⟩ := hex
    let b := μ.mate a
    let c := ν.mate a
    have hab : b ≠ a := μ.ne_self a
    have hac : c ≠ a := ν.ne_self a
    have hbc : b ≠ c := ha
    -- The fourth vertex `d = ν.mate b` must differ from `a, b, c`.
    let d := ν.mate b
    have hdb : d ≠ b := ν.ne_self b
    have hda : d ≠ a := by
      intro h
      have := congrArg ν.mate h
      rw [ν.invol b] at this
      exact hbc this
    have hdc : d ≠ c := by
      intro h
      have := congrArg ν.mate h
      rw [ν.invol b, ν.invol a] at this
      exact hab this
    have hall4 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      have hsub : ({a, b, c, d} : Finset (Fin 4)) = univ := by
        apply Finset.eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [hab.symm, hac.symm, hda.symm]),
          card_insert_of_notMem (by simp [hbc, hdb.symm]),
          card_pair hdc.symm]
      have hx : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [hsub]; exact mem_univ x
      simpa using hx
    have hreach_a : ∀ x : Fin 4, (unionGraph μ ν).Reachable a x := by
      intro x
      have hab_r : (unionGraph μ ν).Reachable a b := SimpleGraph.Adj.reachable (Or.inl rfl)
      have hac_r : (unionGraph μ ν).Reachable a c := SimpleGraph.Adj.reachable (Or.inr rfl)
      have hbd_r : (unionGraph μ ν).Reachable b d := SimpleGraph.Adj.reachable (Or.inr rfl)
      rcases hall4 x with rfl | rfl | rfl | rfl
      · exact .refl _
      · exact hab_r
      · exact hac_r
      · exact hab_r.trans hbd_r
    exact ⟨fun x y => (hreach_a x).symm.trans (hreach_a y)⟩

/-- On 6 labels, two perfect matchings form a single 6-cycle iff they share no pair. -/
theorem matchConnected_fin6_iff (μ ν : PerfMatch 6) :
    MatchConnected μ ν ↔ ∀ i : Fin 6, μ.mate i ≠ ν.mate i := by
  constructor
  · intro hconn i hEq
    have hcomp : ∀ x : Fin 6, (unionGraph μ ν).Reachable i x → x = i ∨ x = μ.mate i := by
      intro x ⟨w⟩
      have hstep : ∀ a b : Fin 6, (unionGraph μ ν).Adj a b →
          (a = i ∨ a = μ.mate i) → (b = i ∨ b = μ.mate i) := by
        intro a b hab ha
        rcases ha with rfl | rfl
        · rcases hab with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inr hEq.symm
        · rcases hab with rfl | rfl
          · exact Or.inl (μ.invol i)
          · rw [hEq, ν.invol i]; exact Or.inl rfl
      have hwalk : ∀ {a b : Fin 6} (q : (unionGraph μ ν).Walk a b),
          (a = i ∨ a = μ.mate i) → (b = i ∨ b = μ.mate i) := by
        intro a b q
        induction q with
        | nil => exact id
        | cons hab _ ih => intro ha; exact ih (hstep _ _ hab ha)
      exact hwalk w (Or.inl rfl)
    have hall : (univ : Finset (Fin 6)) ⊆ {i, μ.mate i} := by
      intro j _
      rcases hcomp j (hconn i j) with rfl | rfl <;> simp
    have hle := card_le_card hall
    have hcard6 : (univ : Finset (Fin 6)).card = 6 := by simp
    have hcard2 : ({i, μ.mate i} : Finset (Fin 6)).card ≤ 2 := card_le_two
    omega
  · intro hdisj
    -- Start at `0`: `a₀ = 0`, `a₁ = μ 0`, `a₂ = ν a₁`, `a₃ = μ a₂`, `a₄ = ν a₃`, `a₅ = μ a₄`.
    -- No two consecutive elements are equal, and no 2-cycle or 4-cycle can close early because
    -- the remaining 2 elements would then force a shared pair!
    let a₀ : Fin 6 := 0
    let a₁ := μ.mate a₀
    let a₂ := ν.mate a₁
    let a₃ := μ.mate a₂
    let a₄ := ν.mate a₃
    let a₅ := μ.mate a₄
    have h01 : a₁ ≠ a₀ := μ.ne_self a₀
    have h12 : a₂ ≠ a₁ := ν.ne_self a₁
    have h02 : a₂ ≠ a₀ := by
      intro h
      have h1 : ν.mate a₀ = a₁ := by rw [← h]; exact ν.invol a₁
      exact hdisj a₀ h1.symm
    have h23 : a₃ ≠ a₂ := μ.ne_self a₂
    have h13 : a₃ ≠ a₁ := by
      intro h
      have := congrArg μ.mate h
      rw [μ.invol a₂, μ.invol a₀] at this
      exact h02 this
    have h03 : a₃ ≠ a₀ := by
      intro h
      have := congrArg μ.mate h
      rw [μ.invol a₂] at this
      exact h12 this
    -- Check if `ν a₃ = a₀` (which would form a 4-cycle `{a₀, a₁, a₂, a₃}`, forcing the remaining
    -- two vertices to form a shared pair of `μ` and `ν`, contradicting `hdisj`).
    have h04 : a₄ ≠ a₀ := by
      intro h40
      let S4 : Finset (Fin 6) := {a₀, a₁, a₂, a₃}
      have hcardS4 : S4.card = 4 := by
        rw [card_insert_of_notMem (by simp [h01.symm, h02.symm, h03.symm]),
            card_insert_of_notMem (by simp [h12.symm, h13.symm]),
            card_pair h23.symm]
      have hcardC : S4ᶜ.card = 2 := by
        rw [card_compl, Fintype.card_fin, hcardS4]
      obtain ⟨x, y, hxy, hpairC⟩ := Finset.card_eq_two.mp hcardC
      have hx_not : x ∉ S4 := by
        have : x ∈ S4ᶜ := by rw [hpairC]; simp
        exact mem_compl.mp this
      have hμ_closed : ∀ z ∈ S4, μ.mate z ∈ S4 := by
        intro z hz
        simp only [S4, mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (μ.invol a₀)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (μ.invol a₂)))
      have hν_closed : ∀ z ∈ S4, ν.mate z ∈ S4 := by
        intro z hz
        simp only [S4, mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by rw [← h40, ν.invol a₃])))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl (ν.invol a₁))
        · exact Or.inl h40
      have hμx_not : μ.mate x ∉ S4 := fun hm => hx_not (μ.invol x ▸ hμ_closed _ hm)
      have hνx_not : ν.mate x ∉ S4 := fun hm => hx_not (ν.invol x ▸ hν_closed _ hm)
      have hμx_eq : μ.mate x = y := by
        have hm : μ.mate x ∈ S4ᶜ := mem_compl.mpr hμx_not
        rw [hpairC, mem_insert, mem_singleton] at hm
        exact hm.resolve_left (μ.ne_self x)
      have hνx_eq : ν.mate x = y := by
        have hm : ν.mate x ∈ S4ᶜ := mem_compl.mpr hνx_not
        rw [hpairC, mem_insert, mem_singleton] at hm
        exact hm.resolve_left (ν.ne_self x)
      exact hdisj x (hμx_eq.trans hνx_eq.symm)
    have h34 : a₄ ≠ a₃ := ν.ne_self a₃
    have h24 : a₄ ≠ a₂ := by
      intro h
      have := congrArg ν.mate h
      rw [ν.invol a₃, ν.invol a₁] at this
      exact h13 this
    have h14 : a₄ ≠ a₁ := by
      intro h
      have := congrArg ν.mate h
      rw [ν.invol a₃] at this
      exact h23 this
    have h45 : a₅ ≠ a₄ := μ.ne_self a₄
    have h35 : a₅ ≠ a₃ := by
      intro h
      have := congrArg μ.mate h
      rw [μ.invol a₄, μ.invol a₂] at this
      exact h24 this
    have h25 : a₅ ≠ a₂ := by
      intro h
      have := congrArg μ.mate h
      rw [μ.invol a₄] at this
      exact h34 this
    have h15 : a₅ ≠ a₁ := by
      intro h
      have := congrArg μ.mate h
      rw [μ.invol a₄, μ.invol a₀] at this
      exact h04 this
    have h05 : a₅ ≠ a₀ := by
      intro h
      have := congrArg μ.mate h
      rw [μ.invol a₄] at this
      exact h14 this
    have hall6 : ∀ x : Fin 6, x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ := by
      intro x
      have hsub : ({a₀, a₁, a₂, a₃, a₄, a₅} : Finset (Fin 6)) = univ := by
        apply Finset.eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [h01.symm, h02.symm, h03.symm, h04.symm, h05.symm]),
          card_insert_of_notMem (by simp [h12.symm, h13.symm, h14.symm, h15.symm]),
          card_insert_of_notMem (by simp [h23.symm, h24.symm, h25.symm]),
          card_insert_of_notMem (by simp [h34.symm, h35.symm]),
          card_pair h45.symm]
      have hx : x ∈ ({a₀, a₁, a₂, a₃, a₄, a₅} : Finset (Fin 6)) := by rw [hsub]; exact mem_univ x
      simpa using hx
    have h01_r : (unionGraph μ ν).Reachable a₀ a₁ := SimpleGraph.Adj.reachable (Or.inl rfl)
    have h12_r : (unionGraph μ ν).Reachable a₁ a₂ := SimpleGraph.Adj.reachable (Or.inr rfl)
    have h23_r : (unionGraph μ ν).Reachable a₂ a₃ := SimpleGraph.Adj.reachable (Or.inl rfl)
    have h34_r : (unionGraph μ ν).Reachable a₃ a₄ := SimpleGraph.Adj.reachable (Or.inr rfl)
    have h45_r : (unionGraph μ ν).Reachable a₄ a₅ := SimpleGraph.Adj.reachable (Or.inl rfl)
    have hreach0 : ∀ x : Fin 6, (unionGraph μ ν).Reachable a₀ x := by
      intro x
      rcases hall6 x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .refl _
      · exact h01_r
      · exact h01_r.trans h12_r
      · exact h01_r.trans (h12_r.trans h23_r)
      · exact h01_r.trans (h12_r.trans (h23_r.trans h34_r))
      · exact h01_r.trans (h12_r.trans (h23_r.trans (h34_r.trans h45_r)))
    exact ⟨fun x y => (hreach0 x).symm.trans (hreach0 y)⟩

/-- Canonical 6-port matching `01|23|45`. -/
def canFin6A : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

/-- Canonical 6-port matching `02|14|35`. -/
def canFin6B : Fin 6 → Fin 6
  | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3

/-- Any two connected perfect matchings on `Fin 6` can be mapped by a permutation `σ` to the
canonical pair `(01|23|45, 02|14|35)`. -/
theorem exists_perm_canonical_fin6 {μ ν : PerfMatch 6} (hconn : MatchConnected μ ν) :
    ∃ σ : Equiv.Perm (Fin 6),
      (μ.permute σ).mate = canFin6A ∧
      (ν.permute σ).mate = canFin6B := by
  have hdisj := (matchConnected_fin6_iff μ ν).mp hconn
  let a₀ : Fin 6 := 0
  let a₁ := μ.mate a₀
  let a₂ := ν.mate a₁
  let a₃ := μ.mate a₂
  let a₄ := ν.mate a₃
  let a₅ := μ.mate a₄
  have h01 : a₁ ≠ a₀ := μ.ne_self a₀
  have h12 : a₂ ≠ a₁ := ν.ne_self a₁
  have h02 : a₂ ≠ a₀ := fun h => hdisj a₀ (by
    have : ν.mate a₀ = a₁ := by rw [← h]; exact ν.invol a₁
    exact this.symm)
  have h23 : a₃ ≠ a₂ := μ.ne_self a₂
  have h13 : a₃ ≠ a₁ := fun h => h02 (by have := congrArg μ.mate h; rwa [μ.invol a₂, μ.invol a₀] at this)
  have h03 : a₃ ≠ a₀ := fun h => h12 (by have := congrArg μ.mate h; rwa [μ.invol a₂] at this)
  have h04 : a₄ ≠ a₀ := by
    intro h40
    have hcomp : ∀ x : Fin 6, (unionGraph μ ν).Reachable a₀ x → x ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin 6)) := by
      intro x ⟨w⟩
      have hstep : ∀ u v : Fin 6, (unionGraph μ ν).Adj u v →
          u ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin 6)) → v ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin 6)) := by
        intro u v huv hu
        simp only [mem_insert, mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> rcases huv with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (by rw [← h40, ν.invol a₃])))
        · exact Or.inl (μ.invol a₀)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl (ν.invol a₁))
        · exact Or.inr (Or.inr (Or.inl (μ.invol a₂)))
        · exact Or.inl h40
      have hwalk : ∀ {u v : Fin 6} (q : (unionGraph μ ν).Walk u v),
          u ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin 6)) → v ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin 6)) := by
        intro u v q
        induction q with
        | nil => exact id
        | cons huv _ ih => intro hu; exact ih (hstep _ _ huv hu)
      exact hwalk w (by simp)
    have hall : (univ : Finset (Fin 6)) ⊆ {a₀, a₁, a₂, a₃} := fun x _ => hcomp x (hconn a₀ x)
    have hle := card_le_card hall
    have h6 : (univ : Finset (Fin 6)).card = 6 := by simp
    have h4 : ({a₀, a₁, a₂, a₃} : Finset (Fin 6)).card ≤ 4 := by
      refine le_trans (card_insert_le _ _) ?_
      refine Nat.add_le_add_right (le_trans (card_insert_le _ _) ?_) 1
      refine Nat.add_le_add_right card_le_two 1
    omega
  have h34 : a₄ ≠ a₃ := ν.ne_self a₃
  have h24 : a₄ ≠ a₂ := fun h => h13 (by have := congrArg ν.mate h; rwa [ν.invol a₃, ν.invol a₁] at this)
  have h14 : a₄ ≠ a₁ := fun h => h23 (by have := congrArg ν.mate h; rwa [ν.invol a₃] at this)
  have h45 : a₅ ≠ a₄ := μ.ne_self a₄
  have h35 : a₅ ≠ a₃ := fun h => h24 (by have := congrArg μ.mate h; rwa [μ.invol a₄, μ.invol a₂] at this)
  have h25 : a₅ ≠ a₂ := fun h => h34 (by have := congrArg μ.mate h; rwa [μ.invol a₄] at this)
  have h15 : a₅ ≠ a₁ := fun h => h04 (by have := congrArg μ.mate h; rwa [μ.invol a₄, μ.invol a₀] at this)
  have h05 : a₅ ≠ a₀ := fun h => h14 (by have := congrArg μ.mate h; rwa [μ.invol a₄] at this)
  have h50 : ν.mate a₅ = a₀ := by
    have hsub : ({a₀, a₁, a₂, a₃, a₄, a₅} : Finset (Fin 6)) = univ := by
      apply Finset.eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [h01.symm, h02.symm, h03.symm, h04.symm, h05.symm]),
        card_insert_of_notMem (by simp [h12.symm, h13.symm, h14.symm, h15.symm]),
        card_insert_of_notMem (by simp [h23.symm, h24.symm, h25.symm]),
        card_insert_of_notMem (by simp [h34.symm, h35.symm]),
        card_pair h45.symm]
    have hm : ν.mate a₅ ∈ ({a₀, a₁, a₂, a₃, a₄, a₅} : Finset (Fin 6)) := by rw [hsub]; exact mem_univ _
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · exact h
    · exfalso; have := congrArg ν.mate h; rw [ν.invol a₅] at this; exact h25 this
    · exfalso; have := congrArg ν.mate h; rw [ν.invol a₅, ν.invol a₁] at this; exact h15 this
    · exfalso; have := congrArg ν.mate h; rw [ν.invol a₅] at this; exact h45 this
    · exfalso; have := congrArg ν.mate h; rw [ν.invol a₅, ν.invol a₃] at this; exact h35 this
    · exact absurd h (ν.ne_self a₅)
  let τ : Fin 6 → Fin 6
    | 0 => a₀ | 1 => a₁ | 2 => a₅ | 3 => a₄ | 4 => a₂ | 5 => a₃
  have hfin6 : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := fun ⟨k, hk⟩ => by
    by_cases h0 : k = 0; · exact Or.inl (Fin.ext h0)
    by_cases h1 : k = 1; · exact Or.inr (Or.inl (Fin.ext h1))
    by_cases h2 : k = 2; · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    by_cases h3 : k = 3; · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h3))))
    by_cases h4 : k = 4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4)))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (show k = 5 by omega))))))
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [τ] at hij
    all_goals (
      first
      | rfl
      | exact absurd hij h01 | exact absurd hij h01.symm
      | exact absurd hij h02 | exact absurd hij h02.symm
      | exact absurd hij h03 | exact absurd hij h03.symm
      | exact absurd hij h04 | exact absurd hij h04.symm
      | exact absurd hij h05 | exact absurd hij h05.symm
      | exact absurd hij h12 | exact absurd hij h12.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h14 | exact absurd hij h14.symm
      | exact absurd hij h15 | exact absurd hij h15.symm
      | exact absurd hij h23 | exact absurd hij h23.symm
      | exact absurd hij h24 | exact absurd hij h24.symm
      | exact absurd hij h25 | exact absurd hij h25.symm
      | exact absurd hij h34 | exact absurd hij h34.symm
      | exact absurd hij h35 | exact absurd hij h35.symm
      | exact absurd hij h45 | exact absurd hij h45.symm)
  let eτ : Equiv.Perm (Fin 6) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨eτ.symm, ?_, ?_⟩
  · funext i
    change eτ.symm (μ.mate (eτ i)) = canFin6A i
    apply eτ.injective
    simp only [Equiv.apply_symm_apply]
    change μ.mate (τ i) = τ (canFin6A i)
    rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [τ, canFin6A, a₁, a₂, a₃, a₄, a₅] <;> simp [μ.invol]
  · funext i
    change eτ.symm (ν.mate (eτ i)) = canFin6B i
    apply eτ.injective
    simp only [Equiv.apply_symm_apply]
    change ν.mate (τ i) = τ (canFin6B i)
    rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [τ, canFin6B]; rw [← h50, ν.invol]
    · dsimp only [τ, canFin6B, a₂]
    · dsimp only [τ, canFin6B]; exact h50
    · dsimp only [τ, canFin6B, a₄]; exact ν.invol _
    · dsimp only [τ, canFin6B, a₂]; exact ν.invol _
    · dsimp only [τ, canFin6B, a₄]

end PerfMatch

/-! ### Spanning `m`-path covers with coincident ports allowed -/

namespace Multigraph

section PathCover

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Multiplicity of port slots hitting vertex `v`. -/
def portMult {n : ℕ} (p : Fin n → V) (v : V) : ℕ :=
  (univ.filter fun i : Fin n => p i = v).card

/-- `S` is a spanning `m`-path cover of `G` with `2m` port slots `p : Fin (2 * m) → V` paired by
perfect matching `μ : PerfMatch (2 * m)`. Coincident ports (`p i = p j` for `i ≠ j`) are
natively represented as degree-0 singleton paths. -/
def IsPathCover {m : ℕ} (G : Multigraph V E) (p : Fin (2 * m) → V)
    (μ : PerfMatch (2 * m)) (S : Finset E) : Prop :=
  (∀ v : V, G.deg S v + portMult p v = 2) ∧
  (∀ i : Fin (2 * m), (G.toSimpleGraph S).Reachable (p i) (p (μ.mate i))) ∧
  (∀ v : V, ∃ i : Fin (2 * m), (G.toSimpleGraph S).Reachable v (p i))

/-- Fundamental component bound: in any subgraph `S` with `∀ v, deg S v ≤ 2`, every connected
component `A` has `∑ v ∈ A, (2 - deg S v) ≤ 2`, with equality iff `A` is a tree. -/
lemma sum_two_sub_deg_component_le_two (G : Multigraph V E) (S : Finset E)
    (hdeg2 : ∀ v : V, G.deg S v ≤ 2) (v₀ : V) :
    let A : Finset V := univ.filter fun v => (G.toSimpleGraph S).Reachable v₀ v
    ∑ v ∈ A, (2 - G.deg S v) ≤ 2 := by
  intro A
  let S_A : Finset E := S.filter fun e => ∀ x ∈ G.ends e, x ∈ A
  have hclosed : ∀ e ∈ S, ∀ u ∈ A, ∀ v, G.ends e = s(u, v) → v ∈ A := by
    intro e he u hu v hend
    simp only [A, mem_filter, mem_univ, true_and] at hu ⊢
    exact hu.trans (SimpleGraph.Adj.reachable ⟨e, he, hend⟩)
  have hdegA : ∑ v ∈ A, G.deg S v = 2 * S_A.card := by
    have hcut : (S.filter fun e => (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e).card = 1) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he hcard
      rcases G.exists_ends_pair e with ⟨u, v, huv, hend⟩
      by_cases hu : u ∈ A
      · have hv := hclosed e he u hu v hend
        have hs : (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e) = {u, v} := by
          ext x; simp only [mem_filter, mem_univ, true_and, hend, Sym2.mem_iff, mem_insert,
            mem_singleton]
          exact ⟨fun h => h.2, fun h => by rcases h with rfl | rfl <;> exact ⟨‹_›, by simp⟩⟩
        rw [hs, card_pair huv] at hcard; omega
      · by_cases hv : v ∈ A
        · exact hu (hclosed e he v hv u (by rw [hend, Sym2.eq_swap]))
        · have hs : (univ.filter fun x => x ∈ A ∧ x ∈ G.ends e) = ∅ := by
            ext x; simp only [mem_filter, mem_univ, true_and, hend, Sym2.mem_iff, notMem_empty,
              iff_false]
            rintro ⟨hx, rfl | rfl⟩ <;> contradiction
          rw [hs, card_empty] at hcard; omega
    have h := G.sum_deg_subset S A
    rw [hcut, card_empty, add_zero] at h
    exact h
  -- Restrict `G` to `A` to get `A.card ≤ S_A.card + 1` (since `A` is connected!).
  have hv₀A : v₀ ∈ A := by simp [A]
  let GA : Multigraph {v : V // v ∈ A} {e : E // e ∈ S_A} :=
    { ends := fun e => (G.ends e.1).map fun x => if hx : x ∈ A then ⟨x, hx⟩ else ⟨v₀, hv₀A⟩
      loopless := fun e => by
        rcases G.exists_ends_pair e.1 with ⟨a, b, hab, hend⟩
        have ha : a ∈ A := (mem_filter.mp e.2).2 a (by simp [hend])
        have hb : b ∈ A := (mem_filter.mp e.2).2 b (by simp [hend])
        rw [hend]
        change ¬ (s((if hx : a ∈ A then ⟨a, hx⟩ else ⟨v₀, hv₀A⟩ : {v : V // v ∈ A}),
          (if hx : b ∈ A then ⟨b, hx⟩ else ⟨v₀, hv₀A⟩ : {v : V // v ∈ A}))).IsDiag
        rw [Sym2.mk_isDiag_iff]
        simp [ha, hb, hab] }
  have hconnA : (GA.toSimpleGraph univ).Connected := by
    have : Nonempty {v : V // v ∈ A} := ⟨⟨v₀, hv₀A⟩⟩
    have hreach_v₀ : ∀ x : {v : V // v ∈ A}, (GA.toSimpleGraph univ).Reachable ⟨v₀, hv₀A⟩ x := by
      intro x
      have hr : (G.toSimpleGraph S).Reachable v₀ x.1 := (mem_filter.mp x.2).2
      rcases hr with ⟨w⟩
      have hlift : ∀ {a b : V} (q : (G.toSimpleGraph S).Walk a b) (ha : a ∈ A) (hb : b ∈ A),
          (GA.toSimpleGraph univ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact .refl _
        | @cons u v z huv _ ih =>
          intro hu hz
          obtain ⟨e, heS, heend⟩ := (G.adj_toSimpleGraph_iff S u v).mp huv
          have hv : v ∈ A := hclosed e heS u hu v heend
          have heSA : e ∈ S_A := mem_filter.mpr ⟨heS, fun y hy => by
            rw [heend, Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption⟩
          have hadj : (GA.toSimpleGraph univ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
            refine ⟨⟨e, heSA⟩, mem_univ _, ?_⟩
            change (G.ends e).map _ = _
            rw [heend]
            change s((if hx : u ∈ A then ⟨u, hx⟩ else ⟨v₀, hv₀A⟩ : {v : V // v ∈ A}),
              (if hx : v ∈ A then ⟨v, hx⟩ else ⟨v₀, hv₀A⟩ : {v : V // v ∈ A})) =
              s((⟨u, hu⟩ : {v : V // v ∈ A}), (⟨v, hv⟩ : {v : V // v ∈ A}))
            simp [hu, hv]
          exact hadj.reachable.trans (ih hv hz)
      exact hlift w hv₀A x.2
    exact ⟨fun x y => (hreach_v₀ x).symm.trans (hreach_v₀ y)⟩
  have hle_tree : Fintype.card {v : V // v ∈ A} ≤ (univ : Finset {e : E // e ∈ S_A}).card + 1 :=
    GA.card_vert_le_card_add_one_of_connected hconnA
  rw [Fintype.card_coe, card_univ, Fintype.card_coe] at hle_tree
  have hsum_add : (∑ v ∈ A, (2 - G.deg S v)) + ∑ v ∈ A, G.deg S v = 2 * A.card := by
    rw [← sum_add_distrib]
    have h2 : ∀ v ∈ A, (2 - G.deg S v) + G.deg S v = 2 := fun v _ => by have := hdeg2 v; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  omega

omit [Fintype V] in
/-- The sum of `portMult p v` over a vertex subset `A` equals the number of port slots landing in `A`. -/
lemma sum_portMult {n : ℕ} (p : Fin n → V) (A : Finset V) :
    ∑ v ∈ A, portMult p v = (univ.filter fun i : Fin n => p i ∈ A).card := by
  unfold portMult
  have hbij : (univ.filter fun i : Fin n => p i ∈ A).card =
      (A.sigma fun v => univ.filter fun i : Fin n => p i = v).card := by
    refine Finset.card_bij (fun i hi => ⟨p i, i⟩) ?_ ?_ ?_
    · intro i hi
      exact mem_sigma.mpr ⟨(mem_filter.mp hi).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · intro a _ b _ h
      exact congrArg Sigma.snd h
    · intro ⟨v, i⟩ hm
      rcases mem_sigma.mp hm with ⟨hv, hi⟩
      have hp : p i = v := (mem_filter.mp hi).2
      subst hp
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  rw [hbij, card_sigma]

/-- Exact port-component characterization for a spanning `m`-path cover:
two port slots `i, j` are connected in `S` iff `j = i ∨ j = μ.mate i`. -/
theorem IsPathCover.reachable_ports_iff {m : ℕ} {G : Multigraph V E} {p : Fin (2 * m) → V}
    {μ : PerfMatch (2 * m)} {S : Finset E} (hP : G.IsPathCover p μ S) (i j : Fin (2 * m)) :
    (G.toSimpleGraph S).Reachable (p i) (p j) ↔ j = i ∨ j = μ.mate i := by
  constructor
  · intro hr
    let A : Finset V := univ.filter fun v => (G.toSimpleGraph S).Reachable (p i) v
    have hdeg2 : ∀ v : V, G.deg S v ≤ 2 := fun v => by have := hP.1 v; omega
    have hle := G.sum_two_sub_deg_component_le_two S hdeg2 (p i)
    have hsub_eq : ∀ v ∈ A, 2 - G.deg S v = portMult p v := fun v _ => by
      have := hP.1 v; omega
    have hsum_le : (univ.filter fun k : Fin (2 * m) => p k ∈ A).card ≤ 2 := by
      rw [← sum_portMult, ← sum_congr rfl hsub_eq]
      exact hle
    have hsub_pair : ({i, μ.mate i} : Finset (Fin (2 * m))) ⊆
        univ.filter fun k : Fin (2 * m) => p k ∈ A := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rcases hk with rfl | rfl
      · exact .refl _
      · exact hP.2.1 i
    have hcard2 : ({i, μ.mate i} : Finset (Fin (2 * m))).card = 2 :=
      card_pair (μ.ne_self i).symm
    have heq_set : ({i, μ.mate i} : Finset (Fin (2 * m))) =
        univ.filter fun k : Fin (2 * m) => p k ∈ A :=
      Finset.eq_of_subset_of_card_le hsub_pair (by omega)
    have hj : j ∈ univ.filter fun k : Fin (2 * m) => p k ∈ A :=
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
    rw [← heq_set, mem_insert, mem_singleton] at hj
    exact hj
  · rintro (rfl | rfl)
    · exact .refl _
    · exact hP.2.1 i

/-- A spanning `m`-path cover determines its port matching `μ` uniquely. -/
theorem IsPathCover.unique_matching {m : ℕ} {G : Multigraph V E} {p : Fin (2 * m) → V}
    {μ ν : PerfMatch (2 * m)} {S : Finset E}
    (hμ : G.IsPathCover p μ S) (hν : G.IsPathCover p ν S) : μ = ν := by
  apply PerfMatch.ext; funext i
  have hr : (G.toSimpleGraph S).Reachable (p i) (p (ν.mate i)) := hν.2.1 i
  rcases (hμ.reachable_ports_iff i (ν.mate i)).mp hr with h | h
  · exact absurd h (ν.ne_self i)
  · exact h.symm

/-- Any two distinct port slots landing at the same physical vertex must be paired by every
spanning `m`-path cover. -/
theorem IsPathCover.pair_of_coincident {m : ℕ} {G : Multigraph V E} {p : Fin (2 * m) → V}
    {μ : PerfMatch (2 * m)} {S : Finset E} (hP : G.IsPathCover p μ S)
    {i j : Fin (2 * m)} (hij : i ≠ j) (hp : p i = p j) : μ.mate i = j := by
  have hr : (G.toSimpleGraph S).Reachable (p i) (p j) := hp ▸ .refl _
  rcases (hP.reachable_ports_iff i j).mp hr with h | h
  · exact absurd h.symm hij
  · exact h.symm

/-! ### Loopless multigraph completion of a `2m`-port side -/

/-- A matching `M` is loop-free on ports `p` when no matched pair lands on the same vertex. -/
def IsLoopFree {n : ℕ} (p : Fin n → V) (M : PerfMatch n) : Prop :=
  ∀ i : Fin n, p i ≠ p (M.mate i)

/-- Complete a `2m`-port side multigraph `G` by adding `m` individually labeled artificial edges
corresponding to the pairs of a loop-free matching `M : PerfMatch (2 * m)`. -/
def completeSide {m : ℕ} (G : Multigraph V E) (p : Fin (2 * m) → V)
    (M : PerfMatch (2 * m)) (hlf : IsLoopFree p M) :
    Multigraph V (Sum E {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs}) where
  ends
    | Sum.inl e => G.ends e
    | Sum.inr e => e.1.map p
  loopless
    | Sum.inl e => G.loopless e
    | Sum.inr e => by
      dsimp only
      rcases mem_image.mp e.2 with ⟨i, _, hi⟩
      rw [← hi]
      change ¬ (s(p i, p (M.mate i))).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact hlf i

omit [Fintype V] [DecidableEq E] in
/-- Degree of the artificial edges of `M` at vertex `v` equals `portMult p v`. -/
lemma deg_completeSide_artificial {m : ℕ} (G : Multigraph V E) (p : Fin (2 * m) → V)
    (M : PerfMatch (2 * m)) (hlf : IsLoopFree p M) (v : V) :
    (G.completeSide p M hlf).deg
      ((univ : Finset {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩) v =
      portMult p v := by
  unfold deg incEdges portMult
  symm
  refine Finset.card_bij
    (fun i _ => Sum.inr ⟨s(i, M.mate i), mem_image_of_mem _ (mem_univ i)⟩)
    ?_ ?_ ?_
  · intro i hi
    have hp : p i = v := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_map.mpr ⟨⟨s(i, M.mate i), _⟩, mem_univ _, rfl⟩, ?_⟩
    change v ∈ (s(i, M.mate i)).map p
    change v ∈ s(p i, p (M.mate i))
    rw [hp]; simp
  · intro i hi j hj hEq
    have hpi : p i = v := (mem_filter.mp hi).2
    have hpj : p j = v := (mem_filter.mp hj).2
    have hs : s(i, M.mate i) = s(j, M.mate j) := congrArg Subtype.val (Sum.inr.inj hEq)
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exfalso
      have : p i = p (M.mate i) := by rw [hpi, ← hpj, ← h2]
      exact hlf i this
  · intro g hg
    rcases mem_filter.mp hg with ⟨hm, hv⟩
    rcases mem_map.mp hm with ⟨⟨e, heM⟩, _, rfl⟩
    rcases mem_image.mp heM with ⟨i, _, hi⟩
    change v ∈ e.map p at hv
    rw [← hi] at hv
    change v ∈ s(p i, p (M.mate i)) at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with h1 | h2
    · refine ⟨i, mem_filter.mpr ⟨mem_univ _, h1.symm⟩, ?_⟩
      exact congrArg Sum.inr (Subtype.ext hi)
    · refine ⟨M.mate i, mem_filter.mpr ⟨mem_univ _, h2.symm⟩, ?_⟩
      apply congrArg Sum.inr
      apply Subtype.ext
      change s(M.mate i, M.mate (M.mate i)) = e
      rw [M.invol i, Sym2.eq_swap, hi]

omit [Fintype V] [DecidableEq E] in
lemma deg_completeSide_internal {m : ℕ} (G : Multigraph V E) (p : Fin (2 * m) → V)
    (M : PerfMatch (2 * m)) (hlf : IsLoopFree p M) (S : Finset E) (v : V) :
    (G.completeSide p M hlf).deg (S.map ⟨Sum.inl, Sum.inl_injective⟩) v = G.deg S v := by
  unfold deg incEdges
  refine Finset.card_bij
    (fun g hg => match g with | Sum.inl e => e | Sum.inr _ => Classical.choice ⟨(mem_map.mp (mem_filter.mp hg).1).choose⟩)
    ?_ ?_ ?_
  · intro g hg
    rcases mem_filter.mp hg with ⟨hm, hv⟩
    rcases mem_map.mp hm with ⟨e, heS, rfl⟩
    exact mem_filter.mpr ⟨heS, hv⟩
  · intro g₁ hg₁ g₂ hg₂ h
    rcases mem_map.mp (mem_filter.mp hg₁).1 with ⟨e₁, _, rfl⟩
    rcases mem_map.mp (mem_filter.mp hg₂).1 with ⟨e₂, _, rfl⟩
    exact congrArg Sum.inl h
  · intro e he
    rcases mem_filter.mp he with ⟨heS, hv⟩
    exact ⟨Sum.inl e, mem_filter.mpr ⟨mem_map.mpr ⟨e, heS, rfl⟩, hv⟩, rfl⟩

omit [Fintype V] in
lemma completeSide_isFourRegular [Fintype E] {m : ℕ} (G : Multigraph V E) (p : Fin (2 * m) → V)
    (M : PerfMatch (2 * m)) (hlf : IsLoopFree p M)
    (hdeg : ∀ v : V, G.deg univ v + portMult p v = 4) :
    (G.completeSide p M hlf).IsFourRegular := by
  intro v
  have huniv : (univ : Finset (Sum E {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs})) =
      (univ : Finset E).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (univ : Finset {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext g; cases g <;> simp
  have hdisj : Disjoint
      ((univ : Finset E).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((univ : Finset {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rcases mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases mem_map.mp h2 with ⟨_, _, h⟩
    change Sum.inr _ = Sum.inl _ at h
    exact nomatch h
  rw [huniv, (G.completeSide p M hlf).deg_union_of_disjoint hdisj v,
    G.deg_completeSide_internal p M hlf univ v, G.deg_completeSide_artificial p M hlf v, hdeg v]

/-- **Universal completion correspondence**: for `m ≥ 1` and a loop-free matching `M`, the subset
`S.map inl ∪ univ.map inr` (all `m` artificial edges plus internal edges `S`) is a Hamilton cycle
of `completeSide G p M` if and only if `S` is a spanning `m`-path cover whose matching `μ` forms a
single alternating cycle with `M`. -/
theorem completeSide_isHamiltonCycle_iff {m : ℕ} (hm : 0 < m) (G : Multigraph V E)
    (p : Fin (2 * m) → V) (M : PerfMatch (2 * m)) (hlf : IsLoopFree p M) (S : Finset E) :
    (G.completeSide p M hlf).IsHamiltonCycle
      (S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
       (univ : Finset {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩) ↔
      ∃ μ : PerfMatch (2 * m), G.IsPathCover p μ S ∧ PerfMatch.MatchConnected μ M := by
  set G' := G.completeSide p M hlf
  set S_in := S.map ⟨Sum.inl, Sum.inl_injective⟩
  set S_art := (univ : Finset {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
  set C := S_in ∪ S_art
  have hdisj : Disjoint S_in S_art := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rcases mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases mem_map.mp h2 with ⟨_, _, h⟩
    change Sum.inr _ = Sum.inl _ at h
    exact nomatch h
  have hdegC : ∀ v : V, G'.deg C v = G.deg S v + portMult p v := fun v => by
    rw [G'.deg_union_of_disjoint hdisj v,
      G.deg_completeSide_internal p M hlf S v, G.deg_completeSide_artificial p M hlf v]
  have hreach_S_to_C : ∀ {u v : V}, (G.toSimpleGraph S).Reachable u v →
      (G'.toSimpleGraph C).Reachable u v := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons a b c hab _ ih =>
      obtain ⟨e, heS, heend⟩ := (G.adj_toSimpleGraph_iff S a b).mp hab
      have hstep : (G'.toSimpleGraph C).Reachable a b :=
        SimpleGraph.Adj.reachable ⟨Sum.inl e, mem_union_left _ (mem_map.mpr ⟨e, heS, rfl⟩), heend⟩
      exact hstep.trans ih
  have hart_adj : ∀ i : Fin (2 * m), (G'.toSimpleGraph C).Reachable (p i) (p (M.mate i)) := by
    intro i
    refine SimpleGraph.Adj.reachable
      ⟨Sum.inr ⟨s(i, M.mate i), mem_image_of_mem _ (mem_univ i)⟩,
       mem_union_right _ (mem_map.mpr ⟨_, mem_univ _, rfl⟩), rfl⟩
  constructor
  · rintro ⟨hconnC, hdeg2C⟩
    have hdeg_eq : ∀ v : V, G.deg S v + portMult p v = 2 := fun v => by
      rw [← hdegC v]; exact hdeg2C v
    -- Every vertex `v` reaches some port `p i` inside `S`.
    have hreach_port : ∀ v : V, ∃ i : Fin (2 * m), (G.toSimpleGraph S).Reachable v (p i) := by
      intro v
      let i₀ : Fin (2 * m) := ⟨0, by omega⟩
      rcases hconnC v (p i₀) with ⟨w⟩
      have hwalk : ∀ {a b : V} (q : (G'.toSimpleGraph C).Walk a b),
          (∃ i : Fin (2 * m), b = p i) → ∃ i : Fin (2 * m), (G.toSimpleGraph S).Reachable a (p i) := by
        intro a b q
        induction q with
        | nil => rintro ⟨i, rfl⟩; exact ⟨i, .refl _⟩
        | @cons u v' z huv _ ih =>
          intro hzb
          obtain ⟨g, hgC, hgend⟩ := (G'.adj_toSimpleGraph_iff C u v').mp huv
          rcases mem_union.mp hgC with h_in | h_art
          · rcases mem_map.mp h_in with ⟨e, heS, rfl⟩
            obtain ⟨i, hi⟩ := ih hzb
            have hstep : (G.toSimpleGraph S).Reachable u v' :=
              SimpleGraph.Adj.reachable ⟨e, heS, hgend⟩
            exact ⟨i, hstep.trans hi⟩
          · rcases mem_map.mp h_art with ⟨⟨e, heM⟩, _, rfl⟩
            rcases mem_image.mp heM with ⟨k, _, hk⟩
            change e.map p = s(u, v') at hgend
            rw [← hk] at hgend
            change s(p k, p (M.mate k)) = s(u, v') at hgend
            rcases Sym2.eq_iff.mp hgend with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨k, h1 ▸ .refl _⟩
            · exact ⟨M.mate k, h2 ▸ .refl _⟩
      exact hwalk w ⟨i₀, rfl⟩
    -- Every component of `S` containing a port `p i` contains exactly 2 port slots.
    have hcomp_card2 : ∀ i : Fin (2 * m),
        (univ.filter fun j : Fin (2 * m) => (G.toSimpleGraph S).Reachable (p i) (p j)).card = 2 := by
      intro i
      let A : Finset V := univ.filter fun v => (G.toSimpleGraph S).Reachable (p i) v
      have hclosed : ∀ e ∈ S, ∀ u ∈ A, ∀ v, G.ends e = s(u, v) → v ∈ A := by
        intro e he u hu v hend
        simp only [A, mem_filter, mem_univ, true_and] at hu ⊢
        exact hu.trans (SimpleGraph.Adj.reachable ⟨e, he, hend⟩)
      have heven_deg : Even (∑ v ∈ A, G.deg S v) := G.even_sum_deg_of_closed S A hclosed
      have hsum_add : (∑ v ∈ A, G.deg S v) + ∑ v ∈ A, portMult p v = 2 * A.card := by
        rw [← sum_add_distrib, sum_congr rfl fun v _ => hdeg_eq v, sum_const, smul_eq_mul, mul_comm]
      have heven_pm : Even (∑ v ∈ A, portMult p v) := by
        rcases heven_deg with ⟨d, hd⟩
        refine ⟨A.card - d, ?_⟩
        omega
      have hle2 : ∑ v ∈ A, portMult p v ≤ 2 := by
        have h1 := G.sum_two_sub_deg_component_le_two S (fun v => by have := hdeg_eq v; omega) (p i)
        have h2 : ∀ v ∈ A, 2 - G.deg S v = portMult p v := fun v _ => by have := hdeg_eq v; omega
        rw [← sum_congr rfl h2]
        exact h1
      have hpos : 0 < (univ.filter fun j : Fin (2 * m) => p j ∈ A).card :=
        Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by simp [A]⟩⟩
      rw [sum_portMult p A] at heven_pm hle2
      have hcard_eq : (univ.filter fun j : Fin (2 * m) => p j ∈ A).card = 2 := by
        rcases heven_pm with ⟨k, hk⟩
        omega
      convert hcard_eq using 2
      ext j; simp [A]
    -- Construct the unique matching `μ` pairing the 2 port slots in each component of `S`.
    have hex_mate : ∀ i : Fin (2 * m), ∃! j : Fin (2 * m),
        j ≠ i ∧ (G.toSimpleGraph S).Reachable (p i) (p j) := by
      intro i
      let F := univ.filter fun j : Fin (2 * m) => (G.toSimpleGraph S).Reachable (p i) (p j)
      have hiF : i ∈ F := mem_filter.mpr ⟨mem_univ _, .refl _⟩
      have hcard1 : (F.erase i).card = 1 := by
        have := card_erase_add_one hiF
        have h2 : F.card = 2 := hcomp_card2 i
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ F.erase i := by rw [hj]; exact mem_singleton_self j
      refine ⟨j, ⟨(mem_erase.mp hj_mem).1, (mem_filter.mp (mem_of_mem_erase hj_mem)).2⟩, ?_⟩
      intro k ⟨hki, hkr⟩
      have hk_mem : k ∈ F.erase i := mem_erase.mpr ⟨hki, mem_filter.mpr ⟨mem_univ _, hkr⟩⟩
      rw [hj] at hk_mem
      exact mem_singleton.mp hk_mem
    let μ : PerfMatch (2 * m) :=
      { mate := fun i => Classical.choose (hex_mate i)
        ne_self := fun i => (Classical.choose_spec (hex_mate i)).1.1
        invol := fun i => by
          let j := Classical.choose (hex_mate i)
          have hj := (Classical.choose_spec (hex_mate i)).1
          exact ((Classical.choose_spec (hex_mate j)).2 i ⟨hj.1.symm, hj.2.symm⟩).symm }
    have hP : G.IsPathCover p μ S :=
      ⟨hdeg_eq, fun i => (Classical.choose_spec (hex_mate i)).1.2, hreach_port⟩
    refine ⟨μ, hP, ?_⟩
    have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun i₀ j₀ => ?_⟩
    by_contra hnr
    let I : Finset (Fin (2 * m)) := univ.filter fun k => (PerfMatch.unionGraph μ M).Reachable i₀ k
    let B : Finset V := univ.filter fun v => ∃ k ∈ I, (G.toSimpleGraph S).Reachable v (p k)
    have hp_in_B : ∀ k : Fin (2 * m), p k ∈ B ↔ k ∈ I := by
      intro k
      simp only [B, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨l, hlI, hrl⟩
        rcases (hP.reachable_ports_iff k l).mp hrl with rfl | hml
        · exact hlI
        · simp only [I, mem_filter, mem_univ, true_and] at hlI ⊢
          exact hlI.trans (SimpleGraph.Adj.reachable (Or.inl (by rw [hml, μ.invol k])))
      · intro hkI; exact ⟨k, hkI, .refl _⟩
    have hB_closed : ∀ u v : V, (G'.toSimpleGraph C).Adj u v → u ∈ B → v ∈ B := by
      intro u v huv huB
      obtain ⟨g, hgC, hgend⟩ := (G'.adj_toSimpleGraph_iff C u v).mp huv
      rcases mem_union.mp hgC with h_in | h_art
      · rcases mem_map.mp h_in with ⟨e, heS, rfl⟩
        rcases (mem_filter.mp huB).2 with ⟨k, hkI, huk⟩
        change G.ends e = s(u, v) at hgend
        have hstep : (G.toSimpleGraph S).Reachable v u :=
          SimpleGraph.Adj.reachable ⟨e, heS, by rw [hgend, Sym2.eq_swap]⟩
        exact mem_filter.mpr ⟨mem_univ _, k, hkI, hstep.trans huk⟩
      · rcases mem_map.mp h_art with ⟨⟨e, heM⟩, _, rfl⟩
        rcases mem_image.mp heM with ⟨k, _, hk⟩
        change e.map p = s(u, v) at hgend
        rw [← hk] at hgend
        change s(p k, p (M.mate k)) = s(u, v) at hgend
        rcases Sym2.eq_iff.mp hgend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hkI : k ∈ I := (hp_in_B k).mp (h1 ▸ huB)
          have hMkI : M.mate k ∈ I := by
            simp only [I, mem_filter, mem_univ, true_and] at hkI ⊢
            exact hkI.trans (SimpleGraph.Adj.reachable (Or.inr rfl))
          exact h2 ▸ (hp_in_B (M.mate k)).mpr hMkI
        · have hMkI : M.mate k ∈ I := (hp_in_B (M.mate k)).mp (h2 ▸ huB)
          have hkI : k ∈ I := by
            simp only [I, mem_filter, mem_univ, true_and] at hMkI ⊢
            exact hMkI.trans (SimpleGraph.Adj.reachable (Or.inr (M.invol k)))
          exact h1 ▸ (hp_in_B k).mpr hkI
    have hwalk : ∀ {u v : V} (w : (G'.toSimpleGraph C).Walk u v), u ∈ B → v ∈ B := by
      intro u v w
      induction w with
      | nil => exact id
      | cons huv _ ih => intro hu; exact ih (hB_closed _ _ huv hu)
    rcases hconnC (p i₀) (p j₀) with ⟨w⟩
    have hjB : p j₀ ∈ B := hwalk w ((hp_in_B i₀).mpr (by simp [I]))
    exact hnr (mem_filter.mp ((hp_in_B j₀).mp hjB)).2
  · rintro ⟨μ, hP, hconnM⟩
    refine ⟨?_, fun v => by rw [hdegC v]; exact hP.1 v⟩
    have hport_reach : ∀ i j : Fin (2 * m), (G'.toSimpleGraph C).Reachable (p i) (p j) := by
      intro i j
      rcases hconnM i j with ⟨w⟩
      induction w with
      | nil => exact .refl _
      | @cons a b c hab _ ih =>
        have hstep : (G'.toSimpleGraph C).Reachable (p a) (p b) := by
          rcases hab with rfl | rfl
          · exact hreach_S_to_C (hP.2.1 a)
          · exact hart_adj a
        exact hstep.trans ih
    have : Nonempty V := ⟨p ⟨0, by omega⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨i, hi⟩ := hP.2.2 u
    obtain ⟨j, hj⟩ := hP.2.2 v
    exact (hreach_S_to_C hi).trans ((hport_reach i j).trans (hreach_S_to_C hj).symm)

/-- **Subset artificial-edge correspondence**: if `C` is a Hamilton cycle of `completeSide G p M`
whose artificial edges form a nonempty subset `L ⊆ M.pairs` of size `r ≥ 1`, encoded by an
injective family of `2r` port labels `ι : Fin (2 * r) → Fin (2 * m)` pairing `2t` with `2t + 1`
under `M`, then the internal edges `S` of `C` form a spanning `r`-path cover on ports `p ∘ ι`
whose matching connects with the `L`-matching `M_L`. -/
theorem completeSide_subset_isPathCover {m r : ℕ} (hr : 0 < r) (G : Multigraph V E)
    (p : Fin (2 * m) → V) (M : PerfMatch (2 * m)) (hlf : IsLoopFree p M)
    (ι : Fin (2 * r) ↪ Fin (2 * m)) (M_L : PerfMatch (2 * r))
    (hι_match : ∀ k : Fin (2 * r), M.mate (ι k) = ι (M_L.mate k))
    (S : Finset E) :
    let L_art : Finset {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs} :=
      (univ : Finset (Fin (2 * r))).image fun k =>
        ⟨s(ι k, M.mate (ι k)), mem_image_of_mem _ (mem_univ _)⟩
    (G.completeSide p M hlf).IsHamiltonCycle
      (S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ L_art.map ⟨Sum.inr, Sum.inr_injective⟩) ↔
      ∃ μ : PerfMatch (2 * r), G.IsPathCover (p ∘ ι) μ S ∧ PerfMatch.MatchConnected μ M_L := by
  intro L_art
  have hlf_L : IsLoopFree (p ∘ ι) M_L := fun k => by
    change p (ι k) ≠ p (ι (M_L.mate k))
    rw [← hι_match k]
    exact hlf (ι k)
  -- Relate `completeSide G p M` restricted to `S ∪ L_art` directly to `completeSide G (p ∘ ι) M_L`
  -- by transporting along the bijection `M_L.pairs ≃ L_art`!
  let G1 := G.completeSide p M hlf
  let G2 := G.completeSide (p ∘ ι) M_L hlf_L
  let C1 := S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ L_art.map ⟨Sum.inr, Sum.inr_injective⟩
  let C2 := S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (univ : Finset {e : Sym2 (Fin (2 * r)) // e ∈ M_L.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
  rw [← G.completeSide_isHamiltonCycle_iff hr (p ∘ ι) M_L hlf_L S]
  -- Bijection `φ : {e // e ∈ M_L.pairs} → {e // e ∈ M.pairs}` sending `s(a, b)` to `s(ι a, ι b)`
  let φ : {e : Sym2 (Fin (2 * r)) // e ∈ M_L.pairs} → {e : Sym2 (Fin (2 * m)) // e ∈ M.pairs} :=
    fun e => ⟨e.1.map ι, by
      rcases mem_image.mp e.2 with ⟨k, _, hk⟩
      rw [← hk]
      change s(ι k, ι (M_L.mate k)) ∈ M.pairs
      rw [← hι_match k]
      exact mem_image_of_mem _ (mem_univ _)⟩
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ hEq
    apply Subtype.ext
    have hmap : e₁.1.map ι = e₂.1.map ι := congrArg Subtype.val hEq
    exact Sym2.map.injective ι.injective hmap
  have hφ_ends : ∀ e : {e : Sym2 (Fin (2 * r)) // e ∈ M_L.pairs},
      G1.ends (Sum.inr (φ e)) = G2.ends (Sum.inr e) := by
    intro e
    change (e.1.map ι).map p = e.1.map (p ∘ ι)
    rw [Sym2.map_map]
  have hφ_image : (univ : Finset {e : Sym2 (Fin (2 * r)) // e ∈ M_L.pairs}).image φ = L_art := by
    ext ⟨e, heM⟩
    simp only [mem_image, mem_univ, true_and, L_art, Subtype.ext_iff, φ]
    constructor
    · rintro ⟨⟨e', he'⟩, hEq⟩
      rcases mem_image.mp he' with ⟨k, _, rfl⟩
      refine ⟨k, ?_⟩
      rw [← hEq]
      change s(ι k, M.mate (ι k)) = s(ι k, ι (M_L.mate k))
      rw [hι_match k]
    · rintro ⟨k, hk⟩
      refine ⟨⟨s(k, M_L.mate k), mem_image_of_mem _ (mem_univ k)⟩, ?_⟩
      change s(ι k, ι (M_L.mate k)) = e
      rw [← hι_match k, hk]
  have hgraph_eq : G1.toSimpleGraph C1 = G2.toSimpleGraph C2 := by
    ext u v
    simp only [toSimpleGraph, C1, C2, mem_union, mem_map, Function.Embedding.coeFn_mk, mem_univ,
      true_and]
    constructor
    · rintro ⟨g, ⟨e, heS, rfl⟩ | ⟨e, heL, rfl⟩, hgend⟩
      · exact ⟨Sum.inl e, Or.inl ⟨e, heS, rfl⟩, hgend⟩
      · rw [← hφ_image] at heL
        rcases mem_image.mp heL with ⟨e', _, rfl⟩
        exact ⟨Sum.inr e', Or.inr ⟨e', rfl⟩, (hφ_ends e').symm.trans hgend⟩
    · rintro ⟨g, ⟨e, heS, rfl⟩ | ⟨e', rfl⟩, hgend⟩
      · exact ⟨Sum.inl e, Or.inl ⟨e, heS, rfl⟩, hgend⟩
      · refine ⟨Sum.inr (φ e'), Or.inr ⟨φ e', ?_, rfl⟩, (hφ_ends e').trans hgend⟩
        rw [← hφ_image]; exact mem_image_of_mem φ (mem_univ e')
  have hdeg_eq : ∀ v : V, G1.deg C1 v = G2.deg C2 v := by
    intro v
    have hdisj1 : Disjoint (S.map ⟨Sum.inl, Sum.inl_injective⟩) (L_art.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      rcases mem_map.mp h1 with ⟨_, _, rfl⟩; rcases mem_map.mp h2 with ⟨_, _, h⟩
      change Sum.inr _ = Sum.inl _ at h; exact nomatch h
    have hdisj2 : Disjoint (S.map ⟨Sum.inl, Sum.inl_injective⟩)
        ((univ : Finset {e : Sym2 (Fin (2 * r)) // e ∈ M_L.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro g h1 h2
      rcases mem_map.mp h1 with ⟨_, _, rfl⟩; rcases mem_map.mp h2 with ⟨_, _, h⟩
      change Sum.inr _ = Sum.inl _ at h; exact nomatch h
    rw [G1.deg_union_of_disjoint hdisj1 v, G2.deg_union_of_disjoint hdisj2 v,
      G.deg_completeSide_internal p M hlf S v, G.deg_completeSide_internal (p ∘ ι) M_L hlf_L S v]
    congr 1
    unfold deg incEdges
    let k₀ : Fin (2 * r) := ⟨0, by omega⟩
    let d₀ : {e : Sym2 (Fin (2 * r)) // e ∈ M_L.pairs} :=
      ⟨s(k₀, M_L.mate k₀), mem_image_of_mem (fun i => s(i, M_L.mate i)) (mem_univ k₀)⟩
    symm
    refine Finset.card_bij
      (fun g _ => match g with | Sum.inr e' => Sum.inr (φ e') | Sum.inl _ => Sum.inr (φ d₀))
      ?_ ?_ ?_
    · intro g hg
      rcases mem_filter.mp hg with ⟨hm, hv⟩
      rcases mem_map.mp hm with ⟨e', _, rfl⟩
      change v ∈ G2.ends (Sum.inr e') at hv
      refine mem_filter.mpr ⟨mem_map.mpr ⟨φ e', ?_, rfl⟩, ?_⟩
      · rw [← hφ_image]; exact mem_image_of_mem φ (mem_univ e')
      · change v ∈ G1.ends (Sum.inr (φ e')); rw [hφ_ends e']; exact hv
    · intro g₁ hg₁ g₂ hg₂ hEq
      rcases mem_map.mp (mem_filter.mp hg₁).1 with ⟨e₁', _, rfl⟩
      rcases mem_map.mp (mem_filter.mp hg₂).1 with ⟨e₂', _, rfl⟩
      change Sum.inr (φ e₁') = Sum.inr (φ e₂') at hEq
      exact congrArg Sum.inr (hφ_inj (Sum.inr.inj hEq))
    · intro g hg
      rcases mem_filter.mp hg with ⟨hm, hv⟩
      rcases mem_map.mp hm with ⟨e, heL, rfl⟩
      change v ∈ G1.ends (Sum.inr e) at hv
      rw [← hφ_image] at heL
      rcases mem_image.mp heL with ⟨e', _, rfl⟩
      refine ⟨Sum.inr e', mem_filter.mpr ⟨mem_map.mpr ⟨e', mem_univ _, rfl⟩, ?_⟩, rfl⟩
      rw [← hφ_ends e']; exact hv
  unfold IsHamiltonCycle
  rw [hgraph_eq]
  exact and_congr Iff.rfl (forall_congr' fun v => by rw [hdeg_eq v])

end PathCover

end Multigraph

/-! ### Global splicing and cut restriction on `SimpleGraph V` -/

section Splicing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut edges of a simple graph `G` crossing between `X` and `Xᶜ`. -/
noncomputable def cutEdges (G : SimpleGraph V) (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (∃ x ∈ X, x ∈ e) ∧ (∃ y ∈ Xᶜ, y ∈ e)

/-- Edges of `G` with both endpoints inside `X`. -/
noncomputable def internalEdges (G : SimpleGraph V) (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ X

/-- The induced internal multigraph on `{v : V // v ∈ X}` with edges `{e : Sym2 V // e ∈ E_X}`
for any edge subset `E_X ⊆ internalEdges G X`. -/
def sideMultigraph (G : SimpleGraph V) (X : Finset V) (E_X : Finset (Sym2 V))
    (hsub : E_X ⊆ internalEdges G X) (v₀ : {v : V // v ∈ X}) :
    Multigraph {v : V // v ∈ X} {e : Sym2 V // e ∈ E_X} where
  ends e := e.1.map fun v => if hv : v ∈ X then ⟨v, hv⟩ else v₀
  loopless e := by
    have heI := hsub e.2
    have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heI).1
    have hall : ∀ x ∈ e.1, x ∈ X := (mem_filter.mp heI).2
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, b, hab, hend⟩
    change e.1 = s(a, b) at hend
    have ha : a ∈ X := hall a (by simp [hend])
    have hb : b ∈ X := hall b (by simp [hend])
    rw [hend]
    change ¬ (s(if hv : a ∈ X then ⟨a, hv⟩ else v₀, if hv : b ∈ X then ⟨b, hv⟩ else v₀)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    simp [ha, hb, hab]

lemma sideMultigraph_deg (G : SimpleGraph V) (X : Finset V) (E_X : Finset (Sym2 V))
    (hsub : E_X ⊆ internalEdges G X) (v₀ : {v : V // v ∈ X})
    (S : Finset {e : Sym2 V // e ∈ E_X}) (x : {v : V // v ∈ X}) :
    (sideMultigraph G X E_X hsub v₀).deg S x =
      edgeSetDeg (S.map ⟨Subtype.val, Subtype.val_injective⟩) x.1 := by
  unfold Multigraph.deg Multigraph.incEdges edgeSetDeg
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heS, hx⟩
    have hall : ∀ y ∈ e.1, y ∈ X := (mem_filter.mp (hsub e.2)).2
    have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (hsub e.2)).1
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, b, _, hend⟩
    change e.1 = s(a, b) at hend
    have ha : a ∈ X := hall a (by simp [hend])
    have hb : b ∈ X := hall b (by simp [hend])
    change x ∈ e.1.map _ at hx
    rw [hend] at hx ⊢
    change x ∈ s(if hv : a ∈ X then ⟨a, hv⟩ else v₀, if hv : b ∈ X then ⟨b, hv⟩ else v₀) at hx
    simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff, Subtype.ext_iff] at hx
    exact mem_filter.mpr ⟨mem_map.mpr ⟨e, heS, hend⟩, by simp [Sym2.mem_iff, hx]⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e₀ he₀
    rcases mem_filter.mp he₀ with ⟨hm, hx⟩
    rcases mem_map.mp hm with ⟨e, heS, rfl⟩
    have hall : ∀ y ∈ e.1, y ∈ X := (mem_filter.mp (hsub e.2)).2
    have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (hsub e.2)).1
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, b, _, hend⟩
    change e.1 = s(a, b) at hend
    have ha : a ∈ X := hall a (by simp [hend])
    have hb : b ∈ X := hall b (by simp [hend])
    refine ⟨e, mem_filter.mpr ⟨heS, ?_⟩, rfl⟩
    change x.1 ∈ e.1 at hx
    change x ∈ e.1.map _
    rw [hend] at hx ⊢
    change x ∈ s(if hv : a ∈ X then ⟨a, hv⟩ else v₀, if hv : b ∈ X then ⟨b, hv⟩ else v₀)
    simp only [ha, hb, ↓reduceDIte, Sym2.mem_iff, Subtype.ext_iff]
    simpa [Sym2.mem_iff] using hx

lemma sideMultigraph_reachable_to_global (G : SimpleGraph V) (X : Finset V) (E_X : Finset (Sym2 V))
    (hsub : E_X ⊆ internalEdges G X) (v₀ : {v : V // v ∈ X})
    (S : Finset {e : Sym2 V // e ∈ E_X}) (C : Finset (Sym2 V))
    (hSC : S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ C)
    {x y : {v : V // v ∈ X}}
    (hr : ((sideMultigraph G X E_X hsub v₀).toSimpleGraph S).Reachable x y) :
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Reachable x.1 y.1 := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact .refl _
  | @cons a b c hab _ ih =>
    obtain ⟨e, heS, heend⟩ := ((sideMultigraph G X E_X hsub v₀).adj_toSimpleGraph_iff S a b).mp hab
    have hall : ∀ z ∈ e.1, z ∈ X := (mem_filter.mp (hsub e.2)).2
    have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (hsub e.2)).1
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨u, v, huv, hend⟩
    change e.1 = s(u, v) at hend
    have hu : u ∈ X := hall u (by simp [hend])
    have hv : v ∈ X := hall v (by simp [hend])
    change e.1.map _ = s(a, b) at heend
    rw [hend] at heend
    change s(if hx : u ∈ X then ⟨u, hx⟩ else v₀, if hx : v ∈ X then ⟨v, hx⟩ else v₀) = s(a, b) at heend
    simp only [hu, hv, ↓reduceDIte, Sym2.eq_iff, Subtype.ext_iff] at heend
    have he_eq : e.1 = s(a.1, b.1) := by
      rw [hend, Sym2.eq_iff]
      exact heend
    have hne : a.1 ≠ b.1 := by
      intro h; exact G.not_isDiag_of_mem_edgeSet heG (by rw [he_eq, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hadj : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Adj a.1 b.1 := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hSC (mem_map.mpr ⟨e, heS, he_eq⟩), hne⟩
    exact hadj.reachable.trans ih

/-- **Universal splicing theorem**: given `2r` distinct cut edges `c k = s(pX k, pY k)` between
`X` and `Xᶜ` (`r ≥ 1`), any spanning `r`-path cover `S_X` on `X` of matching `μX` and any spanning
`r`-path cover `S_Y` on `Xᶜ` of matching `μY` with `MatchConnected μX μY` splice through
`{c k | k}` into a literal Hamilton cycle of `G` whose exact cut-edge set is `{c k | k}`.
Coincident ports on either side are allowed. -/
theorem splice_pathCovers {r : ℕ} (hr : 0 < r) (G : SimpleGraph V) (X : Finset V)
    (E_X E_Y : Finset (Sym2 V))
    (hsubX : E_X ⊆ internalEdges G X) (hsubY : E_Y ⊆ internalEdges G Xᶜ)
    (vX : {v : V // v ∈ X}) (vY : {v : V // v ∈ Xᶜ})
    (pX : Fin (2 * r) → {v : V // v ∈ X}) (pY : Fin (2 * r) → {v : V // v ∈ Xᶜ})
    (hc_edge : ∀ k : Fin (2 * r), s((pX k).1, (pY k).1) ∈ G.edgeSet)
    (hc_inj : Function.Injective (fun k : Fin (2 * r) => s((pX k).1, (pY k).1)))
    {μX μY : PerfMatch (2 * r)}
    {S_X : Finset {e : Sym2 V // e ∈ E_X}} {S_Y : Finset {e : Sym2 V // e ∈ E_Y}}
    (hPX : (sideMultigraph G X E_X hsubX vX).IsPathCover pX μX S_X)
    (hPY : (sideMultigraph G Xᶜ E_Y hsubY vY).IsPathCover pY μY S_Y)
    (hconn : PerfMatch.MatchConnected μX μY) :
    let cutS : Finset (Sym2 V) := univ.image fun k : Fin (2 * r) => s((pX k).1, (pY k).1)
    let C : Finset (Sym2 V) :=
      S_X.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      S_Y.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ cutS
    IsHamiltonCycleEdges G C ∧ C ∩ cutEdges G X = cutS := by
  intro cutS C
  set CX := S_X.map ⟨Subtype.val, Subtype.val_injective⟩
  set CY := S_Y.map ⟨Subtype.val, Subtype.val_injective⟩
  have hCX_in : ∀ e ∈ CX, ∀ v ∈ e, v ∈ X := by
    intro e he
    rcases mem_map.mp he with ⟨e', _, rfl⟩
    exact (mem_filter.mp (hsubX e'.2)).2
  have hCY_in : ∀ e ∈ CY, ∀ v ∈ e, v ∈ Xᶜ := by
    intro e he
    rcases mem_map.mp he with ⟨e', _, rfl⟩
    exact (mem_filter.mp (hsubY e'.2)).2
  have hdisj_XY : Disjoint CX CY := by
    rw [Finset.disjoint_left]
    intro e heX heY
    rcases mem_map.mp heX with ⟨e', _, rfl⟩
    have heG : e'.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (hsubX e'.2)).1
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e'.1, heG⟩ with ⟨a, _, _, hend⟩
    change e'.1 = s(a, _) at hend
    have haX := hCX_in e'.1 heX a (by simp [hend])
    have haY := hCY_in e'.1 heY a (by simp [hend])
    exact (mem_compl.mp haY) haX
  have hdisj_Xcut : Disjoint CX cutS := by
    rw [Finset.disjoint_left]
    intro e heX heC
    rcases mem_image.mp heC with ⟨k, _, rfl⟩
    have h1 := hCX_in _ heX (pY k).1 (by simp)
    exact (mem_compl.mp (pY k).2) h1
  have hdisj_Ycut : Disjoint CY cutS := by
    rw [Finset.disjoint_left]
    intro e heY heC
    rcases mem_image.mp heC with ⟨k, _, rfl⟩
    have h1 := hCY_in _ heY (pX k).1 (by simp)
    exact (mem_compl.mp h1) (pX k).2
  have hC_sub : ∀ e ∈ C, e ∈ G.edgeSet := by
    intro e he
    rcases mem_union.mp he with hXY | hcut
    · rcases mem_union.mp hXY with hX | hY
      · rcases mem_map.mp hX with ⟨e', _, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (hsubX e'.2)).1
      · rcases mem_map.mp hY with ⟨e', _, rfl⟩
        exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (hsubY e'.2)).1
    · rcases mem_image.mp hcut with ⟨k, _, rfl⟩
      exact hc_edge k
  have hcut_inter : C ∩ cutEdges G X = cutS := by
    ext e
    simp only [mem_inter, cutEdges, mem_filter, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨heC, _, ⟨x, hxX, hxe⟩, ⟨y, hyY, hye⟩⟩
      rcases mem_union.mp heC with hXY | hcut
      · rcases mem_union.mp hXY with hX | hY
        · exact absurd (hCX_in e hX y hye) (mem_compl.mp hyY)
        · exact absurd hxX (mem_compl.mp (hCY_in e hY x hxe))
      · exact hcut
    · intro hcut
      rcases mem_image.mp hcut with ⟨k, _, rfl⟩
      refine ⟨mem_union_right _ hcut, hc_edge k, ⟨(pX k).1, (pX k).2, by simp⟩,
        ⟨(pY k).1, (pY k).2, by simp⟩⟩
  refine ⟨⟨hC_sub, ?_, ?_⟩, hcut_inter⟩
  · -- Connectivity on `V`
    have hCX_C : CX ⊆ C := (subset_union_left).trans subset_union_left
    have hCY_C : CY ⊆ C := (subset_union_right).trans subset_union_left
    have hcut_adj : ∀ k : Fin (2 * r),
        (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Reachable (pX k).1 (pY k).1 := by
      intro k
      have hne : (pX k).1 ≠ (pY k).1 := fun h => (mem_compl.mp (pY k).2) (h ▸ (pX k).2)
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ k)), hne⟩
    have hport_reach : ∀ i j : Fin (2 * r),
        (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Reachable (pX i).1 (pX j).1 := by
      intro i j
      rcases hconn i j with ⟨w⟩
      induction w with
      | nil => exact .refl _
      | @cons a b c hab _ ih =>
        have hstep : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Reachable (pX a).1 (pX b).1 := by
          rcases hab with rfl | rfl
          · exact sideMultigraph_reachable_to_global G X E_X hsubX vX S_X C hCX_C (hPX.2.1 a)
          · exact (hcut_adj a).trans
              ((sideMultigraph_reachable_to_global G Xᶜ E_Y hsubY vY S_Y C hCY_C (hPY.2.1 a)).trans
                (hcut_adj (μY.mate a)).symm)
        exact hstep.trans ih
    have : Nonempty V := ⟨vX.1⟩
    let k₀ : Fin (2 * r) := ⟨0, by omega⟩
    have hreach_k₀ : ∀ v : V,
        (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Reachable v (pX k₀).1 := by
      intro v
      by_cases hv : v ∈ X
      · obtain ⟨k, hk⟩ := hPX.2.2 ⟨v, hv⟩
        exact (sideMultigraph_reachable_to_global G X E_X hsubX vX S_X C hCX_C hk).trans
          (hport_reach k k₀)
      · have hvY : v ∈ Xᶜ := mem_compl.mpr hv
        obtain ⟨k, hk⟩ := hPY.2.2 ⟨v, hvY⟩
        exact (sideMultigraph_reachable_to_global G Xᶜ E_Y hsubY vY S_Y C hCY_C hk).trans
          ((hcut_adj k).symm.trans (hport_reach k k₀))
    exact ⟨fun u v => (hreach_k₀ u).trans (hreach_k₀ v).symm⟩
  · -- Degree 2 at every `v : V`
    intro v
    have hdeg_split : edgeSetDeg C v = edgeSetDeg CX v + edgeSetDeg CY v + edgeSetDeg cutS v := by
      unfold edgeSetDeg
      change ((CX ∪ CY ∪ cutS).filter fun e => v ∈ e).card = _
      rw [filter_union, card_union_of_disjoint
          ((Finset.disjoint_union_left.mpr ⟨hdisj_Xcut, hdisj_Ycut⟩).mono
            (filter_subset _ _) (filter_subset _ _)),
        filter_union, card_union_of_disjoint (hdisj_XY.mono (filter_subset _ _) (filter_subset _ _))]
    change edgeSetDeg C v = 2
    rw [hdeg_split]
    by_cases hv : v ∈ X
    · have hCY0 : edgeSetDeg CY v = 0 := by
        unfold edgeSetDeg
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hve; exact (mem_compl.mp (hCY_in e he v hve)) hv
      have hcut_eq : edgeSetDeg cutS v = Multigraph.portMult pX ⟨v, hv⟩ := by
        unfold edgeSetDeg Multigraph.portMult
        symm
        refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ ?_ ?_
        · intro k hk
          have hpk : pX k = ⟨v, hv⟩ := (mem_filter.mp hk).2
          exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ k), by rw [hpk]; simp⟩
        · intro a _ b _ h; exact hc_inj h
        · intro e he
          rcases mem_filter.mp he with ⟨hm, hve⟩
          rcases mem_image.mp hm with ⟨k, _, rfl⟩
          rw [Sym2.mem_iff] at hve
          rcases hve with h1 | h2
          · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h1.symm⟩, rfl⟩
          · exact absurd (h2 ▸ hv) (mem_compl.mp (pY k).2)
      rw [hCY0, hcut_eq, ← sideMultigraph_deg G X E_X hsubX vX S_X ⟨v, hv⟩, add_zero]
      exact hPX.1 ⟨v, hv⟩
    · have hvY : v ∈ Xᶜ := mem_compl.mpr hv
      have hCX0 : edgeSetDeg CX v = 0 := by
        unfold edgeSetDeg
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hve; exact hv (hCX_in e he v hve)
      have hcut_eq : edgeSetDeg cutS v = Multigraph.portMult pY ⟨v, hvY⟩ := by
        unfold edgeSetDeg Multigraph.portMult
        symm
        refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ ?_ ?_
        · intro k hk
          have hpk : pY k = ⟨v, hvY⟩ := (mem_filter.mp hk).2
          exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ k), by rw [hpk]; simp⟩
        · intro a _ b _ h; exact hc_inj h
        · intro e he
          rcases mem_filter.mp he with ⟨hm, hve⟩
          rcases mem_image.mp hm with ⟨k, _, rfl⟩
          rw [Sym2.mem_iff] at hve
          rcases hve with h1 | h2
          · exact absurd (h1 ▸ (pX k).2) hv
          · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h2.symm⟩, rfl⟩
      rw [hCX0, hcut_eq, ← sideMultigraph_deg G Xᶜ E_Y hsubY vY S_Y ⟨v, hvY⟩, zero_add]
      exact hPY.1 ⟨v, hvY⟩

/-- **Global cut restriction theorem**: if `C` is a Hamilton cycle of `G` whose cut edges across
`(X, Xᶜ)` are `cutS = {s(pX k, pY k) | k : Fin (2 * r)}` (`r ≥ 1`), and its internal edges on `X`
and `Xᶜ` lie in `E_X` and `E_Y`, then `C` restricts to spanning `r`-path covers `S_X` and `S_Y`
with unique matchings `μX, μY` satisfying `MatchConnected μX μY`. -/
theorem restrict_isHamiltonCycleEdges {r : ℕ} (hr : 0 < r) (G : SimpleGraph V) (X : Finset V)
    (E_X E_Y : Finset (Sym2 V))
    (hsubX : E_X ⊆ internalEdges G X) (hsubY : E_Y ⊆ internalEdges G Xᶜ)
    (vX : {v : V // v ∈ X}) (vY : {v : V // v ∈ Xᶜ})
    (pX : Fin (2 * r) → {v : V // v ∈ X}) (pY : Fin (2 * r) → {v : V // v ∈ Xᶜ})
    (hc_inj : Function.Injective (fun k : Fin (2 * r) => s((pX k).1, (pY k).1)))
    {C : Finset (Sym2 V)} (hC : IsHamiltonCycleEdges G C)
    (hcut : C ∩ cutEdges G X = univ.image fun k : Fin (2 * r) => s((pX k).1, (pY k).1))
    (hCX_sub : C ∩ internalEdges G X ⊆ E_X) (hCY_sub : C ∩ internalEdges G Xᶜ ⊆ E_Y) :
    let S_X : Finset {e : Sym2 V // e ∈ E_X} := univ.filter fun e => e.1 ∈ C
    let S_Y : Finset {e : Sym2 V // e ∈ E_Y} := univ.filter fun e => e.1 ∈ C
    ∃ μX μY : PerfMatch (2 * r),
      (sideMultigraph G X E_X hsubX vX).IsPathCover pX μX S_X ∧
      (sideMultigraph G Xᶜ E_Y hsubY vY).IsPathCover pY μY S_Y ∧
      PerfMatch.MatchConnected μX μY := by
  intro S_X S_Y
  set GX := sideMultigraph G X E_X hsubX vX
  set GY := sideMultigraph G Xᶜ E_Y hsubY vY
  set cutS : Finset (Sym2 V) := univ.image fun k : Fin (2 * r) => s((pX k).1, (pY k).1)
  -- Partition `C` into `C_X`, `C_Y`, `cutS`.
  have hC_part : ∀ e ∈ C, e ∈ internalEdges G X ∨ e ∈ internalEdges G Xᶜ ∨ e ∈ cutEdges G X := by
    intro e he
    have heG : e ∈ G.edgeSet := hC.1 e he
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heG⟩ with ⟨a, b, _, hend⟩
    change e = s(a, b) at hend
    have heF : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr heG
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · left; refine mem_filter.mpr ⟨heF, fun z hz => ?_⟩
      rw [hend, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
    · right; right
      exact mem_filter.mpr ⟨heF, ⟨a, ha, by simp [hend]⟩, ⟨b, mem_compl.mpr hb, by simp [hend]⟩⟩
    · right; right
      exact mem_filter.mpr ⟨heF, ⟨b, hb, by simp [hend]⟩, ⟨a, mem_compl.mpr ha, by simp [hend]⟩⟩
    · right; left; refine mem_filter.mpr ⟨heF, fun z hz => ?_⟩
      rw [hend, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> exact mem_compl.mpr ‹_›
  have hSX_map : S_X.map ⟨Subtype.val, Subtype.val_injective⟩ = C ∩ internalEdges G X := by
    ext e
    simp only [mem_map, S_X, mem_filter, mem_univ, true_and, mem_inter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hxC, rfl⟩; exact ⟨hxC, hsubX x.2⟩
    · rintro ⟨heC, heI⟩; exact ⟨⟨e, hCX_sub (mem_inter.mpr ⟨heC, heI⟩)⟩, heC, rfl⟩
  have hSY_map : S_Y.map ⟨Subtype.val, Subtype.val_injective⟩ = C ∩ internalEdges G Xᶜ := by
    ext e
    simp only [mem_map, S_Y, mem_filter, mem_univ, true_and, mem_inter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hxC, rfl⟩; exact ⟨hxC, hsubY x.2⟩
    · rintro ⟨heC, heI⟩; exact ⟨⟨e, hCY_sub (mem_inter.mpr ⟨heC, heI⟩)⟩, heC, rfl⟩
  -- Helper proving `IsPathCover` for one side (using `side_deg` + `side_reach_port` + component parity).
  have hside_cover : ∀ (Z : Finset V) (EZ : Finset (Sym2 V)) (hsubZ : EZ ⊆ internalEdges G Z)
      (vZ : {v : V // v ∈ Z}) (pZ : Fin (2 * r) → {v : V // v ∈ Z})
      (pW : Fin (2 * r) → {v : V // v ∈ Zᶜ})
      (hcutZ : C ∩ cutEdges G Z = univ.image fun k : Fin (2 * r) => s((pZ k).1, (pW k).1))
      (hcZ_inj : Function.Injective (fun k : Fin (2 * r) => s((pZ k).1, (pW k).1)))
      (hCZ_sub : C ∩ internalEdges G Z ⊆ EZ)
      (vOut : V) (hvOut : vOut ∉ Z),
      let SZ : Finset {e : Sym2 V // e ∈ EZ} := univ.filter fun e => e.1 ∈ C
      ∃ μZ : PerfMatch (2 * r), (sideMultigraph G Z EZ hsubZ vZ).IsPathCover pZ μZ SZ := by
    intro Z EZ hsubZ vZ pZ pW hcutZ hcZ_inj hCZ_sub vOut hvOut SZ
    set GZ := sideMultigraph G Z EZ hsubZ vZ
    have hSZ_map : SZ.map ⟨Subtype.val, Subtype.val_injective⟩ = C ∩ internalEdges G Z := by
      ext e
      simp only [mem_map, SZ, mem_filter, mem_univ, true_and, mem_inter, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hxC, rfl⟩; exact ⟨hxC, hsubZ x.2⟩
      · rintro ⟨heC, heI⟩; exact ⟨⟨e, hCZ_sub (mem_inter.mpr ⟨heC, heI⟩)⟩, heC, rfl⟩
    have hdeg_Z : ∀ x : {v : V // v ∈ Z}, GZ.deg SZ x + Multigraph.portMult pZ x = 2 := by
      intro x
      rw [sideMultigraph_deg, hSZ_map]
      have hcut_deg : edgeSetDeg (C ∩ cutEdges G Z) x.1 = Multigraph.portMult pZ x := by
        rw [hcutZ]
        unfold edgeSetDeg Multigraph.portMult
        symm
        refine Finset.card_bij (fun k _ => s((pZ k).1, (pW k).1)) ?_ ?_ ?_
        · intro k hk
          have hpk : pZ k = x := (mem_filter.mp hk).2
          exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ k), by rw [hpk]; simp⟩
        · intro a _ b _ h; exact hcZ_inj h
        · intro e he
          rcases mem_filter.mp he with ⟨hm, hxe⟩
          rcases mem_image.mp hm with ⟨k, _, rfl⟩
          rw [Sym2.mem_iff] at hxe
          rcases hxe with h1 | h2
          · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h1.symm⟩, rfl⟩
          · exact absurd (h2 ▸ x.2) (mem_compl.mp (pW k).2)
      rw [← hcut_deg]
      unfold edgeSetDeg
      have hdisj : Disjoint ((C ∩ internalEdges G Z).filter fun e => x.1 ∈ e)
          ((C ∩ cutEdges G Z).filter fun e => x.1 ∈ e) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have hI := (mem_inter.mp (mem_filter.mp h1).1).2
        have hK := (mem_inter.mp (mem_filter.mp h2).1).2
        rcases (mem_filter.mp hK).2.2 with ⟨y, hyZc, hye⟩
        exact (mem_compl.mp hyZc) ((mem_filter.mp hI).2 y hye)
      have hunion : ((C ∩ internalEdges G Z).filter fun e => x.1 ∈ e) ∪
          ((C ∩ cutEdges G Z).filter fun e => x.1 ∈ e) = C.filter fun e => x.1 ∈ e := by
        ext e
        simp only [mem_union, mem_filter, mem_inter]
        constructor
        · rintro (⟨⟨heC, _⟩, hx⟩ | ⟨⟨heC, _⟩, hx⟩) <;> exact ⟨heC, hx⟩
        · rintro ⟨heC, hx⟩
          have heG := hC.1 e heC
          have heF : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr heG
          rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heG⟩ with ⟨a, b, _, hend⟩
          change e = s(a, b) at hend
          have ha_or_b : x.1 = a ∨ x.1 = b := by rw [hend, Sym2.mem_iff] at hx; exact hx
          by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
          · left; refine ⟨⟨heC, mem_filter.mpr ⟨heF, fun y hy => ?_⟩⟩, hx⟩
            rw [hend, Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption
          · right; exact ⟨⟨heC, mem_filter.mpr ⟨heF, ⟨a, ha, by simp [hend]⟩,
              ⟨b, mem_compl.mpr hb, by simp [hend]⟩⟩⟩, hx⟩
          · right; exact ⟨⟨heC, mem_filter.mpr ⟨heF, ⟨b, hb, by simp [hend]⟩,
              ⟨a, mem_compl.mpr ha, by simp [hend]⟩⟩⟩, hx⟩
          · rcases ha_or_b with h1 | h2
            · exact absurd (h1 ▸ x.2) ha
            · exact absurd (h2 ▸ x.2) hb
      rw [← card_union_of_disjoint hdisj, hunion]
      exact hC.2.2 x.1
    have hreach_port_Z : ∀ x : {v : V // v ∈ Z},
        ∃ k : Fin (2 * r), (GZ.toSimpleGraph SZ).Reachable x (pZ k) := by
      intro x
      rcases hC.2.1 x.1 vOut with ⟨w⟩
      have hwalk : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Walk a b)
          (ha : a ∈ Z), b ∉ Z → ∃ k : Fin (2 * r), (GZ.toSimpleGraph SZ).Reachable ⟨a, ha⟩ (pZ k) := by
        intro a b q
        induction q with
        | nil => intro ha hnot; exact absurd ha hnot
        | @cons u v z huv _ ih =>
          intro hu hnotz
          have heC : s(u, v) ∈ C := by
            rw [SimpleGraph.fromEdgeSet_adj] at huv; exact huv.1
          have heF : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hC.1 _ heC)
          by_cases hv : v ∈ Z
          · have heI : s(u, v) ∈ internalEdges G Z := by
              refine mem_filter.mpr ⟨heF, fun y hy => ?_⟩
              rw [Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption
            let e' : {e : Sym2 V // e ∈ EZ} := ⟨s(u, v), hCZ_sub (mem_inter.mpr ⟨heC, heI⟩)⟩
            have hadj : (GZ.toSimpleGraph SZ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
              refine ⟨e', mem_filter.mpr ⟨mem_univ _, heC⟩, ?_⟩
              change (s(u, v)).map _ = _
              change s(if hx : u ∈ Z then ⟨u, hx⟩ else vZ, if hx : v ∈ Z then ⟨v, hx⟩ else vZ) = _
              simp [hu, hv]
            obtain ⟨k, hk⟩ := ih hv hnotz
            exact ⟨k, hadj.reachable.trans hk⟩
          · have heK : s(u, v) ∈ C ∩ cutEdges G Z :=
              mem_inter.mpr ⟨heC, mem_filter.mpr ⟨heF, ⟨u, hu, by simp⟩, ⟨v, mem_compl.mpr hv, by simp⟩⟩⟩
            rw [hcutZ] at heK
            rcases mem_image.mp heK with ⟨k, _, hk⟩
            rcases Sym2.eq_iff.mp hk with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact ⟨k, (Subtype.ext h1.symm : ⟨u, hu⟩ = pZ k) ▸ .refl _⟩
            · exact absurd (h2 ▸ hu) (mem_compl.mp (pW k).2)
      exact hwalk w x.2 hvOut
    have hcomp_card2 : ∀ i : Fin (2 * r),
        (univ.filter fun j : Fin (2 * r) => (GZ.toSimpleGraph SZ).Reachable (pZ i) (pZ j)).card = 2 := by
      intro i
      let A : Finset {v : V // v ∈ Z} := univ.filter fun v => (GZ.toSimpleGraph SZ).Reachable (pZ i) v
      have hclosed : ∀ e ∈ SZ, ∀ u ∈ A, ∀ v, GZ.ends e = s(u, v) → v ∈ A := by
        intro e he u hu v hend
        simp only [A, mem_filter, mem_univ, true_and] at hu ⊢
        exact hu.trans (SimpleGraph.Adj.reachable ⟨e, he, hend⟩)
      have heven_deg := GZ.even_sum_deg_of_closed SZ A hclosed
      have hsum_add : (∑ v ∈ A, GZ.deg SZ v) + ∑ v ∈ A, Multigraph.portMult pZ v = 2 * A.card := by
        rw [← sum_add_distrib, sum_congr rfl fun v _ => hdeg_Z v, sum_const, smul_eq_mul, mul_comm]
      have heven_pm : Even (∑ v ∈ A, Multigraph.portMult pZ v) := by
        rcases heven_deg with ⟨d, hd⟩
        exact ⟨A.card - d, by omega⟩
      have hle2 : ∑ v ∈ A, Multigraph.portMult pZ v ≤ 2 := by
        have h1 := GZ.sum_two_sub_deg_component_le_two SZ (fun v => by have := hdeg_Z v; omega) (pZ i)
        have h2 : ∀ v ∈ A, 2 - GZ.deg SZ v = Multigraph.portMult pZ v := fun v _ => by
          have := hdeg_Z v; omega
        rw [← sum_congr rfl h2]
        exact h1
      have hpos : 0 < (univ.filter fun j : Fin (2 * r) => pZ j ∈ A).card :=
        Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by simp [A]⟩⟩
      rw [Multigraph.sum_portMult pZ A] at heven_pm hle2
      have hcard_eq : (univ.filter fun j : Fin (2 * r) => pZ j ∈ A).card = 2 := by
        rcases heven_pm with ⟨k, hk⟩; omega
      convert hcard_eq using 2
      ext j; simp [A]
    have hex_mate : ∀ i : Fin (2 * r), ∃! j : Fin (2 * r),
        j ≠ i ∧ (GZ.toSimpleGraph SZ).Reachable (pZ i) (pZ j) := by
      intro i
      let F := univ.filter fun j : Fin (2 * r) => (GZ.toSimpleGraph SZ).Reachable (pZ i) (pZ j)
      have hiF : i ∈ F := mem_filter.mpr ⟨mem_univ _, .refl _⟩
      have hcard1 : (F.erase i).card = 1 := by
        have := card_erase_add_one hiF; have h2 : F.card = 2 := hcomp_card2 i; omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ F.erase i := by rw [hj]; exact mem_singleton_self j
      refine ⟨j, ⟨(mem_erase.mp hj_mem).1, (mem_filter.mp (mem_of_mem_erase hj_mem)).2⟩, ?_⟩
      intro k ⟨hki, hkr⟩
      have hk_mem : k ∈ F.erase i := mem_erase.mpr ⟨hki, mem_filter.mpr ⟨mem_univ _, hkr⟩⟩
      rw [hj] at hk_mem
      exact mem_singleton.mp hk_mem
    let μZ : PerfMatch (2 * r) :=
      { mate := fun i => Classical.choose (hex_mate i)
        ne_self := fun i => (Classical.choose_spec (hex_mate i)).1.1
        invol := fun i => by
          let j := Classical.choose (hex_mate i)
          have hj := (Classical.choose_spec (hex_mate i)).1
          exact ((Classical.choose_spec (hex_mate j)).2 i ⟨hj.1.symm, hj.2.symm⟩).symm }
    exact ⟨μZ, hdeg_Z, fun i => (Classical.choose_spec (hex_mate i)).1.2, hreach_port_Z⟩
  -- Apply `hside_cover` to `X` and `Xᶜ`.
  obtain ⟨μX, hPX⟩ := hside_cover X E_X hsubX vX pX pY hcut hc_inj hCX_sub vY.1 (mem_compl.mp vY.2)
  have hcut_compl : C ∩ cutEdges G Xᶜ =
      univ.image fun k : Fin (2 * r) => s((pY k).1, ((⟨(pX k).1, by simp [(pX k).2]⟩ : {v : V // v ∈ Xᶜᶜ})).1) := by
    have hce : cutEdges G Xᶜ = cutEdges G X := by
      ext e; simp only [cutEdges, mem_filter, compl_compl]; tauto
    rw [hce, hcut]
    ext e; simp only [cutS, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, Sym2.eq_swap⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, Sym2.eq_swap⟩
  have hcY_inj : Function.Injective
      (fun k : Fin (2 * r) => s((pY k).1, ((⟨(pX k).1, by simp [(pX k).2]⟩ : {v : V // v ∈ Xᶜᶜ})).1)) := by
    intro a b h
    dsimp only at h
    exact hc_inj (by dsimp only; rw [Sym2.eq_swap, h, Sym2.eq_swap])
  obtain ⟨μY, hPY⟩ := hside_cover Xᶜ E_Y hsubY vY pY
    (fun k => ⟨(pX k).1, by simp [(pX k).2]⟩) hcut_compl hcY_inj hCY_sub vX.1 (by simp [vX.2])
  refine ⟨μX, μY, hPX, hPY, ?_⟩
  have : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun i₀ j₀ => ?_⟩
  by_contra hnr
  let I : Finset (Fin (2 * r)) := univ.filter fun k => (PerfMatch.unionGraph μX μY).Reachable i₀ k
  let B : Finset V := univ.filter fun v =>
    (∃ hv : v ∈ X, ∃ k ∈ I, (GX.toSimpleGraph S_X).Reachable ⟨v, hv⟩ (pX k)) ∨
    (∃ hv : v ∈ Xᶜ, ∃ k ∈ I, (GY.toSimpleGraph S_Y).Reachable ⟨v, hv⟩ (pY k))
  have hpX_B : ∀ k : Fin (2 * r), (pX k).1 ∈ B ↔ k ∈ I := by
    intro k
    simp only [B, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨hv, l, hlI, hrl⟩ | ⟨hv, _⟩)
      · rcases (hPX.reachable_ports_iff k l).mp hrl with rfl | hml
        · exact hlI
        · simp only [I, mem_filter, mem_univ, true_and] at hlI ⊢
          exact hlI.trans (SimpleGraph.Adj.reachable (Or.inl (by rw [hml, μX.invol k])))
      · exact absurd (pX k).2 (mem_compl.mp hv)
    · intro hkI; exact Or.inl ⟨(pX k).2, k, hkI, .refl _⟩
  have hpY_B : ∀ k : Fin (2 * r), (pY k).1 ∈ B ↔ k ∈ I := by
    intro k
    simp only [B, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, l, hlI, hrl⟩)
      · exact absurd hv (mem_compl.mp (pY k).2)
      · rcases (hPY.reachable_ports_iff k l).mp hrl with rfl | hml
        · exact hlI
        · simp only [I, mem_filter, mem_univ, true_and] at hlI ⊢
          exact hlI.trans (SimpleGraph.Adj.reachable (Or.inr (by rw [hml, μY.invol k])))
    · intro hkI; exact Or.inr ⟨(pY k).2, k, hkI, .refl _⟩
  have hB_closed : ∀ u v : V, (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Adj u v →
      u ∈ B → v ∈ B := by
    intro u v huv huB
    have heC : s(u, v) ∈ C := by
      rw [SimpleGraph.fromEdgeSet_adj] at huv; exact huv.1
    rcases hC_part _ heC with hIX | hIY | hK
    · have huX : u ∈ X := (mem_filter.mp hIX).2 u (by simp)
      have hvX : v ∈ X := (mem_filter.mp hIX).2 v (by simp)
      let e' : {e : Sym2 V // e ∈ E_X} := ⟨s(u, v), hCX_sub (mem_inter.mpr ⟨heC, hIX⟩)⟩
      have hadjX : (GX.toSimpleGraph S_X).Adj ⟨v, hvX⟩ ⟨u, huX⟩ := by
        refine ⟨e', mem_filter.mpr ⟨mem_univ _, heC⟩, ?_⟩
        change (s(u, v)).map _ = _
        change s(if hx : u ∈ X then ⟨u, hx⟩ else vX, if hx : v ∈ X then ⟨v, hx⟩ else vX) = _
        simp [huX, hvX, Sym2.eq_swap]
      rcases (mem_filter.mp huB).2 with ⟨_, k, hkI, huk⟩ | ⟨huY, _⟩
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hvX, k, hkI, hadjX.reachable.trans huk⟩⟩
      · exact absurd huX (mem_compl.mp huY)
    · have huY : u ∈ Xᶜ := (mem_filter.mp hIY).2 u (by simp)
      have hvY : v ∈ Xᶜ := (mem_filter.mp hIY).2 v (by simp)
      let e' : {e : Sym2 V // e ∈ E_Y} := ⟨s(u, v), hCY_sub (mem_inter.mpr ⟨heC, hIY⟩)⟩
      have hadjY : (GY.toSimpleGraph S_Y).Adj ⟨v, hvY⟩ ⟨u, huY⟩ := by
        refine ⟨e', mem_filter.mpr ⟨mem_univ _, heC⟩, ?_⟩
        change (s(u, v)).map _ = _
        change s(if hx : u ∈ Xᶜ then ⟨u, hx⟩ else vY, if hx : v ∈ Xᶜ then ⟨v, hx⟩ else vY) = _
        simp [huY, hvY, Sym2.eq_swap]
      rcases (mem_filter.mp huB).2 with ⟨huX, _⟩ | ⟨_, k, hkI, huk⟩
      · exact absurd huX (mem_compl.mp huY)
      · exact mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hvY, k, hkI, hadjY.reachable.trans huk⟩⟩
    · have hmem : s(u, v) ∈ cutS := by rw [← hcut]; exact mem_inter.mpr ⟨heC, hK⟩
      rcases mem_image.mp hmem with ⟨k, _, hk⟩
      rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hkI := (hpX_B k).mp (h1 ▸ huB)
        exact h2 ▸ (hpY_B k).mpr hkI
      · have hkI := (hpY_B k).mp (h2 ▸ huB)
        exact h1 ▸ (hpX_B k).mpr hkI
  have hwalk : ∀ {u v : V} (w : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Walk u v),
      u ∈ B → v ∈ B := by
    intro u v w
    induction w with
    | nil => exact id
    | cons huv _ ih => intro hu; exact ih (hB_closed _ _ huv hu)
  rcases hC.2.1 (pX i₀).1 (pX j₀).1 with ⟨w⟩
  have hjB : (pX j₀).1 ∈ B := hwalk w ((hpX_B i₀).mpr (by simp [I]))
  exact hnr (mem_filter.mp ((hpX_B j₀).mp hjB)).2

end Splicing

end Sheehan
