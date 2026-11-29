/-
  Erdős Problem #149 — Strong Clique Bound Reduction Lemma (M1)

  Formalizes Steps 0–6 (plus active-vertex restriction and minimum-neighborhood anchor)
  of the structural reduction for strong cliques in L(G)²:
  Given any finite simple graph `G` on `Fin N` with `MaxDegreeLe G Δ` and a strong clique
  `C` with `|C| ≥ T` (`T ≥ 1`), restricting to active vertices `V(C)` and relabelling around
  an anchor clique edge `01` minimizing `|N[u] ∪ N[v]|` yields a `ReducedWitness Δ T`
  on `Fin n'` with `r₀ = |N[0] ∪ N[1]|` satisfying:
    1. `2 ≤ r₀`, `r₀ ≤ n'`, `r₀ ≤ 2 * Δ`,
    2. `T ≤ Δ * (r₀ - 2) + 1` and `T ≤ (Δ - 1) * r₀ + 1`,
    3. `n' ≤ r₀ + (Δ - 1) * (r₀ - 2)` and `2 * T ≤ n' * Δ`,
    4. `MaxDegreeLe G' Δ` and `IsStrongClique G' C' T`,
    5. Anchor `s(0, 1) ∈ C'`,
    6. `R₀ = {v | v.val < r₀}`, `S = {v | 2 ≤ v.val < r₀}` (every `s ∈ S` adjacent to 0 or 1),
       `O = {v | r₀ ≤ v.val}` (no `o ∈ O` adjacent to 0 or 1),
    7. Every clique edge meets `R₀`,
    8. Every vertex is incident to some edge of `C'` (so every `o ∈ O` has a clique edge to `S`),
    9. Minimum-neighborhood property `∀ s(u,v) ∈ C', r₀ ≤ |N(u) ∪ N(v)|`.

  Refactored and fixed from `Reduction_A3_orig.lean` (resolved 9 build errors including
  noncomputable `pairEquivFin2`, `Finset.mem_coe`, `mem_neighborFinset`, `whnf` timeout
  via modular lemma decomposition, and `hr₀_le_two_Δ` in `reduced_min_degree`).
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

open scoped Classical
open SimpleGraph Finset

namespace Erdos149

/-! ### Core Definitions -/

/-- Two edges `e₁, e₂ : Sym2 V` are adjacent in `L(G)²` (at distance ≤ 2 in `L(G)`):
    some endpoint of `e₁` equals or is adjacent in `G` to some endpoint of `e₂`. -/
def StrongAdj {V : Type*} (G : SimpleGraph V) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b : V, a ∈ e₁ ∧ b ∈ e₂ ∧ (a = b ∨ G.Adj a b)

/-- A finite set of edges `C : Finset (Sym2 V)` is a strong clique of size at least `T` in `G`. -/
structure IsStrongClique {V : Type*} (G : SimpleGraph V) (C : Finset (Sym2 V)) (T : ℕ) : Prop where
  card_ge : T ≤ C.card
  subset_edges : ∀ e ∈ C, e ∈ G.edgeSet
  pairwise_strong : ∀ e₁ ∈ C, ∀ e₂ ∈ C, StrongAdj G e₁ e₂

/-- Maximum degree of `G` is at most `Δ`. -/
def MaxDegreeLe {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ Δ

/-- Closed neighborhood of an unordered pair `e : Sym2 V` in a finite graph `G`. -/
noncomputable def edgeClosedNbhd {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    Finset V :=
  Finset.univ.filter fun w => ∃ x ∈ e, w = x ∨ G.Adj x w

/-! ### Basic Combinatorial Helpers -/

lemma sym2_exists_pair {V : Type*} (e : Sym2 V) : ∃ u v : V, e = s(u, v) := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, rfl⟩

lemma edgeClosedNbhd_eq_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    edgeClosedNbhd G s(u, v) = G.neighborFinset u ∪ G.neighborFinset v := by
  ext w
  simp only [edgeClosedNbhd, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, SimpleGraph.mem_neighborFinset, Sym2.mem_iff]
  constructor
  · rintro ⟨x, rfl | rfl, rfl | h⟩
    · exact Or.inr huv.symm
    · exact Or.inl h
    · exact Or.inl huv
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨u, Or.inl rfl, Or.inr h⟩
    · exact ⟨v, Or.inr rfl, Or.inr h⟩

lemma defect_bound_of_union_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {Δ r₀ : ℕ}
    (hΔ : MaxDegreeLe G Δ) {u v : V}
    (hr : r₀ ≤ (G.neighborFinset u ∪ G.neighborFinset v).card) :
    (Δ - G.degree u) + (Δ - G.degree v) + (G.neighborFinset u ∩ G.neighborFinset v).card ≤
      2 * Δ - r₀ := by
  have hu : G.degree u ≤ Δ := hΔ u
  have hv : G.degree v ≤ Δ := hΔ v
  have hie := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hie
  omega

lemma degree_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : V ≃ W) (w : W)
    [Fintype ((G.comap e.symm).neighborSet w)] [Fintype (G.neighborSet (e.symm w))] :
    (G.comap e.symm).degree w = G.degree (e.symm w) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    simpa [SimpleGraph.comap_adj] using hy

lemma card_union_neighborFinset_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (e : V ≃ W) (x y : W) :
    ((G.comap e.symm).neighborFinset x ∪ (G.comap e.symm).neighborFinset y).card =
      (G.neighborFinset (e.symm x) ∪ G.neighborFinset (e.symm y)).card := by
  refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hz ⊢
    exact hz
  · intro z₁ _ z₂ _ h
    exact e.symm.injective h
  · intro z hz
    refine ⟨e z, ?_, e.symm_apply_apply z⟩
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hz ⊢
    simpa using hz

/-! ### Partition Relabelling Equivalence -/

private def finSumEquiv (m k : ℕ) : Fin m ⊕ Fin k ≃ Fin (m + k) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨m + j.1, by omega⟩
  invFun x :=
    if h : x.1 < m then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1 - m, by omega⟩
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · simp [hi]
    · have h : ¬ (m + j < m) := by omega
      simp [h]
  right_inv := by
    rintro ⟨x, hx⟩
    by_cases h : x < m
    · simp [h]
    · simp only [dif_neg h, Fin.mk.injEq]
      omega

private noncomputable def pairEquivFin2 {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α) ≃ Fin 2 where
  toFun x := if x.1 = a then ⟨0, by omega⟩ else ⟨1, by omega⟩
  invFun x :=
    match x with
    | ⟨0, _⟩ => ⟨a, by simp⟩
    | ⟨1, _⟩ => ⟨b, by simp⟩
    | ⟨k + 2, hk⟩ => absurd hk (by omega)
  left_inv := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simp [hab.symm]
  right_inv := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp [hab.symm]
    | k + 2, hk => omega

private noncomputable def splitThreeEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (ha : a ∈ R₀) (hb : b ∈ R₀) :
    α ≃ (({a, b} : Finset α) ⊕ (R₀ \ {a, b} : Finset α)) ⊕ (Finset.univ \ R₀ : Finset α) where
  toFun v :=
    if hvP : v ∈ ({a, b} : Finset α) then Sum.inl (Sum.inl ⟨v, hvP⟩)
    else if hvR : v ∈ R₀ then Sum.inl (Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvR, hvP⟩⟩)
    else Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvR⟩⟩
  invFun
    | Sum.inl (Sum.inl x) => x.1
    | Sum.inl (Sum.inr x) => x.1
    | Sum.inr x => x.1
  left_inv v := by
    by_cases hvP : v ∈ ({a, b} : Finset α)
    · simp [hvP]
    · by_cases hvR : v ∈ R₀ <;> simp [hvP, hvR]
  right_inv := by
    rintro ((⟨v, hvP⟩ | ⟨v, hvS⟩) | ⟨v, hvO⟩)
    · simp [hvP]
    · have hvR : v ∈ R₀ := (Finset.mem_sdiff.mp hvS).1
      have hvP : v ∉ ({a, b} : Finset α) := (Finset.mem_sdiff.mp hvS).2
      simp [hvP, hvR]
    · have hvR : v ∉ R₀ := (Finset.mem_sdiff.mp hvO).2
      have hvP : v ∉ ({a, b} : Finset α) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hvR ha
        · exact hvR hb
      simp [hvP, hvR]

private noncomputable def partitionEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) :
    α ≃ Fin ((2 + (R₀ \ {a, b}).card) + (Finset.univ \ R₀).card) :=
  (splitThreeEquiv R₀ ha hb).trans
    (((Equiv.sumCongr (pairEquivFin2 hab)
        ((Fintype.equivFin (R₀ \ {a, b} : Finset α)).trans
          (finCongr (Fintype.card_coe (R₀ \ {a, b})))))
      |>.trans (finSumEquiv 2 (R₀ \ {a, b}).card))
      |>.sumCongr
        ((Fintype.equivFin (Finset.univ \ R₀ : Finset α)).trans
          (finCongr (Fintype.card_coe (Finset.univ \ R₀))))
      |>.trans (finSumEquiv (2 + (R₀ \ {a, b}).card) (Finset.univ \ R₀).card))

private lemma partitionEquiv_a {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) :
    (partitionEquiv R₀ hab ha hb a).1 = 0 := by
  simp [partitionEquiv, splitThreeEquiv, pairEquivFin2, finSumEquiv]

private lemma partitionEquiv_b {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) :
    (partitionEquiv R₀ hab ha hb b).1 = 1 := by
  simp [partitionEquiv, splitThreeEquiv, pairEquivFin2, finSumEquiv, hab.symm]

private lemma partitionEquiv_lt_r0_iff {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) (v : α) :
    (partitionEquiv R₀ hab ha hb v).1 < 2 + (R₀ \ {a, b}).card ↔ v ∈ R₀ := by
  simp only [partitionEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, splitThreeEquiv,
    Equiv.coe_fn_mk]
  by_cases hvP : v ∈ ({a, b} : Finset α)
  · simp only [dif_pos hvP, Sum.map_inl, Equiv.trans_apply, Equiv.sumCongr_apply,
      finSumEquiv, Equiv.coe_fn_mk]
    have hvR : v ∈ R₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvP
      rcases hvP with rfl | rfl <;> assumption
    have hlt : ((pairEquivFin2 hab) ⟨v, hvP⟩).1 < 2 := ((pairEquivFin2 hab) ⟨v, hvP⟩).2
    constructor <;> intro _
    · exact hvR
    · omega
  · by_cases hvR : v ∈ R₀
    · simp only [dif_neg hvP, dif_pos hvR, Sum.map_inl, Sum.map_inr, Equiv.trans_apply,
        Equiv.sumCongr_apply, finSumEquiv, Equiv.coe_fn_mk]
      have hlt : (((Fintype.equivFin (R₀ \ {a, b} : Finset α)).trans
          (finCongr (Fintype.card_coe (R₀ \ {a, b}))))
          ⟨v, Finset.mem_sdiff.mpr ⟨hvR, hvP⟩⟩).1 < (R₀ \ {a, b}).card :=
        (((Fintype.equivFin (R₀ \ {a, b} : Finset α)).trans
          (finCongr (Fintype.card_coe (R₀ \ {a, b}))))
          ⟨v, Finset.mem_sdiff.mpr ⟨hvR, hvP⟩⟩).2
      constructor <;> intro _
      · exact hvR
      · omega
    · simp only [dif_neg hvP, dif_neg hvR, Sum.map_inr, Equiv.trans_apply,
        finSumEquiv, Equiv.coe_fn_mk]
      constructor <;> intro h
      · omega
      · exact absurd h hvR

/-! ### Counting Lemmas on a Relabelled Graph with R₀/S/O Layout -/

private lemma card_filter_S {n r₀ : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n) :
    (Finset.univ.filter fun s : Fin n => 2 ≤ s.1 ∧ s.1 < r₀).card = r₀ - 2 := by
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n => 2 ≤ s.1 ∧ s.1 < r₀
  change S.card = r₀ - 2
  rw [← Fintype.card_fin (r₀ - 2), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (s : Fin n) (hs : s ∈ S) =>
      (⟨s.1 - 2, by have := (Finset.mem_filter.mp hs).2; omega⟩ : Fin (r₀ - 2)))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ hs₁ s₂ hs₂ h
    rcases Finset.mem_filter.mp hs₁ with ⟨_, h1, _⟩
    rcases Finset.mem_filter.mp hs₂ with ⟨_, h2, _⟩
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.1 + 2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

private lemma card_filter_O {n r₀ : ℕ} (hr₀_le : r₀ ≤ n) :
    (Finset.univ.filter fun o : Fin n => r₀ ≤ o.1).card = n - r₀ := by
  let O : Finset (Fin n) := Finset.univ.filter fun o : Fin n => r₀ ≤ o.1
  change O.card = n - r₀
  rw [← Fintype.card_fin (n - r₀), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (o : Fin n) (ho : o ∈ O) =>
      (⟨o.1 - r₀, by have := (Finset.mem_filter.mp ho).2; omega⟩ : Fin (n - r₀)))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro o₁ ho₁ o₂ ho₂ h
    have h1 := (Finset.mem_filter.mp ho₁).2
    have h2 := (Finset.mem_filter.mp ho₂).2
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.1 + r₀, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

/-- Step 6a: Upper bound `n ≤ r₀ + (Δ - 1) * (r₀ - 2)`. -/
private lemma layout_n_bound {n r₀ Δ T : ℕ}
    (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n)
    (hmaxDeg : MaxDegreeLe G Δ) (hclique : IsStrongClique G C T)
    (hR₀_in : ∀ v : Fin n, 2 ≤ v.1 → v.1 < r₀ →
      G.Adj ⟨0, by omega⟩ v ∨ G.Adj ⟨1, by omega⟩ v)
    (houtside_to_S : ∀ o : Fin n, r₀ ≤ o.1 →
      ∃ s : Fin n, 2 ≤ s.1 ∧ s.1 < r₀ ∧ s(s, o) ∈ C) :
    n ≤ r₀ + (Δ - 1) * (r₀ - 2) := by
  have h0_lt : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  let S : Finset (Fin n) := Finset.univ.filter fun s => 2 ≤ s.1 ∧ s.1 < r₀
  let O : Finset (Fin n) := Finset.univ.filter fun o => r₀ ≤ o.1
  have hS_card : S.card = r₀ - 2 := card_filter_S hr₀_ge hr₀_le
  have hO_card : O.card = n - r₀ := card_filter_O hr₀_le
  have hO_sub : O ⊆ S.biUnion fun s => G.neighborFinset s \ {⟨0, h0_lt⟩, ⟨1, h1_lt⟩} := by
    intro o ho
    have hge : r₀ ≤ o.1 := (Finset.mem_filter.mp ho).2
    rcases houtside_to_S o hge with ⟨s, hs2, hslt, hso⟩
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hslt⟩, ?_⟩
    refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset s o).mpr
      ((G.mem_edgeSet).mp (hclique.subset_edges _ hso)), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;> omega
  have hcard_O : O.card ≤ (Δ - 1) * (r₀ - 2) := by
    calc O.card
        ≤ (S.biUnion fun s => G.neighborFinset s \ {⟨0, h0_lt⟩, ⟨1, h1_lt⟩}).card :=
          Finset.card_le_card hO_sub
      _ ≤ ∑ s ∈ S, (G.neighborFinset s \ {⟨0, h0_lt⟩, ⟨1, h1_lt⟩}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S, (Δ - 1) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rcases Finset.mem_filter.mp hs with ⟨_, hs2, hslt⟩
          have hdeg : (G.neighborFinset s).card ≤ Δ := by
            rw [G.card_neighborFinset_eq_degree]; exact hmaxDeg s
          have hhit : ∃ z ∈ ({⟨0, h0_lt⟩, ⟨1, h1_lt⟩} : Finset (Fin n)),
              z ∈ G.neighborFinset s := by
            rcases hR₀_in s hs2 hslt with h0 | h1
            · exact ⟨⟨0, h0_lt⟩, by simp, (G.mem_neighborFinset s _).mpr h0.symm⟩
            · exact ⟨⟨1, h1_lt⟩, by simp, (G.mem_neighborFinset s _).mpr h1.symm⟩
          rcases hhit with ⟨z, hzP, hzN⟩
          have hsub : G.neighborFinset s \ {⟨0, h0_lt⟩, ⟨1, h1_lt⟩} ⊆
              (G.neighborFinset s).erase z := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwP⟩
            exact Finset.mem_erase.mpr ⟨fun h => hwP (h ▸ hzP), hwN⟩
          have hle := Finset.card_le_card hsub
          have herase := Finset.card_erase_add_one hzN
          omega
      _ = S.card * (Δ - 1) := by simp
      _ = (Δ - 1) * (r₀ - 2) := by rw [hS_card, Nat.mul_comm]
  omega

/-- Step 3a: Sharp bound `T ≤ Δ * (r₀ - 2) + 1` (every clique edge other than `01` meets `S`). -/
private lemma layout_T_tight {n r₀ Δ T : ℕ}
    (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n)
    (hmaxDeg : MaxDegreeLe G Δ) (hclique : IsStrongClique G C T)
    (hseed_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ C)
    (hR₀_out : ∀ v : Fin n, r₀ ≤ v.1 →
      ¬ G.Adj ⟨0, by omega⟩ v ∧ ¬ G.Adj ⟨1, by omega⟩ v)
    (hall_meet_R₀ : ∀ e ∈ C, ∃ u ∈ e, u.1 < r₀) :
    T ≤ Δ * (r₀ - 2) + 1 := by
  have h0_lt : 0 < n := by omega
  have h1_lt : 1 < n := by omega
  let S : Finset (Fin n) := Finset.univ.filter fun s => 2 ≤ s.1 ∧ s.1 < r₀
  have hS_card : S.card = r₀ - 2 := card_filter_S hr₀_ge hr₀_le
  let seed : Sym2 (Fin n) := s(⟨0, h0_lt⟩, ⟨1, h1_lt⟩)
  have hC_sub : C.erase seed ⊆ S.biUnion fun s => (G.neighborFinset s).image (fun v => s(s, v)) := by
    intro e he
    rcases Finset.mem_erase.mp he with ⟨hne, heC⟩
    rcases hall_meet_R₀ e heC with ⟨u, hue, hult⟩
    have hedge : e ∈ G.edgeSet := hclique.subset_edges e heC
    obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
    have hadj : G.Adj x y := (G.mem_edgeSet).mp hedge
    have case_root : ∀ a b : Fin n, G.Adj a b → a.1 < r₀ → s(a, b) ≠ seed →
        ∃ s ∈ S, ∃ v ∈ G.neighborFinset s, s(s, v) = s(a, b) := by
      intro a b hab halt hne_ab
      by_cases ha2 : 2 ≤ a.1
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, halt⟩, b,
          (G.mem_neighborFinset a b).mpr hab, rfl⟩
      · have ha01 : a = ⟨0, h0_lt⟩ ∨ a = ⟨1, h1_lt⟩ := by
          by_cases h0 : a.1 = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by dsimp; omega))
        have hb_lt : b.1 < r₀ := by
          by_contra hge
          push Not at hge
          have hno := hR₀_out b hge
          rcases ha01 with rfl | rfl
          · exact hno.1 hab
          · exact hno.2 hab
        have hb2 : 2 ≤ b.1 := by
          have hne_ba : b ≠ a := (G.ne_of_adj hab).symm
          by_contra hblt2
          push Not at hblt2
          have hb01 : b = ⟨0, h0_lt⟩ ∨ b = ⟨1, h1_lt⟩ := by
            by_cases h0 : b.1 = 0
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (by dsimp; omega))
          rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
          · exact hne_ba rfl
          · exact hne_ab rfl
          · exact hne_ab Sym2.eq_swap
          · exact hne_ba rfl
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2, hb_lt⟩, a,
          (G.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩
    simp only [Sym2.mem_iff] at hue
    have hxy : ∃ s ∈ S, ∃ v ∈ G.neighborFinset s, s(s, v) = s(x, y) := by
      rcases hue with rfl | rfl
      · exact case_root u y hadj hult hne
      · rcases case_root u x hadj.symm hult (by rw [Sym2.eq_swap]; exact hne) with
          ⟨s, hs, v, hv, heq⟩
        exact ⟨s, hs, v, hv, heq.trans Sym2.eq_swap⟩
    rcases hxy with ⟨s, hs, v, hv, heq⟩
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨v, hv, heq⟩⟩
  have hcard_erase : (C.erase seed).card ≤ Δ * (r₀ - 2) := by
    calc (C.erase seed).card
        ≤ (S.biUnion fun s => (G.neighborFinset s).image (fun v => s(s, v))).card :=
          Finset.card_le_card hC_sub
      _ ≤ ∑ s ∈ S, ((G.neighborFinset s).image (fun v => s(s, v))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S, (G.neighborFinset s).card :=
          Finset.sum_le_sum fun s _ => Finset.card_image_le
      _ ≤ ∑ _s ∈ S, Δ := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [G.card_neighborFinset_eq_degree]
          exact hmaxDeg s
      _ = S.card * Δ := by simp
      _ = Δ * (r₀ - 2) := by rw [hS_card, Nat.mul_comm]
  have hadd := Finset.card_erase_add_one (s := C) (a := seed) hseed_mem
  have hC_ge : T ≤ C.card := hclique.card_ge
  omega

/-- Step 3b: Consequence `T ≤ (Δ - 1) * r₀ + 1` from `T ≤ Δ * (r₀ - 2) + 1` and `r₀ ≤ 2 * Δ`. -/
private lemma layout_T_bound {r₀ Δ T : ℕ} (hΔ_pos : 1 ≤ Δ) (hr₀_ge : 2 ≤ r₀)
    (hr₀_le_two_Δ : r₀ ≤ 2 * Δ) (hT_tight : T ≤ Δ * (r₀ - 2) + 1) :
    T ≤ (Δ - 1) * r₀ + 1 := by
  have h1 : Δ * r₀ = Δ * (r₀ - 2) + 2 * Δ := by
    calc Δ * r₀ = Δ * ((r₀ - 2) + 2) := by congr 1; omega
      _ = Δ * (r₀ - 2) + Δ * 2 := Nat.mul_add _ _ _
      _ = Δ * (r₀ - 2) + 2 * Δ := by ring
  have h2 : (Δ - 1) * r₀ + r₀ = Δ * r₀ := by
    calc (Δ - 1) * r₀ + r₀ = (Δ - 1) * r₀ + 1 * r₀ := by ring
      _ = (Δ - 1 + 1) * r₀ := (Nat.add_mul _ _ _).symm
      _ = Δ * r₀ := by congr 1; omega
  omega

/-- Step 6b: Handshaking lower bound `2 * T ≤ n * Δ`. -/
private lemma layout_handshaking {n Δ T : ℕ}
    (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hmaxDeg : MaxDegreeLe G Δ) (hclique : IsStrongClique G C T) :
    2 * T ≤ n * Δ := by
  have hsub : C ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (hclique.subset_edges e he)
  have hle_e : T ≤ G.edgeFinset.card := le_trans hclique.card_ge (Finset.card_le_card hsub)
  have hhs := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, G.degree v ≤ n * Δ := by
    calc ∑ v : Fin n, G.degree v
        ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => hmaxDeg v
      _ = n * Δ := by simp
  omega

/-! ### Stage A: Restrict to Active Vertices `V(C)` -/

private noncomputable def activeVerts {V : Type*} [Fintype V] (C : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ C, v ∈ e

private def activeGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    SimpleGraph (activeVerts C) :=
  G.induce (activeVerts C : Set V)

private noncomputable def activeClique {V : Type*} [Fintype V] (C : Finset (Sym2 V)) :
    Finset (Sym2 (activeVerts C)) :=
  Finset.univ.filter fun e => Sym2.map Subtype.val e ∈ C

/-- Restricting a graph to vertices incident to at least one clique edge preserves
    `MaxDegreeLe`, `IsStrongClique`, and makes every vertex incident to `C₁`. -/
private lemma restrict_active {V : Type*} [Fintype V] {Δ T : ℕ}
    (G : SimpleGraph V) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 V)) (hC : IsStrongClique G C T) :
    MaxDegreeLe (activeGraph G C) Δ ∧
    IsStrongClique (activeGraph G C) (activeClique C) T ∧
    (∀ v : activeVerts C, ∃ e ∈ activeClique C, v ∈ e) := by
  let V' := activeVerts C
  let G₁ := activeGraph G C
  let C₁ := activeClique C
  have hC₁_card : C₁.card = C.card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ V' := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨s(u, v), he, by simp⟩⟩
        have hv : v ∈ V' := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨s(u, v), he, by simp⟩⟩
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using he⟩
  have hG₁_deg : MaxDegreeLe G₁ Δ := by
    intro v
    calc G₁.degree v
        = (G₁.neighborFinset v).card := (G₁.card_neighborFinset_eq_degree v).symm
      _ ≤ (G.neighborFinset v.1).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
            exact hw
          · intro w₁ _ w₂ _ h
            exact Subtype.ext h
      _ = G.degree v.1 := G.card_neighborFinset_eq_degree v.1
      _ ≤ Δ := hΔ v.1
  have hC₁_clique : IsStrongClique G₁ C₁ T := by
    have hC_ge : T ≤ C.card := hC.card_ge
    refine ⟨by omega, ?_, ?_⟩
    · intro e he
      have hmap : Sym2.map Subtype.val e ∈ C := (Finset.mem_filter.mp he).2
      have hedge : Sym2.map Subtype.val e ∈ G.edgeSet := hC.subset_edges _ hmap
      induction e using Sym2.ind with
      | _ u v =>
        simpa [G₁, activeGraph, SimpleGraph.mem_edgeSet] using hedge
    · intro e₁ he₁ e₂ he₂
      have hm₁ : Sym2.map Subtype.val e₁ ∈ C := (Finset.mem_filter.mp he₁).2
      have hm₂ : Sym2.map Subtype.val e₂ ∈ C := (Finset.mem_filter.mp he₂).2
      rcases hC.pairwise_strong _ hm₁ _ hm₂ with ⟨a, b, ha, hb, hab⟩
      rw [Sym2.mem_map] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      refine ⟨a', b', ha', hb', ?_⟩
      rcases hab with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
  have hV'_min : ∀ v : V', ∃ e ∈ C₁, v ∈ e := by
    intro ⟨v, hv⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨e, heC, hve⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ V' := Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨s(x, y), heC, by simp⟩⟩
      have hy : y ∈ V' := Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨s(x, y), heC, by simp⟩⟩
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using heC⟩, ?_⟩
      simp only [Sym2.mem_iff] at hve ⊢
      rcases hve with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact ⟨hG₁_deg, hC₁_clique, hV'_min⟩

/-! ### Main Reduction Result -/

/-- Bundled canonical reduced witness produced by the `R₀ = N[0] ∪ N[1]` reduction. -/
structure ReducedWitness (Δ T : ℕ) where
  n' : ℕ
  r₀ : ℕ
  G' : SimpleGraph (Fin n')
  C' : Finset (Sym2 (Fin n'))
  hr₀_ge : 2 ≤ r₀
  hr₀_le_n' : r₀ ≤ n'
  hr₀_le_two_Δ : r₀ ≤ 2 * Δ
  hT_tight : T ≤ Δ * (r₀ - 2) + 1
  hT_bound : T ≤ (Δ - 1) * r₀ + 1
  hn'_bound : n' ≤ r₀ + (Δ - 1) * (r₀ - 2)
  hhandshaking : 2 * T ≤ n' * Δ
  hmaxDeg : MaxDegreeLe G' Δ
  hclique : IsStrongClique G' C' T
  hseed_mem : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ C'
  hR₀_in : ∀ v : Fin n', 2 ≤ v.1 → v.1 < r₀ →
    G'.Adj ⟨0, by omega⟩ v ∨ G'.Adj ⟨1, by omega⟩ v
  hR₀_out : ∀ v : Fin n', r₀ ≤ v.1 →
    ¬ G'.Adj ⟨0, by omega⟩ v ∧ ¬ G'.Adj ⟨1, by omega⟩ v
  hall_meet_R₀ : ∀ e ∈ C', ∃ u ∈ e, u.1 < r₀
  hvertex_min : ∀ v : Fin n', ∃ e ∈ C', v ∈ e
  houtside_to_S : ∀ o : Fin n', r₀ ≤ o.1 →
    ∃ s : Fin n', 2 ≤ s.1 ∧ s.1 < r₀ ∧ s(s, o) ∈ C'
  hmin_nbhd : ∀ u v : Fin n', s(u, v) ∈ C' →
    r₀ ≤ (G'.neighborFinset u ∪ G'.neighborFinset v).card

/-- Stage B: From an active-vertex graph `(G₁, C₁)` on a finite type `V`, pick a minimum-`r(e)`
    anchor edge and relabel to obtain a `ReducedWitness Δ T`. -/
private theorem reduction_from_active {V : Type*} [Fintype V] [DecidableEq V] {Δ T : ℕ} (hT : 1 ≤ T)
    (G₁ : SimpleGraph V) (hG₁_deg : MaxDegreeLe G₁ Δ)
    (C₁ : Finset (Sym2 V)) (hC₁_clique : IsStrongClique G₁ C₁ T)
    (hV_min : ∀ v : V, ∃ e ∈ C₁, v ∈ e) :
    Nonempty (ReducedWitness Δ T) := by
  have hC₁_nonempty : C₁.Nonempty := by
    have hC_ge : T ≤ C₁.card := hC₁_clique.card_ge
    exact Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀_mem, he₀_min⟩ :=
    Finset.exists_min_image C₁ (fun e => (edgeClosedNbhd G₁ e).card) hC₁_nonempty
  have he₀_edge : e₀ ∈ G₁.edgeSet := hC₁_clique.subset_edges e₀ he₀_mem
  obtain ⟨u₀, v₀, he₀_eq⟩ := sym2_exists_pair e₀
  subst he₀_eq
  have hu₀v₀ : G₁.Adj u₀ v₀ := (G₁.mem_edgeSet).mp he₀_edge
  have hu₀_ne_v₀ : u₀ ≠ v₀ := G₁.ne_of_adj hu₀v₀

  let R₀ : Finset V := G₁.neighborFinset u₀ ∪ G₁.neighborFinset v₀
  have hu₀_mem_R₀ : u₀ ∈ R₀ :=
    Finset.mem_union_right _ ((G₁.mem_neighborFinset v₀ u₀).mpr hu₀v₀.symm)
  have hv₀_mem_R₀ : v₀ ∈ R₀ :=
    Finset.mem_union_left _ ((G₁.mem_neighborFinset u₀ v₀).mpr hu₀v₀)
  have hP_sub_R₀ : ({u₀, v₀} : Finset V) ⊆ R₀ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

  have hR₀_card_eq : R₀.card = 2 + (R₀ \ {u₀, v₀}).card := by
    have hunion : (R₀ \ {u₀, v₀}) ∪ ({u₀, v₀} : Finset V) = R₀ :=
      Finset.sdiff_union_of_subset hP_sub_R₀
    have hdisj : Disjoint (R₀ \ {u₀, v₀}) ({u₀, v₀} : Finset V) := Finset.sdiff_disjoint
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_pair hu₀_ne_v₀] at hcard
    omega

  let r₀ : ℕ := 2 + (R₀ \ {u₀, v₀}).card
  let n' : ℕ := r₀ + (Finset.univ \ R₀).card
  let φ : V ≃ Fin n' := partitionEquiv R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀
  let G' : SimpleGraph (Fin n') := G₁.comap φ.symm
  let C' : Finset (Sym2 (Fin n')) := C₁.image (Sym2.map φ)

  have hr₀_eq : r₀ = R₀.card := hR₀_card_eq.symm
  have hr₀_ge : 2 ≤ r₀ := by omega
  have hr₀_le_n' : r₀ ≤ n' := by omega
  have h0_lt : 0 < n' := by omega
  have h1_lt : 1 < n' := by omega

  have hΔ_pos : 1 ≤ Δ := by
    have : 1 ≤ G₁.degree u₀ := by
      rw [← G₁.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v₀, (G₁.mem_neighborFinset u₀ v₀).mpr hu₀v₀⟩
    have := hG₁_deg u₀
    omega

  have hr₀_le_two_Δ : r₀ ≤ 2 * Δ := by
    calc r₀ = R₀.card := hr₀_eq
      _ ≤ (G₁.neighborFinset u₀).card + (G₁.neighborFinset v₀).card := Finset.card_union_le _ _
      _ = G₁.degree u₀ + G₁.degree v₀ := by
          rw [G₁.card_neighborFinset_eq_degree, G₁.card_neighborFinset_eq_degree]
      _ ≤ Δ + Δ := Nat.add_le_add (hG₁_deg u₀) (hG₁_deg v₀)
      _ = 2 * Δ := by omega

  have hφ_u₀ : φ u₀ = ⟨0, h0_lt⟩ := Fin.ext (partitionEquiv_a R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀)
  have hφ_v₀ : φ v₀ = ⟨1, h1_lt⟩ := Fin.ext (partitionEquiv_b R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀)

  have hG'_deg : MaxDegreeLe G' Δ := by
    intro v
    calc G'.degree v
        = G₁.degree (φ.symm v) := by convert degree_comap_equiv G₁ φ v
      _ ≤ Δ := hG₁_deg (φ.symm v)

  have hC'_card : C'.card = C₁.card :=
    Finset.card_image_of_injective C₁ (Sym2.map.injective φ.injective)

  have hC'_clique : IsStrongClique G' C' T := by
    have hC₁_ge : T ≤ C₁.card := hC₁_clique.card_ge
    refine ⟨by omega, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
      have hedge := hC₁_clique.subset_edges e₁ he₁
      induction e₁ using Sym2.ind with
      | _ x y =>
        simpa [G', SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using hedge
    · intro e₁ he₁ e₂ he₂
      rcases Finset.mem_image.mp he₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨f₂, hf₂, rfl⟩
      rcases hC₁_clique.pairwise_strong f₁ hf₁ f₂ hf₂ with ⟨a, b, ha, hb, hab⟩
      refine ⟨φ a, φ b, Sym2.mem_map.mpr ⟨a, ha, rfl⟩, Sym2.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
      rcases hab with rfl | h
      · exact Or.inl rfl
      · right
        simpa [G', SimpleGraph.comap_adj] using h

  have hseed_mem : s(⟨0, h0_lt⟩, ⟨1, h1_lt⟩) ∈ C' := by
    rw [← hφ_u₀, ← hφ_v₀]
    exact Finset.mem_image.mpr ⟨s(u₀, v₀), he₀_mem, by simp⟩

  have hlt_r₀_iff : ∀ v : Fin n', v.1 < r₀ ↔ φ.symm v ∈ R₀ := by
    intro v
    have h := partitionEquiv_lt_r0_iff R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀ (φ.symm v)
    simpa [φ, r₀] using h

  have hR₀_in : ∀ v : Fin n', 2 ≤ v.1 → v.1 < r₀ →
      G'.Adj ⟨0, h0_lt⟩ v ∨ G'.Adj ⟨1, h1_lt⟩ v := by
    intro v _ hlt
    have hvR : φ.symm v ∈ R₀ := (hlt_r₀_iff v).mp hlt
    simp only [R₀, Finset.mem_union, SimpleGraph.mem_neighborFinset] at hvR
    rcases hvR with h | h
    · left; simpa [G', SimpleGraph.comap_adj, ← hφ_u₀] using h
    · right; simpa [G', SimpleGraph.comap_adj, ← hφ_v₀] using h

  have hR₀_out : ∀ v : Fin n', r₀ ≤ v.1 →
      ¬ G'.Adj ⟨0, h0_lt⟩ v ∧ ¬ G'.Adj ⟨1, h1_lt⟩ v := by
    intro v hge
    have hvR : φ.symm v ∉ R₀ := fun h => by
      have := (hlt_r₀_iff v).mpr h
      omega
    simp only [R₀, Finset.mem_union, SimpleGraph.mem_neighborFinset, not_or] at hvR
    constructor
    · intro hadj
      apply hvR.1
      simpa [G', SimpleGraph.comap_adj, ← hφ_u₀] using hadj
    · intro hadj
      apply hvR.2
      simpa [G', SimpleGraph.comap_adj, ← hφ_v₀] using hadj

  have hall_meet_R₀ : ∀ e ∈ C', ∃ u ∈ e, u.1 < r₀ := by
    intro e he
    rcases hC'_clique.pairwise_strong e he _ hseed_mem with ⟨a, b, ha, hb, hab⟩
    refine ⟨a, ha, (hlt_r₀_iff a).mpr ?_⟩
    simp only [Sym2.mem_iff] at hb
    rcases hb with rfl | rfl
    · rcases hab with rfl | hadj
      · rw [← hφ_u₀, Equiv.symm_apply_apply]; exact hu₀_mem_R₀
      · refine Finset.mem_union_left _ ((G₁.mem_neighborFinset u₀ _).mpr ?_)
        have hadj' : G₁.Adj (φ.symm a) (φ.symm ⟨0, h0_lt⟩) := hadj
        rw [← hφ_u₀, Equiv.symm_apply_apply] at hadj'
        exact hadj'.symm
    · rcases hab with rfl | hadj
      · rw [← hφ_v₀, Equiv.symm_apply_apply]; exact hv₀_mem_R₀
      · refine Finset.mem_union_right _ ((G₁.mem_neighborFinset v₀ _).mpr ?_)
        have hadj' : G₁.Adj (φ.symm a) (φ.symm ⟨1, h1_lt⟩) := hadj
        rw [← hφ_v₀, Equiv.symm_apply_apply] at hadj'
        exact hadj'.symm

  have hvertex_min : ∀ v : Fin n', ∃ e ∈ C', v ∈ e := by
    intro v
    rcases hV_min (φ.symm v) with ⟨e₁, he₁, hv₁⟩
    refine ⟨Sym2.map φ e₁, Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩, ?_⟩
    exact Sym2.mem_map.mpr ⟨φ.symm v, hv₁, φ.apply_symm_apply v⟩

  have houtside_to_S : ∀ o : Fin n', r₀ ≤ o.1 →
      ∃ s : Fin n', 2 ≤ s.1 ∧ s.1 < r₀ ∧ s(s, o) ∈ C' := by
    intro o ho
    rcases hvertex_min o with ⟨e, heC, hoe⟩
    rcases hall_meet_R₀ e heC with ⟨s, hse, hs_lt⟩
    have hs_ne_o : s ≠ o := by intro h; subst h; omega
    have he_eq : e = s(s, o) := by
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hoe hse
        rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
        · exact absurd rfl hs_ne_o
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hs_ne_o
    subst he_eq
    have hadj : G'.Adj s o := (G'.mem_edgeSet).mp (hC'_clique.subset_edges _ heC)
    have hno := hR₀_out o ho
    have hs0 : s.1 ≠ 0 := by
      intro h0
      have hs_eq : s = ⟨0, h0_lt⟩ := Fin.ext h0
      subst hs_eq
      exact hno.1 hadj
    have hs1 : s.1 ≠ 1 := by
      intro h1
      have hs_eq : s = ⟨1, h1_lt⟩ := Fin.ext h1
      subst hs_eq
      exact hno.2 hadj
    exact ⟨s, by omega, hs_lt, heC⟩

  have hmin_nbhd : ∀ u v : Fin n', s(u, v) ∈ C' →
      r₀ ≤ (G'.neighborFinset u ∪ G'.neighborFinset v).card := by
    intro u v huv
    dsimp only [G']
    rw [card_union_neighborFinset_comap_equiv]
    have huv₁ : s(φ.symm u, φ.symm v) ∈ C₁ := by
      rcases Finset.mem_image.mp huv with ⟨f, hf, hfeq⟩
      induction f using Sym2.ind with
      | _ a b =>
        have hpair : s(φ a, φ b) = s(u, v) := by simpa [Sym2.map_mk] using hfeq
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hf
        · simpa [Sym2.eq_swap] using hf
    have hadj₁ : G₁.Adj (φ.symm u) (φ.symm v) :=
      (G₁.mem_edgeSet).mp (hC₁_clique.subset_edges _ huv₁)
    have hmin := he₀_min _ huv₁
    rw [edgeClosedNbhd_eq_union G₁ hu₀v₀, edgeClosedNbhd_eq_union G₁ hadj₁] at hmin
    rw [hr₀_eq]
    exact hmin

  have hn'_bound : n' ≤ r₀ + (Δ - 1) * (r₀ - 2) :=
    layout_n_bound G' C' hr₀_ge hr₀_le_n' hG'_deg hC'_clique hR₀_in houtside_to_S
  have hT_tight : T ≤ Δ * (r₀ - 2) + 1 :=
    layout_T_tight G' C' hr₀_ge hr₀_le_n' hG'_deg hC'_clique hseed_mem hR₀_out hall_meet_R₀
  have hT_bound : T ≤ (Δ - 1) * r₀ + 1 :=
    layout_T_bound hΔ_pos hr₀_ge hr₀_le_two_Δ hT_tight
  have hhandshaking : 2 * T ≤ n' * Δ :=
    layout_handshaking G' C' hG'_deg hC'_clique

  exact ⟨{
    n' := n'
    r₀ := r₀
    G' := G'
    C' := C'
    hr₀_ge := hr₀_ge
    hr₀_le_n' := hr₀_le_n'
    hr₀_le_two_Δ := hr₀_le_two_Δ
    hT_tight := hT_tight
    hT_bound := hT_bound
    hn'_bound := hn'_bound
    hhandshaking := hhandshaking
    hmaxDeg := hG'_deg
    hclique := hC'_clique
    hseed_mem := hseed_mem
    hR₀_in := hR₀_in
    hR₀_out := hR₀_out
    hall_meet_R₀ := hall_meet_R₀
    hvertex_min := hvertex_min
    houtside_to_S := houtside_to_S
    hmin_nbhd := hmin_nbhd
  }⟩

/-- **Main M1 Reduction Theorem**:
    If a simple graph `G` on `Fin N` has maximum degree `≤ Δ` and a strong clique `C` of size
    `≥ T` (`1 ≤ T`), then there exists a `ReducedWitness Δ T` on `Fin n'` with the `R₀ / S / O`
    layout and all Step 0–6 bounds. -/
theorem strong_clique_reduction {N Δ T : ℕ} (hT : 1 ≤ T)
    (G : SimpleGraph (Fin N)) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 (Fin N))) (hC : IsStrongClique G C T) :
    Nonempty (ReducedWitness Δ T) := by
  have ⟨hG₁_deg, hC₁_clique, hV'_min⟩ := restrict_active G hΔ C hC
  exact reduction_from_active hT (activeGraph G C) hG₁_deg (activeClique C) hC₁_clique hV'_min

/-- Corollary: the exact defect inequality holds on every clique edge of the reduced witness. -/
theorem reduced_defect_inequality {Δ T : ℕ} (w : ReducedWitness Δ T)
    {u v : Fin w.n'} (huv : s(u, v) ∈ w.C') :
    (Δ - w.G'.degree u) + (Δ - w.G'.degree v) +
      (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card ≤ 2 * Δ - w.r₀ :=
  defect_bound_of_union_ge w.G' w.hmaxDeg (w.hmin_nbhd u v huv)

/-- Corollary: global minimum degree bound `w.r₀ - Δ ≤ w.G'.degree v` for every vertex `v`. -/
theorem reduced_min_degree {Δ T : ℕ} (w : ReducedWitness Δ T) (v : Fin w.n') :
    w.r₀ - Δ ≤ w.G'.degree v := by
  rcases w.hvertex_min v with ⟨e, heC, hve⟩
  obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
  have hdef := reduced_defect_inequality w heC
  have hx := w.hmaxDeg x
  have hy := w.hmaxDeg y
  have hr₀ := w.hr₀_le_two_Δ
  simp only [Sym2.mem_iff] at hve
  rcases hve with rfl | rfl <;> omega

/-- Arithmetic specialization for `Δ = 5, T = 30`: every reduced witness has `r₀ ∈ {8, 9, 10}`
    and `12 ≤ n' ≤ r₀ + 4 * (r₀ - 2)`. -/
theorem reduced_bounds_5_30 (w : ReducedWitness 5 30) :
    (w.r₀ = 8 ∨ w.r₀ = 9 ∨ w.r₀ = 10) ∧ 12 ≤ w.n' ∧ w.n' ≤ w.r₀ + 4 * (w.r₀ - 2) := by
  have h1 := w.hr₀_ge
  have h2 := w.hr₀_le_two_Δ
  have h3 := w.hT_bound
  have h4 := w.hn'_bound
  have h5 := w.hhandshaking
  omega

#print axioms strong_clique_reduction
#print axioms reduced_bounds_5_30

end Erdos149
