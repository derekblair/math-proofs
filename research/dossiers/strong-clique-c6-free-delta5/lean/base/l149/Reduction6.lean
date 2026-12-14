/-
  Erdős Problem #149 — Round 2 Reduction with Tertiary Anchor Choice (L-B / M5)

  Extends `Reduction.lean` (without modifying it) by choosing the anchor edge `e₀ = s(0, 1) ∈ C₁`
  to minimize `r(e) = |N[u] ∪ N[v]|` and, among minimizers, maximize
  `σ_C(e) = deg_C(u) + deg_C(v)`, oriented with `deg_C(0) ≥ deg_C(1)`.
  Produces `ReducedWitness6 Δ T` extending `ReducedWitness Δ T`.
-/

import Reduction

open scoped Classical
open SimpleGraph Finset

namespace Erdos149

/-! ### Clique Degree and Tertiary Anchor Score -/

/-- Clique degree of vertex `u` in `C : Finset (Sym2 V)`. -/
noncomputable def cliqueDeg {V : Type*} [Fintype V] [DecidableEq V] (C : Finset (Sym2 V)) (u : V) : ℕ :=
  (C.filter fun e => u ∈ e).card

/-- Sum of clique degrees over endpoints of `e` (equals `deg_C u + deg_C v` for `u ≠ v`). -/
noncomputable def edgeSigmaC {V : Type*} [Fintype V] [DecidableEq V] (C : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  (Finset.univ.filter fun w : V => w ∈ e).sum (cliqueDeg C)

lemma edgeSigmaC_pair {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) {u v : V} (huv : u ≠ v) :
    edgeSigmaC C s(u, v) = cliqueDeg C u + cliqueDeg C v := by
  unfold edgeSigmaC
  have hset : (Finset.univ.filter fun w : V => w ∈ s(u, v)) = ({u, v} : Finset V) := by
    ext w
    simp [Sym2.mem_iff]
  rw [hset, Finset.sum_pair huv]

lemma cliqueDeg_image_equiv {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (C : Finset (Sym2 V)) (φ : V ≃ W) (w : W) :
    cliqueDeg (C.image (Sym2.map φ)) w = cliqueDeg C (φ.symm w) := by
  unfold cliqueDeg
  refine Finset.card_bij (fun e _ => Sym2.map φ.symm e) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heC, hw⟩
    rcases Finset.mem_image.mp heC with ⟨e₁, he₁, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · convert he₁ using 1
      induction e₁ using Sym2.ind with
      | _ x y => simp
    · rw [Sym2.mem_map] at hw
      rcases hw with ⟨x, hx, rfl⟩
      simpa using hx
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective φ.symm.injective h
  · intro e₁ he₁
    rcases Finset.mem_filter.mp he₁ with ⟨he₁C, hφ⟩
    refine ⟨Sym2.map φ e₁, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e₁, he₁C, rfl⟩, ?_⟩, ?_⟩
    · exact Sym2.mem_map.mpr ⟨φ.symm w, hφ, φ.apply_symm_apply w⟩
    · induction e₁ using Sym2.ind with
      | _ x y => simp

/-! ### Partition Relabelling Equivalence (self-contained mirror for `ReducedWitness6`) -/

private def finSumEquiv6 (m k : ℕ) : Fin m ⊕ Fin k ≃ Fin (m + k) where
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

private noncomputable def pairEquivFin2_6 {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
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

private noncomputable def splitThreeEquiv6 {α : Type*} [Fintype α] [DecidableEq α]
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

private noncomputable def partitionEquiv6 {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) :
    α ≃ Fin ((2 + (R₀ \ {a, b}).card) + (Finset.univ \ R₀).card) :=
  (splitThreeEquiv6 R₀ ha hb).trans
    (((Equiv.sumCongr (pairEquivFin2_6 hab)
        ((Fintype.equivFin (R₀ \ {a, b} : Finset α)).trans
          (finCongr (Fintype.card_coe (R₀ \ {a, b})))))
      |>.trans (finSumEquiv6 2 (R₀ \ {a, b}).card))
      |>.sumCongr
        ((Fintype.equivFin (Finset.univ \ R₀ : Finset α)).trans
          (finCongr (Fintype.card_coe (Finset.univ \ R₀))))
      |>.trans (finSumEquiv6 (2 + (R₀ \ {a, b}).card) (Finset.univ \ R₀).card))

private lemma partitionEquiv6_a {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) :
    (partitionEquiv6 R₀ hab ha hb a).1 = 0 := by
  simp [partitionEquiv6, splitThreeEquiv6, pairEquivFin2_6, finSumEquiv6]

private lemma partitionEquiv6_b {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) :
    (partitionEquiv6 R₀ hab ha hb b).1 = 1 := by
  simp [partitionEquiv6, splitThreeEquiv6, pairEquivFin2_6, finSumEquiv6, hab.symm]

private lemma partitionEquiv6_lt_r0_iff {α : Type*} [Fintype α] [DecidableEq α]
    (R₀ : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ R₀) (hb : b ∈ R₀) (v : α) :
    (partitionEquiv6 R₀ hab ha hb v).1 < 2 + (R₀ \ {a, b}).card ↔ v ∈ R₀ := by
  simp only [partitionEquiv6, Equiv.trans_apply, Equiv.sumCongr_apply, splitThreeEquiv6,
    Equiv.coe_fn_mk]
  by_cases hvP : v ∈ ({a, b} : Finset α)
  · simp only [dif_pos hvP, Sum.map_inl, Equiv.trans_apply, Equiv.sumCongr_apply,
      finSumEquiv6, Equiv.coe_fn_mk]
    have hvR : v ∈ R₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvP
      rcases hvP with rfl | rfl <;> assumption
    have hlt : ((pairEquivFin2_6 hab) ⟨v, hvP⟩).1 < 2 := ((pairEquivFin2_6 hab) ⟨v, hvP⟩).2
    constructor <;> intro _
    · exact hvR
    · omega
  · by_cases hvR : v ∈ R₀
    · simp only [dif_neg hvP, dif_pos hvR, Sum.map_inl, Sum.map_inr, Equiv.trans_apply,
        Equiv.sumCongr_apply, finSumEquiv6, Equiv.coe_fn_mk]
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
        finSumEquiv6, Equiv.coe_fn_mk]
      constructor <;> intro h
      · omega
      · exact absurd h hvR

/-! ### Counting Helpers for `ReducedWitness6` -/

private lemma card_filter_S6 {n r₀ : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n) :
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

private lemma card_filter_O6 {n r₀ : ℕ} (hr₀_le : r₀ ≤ n) :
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

private lemma layout_n_bound6 {n r₀ Δ T : ℕ}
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
  have hS_card : S.card = r₀ - 2 := card_filter_S6 hr₀_ge hr₀_le
  have hO_card : O.card = n - r₀ := card_filter_O6 hr₀_le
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

private lemma layout_T_tight6 {n r₀ Δ T : ℕ}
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
  have hS_card : S.card = r₀ - 2 := card_filter_S6 hr₀_ge hr₀_le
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

private lemma layout_T_bound6 {r₀ Δ T : ℕ} (hΔ_pos : 1 ≤ Δ) (hr₀_ge : 2 ≤ r₀)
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

private lemma layout_handshaking6 {n Δ T : ℕ}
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

private noncomputable def activeVerts6 {V : Type*} [Fintype V] (C : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ C, v ∈ e

private def activeGraph6 {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    SimpleGraph (activeVerts6 C) :=
  G.induce (activeVerts6 C : Set V)

private noncomputable def activeClique6 {V : Type*} [Fintype V] (C : Finset (Sym2 V)) :
    Finset (Sym2 (activeVerts6 C)) :=
  Finset.univ.filter fun e => Sym2.map Subtype.val e ∈ C

lemma restrict_active6_inv (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP_ind : ∀ {W : Type} {H : SimpleGraph W} (S : Finset W), P H → P (H.induce (S : Set W)))
    {V : Type} [Fintype V] {Δ T : ℕ}
    (G : SimpleGraph V) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 V)) (hC : IsStrongClique G C T) (hPG : P G) :
    MaxDegreeLe (activeGraph6 G C) Δ ∧
    IsStrongClique (activeGraph6 G C) (activeClique6 C) T ∧
    (∀ v : activeVerts6 C, ∃ e ∈ activeClique6 C, v ∈ e) ∧
    P (activeGraph6 G C) := by
  let V' := activeVerts6 C
  let G₁ := activeGraph6 G C
  let C₁ := activeClique6 C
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
        simpa [G₁, activeGraph6, SimpleGraph.mem_edgeSet] using hedge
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
  exact ⟨hG₁_deg, hC₁_clique, hV'_min, hP_ind (activeVerts6 C) hPG⟩

private lemma restrict_active6 {V : Type} [Fintype V] {Δ T : ℕ}
    (G : SimpleGraph V) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 V)) (hC : IsStrongClique G C T) :
    MaxDegreeLe (activeGraph6 G C) Δ ∧
    IsStrongClique (activeGraph6 G C) (activeClique6 C) T ∧
    (∀ v : activeVerts6 C, ∃ e ∈ activeClique6 C, v ∈ e) :=
  let h := restrict_active6_inv (fun _ => True) (fun _ _ => trivial) G hΔ C hC trivial
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ### `ReducedWitness6` with Tertiary Anchor Maximization & Orientation -/

/-- Extended `ReducedWitness` whose anchor `s(0, 1) ∈ C'` minimizes `r(e) = |N[u] ∪ N[v]|`
    and, among minimizers, maximizes `σ_C(e) = deg_C(u) + deg_C(v)`, oriented with
    `deg_C(0) ≥ deg_C(1)`. -/
structure ReducedWitness6 (Δ T : ℕ) extends ReducedWitness Δ T where
  hmax_sigmaC : ∀ u v : Fin n', s(u, v) ∈ C' →
    (G'.neighborFinset u ∪ G'.neighborFinset v).card = r₀ →
    cliqueDeg C' u + cliqueDeg C' v ≤
      cliqueDeg C' ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ +
      cliqueDeg C' ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hseed_orient :
    cliqueDeg C' ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ≤
    cliqueDeg C' ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩

theorem reduction6_from_active_inv (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP_comap : ∀ {W₁ W₂ : Type} {H : SimpleGraph W₁} (e : W₁ ≃ W₂), P H → P (H.comap e.symm))
    {V : Type} [Fintype V] [DecidableEq V] {Δ T : ℕ} (hT : 1 ≤ T)
    (G₁ : SimpleGraph V) (hG₁_deg : MaxDegreeLe G₁ Δ)
    (C₁ : Finset (Sym2 V)) (hC₁_clique : IsStrongClique G₁ C₁ T)
    (hV_min : ∀ v : V, ∃ e ∈ C₁, v ∈ e) (hPG₁ : P G₁) :
    ∃ w : ReducedWitness6 Δ T, P w.G' := by
  have hC₁_nonempty : C₁.Nonempty := by
    have hC_ge : T ≤ C₁.card := hC₁_clique.card_ge
    exact Finset.card_pos.mp (by omega)
  obtain ⟨e_min, he_min_mem, he_min⟩ :=
    Finset.exists_min_image C₁ (fun e => (edgeClosedNbhd G₁ e).card) hC₁_nonempty
  let C_min : Finset (Sym2 V) :=
    C₁.filter fun e => (edgeClosedNbhd G₁ e).card = (edgeClosedNbhd G₁ e_min).card
  have hC_min_nonempty : C_min.Nonempty :=
    ⟨e_min, Finset.mem_filter.mpr ⟨he_min_mem, rfl⟩⟩
  obtain ⟨e₀, he₀_min_mem, he₀_max⟩ :=
    Finset.exists_max_image C_min (edgeSigmaC C₁) hC_min_nonempty
  have he₀_mem : e₀ ∈ C₁ := (Finset.mem_filter.mp he₀_min_mem).1
  have he₀_card : (edgeClosedNbhd G₁ e₀).card = (edgeClosedNbhd G₁ e_min).card :=
    (Finset.mem_filter.mp he₀_min_mem).2
  have he₀_min : ∀ e ∈ C₁, (edgeClosedNbhd G₁ e₀).card ≤ (edgeClosedNbhd G₁ e).card := by
    intro e he
    rw [he₀_card]
    exact he_min e he
  have he₀_edge : e₀ ∈ G₁.edgeSet := hC₁_clique.subset_edges e₀ he₀_mem
  obtain ⟨u₁, v₁, he₀_eq⟩ := sym2_exists_pair e₀
  -- Orient (u₀, v₀) so that cliqueDeg C₁ v₀ ≤ cliqueDeg C₁ u₀
  let u₀ : V := if cliqueDeg C₁ v₁ ≤ cliqueDeg C₁ u₁ then u₁ else v₁
  let v₀ : V := if cliqueDeg C₁ v₁ ≤ cliqueDeg C₁ u₁ then v₁ else u₁
  have hpair_eq : s(u₀, v₀) = e₀ := by
    dsimp [u₀, v₀]
    split_ifs
    · exact he₀_eq.symm
    · exact (Sym2.eq_swap.trans he₀_eq.symm)
  have hdeg_orient : cliqueDeg C₁ v₀ ≤ cliqueDeg C₁ u₀ := by
    dsimp [u₀, v₀]
    split_ifs with h
    · exact h
    · omega
  have he₀_mem' : s(u₀, v₀) ∈ C₁ := hpair_eq.symm ▸ he₀_mem
  have hu₀v₀ : G₁.Adj u₀ v₀ := (G₁.mem_edgeSet).mp (hC₁_clique.subset_edges _ he₀_mem')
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
  let φ : V ≃ Fin n' := partitionEquiv6 R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀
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

  have hφ_u₀ : φ u₀ = ⟨0, h0_lt⟩ := Fin.ext (partitionEquiv6_a R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀)
  have hφ_v₀ : φ v₀ = ⟨1, h1_lt⟩ := Fin.ext (partitionEquiv6_b R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀)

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
    exact Finset.mem_image.mpr ⟨s(u₀, v₀), he₀_mem', by simp⟩

  have hlt_r₀_iff : ∀ v : Fin n', v.1 < r₀ ↔ φ.symm v ∈ R₀ := by
    intro v
    have h := partitionEquiv6_lt_r0_iff R₀ hu₀_ne_v₀ hu₀_mem_R₀ hv₀_mem_R₀ (φ.symm v)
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

  have hc'_pullback : ∀ u v : Fin n', s(u, v) ∈ C' → s(φ.symm u, φ.symm v) ∈ C₁ := by
    intro u v huv
    rcases Finset.mem_image.mp huv with ⟨f, hf, hfeq⟩
    induction f using Sym2.ind with
    | _ a b =>
      have hpair : s(φ a, φ b) = s(u, v) := by simpa [Sym2.map_mk] using hfeq
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hf
      · simpa [Sym2.eq_swap] using hf

  have hmin_nbhd : ∀ u v : Fin n', s(u, v) ∈ C' →
      r₀ ≤ (G'.neighborFinset u ∪ G'.neighborFinset v).card := by
    intro u v huv
    dsimp only [G']
    rw [card_union_neighborFinset_comap_equiv]
    have huv₁ := hc'_pullback u v huv
    have hadj₁ : G₁.Adj (φ.symm u) (φ.symm v) :=
      (G₁.mem_edgeSet).mp (hC₁_clique.subset_edges _ huv₁)
    have hmin := he₀_min _ huv₁
    rw [← hpair_eq, edgeClosedNbhd_eq_union G₁ hu₀v₀, edgeClosedNbhd_eq_union G₁ hadj₁] at hmin
    rw [hr₀_eq]
    exact hmin

  have hmax_sigmaC : ∀ u v : Fin n', s(u, v) ∈ C' →
      (G'.neighborFinset u ∪ G'.neighborFinset v).card = r₀ →
      cliqueDeg C' u + cliqueDeg C' v ≤
        cliqueDeg C' ⟨0, h0_lt⟩ + cliqueDeg C' ⟨1, h1_lt⟩ := by
    intro u v huv hcard
    have huv₁ := hc'_pullback u v huv
    have hadj₁ : G₁.Adj (φ.symm u) (φ.symm v) :=
      (G₁.mem_edgeSet).mp (hC₁_clique.subset_edges _ huv₁)
    have hne₁ : φ.symm u ≠ φ.symm v := G₁.ne_of_adj hadj₁
    have hcard₁ : (edgeClosedNbhd G₁ s(φ.symm u, φ.symm v)).card = (edgeClosedNbhd G₁ e_min).card := by
      rw [edgeClosedNbhd_eq_union G₁ hadj₁]
      dsimp only [G'] at hcard
      rw [card_union_neighborFinset_comap_equiv] at hcard
      have hR₀_min : R₀.card = (edgeClosedNbhd G₁ e_min).card := by
        rw [← he₀_card, ← hpair_eq, edgeClosedNbhd_eq_union G₁ hu₀v₀]
      rw [hr₀_eq, hR₀_min] at hcard
      exact hcard
    have hmem_min : s(φ.symm u, φ.symm v) ∈ C_min :=
      Finset.mem_filter.mpr ⟨huv₁, hcard₁⟩
    have hle_sig := he₀_max _ hmem_min
    rw [← hpair_eq, edgeSigmaC_pair C₁ hu₀_ne_v₀, edgeSigmaC_pair C₁ hne₁] at hle_sig
    rw [cliqueDeg_image_equiv C₁ φ u, cliqueDeg_image_equiv C₁ φ v,
        cliqueDeg_image_equiv C₁ φ ⟨0, h0_lt⟩, cliqueDeg_image_equiv C₁ φ ⟨1, h1_lt⟩]
    have h0' : φ.symm ⟨0, h0_lt⟩ = u₀ := by rw [← hφ_u₀, Equiv.symm_apply_apply]
    have h1' : φ.symm ⟨1, h1_lt⟩ = v₀ := by rw [← hφ_v₀, Equiv.symm_apply_apply]
    rw [h0', h1']
    exact hle_sig

  have hseed_orient :
      cliqueDeg C' ⟨1, h1_lt⟩ ≤ cliqueDeg C' ⟨0, h0_lt⟩ := by
    rw [cliqueDeg_image_equiv C₁ φ ⟨0, h0_lt⟩, cliqueDeg_image_equiv C₁ φ ⟨1, h1_lt⟩]
    have h0' : φ.symm ⟨0, h0_lt⟩ = u₀ := by rw [← hφ_u₀, Equiv.symm_apply_apply]
    have h1' : φ.symm ⟨1, h1_lt⟩ = v₀ := by rw [← hφ_v₀, Equiv.symm_apply_apply]
    rw [h0', h1']
    exact hdeg_orient

  have hn'_bound : n' ≤ r₀ + (Δ - 1) * (r₀ - 2) :=
    layout_n_bound6 G' C' hr₀_ge hr₀_le_n' hG'_deg hC'_clique hR₀_in houtside_to_S
  have hT_tight : T ≤ Δ * (r₀ - 2) + 1 :=
    layout_T_tight6 G' C' hr₀_ge hr₀_le_n' hG'_deg hC'_clique hseed_mem hR₀_out hall_meet_R₀
  have hT_bound : T ≤ (Δ - 1) * r₀ + 1 :=
    layout_T_bound6 hΔ_pos hr₀_ge hr₀_le_two_Δ hT_tight
  have hhandshaking : 2 * T ≤ n' * Δ :=
    layout_handshaking6 G' C' hG'_deg hC'_clique

  refine ⟨{
    toReducedWitness := {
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
    }
    hmax_sigmaC := hmax_sigmaC
    hseed_orient := hseed_orient
  }, hP_comap φ hPG₁⟩

private theorem reduction6_from_active {V : Type} [Fintype V] [DecidableEq V] {Δ T : ℕ} (hT : 1 ≤ T)
    (G₁ : SimpleGraph V) (hG₁_deg : MaxDegreeLe G₁ Δ)
    (C₁ : Finset (Sym2 V)) (hC₁_clique : IsStrongClique G₁ C₁ T)
    (hV_min : ∀ v : V, ∃ e ∈ C₁, v ∈ e) :
    Nonempty (ReducedWitness6 Δ T) :=
  let ⟨w, _⟩ := reduction6_from_active_inv (fun _ => True) (fun _ _ => trivial)
    hT G₁ hG₁_deg C₁ hC₁_clique hV_min trivial
  ⟨w⟩

/-- `P`-preserving version of `strong_clique_reduction6` for any hereditary, isomorphism-invariant
    graph property `P` (such as `C6Free`). -/
theorem strong_clique_reduction6_inv
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP_ind : ∀ {W : Type} {H : SimpleGraph W} (S : Finset W), P H → P (H.induce (S : Set W)))
    (hP_comap : ∀ {W₁ W₂ : Type} {H : SimpleGraph W₁} (e : W₁ ≃ W₂), P H → P (H.comap e.symm))
    {N Δ T : ℕ} (hT : 1 ≤ T)
    (G : SimpleGraph (Fin N)) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 (Fin N))) (hC : IsStrongClique G C T) (hPG : P G) :
    ∃ w : ReducedWitness6 Δ T, P w.G' := by
  have ⟨hG₁_deg, hC₁_clique, hV'_min, hPG₁⟩ := restrict_active6_inv P hP_ind G hΔ C hC hPG
  exact reduction6_from_active_inv P hP_comap hT (activeGraph6 G C) hG₁_deg (activeClique6 C) hC₁_clique hV'_min hPG₁

/-- **Round-2 Structural Reduction Theorem (L-B + tertiary anchor)**:
    Every finite simple graph `G` with `MaxDegreeLe G Δ` and `IsStrongClique G C T` (`1 ≤ T`)
    reduces to a `ReducedWitness6 Δ T`. -/
theorem strong_clique_reduction6 {N Δ T : ℕ} (hT : 1 ≤ T)
    (G : SimpleGraph (Fin N)) (hΔ : MaxDegreeLe G Δ)
    (C : Finset (Sym2 (Fin N))) (hC : IsStrongClique G C T) :
    Nonempty (ReducedWitness6 Δ T) := by
  have ⟨hG₁_deg, hC₁_clique, hV'_min⟩ := restrict_active6 G hΔ C hC
  exact reduction6_from_active hT (activeGraph6 G C) hG₁_deg (activeClique6 C) hC₁_clique hV'_min

#print axioms strong_clique_reduction6

end Erdos149
