/-
  Erdős Problem #149 — Round 2 Structural Lemmas (L-B, L-3, L-4, L-6 / M5)

  Formalizes for `ReducedWitness Δ T` / `ReducedWitness6 Δ T`:
  - L-B (`lemmaB_defect`, `lemmaB_min_deg`): B0/B1 neighborhood defect inequality and minimum degree.
  - L-3 (`lemma3_budget_eq`, `lemma3_card_le`, `lemma3_master_budget`, `lemma3_r0_bounds_6_46`):
        exact master budget identity `a_S + s_S + nonCliqueR0 + |C'| = Δ * (r₀ - 2) + 1`,
        forcing `r₀ ∈ {10, 11, 12}` for `Δ = 6, T = 46`.
  - L-4 (`lemma4_b_all_eq`, `lemma4_O_bound`, `lemma4_bounds_6_46`):
        2-hop bound `|O| ≤ (Δ + 1) + (Δ - 3) * (x + k)` with `k * |O| ≤ b_all`, `x ≤ min (Δ - 2) a_S`,
        concluding `n' ≤ 29 / 33 / 34` for `r₀ = 10 / 11 / 12` at `Δ = 6, T = 46`.
  - L-6 (`lemma6_regular`, `lemma6_degC_bound`, `lemma6_cauchy_schwarz`):
        at `r₀ = 2 * Δ`, `G'` is `Δ`-regular, clique edges have 0 common neighbors,
        `deg_C u + deg_C v ≤ k₀ + k₁ + 2` for all `s(u, v) ∈ C'`, and `(k₀ + k₁ + 2) * n' ≥ 4 * T`.
-/

import Reduction6
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

open scoped Classical
open SimpleGraph Finset

namespace Erdos149

/-! ### Part L-B: B0/B1 Defect Inequality & Minimum Degree -/

theorem lemmaB_defect {Δ T : ℕ} (w : ReducedWitness6 Δ T)
    {u v : Fin w.n'} (huv : s(u, v) ∈ w.C') :
    (Δ - w.G'.degree u) + (Δ - w.G'.degree v) +
      (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card ≤ 2 * Δ - w.r₀ :=
  reduced_defect_inequality w.toReducedWitness huv

theorem lemmaB_min_deg {Δ T : ℕ} (w : ReducedWitness6 Δ T) (v : Fin w.n') :
    w.r₀ - Δ ≤ w.G'.degree v :=
  reduced_min_degree w.toReducedWitness v

/-! ### Part L-3: Master Budget Identity & `r₀ ≥ 10` for `Δ = 6, T = 46` -/

noncomputable def S_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  Finset.univ.filter fun s => 2 ≤ s.1 ∧ s.1 < w.r₀

noncomputable def O_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  Finset.univ.filter fun o => w.r₀ ≤ o.1

noncomputable def a_S {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w).card

noncomputable def s_S (Δ : ℕ) {T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  ∑ s ∈ S_set w, (Δ - w.G'.degree s)

noncomputable def edgesMeetR0 {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Sym2 (Fin w.n')) :=
  w.G'.edgeFinset.filter fun e => ∃ v ∈ e, v.1 < w.r₀

noncomputable def nonCliqueR0 {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (edgesMeetR0 w \ w.C').card

lemma S_set_card {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S_set w).card = w.r₀ - 2 := by
  have hr₀_ge := w.hr₀_ge
  have hr₀_le := w.hr₀_le_n'
  unfold S_set
  rw [← Fintype.card_fin (w.r₀ - 2), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (s : Fin w.n') (hs : s ∈ Finset.univ.filter fun s : Fin w.n' => 2 ≤ s.1 ∧ s.1 < w.r₀) =>
      (⟨s.1 - 2, by have := (Finset.mem_filter.mp hs).2; omega⟩ : Fin (w.r₀ - 2)))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s₁ hs₁ s₂ hs₂ h
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.1 + 2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

lemma O_set_card {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (O_set w).card = w.n' - w.r₀ := by
  have hr₀_le := w.hr₀_le_n'
  unfold O_set
  rw [← Fintype.card_fin (w.n' - w.r₀), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (o : Fin w.n') (ho : o ∈ Finset.univ.filter fun o : Fin w.n' => w.r₀ ≤ o.1) =>
      (⟨o.1 - w.r₀, by have := (Finset.mem_filter.mp ho).2; omega⟩ : Fin (w.n' - w.r₀)))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro o₁ ho₁ o₂ ho₂ h
    have h1 := (Finset.mem_filter.mp ho₁).2
    have h2 := (Finset.mem_filter.mp ho₂).2
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨j.1 + w.r₀, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

private lemma clique_sub_edgesMeetR0 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    w.C' ⊆ edgesMeetR0 w := by
  intro e he
  refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (w.hclique.subset_edges e he), ?_⟩
  exact w.hall_meet_R₀ e he

private lemma degree_eq_card_edgeFinset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    G.degree v = (G.edgeFinset.filter fun e => v ∈ e).card := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hu, by simp⟩
  · intro u₁ _ u₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hve⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
    have hadj : G.Adj x y := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
    simp only [Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact ⟨y, (G.mem_neighborFinset v y).mpr hadj, rfl⟩
    · exact ⟨x, (G.mem_neighborFinset v x).mpr hadj.symm, Sym2.eq_swap⟩

private lemma double_count_bipartite {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidablePred (fun p : α × β => R p.1 p.2)]
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] (f : α → ℕ) :
    ∑ a ∈ A, ∑ _b ∈ B.filter (R a), f a = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => R a b), f a := by
  calc ∑ a ∈ A, ∑ _b ∈ B.filter (R a), f a
      = ∑ a ∈ A, ∑ b ∈ B, if R a b then f a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ b ∈ B, ∑ a ∈ A, if R a b then f a else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ a ∈ A.filter (fun a => R a b), f a := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter]

/-- Exact Lemma 3 double-counting identity:
    `a_S + s_S + nonCliqueR0 + |C'| = Δ * (r₀ - 2) + 1`. -/
theorem lemma3_budget_eq {Δ T : ℕ} (w : ReducedWitness Δ T) :
    a_S w + s_S Δ w + nonCliqueR0 w + w.C'.card = Δ * (w.r₀ - 2) + 1 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let seed : Sym2 (Fin w.n') := s(⟨0, h0_lt⟩, ⟨1, h1_lt⟩)
  have hseed_mem : seed ∈ edgesMeetR0 w := clique_sub_edgesMeetR0 w w.hseed_mem
  have hS_sub_meet : ∀ s ∈ S_set w, ∀ e ∈ w.G'.edgeFinset, s ∈ e → e ∈ edgesMeetR0 w := by
    intro s hs e he hse
    have hs_lt : s.1 < w.r₀ := (Finset.mem_filter.mp hs).2.2
    exact Finset.mem_filter.mpr ⟨he, ⟨s, hse, hs_lt⟩⟩
  -- 1. Sum of degrees over S equals sum over edgesMeetR0 of #{endpoints in S}
  have hsum_deg :
      ∑ s ∈ S_set w, w.G'.degree s =
        ∑ e ∈ edgesMeetR0 w, ((S_set w).filter fun s => s ∈ e).card := by
    calc ∑ s ∈ S_set w, w.G'.degree s
        = ∑ s ∈ S_set w, ((edgesMeetR0 w).filter fun e => s ∈ e).card := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [degree_eq_card_edgeFinset_filter]
            congr 1
            ext e
            simp only [Finset.mem_filter, edgesMeetR0]
            constructor
            · rintro ⟨he, hse⟩; exact ⟨⟨he, ⟨s, hse, (Finset.mem_filter.mp hs).2.2⟩⟩, hse⟩
            · rintro ⟨⟨he, _⟩, hse⟩; exact ⟨he, hse⟩
      _ = ∑ s ∈ S_set w, ∑ _e ∈ (edgesMeetR0 w).filter (fun e => s ∈ e), 1 := by
            simp
      _ = ∑ e ∈ edgesMeetR0 w, ∑ _s ∈ (S_set w).filter (fun s => s ∈ e), 1 :=
            double_count_bipartite (S_set w) (edgesMeetR0 w) (fun s e => s ∈ e) (fun _ => 1)
      _ = ∑ e ∈ edgesMeetR0 w, ((S_set w).filter fun s => s ∈ e).card := by
            simp
  -- 2. Pointwise identity on edgesMeetR0
  have hpt : ∀ e ∈ edgesMeetR0 w,
      ((S_set w).filter fun s => s ∈ e).card + (if e = seed then 1 else 0) =
        1 + (if ∀ v ∈ e, v ∈ S_set w then 1 else 0) := by
    intro e he
    have heG : e ∈ w.G'.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    have hmeet : ∃ v ∈ e, v.1 < w.r₀ := (Finset.mem_filter.mp he).2
    obtain ⟨u, v, rfl⟩ := sym2_exists_pair e
    have hadj : w.G'.Adj u v := (w.G'.mem_edgeSet).mp heG
    have huv : u ≠ v := w.G'.ne_of_adj hadj
    have hcard_S :
        ((S_set w).filter fun s => s ∈ s(u, v)).card =
          (if u ∈ S_set w then 1 else 0) + (if v ∈ S_set w then 1 else 0) := by
      have hset : (S_set w).filter (fun s => s ∈ s(u, v)) =
          ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) := by
        ext s; simp [Sym2.mem_iff, and_comm]
      rw [hset]
      by_cases hu : u ∈ S_set w <;> by_cases hv : v ∈ S_set w
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = {u, v} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [this, Finset.card_pair huv, if_pos hu, if_pos hv]
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = {u} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩; rfl; exact absurd hs hv
          · rintro rfl; exact ⟨Or.inl rfl, hu⟩
        rw [this, Finset.card_singleton, if_pos hu, if_neg hv]
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = {v} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hs⟩; exact absurd hs hu; rfl
          · rintro rfl; exact ⟨Or.inr rfl, hv⟩
        rw [this, Finset.card_singleton, if_neg hu, if_pos hv]
      · have : ({u, v} : Finset (Fin w.n')).filter (fun s => s ∈ S_set w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption
        rw [this, Finset.card_empty, if_neg hu, if_neg hv]
    have hforall : (∀ x ∈ s(u, v), x ∈ S_set w) ↔ (u ∈ S_set w ∧ v ∈ S_set w) := by
      simp [Sym2.mem_iff]
    rw [hcard_S]
    by_cases hsd : s(u, v) = seed
    · have hu01 : u.1 < 2 ∧ v.1 < 2 := by
        rw [Sym2.eq_iff] at hsd
        rcases hsd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have huS : u ∉ S_set w := by simp [S_set]; omega
      have hvS : v ∉ S_set w := by simp [S_set]; omega
      have hall : ¬ (∀ x ∈ s(u, v), x ∈ S_set w) := by rw [hforall]; exact fun h => huS h.1
      rw [if_pos hsd, if_neg huS, if_neg hvS, if_neg hall]
    · have hnot01 : ¬ (u.1 < 2 ∧ v.1 < 2) := by
        intro ⟨hu2, hv2⟩
        apply hsd
        have hne_val : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        by_cases hu0 : u.1 = 0
        · have hv1 : v.1 = 1 := by omega
          have : u = ⟨0, h0_lt⟩ := Fin.ext hu0
          have : v = ⟨1, h1_lt⟩ := Fin.ext hv1
          subst_vars; rfl
        · have hu1 : u.1 = 1 := by omega
          have hv0 : v.1 = 0 := by omega
          have : u = ⟨1, h1_lt⟩ := Fin.ext hu1
          have : v = ⟨0, h0_lt⟩ := Fin.ext hv0
          subst_vars; exact Sym2.eq_swap
      have horS : u ∈ S_set w ∨ v ∈ S_set w := by
        rcases hmeet with ⟨z, hz, hz_lt⟩
        simp only [Sym2.mem_iff] at hz
        rcases hz with hzu | hzv
        · rw [hzu] at hz_lt
          by_cases hu2 : 2 ≤ u.1
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2, hz_lt⟩)
          · have hv_lt : v.1 < w.r₀ := by
              by_contra hv_ge
              push Not at hv_ge
              have hno := w.hR₀_out v hv_ge
              by_cases hu0 : u.1 = 0
              · exact hno.1 ((Fin.ext hu0 : u = ⟨0, h0_lt⟩) ▸ hadj)
              · exact hno.2 ((Fin.ext (by dsimp; omega) : u = ⟨1, h1_lt⟩) ▸ hadj)
            exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hv_lt⟩)
        · rw [hzv] at hz_lt
          by_cases hv2 : 2 ≤ v.1
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, hz_lt⟩)
          · have hu_lt : u.1 < w.r₀ := by
              by_contra hu_ge
              push Not at hu_ge
              have hno := w.hR₀_out u hu_ge
              by_cases hv0 : v.1 = 0
              · exact hno.1 ((Fin.ext hv0 : v = ⟨0, h0_lt⟩) ▸ hadj.symm)
              · exact hno.2 ((Fin.ext (by dsimp; omega) : v = ⟨1, h1_lt⟩) ▸ hadj.symm)
            exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hu_lt⟩)
      rw [if_neg hsd]
      by_cases huS : u ∈ S_set w <;> by_cases hvS : v ∈ S_set w
      · have hall : ∀ x ∈ s(u, v), x ∈ S_set w := hforall.mpr ⟨huS, hvS⟩
        rw [if_pos huS, if_pos hvS, if_pos hall]
      · have hall : ¬ (∀ x ∈ s(u, v), x ∈ S_set w) := by rw [hforall]; exact fun h => hvS h.2
        rw [if_pos huS, if_neg hvS, if_neg hall]
      · have hall : ¬ (∀ x ∈ s(u, v), x ∈ S_set w) := by rw [hforall]; exact fun h => huS h.1
        rw [if_neg huS, if_pos hvS, if_neg hall]
      · exfalso; rcases horS with h | h <;> contradiction
  -- 3. Sum hpt over edgesMeetR0
  have hsum_pt := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
  have hsum_seed : (∑ e ∈ edgesMeetR0 w, if e = seed then 1 else 0) = 1 := by
    simp [hseed_mem]
  have hsum_one : (∑ _e ∈ edgesMeetR0 w, 1) = (edgesMeetR0 w).card := by simp
  have hsum_aS : (∑ e ∈ edgesMeetR0 w, if ∀ v ∈ e, v ∈ S_set w then 1 else 0) = a_S w := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext e
    simp only [Finset.mem_filter, edgesMeetR0]
    constructor
    · rintro ⟨⟨he, _⟩, hall⟩; exact ⟨he, hall⟩
    · rintro ⟨he, hall⟩
      refine ⟨⟨he, ?_⟩, hall⟩
      obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
      have hx := (Finset.mem_filter.mp (hall x (by simp))).2.2
      exact ⟨x, by simp, hx⟩
  rw [← hsum_deg, hsum_seed, hsum_one, hsum_aS] at hsum_pt
  -- 4. Combine with degree deficit sum and edgesMeetR0 partition
  have hsum_S_deg : ∑ s ∈ S_set w, w.G'.degree s + s_S Δ w = Δ * (w.r₀ - 2) := by
    unfold s_S
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ s ∈ S_set w, w.G'.degree s + (Δ - w.G'.degree s) = Δ := fun s _ => by
      have := w.hmaxDeg s; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, S_set_card, Nat.mul_comm]
  have hmeet_split : (edgesMeetR0 w).card = nonCliqueR0 w + w.C'.card := by
    unfold nonCliqueR0
    have hdisj : Disjoint (edgesMeetR0 w \ w.C') w.C' := Finset.sdiff_disjoint
    have hunion : (edgesMeetR0 w \ w.C') ∪ w.C' = edgesMeetR0 w :=
      Finset.sdiff_union_of_subset (clique_sub_edgesMeetR0 w)
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    exact hc
  omega

theorem lemma3_card_le {Δ T : ℕ} (w : ReducedWitness Δ T) :
    w.C'.card ≤ Δ * (w.r₀ - 2) + 1 := by
  have h := lemma3_budget_eq w
  omega

theorem lemma3_master_budget {Δ T : ℕ} (w : ReducedWitness Δ T) :
    a_S w + s_S Δ w + nonCliqueR0 w ≤ Δ * (w.r₀ - 2) + 1 - T := by
  have h := lemma3_budget_eq w
  have hc := w.hclique.card_ge
  omega

theorem lemma3_r0_bounds_6_46 (w : ReducedWitness 6 46) :
    w.r₀ = 10 ∨ w.r₀ = 11 ∨ w.r₀ = 12 := by
  have h1 := w.hr₀_ge
  have h2 := w.hr₀_le_two_Δ
  have h3 := w.hT_tight
  omega

/-! ### Part L-4: 2-Hop Bound on `|O|` and `n' ≤ 29 / 33 / 34` for `Δ = 6, T = 46` -/

noncomputable def k11_count {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.neighborFinset ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∩
   w.G'.neighborFinset ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩).card

noncomputable def b_all {Δ T : ℕ} (w : ReducedWitness Δ T) : ℕ :=
  (w.G'.edgeFinset.filter fun e => (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)).card

/-- Exact degree-sum identity on `S`: `b_all + 2 * a_S + s_S + k11 = (Δ - 1) * (r₀ - 2)`. -/
theorem lemma4_b_all_eq {Δ T : ℕ} (hΔ : 1 ≤ Δ) (w : ReducedWitness Δ T) :
    b_all w + 2 * a_S w + s_S Δ w + k11_count w = (Δ - 1) * (w.r₀ - 2) := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  -- Count incidences from S to {0, 1}, S, and O
  let deg01 (s : Fin w.n') : ℕ :=
    (if w.G'.Adj v0 s then 1 else 0) + (if w.G'.Adj v1 s then 1 else 0)
  let degS (s : Fin w.n') : ℕ := (w.G'.neighborFinset s ∩ S_set w).card
  let degO (s : Fin w.n') : ℕ := (w.G'.neighborFinset s ∩ O_set w).card
  have hdeg_split : ∀ s ∈ S_set w, w.G'.degree s = deg01 s + degS s + degO s := by
    intro s hs
    rw [← w.G'.card_neighborFinset_eq_degree]
    have hdisj1 : Disjoint (w.G'.neighborFinset s ∩ ({v0, v1} : Finset (Fin w.n')))
        (w.G'.neighborFinset s ∩ S_set w) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_inter.mp hx1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl <;> dsimp [v0, v1] at h2 <;> omega
    have hdisj2 : Disjoint ((w.G'.neighborFinset s ∩ {v0, v1}) ∪ (w.G'.neighborFinset s ∩ S_set w))
        (w.G'.neighborFinset s ∩ O_set w) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hO := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
      rcases Finset.mem_union.mp hx1 with h1 | h1
      · have hP := (Finset.mem_inter.mp h1).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl <;> dsimp [v0, v1] at hO <;> have := w.hr₀_ge <;> omega
      · have hS := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        omega
    have hunion : (w.G'.neighborFinset s ∩ {v0, v1}) ∪ (w.G'.neighborFinset s ∩ S_set w) ∪
        (w.G'.neighborFinset s ∩ O_set w) = w.G'.neighborFinset s := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        S_set, O_set, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hx
        by_cases hx2 : x.1 < 2
        · left; left; refine ⟨hx, ?_⟩
          by_cases h0 : x.1 = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by dsimp [v1]; omega))
        · by_cases hxr : x.1 < w.r₀
          · left; right; exact ⟨hx, by omega, hxr⟩
          · right; exact ⟨hx, by omega⟩
    have hc := Finset.card_union_of_disjoint hdisj2
    rw [Finset.card_union_of_disjoint hdisj1, hunion] at hc
    have h01 : (w.G'.neighborFinset s ∩ ({v0, v1} : Finset (Fin w.n'))).card = deg01 s := by
      have hne : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
      dsimp only [deg01]
      by_cases h0 : w.G'.Adj v0 s <;> by_cases h1 : w.G'.Adj v1 s
      · have : w.G'.neighborFinset s ∩ {v0, v1} = {v0, v1} := by
          ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl; exact h0.symm; exact h1.symm, h⟩⟩
        rw [this, Finset.card_pair hne, if_pos h0, if_pos h1]
      · have : w.G'.neighborFinset s ∩ {v0, v1} = {v0} := by
          ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; rfl; exact absurd hx.symm h1
          · rintro rfl; exact ⟨h0.symm, Or.inl rfl⟩
        rw [this, Finset.card_singleton, if_pos h0, if_neg h1]
      · have : w.G'.neighborFinset s ∩ {v0, v1} = {v1} := by
          ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; exact absurd hx.symm h0; rfl
          · rintro rfl; exact ⟨h1.symm, Or.inr rfl⟩
        rw [this, Finset.card_singleton, if_neg h0, if_pos h1]
      · have : w.G'.neighborFinset s ∩ {v0, v1} = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton] at hx
          rcases hx with ⟨hx, rfl | rfl⟩
          · exact h0 hx.symm
          · exact h1 hx.symm
        rw [this, Finset.card_empty, if_neg h0, if_neg h1]
    dsimp only [degS, degO]
    rw [← h01]
    exact hc
  -- Sum of deg01 over S equals (r₀ - 2) + k11_count w
  have hsum_01 : ∑ s ∈ S_set w, deg01 s = (w.r₀ - 2) + k11_count w := by
    have hpt : ∀ s ∈ S_set w, deg01 s =
        1 + (if s ∈ w.G'.neighborFinset v0 ∩ w.G'.neighborFinset v1 then 1 else 0) := by
      intro s hs
      have hs2 := (Finset.mem_filter.mp hs).2.1
      have hslt := (Finset.mem_filter.mp hs).2.2
      have hor := w.hR₀_in s hs2 hslt
      dsimp only [deg01]
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      by_cases h0 : w.G'.Adj v0 s <;> by_cases h1 : w.G'.Adj v1 s
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h0, h1]
      · exfalso; rcases hor with h | h <;> contradiction
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, S_set_card, ← Finset.sum_filter]
    congr 1
    simp only [Finset.sum_const, smul_eq_mul, mul_one, k11_count]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, S_set,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h0, h1⟩; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      have hs_ne0 : s ≠ v0 := (w.G'.ne_of_adj h0).symm
      have hs_ne1 : s ≠ v1 := (w.G'.ne_of_adj h1).symm
      have hs2 : 2 ≤ s.1 := by
        have hv0 : s.1 ≠ 0 := fun h => hs_ne0 (Fin.ext h)
        have hv1 : s.1 ≠ 1 := fun h => hs_ne1 (Fin.ext h)
        omega
      have hslt : s.1 < w.r₀ := by
        by_contra hge
        push Not at hge
        exact (w.hR₀_out s hge).1 h0
      exact ⟨⟨hs2, hslt⟩, h0, h1⟩
  -- Sum of degS over S equals 2 * a_S w
  have hsum_S : ∑ s ∈ S_set w, degS s = 2 * a_S w := by
    let E_S := w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w
    have hdegS : ∀ s ∈ S_set w, degS s = (E_S.filter fun e => s ∈ e).card := by
      intro s hs
      refine Finset.card_bij (fun t _ => s(s, t)) ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_inter.mp ht with ⟨htN, htS⟩
        rw [SimpleGraph.mem_neighborFinset] at htN
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr htN, ?_⟩, by simp⟩
        intro v hv
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> assumption
      · intro t₁ _ t₂ _ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heES, hse⟩
        rcases Finset.mem_filter.mp heES with ⟨heG, hall⟩
        obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
        have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
        simp only [Sym2.mem_iff] at hse
        rcases hse with rfl | rfl
        · exact ⟨y, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s y).mpr hadj, hall y (by simp)⟩, rfl⟩
        · exact ⟨x, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s x).mpr hadj.symm, hall x (by simp)⟩,
            Sym2.eq_swap⟩
    calc ∑ s ∈ S_set w, degS s
        = ∑ s ∈ S_set w, ∑ _e ∈ E_S.filter (fun e => s ∈ e), 1 := by
            refine Finset.sum_congr rfl fun s hs => by rw [hdegS s hs]; simp
      _ = ∑ e ∈ E_S, ∑ _s ∈ (S_set w).filter (fun s => s ∈ e), 1 :=
            double_count_bipartite (S_set w) E_S (fun s e => s ∈ e) (fun _ => 1)
      _ = ∑ _e ∈ E_S, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heG, hall⟩
            obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
            have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
            have hxy : x ≠ y := w.G'.ne_of_adj hadj
            have hset : (S_set w).filter (fun s => s = x ∨ s = y) = {x, y} := by
              ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨hall s (by simpa [Sym2.mem_iff] using h), h⟩⟩
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Sym2.mem_iff]
            rw [hset, Finset.card_pair hxy]
      _ = 2 * a_S w := by simp [a_S, E_S, Nat.mul_comm]
  -- Sum of degO over S equals b_all w
  have hsum_O : ∑ s ∈ S_set w, degO s = b_all w := by
    let E_SO := w.G'.edgeFinset.filter fun e => (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)
    have hdegO : ∀ s ∈ S_set w, degO s = (E_SO.filter fun e => s ∈ e).card := by
      intro s hs
      refine Finset.card_bij (fun o _ => s(s, o)) ?_ ?_ ?_
      · intro o ho
        rcases Finset.mem_inter.mp ho with ⟨hoN, hoO⟩
        rw [SimpleGraph.mem_neighborFinset] at hoN
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hoN, ⟨s, hs, by simp⟩, ⟨o, hoO, by simp⟩⟩,
           by simp⟩
      · intro o₁ _ o₂ _ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heSO, hse⟩
        rcases Finset.mem_filter.mp heSO with ⟨heG, _, ⟨o, hoO, hoe⟩⟩
        obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
        have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
        have hs_ne_o : s ≠ o := by
          intro h; subst h
          have h1 := (Finset.mem_filter.mp hs).2.2
          have h2 := (Finset.mem_filter.mp hoO).2
          omega
        simp only [Sym2.mem_iff] at hse hoe
        rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
        · exact absurd rfl hs_ne_o
        · exact ⟨o, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s o).mpr hadj, hoO⟩, rfl⟩
        · exact ⟨o, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s o).mpr hadj.symm, hoO⟩, Sym2.eq_swap⟩
        · exact absurd rfl hs_ne_o
    calc ∑ s ∈ S_set w, degO s
        = ∑ s ∈ S_set w, ∑ _e ∈ E_SO.filter (fun e => s ∈ e), 1 := by
            refine Finset.sum_congr rfl fun s hs => by rw [hdegO s hs]; simp
      _ = ∑ e ∈ E_SO, ∑ _s ∈ (S_set w).filter (fun s => s ∈ e), 1 :=
            double_count_bipartite (S_set w) E_SO (fun s e => s ∈ e) (fun _ => 1)
      _ = ∑ _e ∈ E_SO, 1 := by
            refine Finset.sum_congr rfl fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heG, ⟨s, hsS, hse⟩, ⟨o, hoO, hoe⟩⟩
            obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
            have hs_ne_o : s ≠ o := by
              intro h; subst h
              have h1 := (Finset.mem_filter.mp hsS).2.2
              have h2 := (Finset.mem_filter.mp hoO).2
              omega
            have hset : (S_set w).filter (fun z => z = x ∨ z = y) = {s} := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hzS, hz_mem⟩
                simp only [Sym2.mem_iff] at hse hoe
                rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
                · exact absurd rfl hs_ne_o
                · rcases hz_mem with rfl | rfl
                  · rfl
                  · exfalso; have := (Finset.mem_filter.mp hzS).2.2; have := (Finset.mem_filter.mp hoO).2; omega
                · rcases hz_mem with rfl | rfl
                  · exfalso; have := (Finset.mem_filter.mp hzS).2.2; have := (Finset.mem_filter.mp hoO).2; omega
                  · rfl
                · exact absurd rfl hs_ne_o
              · rintro rfl; exact ⟨hsS, by simpa [Sym2.mem_iff] using hse⟩
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Sym2.mem_iff]
            rw [hset, Finset.card_singleton]
      _ = b_all w := by simp [b_all, E_SO]
  -- Combine
  have hsum_tot : ∑ s ∈ S_set w, w.G'.degree s + s_S Δ w = Δ * (w.r₀ - 2) := by
    unfold s_S
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ s ∈ S_set w, w.G'.degree s + (Δ - w.G'.degree s) = Δ := fun s _ => by
      have := w.hmaxDeg s; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, S_set_card, Nat.mul_comm]
  have hsum_rhs : ∑ s ∈ S_set w, w.G'.degree s =
      ((w.r₀ - 2) + k11_count w) + 2 * a_S w + b_all w := by
    rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsum_01, hsum_S, hsum_O]
  have hmul : Δ * (w.r₀ - 2) = (Δ - 1) * (w.r₀ - 2) + (w.r₀ - 2) := by
    calc Δ * (w.r₀ - 2) = ((Δ - 1) + 1) * (w.r₀ - 2) := by congr 1; omega
      _ = (Δ - 1) * (w.r₀ - 2) + 1 * (w.r₀ - 2) := Nat.add_mul _ _ _
      _ = (Δ - 1) * (w.r₀ - 2) + (w.r₀ - 2) := by ring
  omega

/-- **Lemma 4 (2-hop bound on `|O|`)**: when `3 ≤ Δ` and `O_set w` is nonempty,
    there exist `k ≥ 1` and `x ≤ min (Δ - 2) (a_S w)` such that
    `k * |O| ≤ b_all w` and `|O| ≤ (Δ + 1) + (Δ - 3) * (x + k)`. -/
theorem lemma4_O_bound {Δ T : ℕ} (hΔ : 3 ≤ Δ) (w : ReducedWitness Δ T)
    (hO : (O_set w).Nonempty) :
    ∃ x k : ℕ, 1 ≤ k ∧ k * (O_set w).card ≤ b_all w ∧ x ≤ min (Δ - 2) (a_S w) ∧
      (O_set w).card ≤ (Δ + 1) + (Δ - 3) * (x + k) := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  obtain ⟨o₀, ho₀_mem, ho₀_min⟩ :=
    Finset.exists_min_image (O_set w) (fun o => (w.G'.neighborFinset o ∩ S_set w).card) hO
  have ho₀_ge : w.r₀ ≤ o₀.1 := (Finset.mem_filter.mp ho₀_mem).2
  rcases w.houtside_to_S o₀ ho₀_ge with ⟨s₀, hs₀_ge2, hs₀_lt, hs₀o₀_C⟩
  have hs₀_mem : s₀ ∈ S_set w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_ge2, hs₀_lt⟩
  have hs₀o₀_adj : w.G'.Adj s₀ o₀ := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hs₀o₀_C)
  let k : ℕ := (w.G'.neighborFinset o₀ ∩ S_set w).card
  let x : ℕ := (w.G'.neighborFinset s₀ ∩ S_set w).card
  have hk_ge1 : 1 ≤ k :=
    Finset.card_pos.mpr ⟨s₀, Finset.mem_inter.mpr
      ⟨(w.G'.mem_neighborFinset o₀ s₀).mpr hs₀o₀_adj.symm, hs₀_mem⟩⟩
  -- k * |O| ≤ b_all
  have hk_mul_O : k * (O_set w).card ≤ b_all w := by
    let E_SO := w.G'.edgeFinset.filter fun e => (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)
    have hsum_O : ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card ≤ b_all w := by
      calc ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card
          ≤ ∑ o ∈ O_set w, (E_SO.filter fun e => o ∈ e).card := by
              refine Finset.sum_le_sum fun o ho => le_of_eq (Finset.card_bij (fun s _ => s(s, o)) ?_ ?_ ?_)
              · intro s hs
                rcases Finset.mem_inter.mp hs with ⟨hsN, hsS⟩
                rw [SimpleGraph.mem_neighborFinset] at hsN
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hsN.symm,
                    ⟨s, hsS, by simp⟩, ⟨o, ho, by simp⟩⟩, by simp⟩
              · intro s₁ _ s₂ _ h
                rw [Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact h1
                · exact h1.trans h2
              · intro e he
                rcases Finset.mem_filter.mp he with ⟨heSO, hoe⟩
                rcases Finset.mem_filter.mp heSO with ⟨heG, ⟨s, hsS, hse⟩, _⟩
                obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
                have hadj : w.G'.Adj a b := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
                have hs_ne_o : s ≠ o := by
                  intro h; subst h
                  have h1 := (Finset.mem_filter.mp hsS).2.2
                  have h2 := (Finset.mem_filter.mp ho).2
                  omega
                simp only [Sym2.mem_iff] at hse hoe
                rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
                · exact absurd rfl hs_ne_o
                · exact ⟨s, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o s).mpr hadj.symm, hsS⟩, rfl⟩
                · exact ⟨s, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o s).mpr hadj, hsS⟩, Sym2.eq_swap⟩
                · exact absurd rfl hs_ne_o
        _ = ∑ e ∈ E_SO, ((O_set w).filter fun o => o ∈ e).card := by
              have h1 : ∀ o ∈ O_set w, (E_SO.filter fun e => o ∈ e).card =
                  ∑ _e ∈ E_SO.filter (fun e => o ∈ e), 1 := fun _ _ => by simp
              rw [Finset.sum_congr rfl h1]
              rw [double_count_bipartite (O_set w) E_SO (fun o e => o ∈ e) (fun _ => 1)]
              simp
        _ ≤ ∑ _e ∈ E_SO, 1 := by
              refine Finset.sum_le_sum fun e he => ?_
              rcases Finset.mem_filter.mp he with ⟨_, ⟨s, hsS, hse⟩, ⟨o, hoO, hoe⟩⟩
              obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
              have hs_ne_o : s ≠ o := by
                intro h; subst h
                have h1 := (Finset.mem_filter.mp hsS).2.2
                have h2 := (Finset.mem_filter.mp hoO).2
                omega
              have hsub : (O_set w).filter (fun z => z ∈ s(a, b)) ⊆ {o} := by
                intro z hz
                rcases Finset.mem_filter.mp hz with ⟨hzO, hzm⟩
                simp only [Sym2.mem_iff] at hse hoe hzm
                rw [Finset.mem_singleton]
                rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
                · exact absurd rfl hs_ne_o
                · rcases hzm with rfl | rfl
                  · exfalso; have := (Finset.mem_filter.mp hsS).2.2; have := (Finset.mem_filter.mp hzO).2; omega
                  · rfl
                · rcases hzm with rfl | rfl
                  · rfl
                  · exfalso; have := (Finset.mem_filter.mp hsS).2.2; have := (Finset.mem_filter.mp hzO).2; omega
                · exact absurd rfl hs_ne_o
              calc ((O_set w).filter fun z => z ∈ s(a, b)).card ≤ ({o} : Finset _).card :=
                    Finset.card_le_card hsub
                _ = 1 := Finset.card_singleton o
        _ = b_all w := by simp [b_all, E_SO]
    calc k * (O_set w).card = (O_set w).card * k := Nat.mul_comm _ _
      _ = ∑ _o ∈ O_set w, k := by simp
      _ ≤ ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card :=
          Finset.sum_le_sum fun o ho => ho₀_min o ho
      _ ≤ b_all w := hsum_O
  -- x ≤ a_S w
  have hx_le_aS : x ≤ a_S w := by
    let E_S := w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w
    change (w.G'.neighborFinset s₀ ∩ S_set w).card ≤ E_S.card
    refine Finset.card_le_card_of_injOn (fun s => s(s₀, s)) ?_ ?_
    · intro s hs
      rcases Finset.mem_inter.mp (Finset.mem_coe.mp hs) with ⟨hsN, hsS⟩
      rw [SimpleGraph.mem_neighborFinset] at hsN
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hsN, ?_⟩)
      intro v hv; simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
    · intro s₁ _ s₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  -- Neighborhood decomposition of s₀: adj to {0,1}, S, and O
  let y : ℕ := (w.G'.neighborFinset s₀ ∩ O_set w).card
  have hy_ge1 : 1 ≤ y :=
    Finset.card_pos.mpr ⟨o₀, Finset.mem_inter.mpr
      ⟨(w.G'.mem_neighborFinset s₀ o₀).mpr hs₀o₀_adj, ho₀_mem⟩⟩
  have hxy_le : x + y ≤ Δ - 1 := by
    have hhit : ∃ z ∈ ({v0, v1} : Finset (Fin w.n')), z ∈ w.G'.neighborFinset s₀ := by
      rcases w.hR₀_in s₀ hs₀_ge2 hs₀_lt with h0 | h1
      · exact ⟨v0, by simp, (w.G'.mem_neighborFinset s₀ v0).mpr h0.symm⟩
      · exact ⟨v1, by simp, (w.G'.mem_neighborFinset s₀ v1).mpr h1.symm⟩
    rcases hhit with ⟨z, hzP, hzN⟩
    have hdisj_SO : Disjoint (w.G'.neighborFinset s₀ ∩ S_set w) (w.G'.neighborFinset s₀ ∩ O_set w) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).2).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha2).2).2
      omega
    have hsub : (w.G'.neighborFinset s₀ ∩ S_set w) ∪ (w.G'.neighborFinset s₀ ∩ O_set w) ⊆
        (w.G'.neighborFinset s₀).erase z := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hza; subst hza
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases Finset.mem_union.mp ha with h1 | h1
        · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.1
          rcases hzP with rfl | rfl <;> dsimp [v0, v1] at this <;> omega
        · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have := w.hr₀_ge
          rcases hzP with rfl | rfl <;> dsimp [v0, v1] at this <;> omega
      · rcases Finset.mem_union.mp ha with h1 | h1 <;> exact (Finset.mem_inter.mp h1).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_SO] at hc
    have her := Finset.card_erase_add_one hzN
    have hdeg := w.hmaxDeg s₀
    rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
    omega
  have hx_le_D2 : x ≤ Δ - 2 := by omega
  -- O_near and S_1
  let wO : ℕ := (w.G'.neighborFinset o₀ ∩ O_set w).card
  have hwO_le : wO ≤ Δ - k := by
    have hdisj : Disjoint (w.G'.neighborFinset o₀ ∩ S_set w) (w.G'.neighborFinset o₀ ∩ O_set w) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).2).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha2).2).2
      omega
    have hsub : (w.G'.neighborFinset o₀ ∩ S_set w) ∪ (w.G'.neighborFinset o₀ ∩ O_set w) ⊆
        w.G'.neighborFinset o₀ := by
      intro a ha; rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_inter.mp h).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have hdeg := w.hmaxDeg o₀
    rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
    omega
  let O_near : Finset (Fin w.n') :=
    ((w.G'.neighborFinset s₀ ∩ O_set w) ∪ (w.G'.neighborFinset o₀ ∩ O_set w)) ∪ {o₀}
  have hO_near_sub : O_near ⊆ O_set w := by
    intro o ho
    rcases Finset.mem_union.mp ho with h | h
    · rcases Finset.mem_union.mp h with h1 | h1 <;> exact (Finset.mem_inter.mp h1).2
    · rw [Finset.mem_singleton] at h; exact h ▸ ho₀_mem
  have hO_near_card : O_near.card ≤ y + wO := by
    -- note o₀ ∈ w.G'.neighborFinset s₀ ∩ O_set w, so inserting {o₀} adds nothing!
    have ho₀_in : o₀ ∈ (w.G'.neighborFinset s₀ ∩ O_set w) ∪ (w.G'.neighborFinset o₀ ∩ O_set w) :=
      Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨(w.G'.mem_neighborFinset s₀ o₀).mpr hs₀o₀_adj, ho₀_mem⟩)
    have heq : O_near = (w.G'.neighborFinset s₀ ∩ O_set w) ∪ (w.G'.neighborFinset o₀ ∩ O_set w) := by
      ext o
      simp only [O_near, Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun h => h.elim id (fun ho => by subst ho; exact Finset.mem_union.mp ho₀_in),
             fun h => Or.inl h⟩
    rw [heq]
    exact Finset.card_union_le _ _
  let S_1 : Finset (Fin w.n') :=
    (w.G'.neighborFinset s₀ ∩ S_set w) ∪ ((w.G'.neighborFinset o₀ ∩ S_set w).erase s₀)
  have hS1_card : S_1.card ≤ x + (k - 1) := by
    have hs₀_in : s₀ ∈ w.G'.neighborFinset o₀ ∩ S_set w :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₀ s₀).mpr hs₀o₀_adj.symm, hs₀_mem⟩
    have her := Finset.card_erase_add_one hs₀_in
    have hu : S_1.card ≤ (w.G'.neighborFinset s₀ ∩ S_set w).card +
        ((w.G'.neighborFinset o₀ ∩ S_set w).erase s₀).card := Finset.card_union_le _ _
    omega
  have hS1_sub : S_1 ⊆ S_set w := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact (Finset.mem_inter.mp h).2
    · exact (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2
  have hfar_sub : O_set w \ O_near ⊆ S_1.biUnion fun s => w.G'.neighborFinset s ∩ (O_set w \ O_near) := by
    intro o ho
    rcases Finset.mem_sdiff.mp ho with ⟨hoO, hoN⟩
    have ho_ge : w.r₀ ≤ o.1 := (Finset.mem_filter.mp hoO).2
    rcases w.houtside_to_S o ho_ge with ⟨s, hs2, hslt, hso_C⟩
    have hs_adj_o : w.G'.Adj s o := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hso_C)
    have hs_mem : s ∈ S_set w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hslt⟩
    have ho_ne_o₀ : o ≠ o₀ := fun h => hoN (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
    have hs_ne_s₀ : s ≠ s₀ := by
      intro h; subst h
      apply hoN
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨(w.G'.mem_neighborFinset s o).mpr hs_adj_o, hoO⟩))
    have hno_s₀o : ¬ w.G'.Adj s₀ o := fun hadj =>
      hoN (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨(w.G'.mem_neighborFinset s₀ o).mpr hadj, hoO⟩)))
    have hno_o₀o : ¬ w.G'.Adj o₀ o := fun hadj =>
      hoN (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨(w.G'.mem_neighborFinset o₀ o).mpr hadj, hoO⟩)))
    have hs_in_S1 : s ∈ S_1 := by
      rcases w.hclique.pairwise_strong _ hso_C _ hs₀o₀_C with ⟨a, b, ha, hb, hab⟩
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with hbs | hbo
      · rcases hab with rfl | hadj
        · exact absurd hbs hs_ne_s₀
        · rw [hbs] at hadj
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨(w.G'.mem_neighborFinset s₀ a).mpr hadj.symm, hs_mem⟩)
      · rcases hab with rfl | hadj
        · rw [hbo] at hslt; exfalso; omega
        · rw [hbo] at hadj
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hs_ne_s₀,
            Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₀ a).mpr hadj.symm, hs_mem⟩⟩)
      · rcases hab with rfl | hadj
        · rw [hbs] at ho_ge; exfalso; omega
        · rw [hbs] at hadj; exact absurd hadj.symm hno_s₀o
      · rcases hab with rfl | hadj
        · exact absurd hbo ho_ne_o₀
        · rw [hbo] at hadj; exact absurd hadj.symm hno_o₀o
    exact Finset.mem_biUnion.mpr ⟨s, hs_in_S1, Finset.mem_inter.mpr
      ⟨(w.G'.mem_neighborFinset s o).mpr hs_adj_o, Finset.mem_sdiff.mpr ⟨hoO, hoN⟩⟩⟩
  have hfar_card : (O_set w \ O_near).card ≤ (Δ - 2) * S_1.card := by
    calc (O_set w \ O_near).card
        ≤ (S_1.biUnion fun s => w.G'.neighborFinset s ∩ (O_set w \ O_near)).card :=
          Finset.card_le_card hfar_sub
      _ ≤ ∑ s ∈ S_1, (w.G'.neighborFinset s ∩ (O_set w \ O_near)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S_1, (Δ - 2) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs_mem := hS1_sub hs
          have hs2 := (Finset.mem_filter.mp hs_mem).2.1
          have hslt := (Finset.mem_filter.mp hs_mem).2.2
          -- s has a neighbor z01 ∈ {0, 1} AND a neighbor z1 ∈ {s₀, o₀}
          have hz01 : ∃ z01 ∈ ({v0, v1} : Finset (Fin w.n')), z01 ∈ w.G'.neighborFinset s := by
            rcases w.hR₀_in s hs2 hslt with h0 | h1
            · exact ⟨v0, by simp, (w.G'.mem_neighborFinset s v0).mpr h0.symm⟩
            · exact ⟨v1, by simp, (w.G'.mem_neighborFinset s v1).mpr h1.symm⟩
          have hz1 : ∃ z1 ∈ ({s₀, o₀} : Finset (Fin w.n')), z1 ∈ w.G'.neighborFinset s := by
            rcases Finset.mem_union.mp hs with h | h
            · exact ⟨s₀, by simp, (w.G'.mem_neighborFinset s s₀).mpr
                ((w.G'.mem_neighborFinset s₀ s).mp (Finset.mem_inter.mp h).1).symm⟩
            · exact ⟨o₀, by simp, (w.G'.mem_neighborFinset s o₀).mpr
                ((w.G'.mem_neighborFinset o₀ s).mp (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1).symm⟩
          rcases hz01 with ⟨z01, hz01P, hz01N⟩
          rcases hz1 with ⟨z1, hz1P, hz1N⟩
          have hne_z : z01 ≠ z1 := by
            intro h; subst h
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz01P hz1P
            rcases hz01P with rfl | rfl <;> rcases hz1P with rfl | rfl <;>
              dsimp [v0, v1] at hs₀_ge2 ho₀_ge <;> have := w.hr₀_ge <;> omega
          have hsub : w.G'.neighborFinset s ∩ (O_set w \ O_near) ⊆
              (w.G'.neighborFinset s) \ {z01, z1} := by
            intro w' hw'
            rcases Finset.mem_inter.mp hw' with ⟨hwN, hwSdiff⟩
            rcases Finset.mem_sdiff.mp hwSdiff with ⟨hwO, hwNear⟩
            refine Finset.mem_sdiff.mpr ⟨hwN, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            constructor
            · intro h; subst h
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz01P
              have hw_ge := (Finset.mem_filter.mp hwO).2
              have := w.hr₀_ge
              rcases hz01P with rfl | rfl <;> dsimp [v0, v1] at hw_ge <;> omega
            · intro h; subst h
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1P
              rcases hz1P with rfl | rfl
              · have := (Finset.mem_filter.mp hwO).2; omega
              · exact hwNear (Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl))
          have hle := Finset.card_le_card hsub
          have hpair_sub : ({z01, z1} : Finset (Fin w.n')) ⊆ w.G'.neighborFinset s := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcs := Finset.card_sdiff_add_card_inter (w.G'.neighborFinset s) {z01, z1}
          have hinter : w.G'.neighborFinset s ∩ {z01, z1} = {z01, z1} :=
            Finset.inter_eq_right.mpr hpair_sub
          rw [hinter, Finset.card_pair hne_z] at hcs
          have hdeg := w.hmaxDeg s
          rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
          omega
      _ = S_1.card * (Δ - 2) := by simp
      _ = (Δ - 2) * S_1.card := Nat.mul_comm _ _
  have hO_split : (O_set w).card = O_near.card + (O_set w \ O_near).card := by
    have hunion : (O_set w \ O_near) ∪ O_near = O_set w := Finset.sdiff_union_of_subset hO_near_sub
    have hdisj : Disjoint (O_set w \ O_near) O_near := Finset.sdiff_disjoint
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    omega
  have hmul1 : (Δ - 2) * S_1.card ≤ (Δ - 2) * (x + (k - 1)) := Nat.mul_le_mul_left _ hS1_card
  have halg : y + (Δ - k) + (Δ - 2) * (x + (k - 1)) =
      (x + y) + (Δ - 3) * (x + k) + 2 := by
    zify [show 3 ≤ Δ by omega, show 2 ≤ Δ by omega, show 1 ≤ k by omega]
    have hk_le : k ≤ Δ := by
      have hdeg := w.hmaxDeg o₀
      rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
      exact le_trans (Finset.card_le_card Finset.inter_subset_left) hdeg
    zify [hk_le]
    ring
  refine ⟨x, k, hk_ge1, hk_mul_O, le_min hx_le_D2 hx_le_aS, ?_⟩
  omega

/-- Finite arithmetic consequence of Lemmas 3 and 4 at `Δ = 6, T = 46`:
    `16 ≤ n'` and `n' ≤ 29 / 33 / 34` for `r₀ = 10 / 11 / 12`. -/
theorem lemma4_bounds_6_46 (w : ReducedWitness 6 46) :
    16 ≤ w.n' ∧
    (w.r₀ = 10 → w.n' ≤ 29) ∧
    (w.r₀ = 11 → w.n' ≤ 33) ∧
    (w.r₀ = 12 → w.n' ≤ 34) := by
  have h16 : 16 ≤ w.n' := by have := w.hhandshaking; omega
  have hr₀_bounds := lemma3_r0_bounds_6_46 w
  have hbud := lemma3_master_budget w
  have hball := lemma4_b_all_eq (by omega : 1 ≤ 6) w
  have hO_card := O_set_card w
  refine ⟨h16, ?_, ?_, ?_⟩
  · intro hr10
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have haS_le : a_S w ≤ 3 := by rw [hr10] at hbud; omega
      have hb_le : b_all w + 2 * a_S w ≤ 40 := by rw [hr10] at hball; omega
      have hx_le : x ≤ a_S w := le_trans hx (min_le_right _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · interval_cases a : a_S w <;> omega
      · have h3 : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · intro hr11
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w ≤ 45 := by rw [hr11] at hball; omega
      have hx_le : x ≤ 4 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · omega
      · have h3 : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega
  · intro hr12
    by_cases hO : (O_set w).Nonempty
    · obtain ⟨x, k, hk1, hk_mul, hx, hO_le⟩ := lemma4_O_bound (by omega : 3 ≤ 6) w hO
      have hb_le : b_all w + 2 * a_S w ≤ 50 := by rw [hr12] at hball; omega
      have hx_aS : x ≤ a_S w := le_trans hx (min_le_right _ _)
      have hx_4 : x ≤ 4 := le_trans hx (min_le_left _ _)
      rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
      · omega
      · rcases (by omega : a_S w ≤ 3 ∨ 4 ≤ a_S w) with ha3 | ha4
        · omega
        · omega
      · have h3 : 3 * (O_set w).card ≤ k * (O_set w).card := Nat.mul_le_mul_right _ hk3
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hO
      rw [hO, Finset.card_empty] at hO_card
      omega

/-! ### Part L-6: `Δ`-Regularity, Tertiary Bound, and Cauchy–Schwarz Floor at `r₀ = 2Δ` -/

theorem lemma6_regular {Δ T : ℕ} (w : ReducedWitness6 Δ T) (hr₀ : w.r₀ = 2 * Δ) :
    (∀ v : Fin w.n', w.G'.degree v = Δ) ∧
    (∀ u v : Fin w.n', s(u, v) ∈ w.C' → (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card = 0) ∧
    k11_count w.toReducedWitness = 0 := by
  have hdef : ∀ u v : Fin w.n', s(u, v) ∈ w.C' →
      (Δ - w.G'.degree u) + (Δ - w.G'.degree v) +
        (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card = 0 := by
    intro u v huv
    have h := lemmaB_defect w huv
    rw [hr₀] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hmin := lemmaB_min_deg w v
    have hmax := w.hmaxDeg v
    rw [hr₀] at hmin
    omega
  · intro u v huv
    have h := hdef u v huv
    omega
  · have h := hdef ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
      ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ w.hseed_mem
    unfold k11_count
    omega

theorem lemma6_degC_bound {Δ T : ℕ} (w : ReducedWitness6 Δ T) (hr₀ : w.r₀ = 2 * Δ) :
    let h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
    let h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
    let k₀ := cliqueDeg w.C' ⟨0, h0_lt⟩ - 1
    let k₁ := cliqueDeg w.C' ⟨1, h1_lt⟩ - 1
    k₁ ≤ k₀ ∧ k₀ ≤ Δ - 1 ∧
    cliqueDeg w.C' ⟨0, h0_lt⟩ = k₀ + 1 ∧
    cliqueDeg w.C' ⟨1, h1_lt⟩ = k₁ + 1 ∧
    (∀ u v : Fin w.n', s(u, v) ∈ w.C' → cliqueDeg w.C' u + cliqueDeg w.C' v ≤ k₀ + k₁ + 2) := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have hreg := lemma6_regular w hr₀
  have hcd_pos : ∀ z : Fin w.n', (∃ e ∈ w.C', z ∈ e) → 1 ≤ cliqueDeg w.C' z := by
    intro z ⟨e, heC, hze⟩
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, hze⟩⟩
  have h0_pos : 1 ≤ cliqueDeg w.C' ⟨0, h0_lt⟩ :=
    hcd_pos _ ⟨s(⟨0, h0_lt⟩, ⟨1, h1_lt⟩), w.hseed_mem, by simp⟩
  have h1_pos : 1 ≤ cliqueDeg w.C' ⟨1, h1_lt⟩ :=
    hcd_pos _ ⟨s(⟨0, h0_lt⟩, ⟨1, h1_lt⟩), w.hseed_mem, by simp⟩
  have hcd_le_deg : ∀ z : Fin w.n', cliqueDeg w.C' z ≤ w.G'.degree z := by
    intro z
    rw [degree_eq_card_edgeFinset_filter]
    refine Finset.card_le_card ?_
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heC, hze⟩
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (w.hclique.subset_edges e heC), hze⟩
  have h0_le : cliqueDeg w.C' ⟨0, h0_lt⟩ ≤ Δ :=
    le_trans (hcd_le_deg _) (w.hmaxDeg _)
  have hor := w.hseed_orient
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro u v huv
  have hinter : (w.G'.neighborFinset u ∩ w.G'.neighborFinset v).card = 0 := hreg.2.1 u v huv
  have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset u) (w.G'.neighborFinset v)
  rw [w.G'.card_neighborFinset_eq_degree, w.G'.card_neighborFinset_eq_degree,
      hreg.1 u, hreg.1 v, hinter] at hie
  have hcard : (w.G'.neighborFinset u ∪ w.G'.neighborFinset v).card = w.r₀ := by omega
  have hsig := w.hmax_sigmaC u v huv hcard
  omega

private lemma nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    have h1 : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2)) -
          (∑ x ∈ s, ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)) := by
      calc ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2
          = ∑ x ∈ s, ∑ y ∈ s, (((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2) - 2 * (f x : ℤ) * (f y : ℤ)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ x ∈ s, (∑ y ∈ s, ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2) -
              ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_sub_distrib _ _
        _ = (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2)) -
              (∑ x ∈ s, ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)) :=
              Finset.sum_sub_distrib _ _
    have h2 : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2) =
        2 * (s.card : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 := by
      have ha : ∀ x ∈ s, ∑ y ∈ s, ((f x : ℤ) ^ 2 + (f y : ℤ) ^ 2) =
          (s.card : ℤ) * (f x : ℤ) ^ 2 + ∑ y ∈ s, (f y : ℤ) ^ 2 := fun x _ => by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      ring
    have h3 : ∑ x ∈ s, ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ) =
        2 * (∑ x ∈ s, (f x : ℤ)) * (∑ y ∈ s, (f y : ℤ)) := by
      have h3a : ∀ x ∈ s, ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ) =
          (2 * (f x : ℤ)) * ∑ y ∈ s, (f y : ℤ) := fun x _ => by
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl h3a, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  rw [hid] at h0
  zify
  linarith

/-- **Lemma 6(2) Cauchy–Schwarz floor**: `(k₀ + k₁ + 2) * n' ≥ 4 * T` at `r₀ = 2 * Δ`. -/
theorem lemma6_cauchy_schwarz {Δ T : ℕ} (hT : 1 ≤ T) (w : ReducedWitness6 Δ T)
    (hr₀ : w.r₀ = 2 * Δ) :
    let h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
    let h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
    let k₀ := cliqueDeg w.C' ⟨0, h0_lt⟩ - 1
    let k₁ := cliqueDeg w.C' ⟨1, h1_lt⟩ - 1
    4 * T ≤ (k₀ + k₁ + 2) * w.n' := by
  have hdegC := lemma6_degC_bound w hr₀
  dsimp only at hdegC ⊢
  set k₀ := cliqueDeg w.C' ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ - 1
  set k₁ := cliqueDeg w.C' ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ - 1
  -- 1. Handshaking on C': ∑ v, cliqueDeg C' v = 2 * C'.card
  have hhs_C : ∑ v : Fin w.n', cliqueDeg w.C' v = 2 * w.C'.card := by
    calc ∑ v : Fin w.n', cliqueDeg w.C' v
        = ∑ v : Fin w.n', ∑ _e ∈ w.C'.filter (fun e => v ∈ e), 1 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [Finset.sum_const, smul_eq_mul, mul_one]; rfl
      _ = ∑ e ∈ w.C', ∑ _v ∈ (Finset.univ : Finset (Fin w.n')).filter (fun v => v ∈ e), 1 :=
            double_count_bipartite Finset.univ w.C' (fun v e => v ∈ e) (fun _ => 1)
      _ = ∑ _e ∈ w.C', 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            obtain ⟨u, v, rfl⟩ := sym2_exists_pair e
            have hadj : w.G'.Adj u v := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ he)
            have huv : u ≠ v := w.G'.ne_of_adj hadj
            have hset : (Finset.univ.filter fun z : Fin w.n' => z = u ∨ z = v) = {u, v} := by
              ext z; simp
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Sym2.mem_iff]
            rw [hset, Finset.card_pair huv]
      _ = 2 * w.C'.card := by simp [Nat.mul_comm]
  -- 2. Sum of squares: ∑ v, (cliqueDeg C' v)^2 = ∑ e ∈ C', edgeSigmaC C' e
  have hsq_C : ∑ v : Fin w.n', (cliqueDeg w.C' v) ^ 2 = ∑ e ∈ w.C', edgeSigmaC w.C' e := by
    calc ∑ v : Fin w.n', (cliqueDeg w.C' v) ^ 2
        = ∑ v : Fin w.n', (w.C'.filter fun e => v ∈ e).card * cliqueDeg w.C' v := by
            refine Finset.sum_congr rfl fun v _ => by rw [← cliqueDeg, sq]
      _ = ∑ v : Fin w.n', ∑ _e ∈ w.C'.filter (fun e => v ∈ e), cliqueDeg w.C' v := by
            refine Finset.sum_congr rfl fun v _ => by simp
      _ = ∑ e ∈ w.C', ∑ v ∈ (Finset.univ : Finset (Fin w.n')).filter (fun v => v ∈ e),
            cliqueDeg w.C' v :=
            double_count_bipartite Finset.univ w.C' (fun v e => v ∈ e) (cliqueDeg w.C')
      _ = ∑ e ∈ w.C', edgeSigmaC w.C' e := rfl
  -- 3. Upper bound on ∑ e ∈ C', edgeSigmaC C' e
  have hsum_ub : ∑ e ∈ w.C', edgeSigmaC w.C' e ≤ w.C'.card * (k₀ + k₁ + 2) := by
    calc ∑ e ∈ w.C', edgeSigmaC w.C' e
        ≤ ∑ _e ∈ w.C', (k₀ + k₁ + 2) := by
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨u, v, rfl⟩ := sym2_exists_pair e
            have hadj : w.G'.Adj u v := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ he)
            rw [edgeSigmaC_pair w.C' (w.G'.ne_of_adj hadj)]
            exact hdegC.2.2.2.2 u v he
      _ = w.C'.card * (k₀ + k₁ + 2) := by simp
  -- 4. Cauchy-Schwarz
  have hcs := nat_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin w.n')) (cliqueDeg w.C')
  rw [Finset.card_univ, Fintype.card_fin, hhs_C, hsq_C] at hcs
  have hmul : 4 * w.C'.card * w.C'.card ≤ (k₀ + k₁ + 2) * w.n' * w.C'.card := by
    have h1 : (2 * w.C'.card) ^ 2 = 4 * w.C'.card * w.C'.card := by ring
    have h2 : w.n' * (w.C'.card * (k₀ + k₁ + 2)) = (k₀ + k₁ + 2) * w.n' * w.C'.card := by ring
    have hle : w.n' * ∑ e ∈ w.C', edgeSigmaC w.C' e ≤ w.n' * (w.C'.card * (k₀ + k₁ + 2)) :=
      Nat.mul_le_mul_left _ hsum_ub
    omega
  have hC_pos : 0 < w.C'.card := lt_of_lt_of_le hT w.hclique.card_ge
  have h4C : 4 * w.C'.card ≤ (k₀ + k₁ + 2) * w.n' :=
    Nat.le_of_mul_le_mul_right hmul hC_pos
  have hT_le := w.hclique.card_ge
  omega

#print axioms lemmaB_defect
#print axioms lemma3_budget_eq
#print axioms lemma4_O_bound
#print axioms lemma4_bounds_6_46
#print axioms lemma6_regular
#print axioms lemma6_degC_bound
#print axioms lemma6_cauchy_schwarz

end Erdos149
