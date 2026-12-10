/-
  `OPathFreeD5.lean`: `(e1)` P₃-freeness of `G'[O]` for `C6Free` graphs when `Δ + 3 ≤ r₀`
  (Lemmas E1–E3 + Corollary E4), tightening the `Δ = 5, T = 16` case table from 72 to 59 cells
  (`casesD5C6`) plus the profile-level bound `r₀ = 9 ∧ 1 ≤ k11_count w → n' ≤ 15`.
-/

import BoundsD5

namespace Erdos149

open scoped Classical
open SimpleGraph

/-! ### 1. Partition of `S_set w` and Cycle / Double-Counting Helpers -/

/-- Partition of `S_set w` by adjacency to the anchor edge `s(0, 1)`. -/
noncomputable def S11_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  (S_set w).filter fun s =>
    w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s ∧
    w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s

noncomputable def S10_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  (S_set w).filter fun s =>
    w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s ∧
    ¬ w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s

noncomputable def S01_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  (S_set w).filter fun s =>
    ¬ w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s ∧
    w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s

lemma S11_card_eq_k11_count {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card = k11_count w := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  unfold S11_set k11_count
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, S_set,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h0, h1⟩; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    have hs_ne0 : s ≠ ⟨0, h0_lt⟩ := (w.G'.ne_of_adj h0).symm
    have hs_ne1 : s ≠ ⟨1, h1_lt⟩ := (w.G'.ne_of_adj h1).symm
    have hs2 : 2 ≤ s.1 := by
      have hv0 : s.1 ≠ 0 := fun h => hs_ne0 (Fin.ext h)
      have hv1 : s.1 ≠ 1 := fun h => hs_ne1 (Fin.ext h)
      omega
    have hslt : s.1 < w.r₀ := by
      by_contra hge
      push Not at hge
      exact (w.hR₀_out s hge).1 h0
    exact ⟨⟨hs2, hslt⟩, h0, h1⟩

private lemma S_set_mem_partition {Δ T : ℕ} (w : ReducedWitness Δ T) {s : Fin w.n'}
    (hs : s ∈ S_set w) :
    s ∈ S11_set w ∨ s ∈ S10_set w ∨ s ∈ S01_set w := by
  have hs2 := (Finset.mem_filter.mp hs).2.1
  have hslt := (Finset.mem_filter.mp hs).2.2
  have hor := w.hR₀_in s hs2 hslt
  by_cases h0 : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s <;>
  by_cases h1 : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s
  · exact Or.inl (Finset.mem_filter.mpr ⟨hs, h0, h1⟩)
  · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hs, h0, h1⟩))
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hs, h0, h1⟩))
  · exfalso; rcases hor with ha | hb <;> contradiction

private lemma S11_disjoint_S10 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    Disjoint (S11_set w) (S10_set w) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2

private lemma S11_disjoint_S01 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    Disjoint (S11_set w) (S01_set w) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1

private lemma S10_disjoint_S01 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    Disjoint (S10_set w) (S01_set w) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1

private lemma S_partition_card {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card + (S10_set w).card + (S01_set w).card = w.r₀ - 2 := by
  have hunion : (S11_set w ∪ S10_set w) ∪ S01_set w = S_set w := by
    ext s
    simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hs
      rcases S_set_mem_partition w hs with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hdisj2 : Disjoint (S11_set w ∪ S10_set w) (S01_set w) :=
    Finset.disjoint_union_left.mpr ⟨S11_disjoint_S01 w, S10_disjoint_S01 w⟩
  have hcard := Finset.card_union_of_disjoint hdisj2
  rw [Finset.card_union_of_disjoint (S11_disjoint_S10 w), hunion, S_set_card] at hcard
  exact hcard.symm

private lemma S11_add_S10_le {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card + (S10_set w).card ≤ Δ - 1 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hsub : S11_set w ∪ S10_set w ⊆ (w.G'.neighborFinset v0).erase v1 := by
    intro s hs
    have hsS : s ∈ S_set w := by
      rcases Finset.mem_union.mp hs with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hs2 := (Finset.mem_filter.mp hsS).2.1
    refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [v1]; omega), ?_⟩
    rw [w.G'.mem_neighborFinset]
    rcases Finset.mem_union.mp hs with h | h
    · exact (Finset.mem_filter.mp h).2.1
    · exact (Finset.mem_filter.mp h).2.1
  have h1_mem : v1 ∈ w.G'.neighborFinset v0 :=
    (w.G'.mem_neighborFinset v0 v1).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem))
  have her := Finset.card_erase_add_one h1_mem
  have hdeg := w.hmaxDeg v0
  rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (S11_disjoint_S10 w)] at hle
  omega

private lemma S11_add_S01_le {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card + (S01_set w).card ≤ Δ - 1 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hsub : S11_set w ∪ S01_set w ⊆ (w.G'.neighborFinset v1).erase v0 := by
    intro s hs
    have hsS : s ∈ S_set w := by
      rcases Finset.mem_union.mp hs with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hs2 := (Finset.mem_filter.mp hsS).2.1
    refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [v0]; omega), ?_⟩
    rw [w.G'.mem_neighborFinset]
    rcases Finset.mem_union.mp hs with h | h
    · exact (Finset.mem_filter.mp h).2.2
    · exact (Finset.mem_filter.mp h).2.2
  have h0_mem : v0 ∈ w.G'.neighborFinset v1 :=
    (w.G'.mem_neighborFinset v1 v0).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)).symm
  have her := Finset.card_erase_add_one h0_mem
  have hdeg := w.hmaxDeg v1
  rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (S11_disjoint_S01 w)] at hle
  omega

private lemma O_nbr_S_nonempty {Δ T : ℕ} (w : ReducedWitness Δ T) {o : Fin w.n'}
    (ho : o ∈ O_set w) :
    (w.G'.neighborFinset o ∩ S_set w).Nonempty := by
  have ho_ge : w.r₀ ≤ o.1 := (Finset.mem_filter.mp ho).2
  obtain ⟨s, hs2, hslt, hso_C⟩ := w.houtside_to_S o ho_ge
  have hadj : w.G'.Adj o s := ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hso_C)).symm
  exact ⟨s, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o s).mpr hadj,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, hslt⟩⟩⟩

private lemma deg_O_split {Δ T : ℕ} (w : ReducedWitness Δ T) {o : Fin w.n'}
    (ho : o ∈ O_set w) :
    w.G'.degree o = (w.G'.neighborFinset o ∩ S_set w).card + (w.G'.neighborFinset o ∩ O_set w).card := by
  have ho_ge : w.r₀ ≤ o.1 := (Finset.mem_filter.mp ho).2
  have hno := w.hR₀_out o ho_ge
  rw [← w.G'.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (w.G'.neighborFinset o ∩ S_set w) (w.G'.neighborFinset o ∩ O_set w) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2.2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
    omega
  have hunion : (w.G'.neighborFinset o ∩ S_set w) ∪ (w.G'.neighborFinset o ∩ O_set w) =
      w.G'.neighborFinset o := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, S_set, O_set, Finset.mem_filter,
      Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases hx2 : x.1 < 2
      · exfalso
        by_cases hx0 : x.1 = 0
        · exact hno.1 ((Fin.ext hx0 : x = ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) ▸ hx.symm)
        · exact hno.2 ((Fin.ext (by dsimp; omega) : x = ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) ▸ hx.symm)
      · by_cases hxr : x.1 < w.r₀
        · exact Or.inl ⟨hx, by omega, hxr⟩
        · exact Or.inr ⟨hx, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma double_count_O_S {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidablePred (fun p : α × β => R p.1 p.2)]
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (fun a => R a b)] :
    ∑ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  calc ∑ a ∈ A, (B.filter (R a)).card
      = ∑ a ∈ A, ∑ _b ∈ B.filter (R a), 1 := by simp
    _ = ∑ a ∈ A, ∑ b ∈ B, if R a b then 1 else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_filter _ _
    _ = ∑ b ∈ B, ∑ a ∈ A, if R a b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, ∑ _a ∈ A.filter (fun a => R a b), 1 :=
        Finset.sum_congr rfl fun b _ => (Finset.sum_filter _ _).symm
    _ = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by simp

lemma sum_degS_O_eq_b_all {Δ T : ℕ} (w : ReducedWitness Δ T) :
    ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card = b_all w := by
  let E_SO := w.G'.edgeFinset.filter fun e => (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)
  calc ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card
      = ∑ o ∈ O_set w, (E_SO.filter fun e => o ∈ e).card := by
          refine Finset.sum_congr rfl fun o ho => ?_
          refine Finset.card_bij (fun s _ => s(s, o)) ?_ ?_ ?_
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
    _ = ∑ e ∈ E_SO, ((O_set w).filter fun o => o ∈ e).card :=
          double_count_O_S (O_set w) E_SO (fun o e => o ∈ e)
    _ = ∑ _e ∈ E_SO, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨_, ⟨s, hsS, hse⟩, ⟨o, hoO, hoe⟩⟩
          obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
          have hs_ne_o : s ≠ o := by
            intro h; subst h
            have h1 := (Finset.mem_filter.mp hsS).2.2
            have h2 := (Finset.mem_filter.mp hoO).2
            omega
          have hset : (O_set w).filter (fun z => z ∈ s(a, b)) = {o} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.mem_iff]
            constructor
            · rintro ⟨hzO, hzm⟩
              simp only [Sym2.mem_iff] at hse hoe
              rcases hse with rfl | rfl <;> rcases hoe with rfl | rfl
              · exact absurd rfl hs_ne_o
              · rcases hzm with rfl | rfl
                · exfalso; have := (Finset.mem_filter.mp hsS).2.2; have := (Finset.mem_filter.mp hzO).2; omega
                · rfl
              · rcases hzm with rfl | rfl
                · rfl
                · exfalso; have := (Finset.mem_filter.mp hsS).2.2; have := (Finset.mem_filter.mp hzO).2; omega
              · exact absurd rfl hs_ne_o
            · rintro rfl
              exact ⟨hoO, by simpa [Sym2.mem_iff] using hoe⟩
          rw [hset, Finset.card_singleton]
    _ = b_all w := by simp [b_all, E_SO]

private def c6CycleFun {V : Type*} (v0 v1 v2 v3 v4 v5 : V) : Fin 6 → V
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5

private lemma c6Free_not_cycle6 {V : Type*} {G : SimpleGraph V} (hC6 : C6Free G)
    (v0 v1 v2 v3 v4 v5 : V)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5)
    (a01 : G.Adj v0 v1) (a12 : G.Adj v1 v2) (a23 : G.Adj v2 v3)
    (a34 : G.Adj v3 v4) (a45 : G.Adj v4 v5) (a50 : G.Adj v5 v0) : False := by
  let f : Fin 6 → V := c6CycleFun v0 v1 v2 v3 v4 v5
  have hf_inj : Function.Injective f := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd hab (by assumption)
      | exact absurd hab.symm (by assumption)
  have hf_adj : ∀ i : Fin 6, G.Adj (f i) (f ⟨(i.1 + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩) := by
    intro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact a01
    · exact a12
    · exact a23
    · exact a34
    · exact a45
    · dsimp only [f]
      have hidx0 : (⟨(↑(⟨5, hi⟩ : Fin 6) + 1) % 6, Nat.mod_lt _ (Fin.pos ⟨5, hi⟩)⟩ : Fin 6) =
          ⟨0, by decide⟩ := Fin.ext (by simp)
      rw [hidx0]
      exact a50
  exact hC6 ⟨by decide, f, hf_inj, hf_adj⟩

private lemma not_cross_anchor_c6 {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {a b o₁ o₂ : Fin w.n'}
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hab : a ≠ b)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w)
    (ho12 : w.G'.Adj o₁ o₂) (hao1 : w.G'.Adj a o₁) (hbo2 : w.G'.Adj b o₂)
    (h0a : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a)
    (h1b : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ b) : False := by
  have hr0 := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have ha_b := (Finset.mem_filter.mp ha).2
  have hb_b := (Finset.mem_filter.mp hb).2
  have ho1_b := (Finset.mem_filter.mp ho₁).2
  have ho2_b := (Finset.mem_filter.mp ho₂).2
  have h01_adj : w.G'.Adj v0 v1 := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
  exact c6Free_not_cycle6 hC6 v0 a o₁ o₂ b v1
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hab
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (w.G'.ne_of_adj ho12)
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    h0a hao1 ho12 hbo2.symm h1b.symm h01_adj.symm

private lemma not_same_anchor_P3_c6 {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {z a b o₁ o₂ o₃ : Fin w.n'} (hz : z.1 < 2)
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hab : a ≠ b)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (h13 : o₁ ≠ o₃) (h12 : w.G'.Adj o₁ o₂) (h23 : w.G'.Adj o₂ o₃)
    (hza : w.G'.Adj z a) (hzb : w.G'.Adj z b)
    (hao1 : w.G'.Adj a o₁) (hbo3 : w.G'.Adj b o₃) : False := by
  have ha_b := (Finset.mem_filter.mp ha).2
  have hb_b := (Finset.mem_filter.mp hb).2
  have ho1_b := (Finset.mem_filter.mp ho₁).2
  have ho2_b := (Finset.mem_filter.mp ho₂).2
  have ho3_b := (Finset.mem_filter.mp ho₃).2
  exact c6Free_not_cycle6 hC6 z a o₁ o₂ o₃ b
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hab
    (w.G'.ne_of_adj h12)
    h13
    (Fin.ne_of_val_ne (by omega))
    (w.G'.ne_of_adj h23)
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hza hao1 h12 h23 hbo3.symm hzb.symm

/-! ### 2. Lemmas E1, E2, E3 -/

private lemma s11_forces_nbr_singleton {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ s : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (hadj : w.G'.Adj o₁ o₂)
    (hs1 : s ∈ w.G'.neighborFinset o₁ ∩ S_set w) (hs11 : s ∈ S11_set w) :
    w.G'.neighborFinset o₂ ∩ S_set w = {s} := by
  have hsS : s ∈ S_set w := (Finset.mem_inter.mp hs1).2
  have hso1 : w.G'.Adj s o₁ := ((w.G'.mem_neighborFinset o₁ s).mp (Finset.mem_inter.mp hs1).1).symm
  have hs0 : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s :=
    (Finset.mem_filter.mp hs11).2.1
  have hs1_adj : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s :=
    (Finset.mem_filter.mp hs11).2.2
  obtain ⟨b₀, hb₀⟩ := O_nbr_S_nonempty w ho₂
  have huniq : ∀ b ∈ w.G'.neighborFinset o₂ ∩ S_set w, b = s := by
    intro b hb
    by_contra hne
    have hbS : b ∈ S_set w := (Finset.mem_inter.mp hb).2
    have hbo2 : w.G'.Adj b o₂ := ((w.G'.mem_neighborFinset o₂ b).mp (Finset.mem_inter.mp hb).1).symm
    have hb2 := (Finset.mem_filter.mp hbS).2.1
    have hblt := (Finset.mem_filter.mp hbS).2.2
    rcases w.hR₀_in b hb2 hblt with hb0 | hb1
    · exact not_cross_anchor_c6 w hC6 hbS hsS hne ho₂ ho₁ hadj.symm hbo2 hso1 hb0 hs1_adj
    · exact not_cross_anchor_c6 w hC6 hsS hbS (Ne.symm hne) ho₁ ho₂ hadj hso1 hbo2 hs0 hb1
  have hs_in : s ∈ w.G'.neighborFinset o₂ ∩ S_set w := by
    rw [huniq b₀ hb₀] at hb₀
    exact hb₀
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hs_in, huniq⟩

/-- **Lemma E1**: For every edge `o₁ ~ o₂` in `G'[O]`, `(N(o₁) ∪ N(o₂)) ∩ S` lies entirely in
    `S10_set w`, entirely in `S01_set w`, or equals `{s}` for a single `s ∈ S11_set w`. -/
theorem c6free_O_edge_dichotomy {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (hadj : w.G'.Adj o₁ o₂) :
    let U := (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w
    U ⊆ S10_set w ∨ U ⊆ S01_set w ∨ ∃ s ∈ S11_set w, U = {s} := by
  intro U
  by_cases h11 : ∃ s ∈ U, s ∈ S11_set w
  · right; right
    rcases h11 with ⟨s, hsU, hs11⟩
    have hsU' : s ∈ w.G'.neighborFinset o₁ ∩ S_set w ∨ s ∈ w.G'.neighborFinset o₂ ∩ S_set w := by
      rcases Finset.mem_inter.mp hsU with ⟨hsN, hsS⟩
      rcases Finset.mem_union.mp hsN with h | h
      · exact Or.inl (Finset.mem_inter.mpr ⟨h, hsS⟩)
      · exact Or.inr (Finset.mem_inter.mpr ⟨h, hsS⟩)
    have hboth : w.G'.neighborFinset o₁ ∩ S_set w = {s} ∧ w.G'.neighborFinset o₂ ∩ S_set w = {s} := by
      rcases hsU' with h | h
      · have h2 := s11_forces_nbr_singleton w hC6 ho₁ ho₂ hadj h hs11
        have hs2 : s ∈ w.G'.neighborFinset o₂ ∩ S_set w := by rw [h2]; simp
        have h1 := s11_forces_nbr_singleton w hC6 ho₂ ho₁ hadj.symm hs2 hs11
        exact ⟨h1, h2⟩
      · have h1 := s11_forces_nbr_singleton w hC6 ho₂ ho₁ hadj.symm h hs11
        have hs1 : s ∈ w.G'.neighborFinset o₁ ∩ S_set w := by rw [h1]; simp
        have h2 := s11_forces_nbr_singleton w hC6 ho₁ ho₂ hadj hs1 hs11
        exact ⟨h1, h2⟩
    refine ⟨s, hs11, ?_⟩
    have hUeq : U = (w.G'.neighborFinset o₁ ∩ S_set w) ∪ (w.G'.neighborFinset o₂ ∩ S_set w) := by
      ext x; simp only [U, Finset.mem_inter, Finset.mem_union]; tauto
    rw [hUeq, hboth.1, hboth.2, Finset.union_self]
  · by_cases h10 : U ⊆ S10_set w
    · exact Or.inl h10
    · by_cases h01 : U ⊆ S01_set w
      · exact Or.inr (Or.inl h01)
      · exfalso
        obtain ⟨a, haU, ha10⟩ := Finset.not_subset.mp h10
        obtain ⟨b, hbU, hb01⟩ := Finset.not_subset.mp h01
        have haS : a ∈ S_set w := (Finset.mem_inter.mp haU).2
        have hbS : b ∈ S_set w := (Finset.mem_inter.mp hbU).2
        have ha01 : a ∈ S01_set w := by
          rcases S_set_mem_partition w haS with h | h | h
          · exact absurd ⟨a, haU, h⟩ h11
          · exact absurd h ha10
          · exact h
        have hb10 : b ∈ S10_set w := by
          rcases S_set_mem_partition w hbS with h | h | h
          · exact absurd ⟨b, hbU, h⟩ h11
          · exact h
          · exact absurd h hb01
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hb10 (h ▸ ha01)
        have ha_adj1 : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a :=
          (Finset.mem_filter.mp ha01).2.2
        have hb_adj0 : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ b :=
          (Finset.mem_filter.mp hb10).2.1
        rcases Finset.mem_union.mp (Finset.mem_inter.mp haU).1 with ha1 | ha2 <;>
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hbU).1 with hb1 | hb2
        · obtain ⟨c, hc⟩ := O_nbr_S_nonempty w ho₂
          have hcU : c ∈ U := Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
          have hcS : c ∈ S_set w := (Finset.mem_inter.mp hc).2
          have hco2 : w.G'.Adj c o₂ := ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc).1).symm
          rcases S_set_mem_partition w hcS with h | hc10 | hc01
          · exact absurd ⟨c, hcU, h⟩ h11
          · have hca : c ≠ a := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hc10 (h ▸ ha01)
            exact not_cross_anchor_c6 w hC6 hcS haS hca ho₂ ho₁ hadj.symm hco2
              ((w.G'.mem_neighborFinset o₁ a).mp ha1).symm (Finset.mem_filter.mp hc10).2.1 ha_adj1
          · have hbc : b ≠ c := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hb10 (h ▸ hc01)
            exact not_cross_anchor_c6 w hC6 hbS hcS hbc ho₁ ho₂ hadj
              ((w.G'.mem_neighborFinset o₁ b).mp hb1).symm hco2 hb_adj0 (Finset.mem_filter.mp hc01).2.2
        · exact not_cross_anchor_c6 w hC6 hbS haS hab.symm ho₂ ho₁ hadj.symm
            ((w.G'.mem_neighborFinset o₂ b).mp hb2).symm
            ((w.G'.mem_neighborFinset o₁ a).mp ha1).symm hb_adj0 ha_adj1
        · exact not_cross_anchor_c6 w hC6 hbS haS hab.symm ho₁ ho₂ hadj
            ((w.G'.mem_neighborFinset o₁ b).mp hb1).symm
            ((w.G'.mem_neighborFinset o₂ a).mp ha2).symm hb_adj0 ha_adj1
        · obtain ⟨c, hc⟩ := O_nbr_S_nonempty w ho₁
          have hcU : c ∈ U := Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
          have hcS : c ∈ S_set w := (Finset.mem_inter.mp hc).2
          have hco1 : w.G'.Adj c o₁ := ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc).1).symm
          rcases S_set_mem_partition w hcS with h | hc10 | hc01
          · exact absurd ⟨c, hcU, h⟩ h11
          · have hca : c ≠ a := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hc10 (h ▸ ha01)
            exact not_cross_anchor_c6 w hC6 hcS haS hca ho₁ ho₂ hadj hco1
              ((w.G'.mem_neighborFinset o₂ a).mp ha2).symm (Finset.mem_filter.mp hc10).2.1 ha_adj1
          · have hbc : b ≠ c := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hb10 (h ▸ hc01)
            exact not_cross_anchor_c6 w hC6 hbS hcS hbc ho₂ ho₁ hadj.symm
              ((w.G'.mem_neighborFinset o₂ b).mp hb2).symm hco1 hb_adj0 (Finset.mem_filter.mp hc01).2.2

/-- **Lemma E2**: For every 3-vertex path `o₁ - o₂ - o₃` in `G'[O]`, `o₁` and `o₃` share a
    unique `S`-neighbor `a ∈ S_set w`, with `N(o₁) ∩ S = N(o₃) ∩ S = {a}`. -/
theorem c6free_O_P3_unique_nbr {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ o₃ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (hne : o₁ ≠ o₃) (h12 : w.G'.Adj o₁ o₂) (h23 : w.G'.Adj o₂ o₃) :
    ∃ a ∈ S_set w,
      w.G'.neighborFinset o₁ ∩ S_set w = {a} ∧
      w.G'.neighborFinset o₃ ∩ S_set w = {a} := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  obtain ⟨m, hm⟩ := O_nbr_S_nonempty w ho₂
  have hm12 : m ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hm).2⟩
  have hm23 : m ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hm).2⟩
  have hE12 := c6free_O_edge_dichotomy w hC6 ho₁ ho₂ h12
  have hE23 := c6free_O_edge_dichotomy w hC6 ho₂ ho₃ h23
  have hz_exists : ∃ z : Fin w.n', z.1 < 2 ∧
      (∀ s ∈ w.G'.neighborFinset o₁ ∩ S_set w, w.G'.Adj z s) ∧
      (∀ s ∈ w.G'.neighborFinset o₃ ∩ S_set w, w.G'.Adj z s) := by
    rcases hE12 with h12_10 | h12_01 | ⟨s₁, hs1_11, hU12⟩ <;>
    rcases hE23 with h23_10 | h23_01 | ⟨s₂, hs2_11, hU23⟩
    · refine ⟨v0, by dsimp [v0]; omega, ?_, ?_⟩
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h12_10 hsU)).2.1
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h23_10 hsU)).2.1
    · exfalso; exact Finset.disjoint_left.mp (S10_disjoint_S01 w) (h12_10 hm12) (h23_01 hm23)
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S10 w)
        (by rw [hU23] at hm23; rw [Finset.mem_singleton.mp hm23]; exact hs2_11) (h12_10 hm12)
    · exfalso; exact Finset.disjoint_left.mp (S10_disjoint_S01 w) (h23_10 hm23) (h12_01 hm12)
    · refine ⟨v1, by dsimp [v1]; omega, ?_, ?_⟩
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h12_01 hsU)).2.2
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h23_01 hsU)).2.2
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S01 w)
        (by rw [hU23] at hm23; rw [Finset.mem_singleton.mp hm23]; exact hs2_11) (h12_01 hm12)
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S10 w)
        (by rw [hU12] at hm12; rw [Finset.mem_singleton.mp hm12]; exact hs1_11) (h23_10 hm23)
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S01 w)
        (by rw [hU12] at hm12; rw [Finset.mem_singleton.mp hm12]; exact hs1_11) (h23_01 hm23)
    · refine ⟨v0, by dsimp [v0]; omega, ?_, ?_⟩
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        rw [hU12, Finset.mem_singleton] at hsU
        rw [hsU]
        exact (Finset.mem_filter.mp hs1_11).2.1
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        rw [hU23, Finset.mem_singleton] at hsU
        rw [hsU]
        exact (Finset.mem_filter.mp hs2_11).2.1
  rcases hz_exists with ⟨z, hz_lt, hz1, hz3⟩
  obtain ⟨a, ha⟩ := O_nbr_S_nonempty w ho₁
  have haS : a ∈ S_set w := (Finset.mem_inter.mp ha).2
  have hao1 : w.G'.Adj a o₁ := ((w.G'.mem_neighborFinset o₁ a).mp (Finset.mem_inter.mp ha).1).symm
  have hza : w.G'.Adj z a := hz1 a ha
  obtain ⟨c, hc⟩ := O_nbr_S_nonempty w ho₃
  have huniq3 : ∀ b ∈ w.G'.neighborFinset o₃ ∩ S_set w, b = a := by
    intro b hb
    by_contra hne_ba
    have hbS : b ∈ S_set w := (Finset.mem_inter.mp hb).2
    have hbo3 : w.G'.Adj b o₃ := ((w.G'.mem_neighborFinset o₃ b).mp (Finset.mem_inter.mp hb).1).symm
    exact not_same_anchor_P3_c6 w hC6 hz_lt haS hbS (Ne.symm hne_ba) ho₁ ho₂ ho₃ hne h12 h23
      hza (hz3 b hb) hao1 hbo3
  have ha3 : a ∈ w.G'.neighborFinset o₃ ∩ S_set w := by
    rw [huniq3 c hc] at hc
    exact hc
  have hao3 : w.G'.Adj a o₃ := ((w.G'.mem_neighborFinset o₃ a).mp (Finset.mem_inter.mp ha3).1).symm
  have huniq1 : ∀ b ∈ w.G'.neighborFinset o₁ ∩ S_set w, b = a := by
    intro b hb
    by_contra hne_ba
    have hbS : b ∈ S_set w := (Finset.mem_inter.mp hb).2
    have hbo1 : w.G'.Adj b o₁ := ((w.G'.mem_neighborFinset o₁ b).mp (Finset.mem_inter.mp hb).1).symm
    exact not_same_anchor_P3_c6 w hC6 hz_lt hbS haS hne_ba ho₁ ho₂ ho₃ hne h12 h23
      (hz1 b hb) hza hbo1 hao3
  exact ⟨a, haS,
    Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, huniq1⟩,
    Finset.eq_singleton_iff_unique_mem.mpr ⟨ha3, huniq3⟩⟩

private lemma E1_common_anchor_of_distinct_nbrs {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ u₁ a b : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (hu₁ : u₁ ∈ O_set w) (h1u : w.G'.Adj o₁ u₁)
    (hab : a ≠ b) (ha1 : w.G'.neighborFinset o₁ ∩ S_set w = {a})
    (hb1 : w.G'.neighborFinset u₁ ∩ S_set w = {b}) :
    ∃ z : Fin w.n', z.1 < 2 ∧ w.G'.Adj z a ∧ w.G'.Adj z b := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have ha_mem : a ∈ w.G'.neighborFinset o₁ ∩ S_set w := by rw [ha1]; simp
  have hb_mem : b ∈ w.G'.neighborFinset u₁ ∩ S_set w := by rw [hb1]; simp
  have haU : a ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset u₁) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp ha_mem).1, (Finset.mem_inter.mp ha_mem).2⟩
  have hbU : b ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset u₁) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hb_mem).1, (Finset.mem_inter.mp hb_mem).2⟩
  rcases c6free_O_edge_dichotomy w hC6 ho₁ hu₁ h1u with h10 | h01 | ⟨s, _, hUs⟩
  · exact ⟨v0, by dsimp [v0]; omega, (Finset.mem_filter.mp (h10 haU)).2.1, (Finset.mem_filter.mp (h10 hbU)).2.1⟩
  · exact ⟨v1, by dsimp [v1]; omega, (Finset.mem_filter.mp (h01 haU)).2.2, (Finset.mem_filter.mp (h01 hbU)).2.2⟩
  · exfalso
    rw [hUs, Finset.mem_singleton] at haU hbU
    exact hab (haU.trans hbU.symm)

/-- **Lemma E3 (general)**: Whenever `Δ + 3 ≤ w.r₀` and `C6Free w.G'`, `G'[O]` contains no `P₃`. -/
theorem no_P3_in_O_of_c6Free {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    (hr₀ : Δ + 3 ≤ w.r₀)
    {o₁ o₂ o₃ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (hne : o₁ ≠ o₃) (h12 : w.G'.Adj o₁ o₂) (h23 : w.G'.Adj o₂ o₃) : False := by
  have hr₀_le := w.hr₀_le_two_Δ
  obtain ⟨a, haS, ha1, _⟩ := c6free_O_P3_unique_nbr w hC6 ho₁ ho₂ ho₃ hne h12 h23
  have ho₁_ge : w.r₀ ≤ o₁.1 := (Finset.mem_filter.mp ho₁).2
  obtain ⟨s₀, hs₀2, hs₀lt, hs₀o₁_C⟩ := w.houtside_to_S o₁ ho₁_ge
  have hs₀_in : s₀ ∈ w.G'.neighborFinset o₁ ∩ S_set w := Finset.mem_inter.mpr
    ⟨(w.G'.mem_neighborFinset o₁ s₀).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hs₀o₁_C)).symm,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀2, hs₀lt⟩⟩
  rw [ha1, Finset.mem_singleton] at hs₀_in
  have hao₁_C : s(a, o₁) ∈ w.C' := hs₀_in ▸ hs₀o₁_C
  let D := w.G'.neighborFinset o₁ ∩ O_set w
  have hdeg_o1 : w.G'.degree o₁ = 1 + D.card := by
    rw [deg_O_split w ho₁, ha1, Finset.card_singleton]
  have hmin_o1 := reduced_min_degree w o₁
  have hD_ge2 : 1 < D.card := by omega
  obtain ⟨u₁, hu₁D, u₂, hu₂D, hu12⟩ := Finset.one_lt_card.mp hD_ge2
  have hu₁O : u₁ ∈ O_set w := (Finset.mem_inter.mp hu₁D).2
  have hu₂O : u₂ ∈ O_set w := (Finset.mem_inter.mp hu₂D).2
  have ho1u1 : w.G'.Adj o₁ u₁ := (w.G'.mem_neighborFinset o₁ u₁).mp (Finset.mem_inter.mp hu₁D).1
  have ho1u2 : w.G'.Adj o₁ u₂ := (w.G'.mem_neighborFinset o₁ u₂).mp (Finset.mem_inter.mp hu₂D).1
  obtain ⟨b, hbS, hbu1, hbu2⟩ :=
    c6free_O_P3_unique_nbr w hC6 hu₁O ho₁ hu₂O hu12 ho1u1.symm ho1u2
  have hDu_nbr : ∀ u ∈ D, w.G'.neighborFinset u ∩ S_set w = {b} := by
    intro u huD
    by_cases hu : u = u₁
    · exact hu ▸ hbu1
    · have huO : u ∈ O_set w := (Finset.mem_inter.mp huD).2
      have ho1u : w.G'.Adj o₁ u := (w.G'.mem_neighborFinset o₁ u).mp (Finset.mem_inter.mp huD).1
      obtain ⟨b', _, hbu, hbu1'⟩ :=
        c6free_O_P3_unique_nbr w hC6 huO ho₁ hu₁O hu ho1u.symm ho1u1
      have hbb' : b' = b := by
        have hmem : b' ∈ ({b} : Finset (Fin w.n')) := by rw [← hbu1, hbu1']; simp
        exact Finset.mem_singleton.mp hmem
      exact hbb' ▸ hbu
  by_cases hba : b = a
  · subst hba
    have hD_sub : D ⊆ w.G'.neighborFinset b ∩ w.G'.neighborFinset o₁ := by
      intro u huD
      have hNu : w.G'.neighborFinset u ∩ S_set w = {b} := hDu_nbr u huD
      have hb_in : b ∈ w.G'.neighborFinset u ∩ S_set w := by rw [hNu]; simp
      have hbu_adj : w.G'.Adj b u := ((w.G'.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb_in).1).symm
      exact Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset b u).mpr hbu_adj, (Finset.mem_inter.mp huD).1⟩
    have hD_le := Finset.card_le_card hD_sub
    have hdef := reduced_defect_inequality w hao₁_C
    have hdeg_b := w.hmaxDeg b
    have hdeg_o1_le := w.hmaxDeg o₁
    omega
  · obtain ⟨z, hz_lt, hza, hzb⟩ :=
      E1_common_anchor_of_distinct_nbrs w hC6 ho₁ hu₁O ho1u1 (Ne.symm hba) ha1 hbu1
    have ha_b := (Finset.mem_filter.mp haS).2
    have hb_b := (Finset.mem_filter.mp hbS).2
    have hu1_b := (Finset.mem_filter.mp hu₁O).2
    have hu2_b := (Finset.mem_filter.mp hu₂O).2
    have hao1_adj : w.G'.Adj a o₁ := by
      have hm : a ∈ w.G'.neighborFinset o₁ ∩ S_set w := by rw [ha1]; simp
      exact ((w.G'.mem_neighborFinset o₁ a).mp (Finset.mem_inter.mp hm).1).symm
    have hbu1_adj : w.G'.Adj b u₁ := by
      have hm : b ∈ w.G'.neighborFinset u₁ ∩ S_set w := by rw [hbu1]; simp
      exact ((w.G'.mem_neighborFinset u₁ b).mp (Finset.mem_inter.mp hm).1).symm
    have hbu2_adj : w.G'.Adj b u₂ := by
      have hm : b ∈ w.G'.neighborFinset u₂ ∩ S_set w := by rw [hbu2]; simp
      exact ((w.G'.mem_neighborFinset u₂ b).mp (Finset.mem_inter.mp hm).1).symm
    by_cases hu12_adj : w.G'.Adj u₁ u₂
    · exact c6Free_not_cycle6 hC6 z a o₁ u₁ u₂ b
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Ne.symm hba)
        (w.G'.ne_of_adj ho1u1)
        (w.G'.ne_of_adj ho1u2)
        (Fin.ne_of_val_ne (by omega))
        hu12
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        hza hao1_adj ho1u1 hu12_adj hbu2_adj.symm hzb.symm
    · have hdeg_u2 : w.G'.degree u₂ = 1 + (w.G'.neighborFinset u₂ ∩ O_set w).card := by
        rw [deg_O_split w hu₂O, hbu2, Finset.card_singleton]
      have hmin_u2 := reduced_min_degree w u₂
      have ho1_u2 : o₁ ∈ w.G'.neighborFinset u₂ ∩ O_set w :=
        Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset u₂ o₁).mpr ho1u2.symm, ho₁⟩
      have her_pos : 0 < ((w.G'.neighborFinset u₂ ∩ O_set w).erase o₁).card := by
        have her := Finset.card_erase_add_one ho1_u2
        omega
      obtain ⟨w', hw'_er⟩ := Finset.card_pos.mp her_pos
      have hw'_ne_o1 : w' ≠ o₁ := (Finset.mem_erase.mp hw'_er).1
      have hw'_mem := (Finset.mem_erase.mp hw'_er).2
      have hw'O : w' ∈ O_set w := (Finset.mem_inter.mp hw'_mem).2
      have hw'_b := (Finset.mem_filter.mp hw'O).2
      have hu2w' : w.G'.Adj u₂ w' := (w.G'.mem_neighborFinset u₂ w').mp (Finset.mem_inter.mp hw'_mem).1
      have hw'_ne_u1 : w' ≠ u₁ := by
        intro h; subst h; exact hu12_adj hu2w'.symm
      obtain ⟨c, _, ha1', hcw'⟩ :=
        c6free_O_P3_unique_nbr w hC6 ho₁ hu₂O hw'O hw'_ne_o1.symm ho1u2 hu2w'
      have hca : c = a := by
        have hm : c ∈ ({a} : Finset (Fin w.n')) := by rw [← ha1, ha1']; simp
        exact Finset.mem_singleton.mp hm
      have haw' : w.G'.Adj w' a := by
        have hm : a ∈ w.G'.neighborFinset w' ∩ S_set w := by rw [hcw', hca]; simp
        exact (w.G'.mem_neighborFinset w' a).mp (Finset.mem_inter.mp hm).1
      exact c6Free_not_cycle6 hC6 a o₁ u₁ b u₂ w'
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Ne.symm hba)
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (w.G'.ne_of_adj ho1u1)
        (Fin.ne_of_val_ne (by omega))
        (w.G'.ne_of_adj ho1u2)
        hw'_ne_o1.symm
        (Fin.ne_of_val_ne (by omega))
        hu12
        hw'_ne_u1.symm
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (w.G'.ne_of_adj hu2w')
        hao1_adj ho1u1 hbu1_adj.symm hbu2_adj hu2w' haw'

/-- Specialization of Lemma E3 to `Δ = 5, T = 16, r₀ ∈ {8, 9, 10}`. -/
theorem c6free_no_P3_in_O_d5_rge8 (w : ReducedWitness 5 16) (hC6 : C6Free w.G')
    (hr₀ : 8 ≤ w.r₀)
    {o₁ o₂ o₃ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (hne : o₁ ≠ o₃) (h12 : w.G'.Adj o₁ o₂) (h23 : w.G'.Adj o₂ o₃) : False :=
  no_P3_in_O_of_c6Free w hC6 (by omega) ho₁ ho₂ ho₃ hne h12 h23

/-- Every vertex in `O` has at most `1` neighbor in `O` when `Δ + 3 ≤ w.r₀` and `C6Free w.G'`. -/
theorem c6free_deg_O_le_one {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    (hr₀ : Δ + 3 ≤ w.r₀) {o : Fin w.n'} (ho : o ∈ O_set w) :
    (w.G'.neighborFinset o ∩ O_set w).card ≤ 1 := by
  by_contra hgt
  have h1 : 1 < (w.G'.neighborFinset o ∩ O_set w).card := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp h1
  exact no_P3_in_O_of_c6Free w hC6 hr₀
    (Finset.mem_inter.mp hu₁).2 ho (Finset.mem_inter.mp hu₂).2 hne
    ((w.G'.mem_neighborFinset o u₁).mp (Finset.mem_inter.mp hu₁).1).symm
    ((w.G'.mem_neighborFinset o u₂).mp (Finset.mem_inter.mp hu₂).1)

/-! ### 3. Corollary E4 (`Δ = 5, T = 16`) & `casesD5C6` (59 Cells) -/

private lemma c6free_O_edge_side_card_four_r9 (w : ReducedWitness 5 16) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) {o₁ o₂ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w)
    (hadj : w.G'.Adj o₁ o₂) :
    let U := (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w
    (U ⊆ S10_set w ∧ (S10_set w).card = 4) ∨ (U ⊆ S01_set w ∧ (S01_set w).card = 4) := by
  intro U
  have hdeg_O1 : (w.G'.neighborFinset o₁ ∩ O_set w).card = 1 := by
    have hle := c6free_deg_O_le_one w hC6 (by omega) ho₁
    have hge : 1 ≤ (w.G'.neighborFinset o₁ ∩ O_set w).card :=
      Finset.card_pos.mpr ⟨o₂, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ o₂).mpr hadj, ho₂⟩⟩
    omega
  have hdeg_O2 : (w.G'.neighborFinset o₂ ∩ O_set w).card = 1 := by
    have hle := c6free_deg_O_le_one w hC6 (by omega) ho₂
    have hge : 1 ≤ (w.G'.neighborFinset o₂ ∩ O_set w).card :=
      Finset.card_pos.mpr ⟨o₁, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ o₁).mpr hadj.symm, ho₁⟩⟩
    omega
  have hmin1 := reduced_min_degree w o₁
  have hmin2 := reduced_min_degree w o₂
  have hsp1 := deg_O_split w ho₁
  have hsp2 := deg_O_split w ho₂
  have hS1_ge3 : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by omega
  have hS2_ge3 : 3 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by omega
  have side_card_four : ∀ (A : Finset (Fin w.n')), A.card ≤ 4 → U ⊆ A → A.card = 4 := by
    intro A hA4 hUA
    by_contra hne4
    have hA3 : A.card ≤ 3 := by omega
    have hsub1 : w.G'.neighborFinset o₁ ∩ S_set w ⊆ A := by
      intro x hx
      exact hUA (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩)
    have hsub2 : w.G'.neighborFinset o₂ ∩ S_set w ⊆ A := by
      intro x hx
      exact hUA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩)
    have heq1 : w.G'.neighborFinset o₁ ∩ S_set w = A :=
      Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : w.G'.neighborFinset o₂ ∩ S_set w = A :=
      Finset.eq_of_subset_of_card_le hsub2 (by omega)
    have hS1_card : (w.G'.neighborFinset o₁ ∩ S_set w).card = 3 := by
      have := Finset.card_le_card hsub1; omega
    have ho₁_ge : w.r₀ ≤ o₁.1 := (Finset.mem_filter.mp ho₁).2
    obtain ⟨s₁, hs1_2, hs1_lt, hs1o1_C⟩ := w.houtside_to_S o₁ ho₁_ge
    have hs1_in1 : s₁ ∈ w.G'.neighborFinset o₁ ∩ S_set w := Finset.mem_inter.mpr
      ⟨(w.G'.mem_neighborFinset o₁ s₁).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hs1o1_C)).symm,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1_2, hs1_lt⟩⟩
    have hs1_in2 : s₁ ∈ w.G'.neighborFinset o₂ ∩ S_set w := by rw [heq2, ← heq1]; exact hs1_in1
    have hs1o2 : w.G'.Adj s₁ o₂ := ((w.G'.mem_neighborFinset o₂ s₁).mp (Finset.mem_inter.mp hs1_in2).1).symm
    have ho2_inter : o₂ ∈ w.G'.neighborFinset s₁ ∩ w.G'.neighborFinset o₁ :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s₁ o₂).mpr hs1o2, (w.G'.mem_neighborFinset o₁ o₂).mpr hadj⟩
    have hinter_pos : 1 ≤ (w.G'.neighborFinset s₁ ∩ w.G'.neighborFinset o₁).card :=
      Finset.card_pos.mpr ⟨o₂, ho2_inter⟩
    have hdef := reduced_defect_inequality w hs1o1_C
    have hdeg_s1 := w.hmaxDeg s₁
    omega
  rcases c6free_O_edge_dichotomy w hC6 ho₁ ho₂ hadj with h10 | h01 | ⟨s, _, hUs⟩
  · have h4 : (S10_set w).card ≤ 4 := by have := S11_add_S10_le w; omega
    exact Or.inl ⟨h10, side_card_four (S10_set w) h4 h10⟩
  · have h4 : (S01_set w).card ≤ 4 := by have := S11_add_S01_le w; omega
    exact Or.inr ⟨h01, side_card_four (S01_set w) h4 h01⟩
  · exfalso
    have hsub1 : w.G'.neighborFinset o₁ ∩ S_set w ⊆ U := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    have hle := Finset.card_le_card hsub1
    dsimp only [U] at hle
    rw [hUs, Finset.card_singleton] at hle
    omega

private lemma r9_k11_zero_O_le_seven (w : ReducedWitness 5 16) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk0 : k11_count w = 0)
    (A B : Finset (Fin w.n'))
    (hA_sub : A ⊆ S_set w) (hB_sub : B ⊆ S_set w)
    (hA_card : A.card = 4) (hB_card : B.card = 3)
    (hAB_disj : Disjoint A B)
    (hmatch_sub_A : ∀ o₁ ∈ O_set w, ∀ o₂ ∈ O_set w, w.G'.Adj o₁ o₂ →
      (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w ⊆ A) :
    (O_set w).card ≤ 7 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  let O_match := (O_set w).filter fun o => (w.G'.neighborFinset o ∩ O_set w).card = 1
  let O_iso := (O_set w).filter fun o => (w.G'.neighborFinset o ∩ O_set w).card = 0
  have hO_split : O_iso ∪ O_match = O_set w := by
    ext o
    simp only [O_iso, O_match, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ho
      have hle := c6free_deg_O_le_one w hC6 (by omega) ho
      rcases (by omega : (w.G'.neighborFinset o ∩ O_set w).card = 0 ∨
          (w.G'.neighborFinset o ∩ O_set w).card = 1) with h0 | h1
      · exact Or.inl ⟨ho, h0⟩
      · exact Or.inr ⟨ho, h1⟩
  have hO_disj : Disjoint O_iso O_match := by
    rw [Finset.disjoint_left]
    intro o h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hO_card_sum : O_iso.card + O_match.card = (O_set w).card := by
    rw [← Finset.card_union_of_disjoint hO_disj, hO_split]
  have hmatch_A : ∀ o ∈ O_match,
      w.G'.neighborFinset o ∩ S_set w ⊆ A ∧
      w.G'.neighborFinset o ∩ B = ∅ ∧
      3 ≤ (w.G'.neighborFinset o ∩ A).card := by
    intro o ho
    have hoO : o ∈ O_set w := (Finset.mem_filter.mp ho).1
    have hdegO : (w.G'.neighborFinset o ∩ O_set w).card = 1 := (Finset.mem_filter.mp ho).2
    obtain ⟨o', ho'⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o ∩ O_set w).card)
    have ho'O : o' ∈ O_set w := (Finset.mem_inter.mp ho').2
    have hoo' : w.G'.Adj o o' := (w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1
    have hsubA : w.G'.neighborFinset o ∩ S_set w ⊆ A := by
      intro s hs
      exact hmatch_sub_A o hoO o' ho'O hoo'
        (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩)
    have hB_empty : w.G'.neighborFinset o ∩ B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      have hbA : b ∈ A := hsubA (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).1, hB_sub (Finset.mem_inter.mp hb).2⟩)
      exact Finset.disjoint_left.mp hAB_disj hbA (Finset.mem_inter.mp hb).2
    have hinter_eq : w.G'.neighborFinset o ∩ A = w.G'.neighborFinset o ∩ S_set w := by
      ext s
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1, hA_sub h.2⟩, fun h => ⟨h.1, hsubA (Finset.mem_inter.mpr h)⟩⟩
    have hmin := reduced_min_degree w o
    have hsp := deg_O_split w hoO
    refine ⟨hsubA, hB_empty, ?_⟩
    rw [hinter_eq]
    omega
  have hmatch_le5 : O_match.card ≤ 5 := by
    have hsum_le : ∑ o ∈ O_match, (w.G'.neighborFinset o ∩ A).card ≤ ∑ a ∈ A, (w.G'.neighborFinset a ∩ O_set w).card := by
      have h1 : ∀ o ∈ O_match, (w.G'.neighborFinset o ∩ A).card =
          (A.filter fun a => w.G'.Adj o a).card := fun o _ => by
        congr 1; ext a; simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
      have h2 : ∑ o ∈ O_match, (A.filter fun a => w.G'.Adj o a).card =
          ∑ a ∈ A, (O_match.filter fun o => w.G'.Adj o a).card :=
        double_count_O_S O_match A (fun o a => w.G'.Adj o a)
      rw [Finset.sum_congr rfl h1, h2]
      refine Finset.sum_le_sum fun a _ => Finset.card_le_card fun o ho => ?_
      rcases Finset.mem_filter.mp ho with ⟨hoM, hoa⟩
      exact Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset a o).mpr hoa.symm, (Finset.mem_filter.mp hoM).1⟩
    have hleft : 3 * O_match.card ≤ ∑ o ∈ O_match, (w.G'.neighborFinset o ∩ A).card := by
      calc 3 * O_match.card = ∑ _o ∈ O_match, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ o ∈ O_match, (w.G'.neighborFinset o ∩ A).card :=
            Finset.sum_le_sum fun o ho => (hmatch_A o ho).2.2
    have hright : ∑ a ∈ A, (w.G'.neighborFinset a ∩ O_set w).card ≤ 16 := by
      calc ∑ a ∈ A, (w.G'.neighborFinset a ∩ O_set w).card
          ≤ ∑ _a ∈ A, 4 := by
            refine Finset.sum_le_sum fun a ha => ?_
            have haS := hA_sub ha
            have ha2 := (Finset.mem_filter.mp haS).2.1
            have halt := (Finset.mem_filter.mp haS).2.2
            obtain ⟨z, hz01, hza⟩ : ∃ z : Fin w.n', z.1 < 2 ∧ z ∈ w.G'.neighborFinset a := by
              rcases w.hR₀_in a ha2 halt with h0 | h1
              · exact ⟨v0, by dsimp [v0]; omega, (w.G'.mem_neighborFinset a v0).mpr h0.symm⟩
              · exact ⟨v1, by dsimp [v1]; omega, (w.G'.mem_neighborFinset a v1).mpr h1.symm⟩
            have hsub : w.G'.neighborFinset a ∩ O_set w ⊆ (w.G'.neighborFinset a).erase z := by
              intro o ho
              have ho_ge := (Finset.mem_filter.mp (Finset.mem_inter.mp ho).2).2
              exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega), (Finset.mem_inter.mp ho).1⟩
            have her := Finset.card_erase_add_one hza
            have hdeg := w.hmaxDeg a
            rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
            have hle := Finset.card_le_card hsub
            omega
        _ = 16 := by simp [hA_card]
    omega
  have hmatch_even : Even O_match.card := by
    let H := w.G'.induce (O_match : Set (Fin w.n'))
    have hdeg1 : ∀ v : (O_match : Set (Fin w.n')), H.degree v = 1 := by
      intro ⟨o, ho⟩
      have hoM : o ∈ O_match := ho
      have hdegO : (w.G'.neighborFinset o ∩ O_set w).card = 1 := (Finset.mem_filter.mp hoM).2
      rw [← H.card_neighborFinset_eq_degree]
      rw [← hdegO]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro ⟨x, hx⟩ hxn
        rw [SimpleGraph.mem_neighborFinset] at hxn
        exact Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o x).mpr hxn, (Finset.mem_filter.mp hx).1⟩
      · intro ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ h; exact Subtype.ext h
      · intro x hx
        have hxO : x ∈ O_set w := (Finset.mem_inter.mp hx).2
        have hox : w.G'.Adj o x := (w.G'.mem_neighborFinset o x).mp (Finset.mem_inter.mp hx).1
        have hx_le := c6free_deg_O_le_one w hC6 (by omega) hxO
        have hx_ge : 1 ≤ (w.G'.neighborFinset x ∩ O_set w).card :=
          Finset.card_pos.mpr ⟨o, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset x o).mpr hox.symm,
            (Finset.mem_filter.mp hoM).1⟩⟩
        have hxM : x ∈ O_match := Finset.mem_filter.mpr ⟨hxO, by omega⟩
        exact ⟨⟨x, hxM⟩, (H.mem_neighborFinset ⟨o, ho⟩ ⟨x, hxM⟩).mpr hox, rfl⟩
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hleft : ∑ v : (O_match : Set (Fin w.n')), H.degree v = O_match.card := by
      calc ∑ v : (O_match : Set (Fin w.n')), H.degree v
          = ∑ _v : (O_match : Set (Fin w.n')), 1 := Finset.sum_congr rfl fun v _ => hdeg1 v
        _ = Fintype.card (O_match : Set (Fin w.n')) := by simp
        _ = O_match.card := Fintype.card_coe O_match
    rw [hleft] at hsum
    exact ⟨H.edgeFinset.card, by omega⟩
  have hmatch_le4 : O_match.card ≤ 4 := by
    rw [Nat.even_iff] at hmatch_even
    omega
  have hball := lemma4_b_all_eq (by omega : 1 ≤ 5) w
  have hb_all_le : b_all w ≤ 28 := by rw [hr9, hk0] at hball; omega
  have hsum_degS := sum_degS_O_eq_b_all w
  have hsum_bound : 4 * O_iso.card + 3 * O_match.card ≤ b_all w := by
    have hpart : ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card =
        (∑ o ∈ O_iso, (w.G'.neighborFinset o ∩ S_set w).card) +
        (∑ o ∈ O_match, (w.G'.neighborFinset o ∩ S_set w).card) := by
      rw [← hO_split, Finset.sum_union hO_disj]
    have hiso_sum : 4 * O_iso.card ≤ ∑ o ∈ O_iso, (w.G'.neighborFinset o ∩ S_set w).card := by
      calc 4 * O_iso.card = ∑ _o ∈ O_iso, 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ o ∈ O_iso, (w.G'.neighborFinset o ∩ S_set w).card := by
            refine Finset.sum_le_sum fun o ho => ?_
            have hoO := (Finset.mem_filter.mp ho).1
            have hdeg0 := (Finset.mem_filter.mp ho).2
            have hmin := reduced_min_degree w o
            have hsp := deg_O_split w hoO
            omega
    have hmatch_sum : 3 * O_match.card ≤ ∑ o ∈ O_match, (w.G'.neighborFinset o ∩ S_set w).card := by
      calc 3 * O_match.card = ∑ _o ∈ O_match, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ o ∈ O_match, (w.G'.neighborFinset o ∩ S_set w).card := by
            refine Finset.sum_le_sum fun o ho => ?_
            have hoO := (Finset.mem_filter.mp ho).1
            have hdeg1 := (Finset.mem_filter.mp ho).2
            have hmin := reduced_min_degree w o
            have hsp := deg_O_split w hoO
            omega
    omega
  by_contra hgt7
  have hO_eq8 : (O_set w).card = 8 := by omega
  have hmatch_eq4 : O_match.card = 4 := by omega
  have hiso_eq4 : O_iso.card = 4 := by omega
  have hb_all_eq28 : b_all w = 28 := by omega
  have haS0 : a_S w = 0 := by rw [hr9, hk0, hb_all_eq28] at hball; omega
  have hsS0 : s_S 5 w = 0 := by rw [hr9, hk0, hb_all_eq28] at hball; omega
  have hK34 : ∀ b ∈ B, ∀ x ∈ O_iso, w.G'.Adj b x := by
    intro b hb x hx
    have hbS := hB_sub hb
    have hb2 := (Finset.mem_filter.mp hbS).2.1
    have hblt := (Finset.mem_filter.mp hbS).2.2
    have hdeg_b : w.G'.degree b = 5 := by
      have hle : 5 - w.G'.degree b ≤ s_S 5 w := by
        unfold s_S
        exact Finset.single_le_sum (f := fun s => 5 - w.G'.degree s) (fun _ _ => Nat.zero_le _) hbS
      have hmax := w.hmaxDeg b
      omega
    have hnoS : ∀ s ∈ S_set w, ¬ w.G'.Adj b s := by
      intro s hs hadj
      have he_mem : s(b, s) ∈ w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w := by
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
        intro v hv; simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
      have hpos : 0 < a_S w := Finset.card_pos.mpr ⟨s(b, s), he_mem⟩
      omega
    have hno_match : ∀ o ∈ O_match, ¬ w.G'.Adj b o := by
      intro o ho hadj
      have ho_in : b ∈ w.G'.neighborFinset o ∩ B :=
        Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o b).mpr hadj.symm, hb⟩
      rw [(hmatch_A o ho).2.1] at ho_in
      exact Finset.notMem_empty b ho_in
    have h01_le1 : (w.G'.neighborFinset b ∩ ({v0, v1} : Finset (Fin w.n'))).card ≤ 1 := by
      by_contra hgt1
      have hboth : ∃ y₁ ∈ w.G'.neighborFinset b ∩ {v0, v1},
          ∃ y₂ ∈ w.G'.neighborFinset b ∩ {v0, v1}, y₁ ≠ y₂ := Finset.one_lt_card.mp (by omega)
      rcases hboth with ⟨y₁, hy₁, y₂, hy₂, hyne⟩
      have hy1_set := (Finset.mem_inter.mp hy₁).2
      have hy2_set := (Finset.mem_inter.mp hy₂).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_set hy2_set
      have h0b : w.G'.Adj v0 b := by
        rcases hy1_set with rfl | rfl <;> rcases hy2_set with rfl | rfl
        · exact absurd rfl hyne
        · exact ((w.G'.mem_neighborFinset b v0).mp (Finset.mem_inter.mp hy₁).1).symm
        · exact ((w.G'.mem_neighborFinset b v0).mp (Finset.mem_inter.mp hy₂).1).symm
        · exact absurd rfl hyne
      have h1b : w.G'.Adj v1 b := by
        rcases hy1_set with rfl | rfl <;> rcases hy2_set with rfl | rfl
        · exact absurd rfl hyne
        · exact ((w.G'.mem_neighborFinset b v1).mp (Finset.mem_inter.mp hy₂).1).symm
        · exact ((w.G'.mem_neighborFinset b v1).mp (Finset.mem_inter.mp hy₁).1).symm
        · exact absurd rfl hyne
      have hb_k11 : b ∈ w.G'.neighborFinset v0 ∩ w.G'.neighborFinset v1 :=
        Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset v0 b).mpr h0b, (w.G'.mem_neighborFinset v1 b).mpr h1b⟩
      have hk_pos : 0 < k11_count w := Finset.card_pos.mpr ⟨b, hb_k11⟩
      omega
    have hNb_sub : w.G'.neighborFinset b ⊆ (w.G'.neighborFinset b ∩ {v0, v1}) ∪ O_iso := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      by_cases hy2 : y.1 < 2
      · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset b y).mpr hy, ?_⟩)
        by_cases hy0 : y.1 = 0
        · have hy0' : y = v0 := Fin.ext hy0
          simp [hy0']
        · have hy1 : y = v1 := Fin.ext (by dsimp [v1]; omega)
          simp [hy1]
      · by_cases hyr : y.1 < w.r₀
        · exfalso
          exact hnoS y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hyr⟩) hy
        · have hyO : y ∈ O_set w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          rw [← hO_split, Finset.mem_union] at hyO
          rcases hyO with hyIso | hyMatch
          · exact Finset.mem_union_right _ hyIso
          · exact absurd hy (hno_match y hyMatch)
    have hdisj_b : Disjoint (w.G'.neighborFinset b ∩ ({v0, v1} : Finset (Fin w.n'))) O_iso := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hP := (Finset.mem_inter.mp hy1).2
      have hO := (Finset.mem_filter.mp (Finset.mem_filter.mp hy2).1).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl <;> dsimp [v0, v1] at hO <;> omega
    have hsub_iso : w.G'.neighborFinset b ∩ O_iso ⊆ O_iso := Finset.inter_subset_right
    have hNb_card : 5 = w.G'.degree b := hdeg_b.symm
    rw [← w.G'.card_neighborFinset_eq_degree] at hNb_card
    have hle_b := Finset.card_le_card hNb_sub
    rw [Finset.card_union_of_disjoint hdisj_b] at hle_b
    have h_inter_eq : (w.G'.neighborFinset b ∩ O_iso).card = O_iso.card := by
      have hsub2 : w.G'.neighborFinset b \ {v0, v1} ⊆ O_iso := by
        intro y hy
        have hyN := (Finset.mem_sdiff.mp hy).1
        have hyN' := (Finset.mem_sdiff.mp hy).2
        rcases Finset.mem_union.mp (hNb_sub hyN) with h | h
        · exact absurd (Finset.mem_inter.mp h).2 hyN'
        · exact h
      have hle2 := Finset.card_le_card hsub2
      have hcard_sdiff : (w.G'.neighborFinset b).card - ({v0, v1} : Finset (Fin w.n')).card ≤
          (w.G'.neighborFinset b \ {v0, v1}).card := by
        have := Finset.card_sdiff_add_card_inter (w.G'.neighborFinset b) {v0, v1}
        have := Finset.card_le_card (Finset.inter_subset_right : w.G'.neighborFinset b ∩ {v0, v1} ⊆ {v0, v1})
        omega
      have hcard_pair : ({v0, v1} : Finset (Fin w.n')).card = 2 :=
        Finset.card_pair (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
      have hinter_sub : w.G'.neighborFinset b \ {v0, v1} ⊆ w.G'.neighborFinset b ∩ O_iso := fun y hy =>
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hsub2 hy⟩
      have hle3 := Finset.card_le_card hinter_sub
      have hle4 : (w.G'.neighborFinset b ∩ O_iso).card ≤ O_iso.card := Finset.card_le_card hsub_iso
      -- Actually since (N(b) ∩ {v0, v1}).card ≤ 1, (N(b) ∩ O_iso).card ≥ 4 directly:
      have hNb_split : w.G'.neighborFinset b ⊆ (w.G'.neighborFinset b ∩ {v0, v1}) ∪ (w.G'.neighborFinset b ∩ O_iso) := by
        intro y hy
        rcases Finset.mem_union.mp (hNb_sub hy) with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, h⟩)
      have hle_split := Finset.card_le_card hNb_split
      have hle_u := Finset.card_union_le (w.G'.neighborFinset b ∩ ({v0, v1} : Finset (Fin w.n')))
        (w.G'.neighborFinset b ∩ O_iso)
      omega
    have heq_iso : w.G'.neighborFinset b ∩ O_iso = O_iso :=
      Finset.eq_of_subset_of_card_le hsub_iso (by omega)
    have hx_in : x ∈ w.G'.neighborFinset b ∩ O_iso := by rw [heq_iso]; exact hx
    exact (w.G'.mem_neighborFinset b x).mp (Finset.mem_inter.mp hx_in).1
  -- Extract 3 distinct vertices from B and 3 distinct vertices from O_iso
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hB1 : 0 < (B.erase b0).card := by rw [Finset.card_erase_of_mem hb0]; omega
  obtain ⟨b1, hb1_er⟩ := Finset.card_pos.mp hB1
  have hb10 : b1 ≠ b0 := (Finset.mem_erase.mp hb1_er).1
  have hb1 : b1 ∈ B := (Finset.mem_erase.mp hb1_er).2
  have hB2 : 0 < ((B.erase b0).erase b1).card := by
    rw [Finset.card_erase_of_mem hb1_er, Finset.card_erase_of_mem hb0]; omega
  obtain ⟨b2, hb2_er⟩ := Finset.card_pos.mp hB2
  have hb21 : b2 ≠ b1 := (Finset.mem_erase.mp hb2_er).1
  have hb20 : b2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2_er).2).1
  have hb2 : b2 ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2_er).2).2
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < O_iso.card)
  have hO1 : 0 < (O_iso.erase x0).card := by rw [Finset.card_erase_of_mem hx0]; omega
  obtain ⟨x1, hx1_er⟩ := Finset.card_pos.mp hO1
  have hx10 : x1 ≠ x0 := (Finset.mem_erase.mp hx1_er).1
  have hx1 : x1 ∈ O_iso := (Finset.mem_erase.mp hx1_er).2
  have hO2 : 0 < ((O_iso.erase x0).erase x1).card := by
    rw [Finset.card_erase_of_mem hx1_er, Finset.card_erase_of_mem hx0]; omega
  obtain ⟨x2, hx2_er⟩ := Finset.card_pos.mp hO2
  have hx21 : x2 ≠ x1 := (Finset.mem_erase.mp hx2_er).1
  have hx20 : x2 ≠ x0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2_er).2).1
  have hx2 : x2 ∈ O_iso := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2_er).2).2
  have hb0S := (Finset.mem_filter.mp (hB_sub hb0)).2
  have hb1S := (Finset.mem_filter.mp (hB_sub hb1)).2
  have hb2S := (Finset.mem_filter.mp (hB_sub hb2)).2
  have hx0O := (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
  have hx1O := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2
  have hx2O := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
  exact c6Free_not_cycle6 hC6 b0 x0 b1 x1 b2 x2
    (Fin.ne_of_val_ne (by omega)) hb10.symm (Fin.ne_of_val_ne (by omega)) hb20.symm (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega)) hx10.symm (Fin.ne_of_val_ne (by omega)) hx20.symm
    (Fin.ne_of_val_ne (by omega)) hb21.symm (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega)) hx21.symm
    (Fin.ne_of_val_ne (by omega))
    (hK34 b0 hb0 x0 hx0) (hK34 b1 hb1 x0 hx0).symm
    (hK34 b1 hb1 x1 hx1) (hK34 b2 hb2 x1 hx1).symm
    (hK34 b2 hb2 x2 hx2) (hK34 b0 hb0 x2 hx2).symm

/-- **Corollary E4**: Tight `C₆`-free upper bounds on `n'` for `Δ = 5, T = 16` at `r₀ ∈ {8, 9, 10}`
    (including the profile-level refinement `r₀ = 9 ∧ 1 ≤ k11_count w → n' ≤ 15`). -/
theorem c6free_O_bounds_d5 (w : ReducedWitness 5 16) (hC6 : C6Free w.G') :
    (w.r₀ = 8 → w.n' ≤ 20) ∧
    (w.r₀ = 9 → w.n' ≤ 16) ∧
    (w.r₀ = 9 → 1 ≤ k11_count w → w.n' ≤ 15) ∧
    (w.r₀ = 10 → w.n' ≤ 16) := by
  have hball := lemma4_b_all_eq (by omega : 1 ≤ 5) w
  have hsum_O := sum_degS_O_eq_b_all w
  have hO_card := O_set_card w
  have hr₀_le := w.hr₀_le_n'
  have hr9_k11 : w.r₀ = 9 → 1 ≤ k11_count w → w.n' ≤ 15 := by
    intro hr9 hk1
    have hno_edge : ∀ o ∈ O_set w, (w.G'.neighborFinset o ∩ O_set w).card = 0 := by
      intro o ho
      by_contra hne0
      obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      have ho'O := (Finset.mem_inter.mp ho').2
      have hoo' := (w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1
      have h10_le := S11_add_S10_le w
      have h01_le := S11_add_S01_le w
      have hk11_eq := S11_card_eq_k11_count w
      rcases c6free_O_edge_side_card_four_r9 w hC6 hr9 ho ho'O hoo' with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
    have h4O : 4 * (O_set w).card ≤ b_all w := by
      calc 4 * (O_set w).card = ∑ _o ∈ O_set w, 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card := by
            refine Finset.sum_le_sum fun o ho => ?_
            have hmin := reduced_min_degree w o
            have hsp := deg_O_split w ho
            have h0 := hno_edge o ho
            omega
        _ = b_all w := hsum_O
    have hb_le : b_all w ≤ 27 := by rw [hr9] at hball; omega
    omega
  refine ⟨?_, ?_, hr9_k11, ?_⟩
  · intro hr8
    have h2O : 2 * (O_set w).card ≤ b_all w := by
      calc 2 * (O_set w).card = ∑ _o ∈ O_set w, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card := by
            refine Finset.sum_le_sum fun o ho => ?_
            have hmin := reduced_min_degree w o
            have hsp := deg_O_split w ho
            have hle := c6free_deg_O_le_one w hC6 (by omega) ho
            omega
        _ = b_all w := hsum_O
    have hb_le : b_all w ≤ 24 := by rw [hr8] at hball; omega
    omega
  · intro hr9
    by_cases hk1 : 1 ≤ k11_count w
    · exact le_trans (hr9_k11 hr9 hk1) (by omega)
    · have hk0 : k11_count w = 0 := by omega
      have hS11_empty : (S11_set w).card = 0 := by rw [S11_card_eq_k11_count, hk0]
      have hpart := S_partition_card w
      have h10_le := S11_add_S10_le w
      have h01_le := S11_add_S01_le w
      have hdisj_10_01 := S10_disjoint_S01 w
      have hsub_10 : S10_set w ⊆ S_set w := Finset.filter_subset _ _
      have hsub_01 : S01_set w ⊆ S_set w := Finset.filter_subset _ _
      have hO_le7 : (O_set w).card ≤ 7 := by
        rcases (by omega : ((S10_set w).card = 4 ∧ (S01_set w).card = 3) ∨
            ((S01_set w).card = 4 ∧ (S10_set w).card = 3)) with ⟨h4, h3⟩ | ⟨h4, h3⟩
        · refine r9_k11_zero_O_le_seven w hC6 hr9 hk0 (S10_set w) (S01_set w)
            hsub_10 hsub_01 h4 h3 hdisj_10_01 ?_
          intro o₁ ho₁ o₂ ho₂ hoo'
          rcases c6free_O_edge_side_card_four_r9 w hC6 hr9 ho₁ ho₂ hoo' with ⟨hU, _⟩ | ⟨_, hbad⟩
          · exact hU
          · omega
        · refine r9_k11_zero_O_le_seven w hC6 hr9 hk0 (S01_set w) (S10_set w)
            hsub_01 hsub_10 h4 h3 hdisj_10_01.symm ?_
          intro o₁ ho₁ o₂ ho₂ hoo'
          rcases c6free_O_edge_side_card_four_r9 w hC6 hr9 ho₁ ho₂ hoo' with ⟨_, hbad⟩ | ⟨hU, _⟩
          · omega
          · exact hU
      omega
  · intro hr10
    have hreg := reduced_regular_at_two_delta w hr10
    have hno_edge : ∀ o ∈ O_set w, (w.G'.neighborFinset o ∩ O_set w).card = 0 := by
      intro o ho
      by_contra hne0
      obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      have ho'O := (Finset.mem_inter.mp ho').2
      have hoo' := (w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1
      have hdegO1 : (w.G'.neighborFinset o ∩ O_set w).card = 1 := by
        have hle := c6free_deg_O_le_one w hC6 (by omega) ho
        have hge := Finset.card_pos.mpr ⟨o', ho'⟩
        omega
      have hdegO2 : (w.G'.neighborFinset o' ∩ O_set w).card = 1 := by
        have hle := c6free_deg_O_le_one w hC6 (by omega) ho'O
        have hge : 1 ≤ (w.G'.neighborFinset o' ∩ O_set w).card :=
          Finset.card_pos.mpr ⟨o, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o' o).mpr hoo'.symm, ho⟩⟩
        omega
      have hdeg1 := hreg.1 o
      have hdeg2 := hreg.1 o'
      have hsp1 := deg_O_split w ho
      have hsp2 := deg_O_split w ho'O
      have hS1_eq4 : (w.G'.neighborFinset o ∩ S_set w).card = 4 := by omega
      have hS2_eq4 : (w.G'.neighborFinset o' ∩ S_set w).card = 4 := by omega
      let U := (w.G'.neighborFinset o ∪ w.G'.neighborFinset o') ∩ S_set w
      have hboth_eq : w.G'.neighborFinset o ∩ S_set w = w.G'.neighborFinset o' ∩ S_set w := by
        have side_eq : ∀ (A : Finset (Fin w.n')), A.card ≤ 4 → U ⊆ A →
            w.G'.neighborFinset o ∩ S_set w = w.G'.neighborFinset o' ∩ S_set w := by
          intro A hA4 hUA
          have hsub1 : w.G'.neighborFinset o ∩ S_set w ⊆ A := fun x hx =>
            hUA (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
              (Finset.mem_inter.mp hx).2⟩)
          have hsub2 : w.G'.neighborFinset o' ∩ S_set w ⊆ A := fun x hx =>
            hUA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
              (Finset.mem_inter.mp hx).2⟩)
          have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
          have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
          exact heq1.trans heq2.symm
        rcases c6free_O_edge_dichotomy w hC6 ho ho'O hoo' with h10 | h01 | ⟨s, _, hUs⟩
        · exact side_eq (S10_set w) (by have := S11_add_S10_le w; omega) h10
        · exact side_eq (S01_set w) (by have := S11_add_S01_le w; omega) h01
        · exfalso
          have hsub1 : w.G'.neighborFinset o ∩ S_set w ⊆ U := fun x hx =>
            Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
              (Finset.mem_inter.mp hx).2⟩
          have hle := Finset.card_le_card hsub1
          dsimp only [U] at hle
          rw [hUs, Finset.card_singleton] at hle
          omega
      have ho_ge : w.r₀ ≤ o.1 := (Finset.mem_filter.mp ho).2
      obtain ⟨s₁, hs1_2, hs1_lt, hs1o_C⟩ := w.houtside_to_S o ho_ge
      have hs1_in : s₁ ∈ w.G'.neighborFinset o ∩ S_set w := Finset.mem_inter.mpr
        ⟨(w.G'.mem_neighborFinset o s₁).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hs1o_C)).symm,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1_2, hs1_lt⟩⟩
      rw [hboth_eq] at hs1_in
      have hs1o' : w.G'.Adj s₁ o' := ((w.G'.mem_neighborFinset o' s₁).mp (Finset.mem_inter.mp hs1_in).1).symm
      have ho'_inter : o' ∈ w.G'.neighborFinset s₁ ∩ w.G'.neighborFinset o :=
        Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s₁ o').mpr hs1o', (w.G'.mem_neighborFinset o o').mpr hoo'⟩
      have hpos : 1 ≤ (w.G'.neighborFinset s₁ ∩ w.G'.neighborFinset o).card :=
        Finset.card_pos.mpr ⟨o', ho'_inter⟩
      have h0 := hreg.2.1 s₁ o hs1o_C
      omega
    have h5O : 5 * (O_set w).card ≤ b_all w := by
      calc 5 * (O_set w).card = ∑ _o ∈ O_set w, 5 := by simp [Nat.mul_comm]
        _ ≤ ∑ o ∈ O_set w, (w.G'.neighborFinset o ∩ S_set w).card := by
            refine Finset.sum_le_sum fun o ho => ?_
            have hdeg5 := hreg.1 o
            have hsp := deg_O_split w ho
            have h0 := hno_edge o ho
            omega
        _ = b_all w := hsum_O
    have hb_le : b_all w ≤ 32 := by rw [hr10] at hball; omega
    omega

theorem c6free_O_bounds_d5_c6 (w : ReducedWitnessC6 5 16) :
    (w.r₀ = 8 → w.n' ≤ 20) ∧
    (w.r₀ = 9 → w.n' ≤ 16) ∧
    (w.r₀ = 9 → 1 ≤ k11_count w.toReducedWitness → w.n' ≤ 15) ∧
    (w.r₀ = 10 → w.n' ≤ 16) :=
  c6free_O_bounds_d5 w.toReducedWitness w.hC6Free

/-- Post-`(e1)` maximum `n'` per `r₀ ∈ {5..10}` (`13, 18, 21, 20, 16, 16`). -/
def maxND5C6 (r0 : ℕ) : ℕ :=
  if r0 = 5 then 13
  else if r0 = 6 then 18
  else if r0 = 7 then 21
  else if r0 = 8 then 20
  else 16

/-- Post-`(e1)` explicit 59-cell list for `Δ = 5, T = 16, C6Free` (eliminating 13 cells of `casesD5`). -/
def casesD5C6 : List (ℕ × ℕ) :=
  ([5, 6, 7, 8, 9]).flatMap (fun r0 =>
    let lo := max r0 7
    let hi := maxND5C6 r0
    (List.range (hi + 1 - lo)).map fun i => (lo + i, r0)) ++
  ([10, 12, 14, 16]).map fun n => (n, 10)

theorem casesD5C6_length : casesD5C6.length = 59 := rfl

theorem mem_casesD5C6_iff (n r0 : ℕ) :
    (n, r0) ∈ casesD5C6 ↔
      (r0 = 5 ∧ 7 ≤ n ∧ n ≤ 13) ∨
      (r0 = 6 ∧ 7 ≤ n ∧ n ≤ 18) ∨
      (r0 = 7 ∧ 7 ≤ n ∧ n ≤ 21) ∨
      (r0 = 8 ∧ 8 ≤ n ∧ n ≤ 20) ∨
      (r0 = 9 ∧ 9 ≤ n ∧ n ≤ 16) ∨
      (r0 = 10 ∧ 10 ≤ n ∧ n ≤ 16 ∧ Even n) := by
  unfold casesD5C6
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, i, hi, hni, har⟩ | ⟨x, hx, hnx, h10⟩)
    · rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        dsimp [maxND5C6] at hi hni <;> omega
    · rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨5, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨6, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨7, by omega⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10.symm, by omega, by omega, ⟨8, by omega⟩⟩))))
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
            ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, hev⟩)
    · left; refine ⟨5, by simp, n - 7, by dsimp [maxND5C6]; omega, by omega, rfl⟩
    · left; refine ⟨6, by simp, n - 7, by dsimp [maxND5C6]; omega, by omega, rfl⟩
    · left; refine ⟨7, by simp, n - 7, by dsimp [maxND5C6]; omega, by omega, rfl⟩
    · left; refine ⟨8, by simp, n - 8, by dsimp [maxND5C6]; omega, by omega, rfl⟩
    · left; refine ⟨9, by simp, n - 9, by dsimp [maxND5C6]; omega, by omega, rfl⟩
    · right
      rw [Nat.even_iff] at hev
      rcases (by omega : n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16) with rfl | rfl | rfl | rfl
      · exact ⟨10, by simp, rfl, rfl⟩
      · exact ⟨12, by simp, rfl, rfl⟩
      · exact ⟨14, by simp, rfl, rfl⟩
      · exact ⟨16, by simp, rfl, rfl⟩

theorem casesD5C6_subset_casesD5 : ∀ p ∈ casesD5C6, p ∈ casesD5 := by
  rintro ⟨n, r0⟩ hp
  rw [mem_casesD5C6_iff] at hp
  rw [mem_casesD5_iff]
  rcases hp with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
      ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, hev⟩
  · exact Or.inl ⟨rfl, h1, h2⟩
  · exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, by omega, hev⟩))))

/-- Tight version also exporting the `(16, 9, (1, 3, 3))` exclusion (`r₀ = 9 ∧ k11 ≥ 1 → n' ≤ 15`). -/
theorem lemma4_bounds_5_16_c6_tight (w : ReducedWitnessC6 5 16) :
    (w.n', w.r₀) ∈ casesD5C6 ∧
    (w.r₀ = 9 → 1 ≤ k11_count w.toReducedWitness → w.n' ≤ 15) := by
  have h72 := lemma4_bounds_5_16 w.toReducedWitness
  have hc6 := c6free_O_bounds_d5_c6 w
  rw [mem_casesD5_iff] at h72
  refine ⟨?_, hc6.2.2.1⟩
  rw [mem_casesD5C6_iff]
  rcases h72 with ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ |
      ⟨hr, h1, _⟩ | ⟨hr, h1, _⟩ | ⟨hr, h1, _, hev⟩
  · exact Or.inl ⟨hr, h1, h2⟩
  · exact Or.inr (Or.inl ⟨hr, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hr, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, h1, hc6.1 hr⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, h1, hc6.2.1 hr⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr, h1, hc6.2.2.2 hr, hev⟩))))

/-- Main `C₆`-free case-split theorem: every `ReducedWitnessC6 5 16` lands in `casesD5C6` (59 cells). -/
theorem lemma4_bounds_5_16_c6 (w : ReducedWitnessC6 5 16) :
    (w.n', w.r₀) ∈ casesD5C6 :=
  (lemma4_bounds_5_16_c6_tight w).1

#print axioms c6free_O_edge_dichotomy
#print axioms c6free_O_P3_unique_nbr
#print axioms no_P3_in_O_of_c6Free
#print axioms c6free_no_P3_in_O_d5_rge8
#print axioms c6free_deg_O_le_one
#print axioms c6free_O_bounds_d5
#print axioms c6free_O_bounds_d5_c6
#print axioms casesD5C6_length
#print axioms mem_casesD5C6_iff
#print axioms casesD5C6_subset_casesD5
#print axioms lemma4_bounds_5_16_c6
#print axioms lemma4_bounds_5_16_c6_tight

end Erdos149
