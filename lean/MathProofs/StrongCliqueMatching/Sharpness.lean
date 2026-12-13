/-
  `StrongCliqueMatching/Sharpness.lean`: Anti-vacuity, sharpness, and counterexample checks (S1–S5):
  - S1: `hairyK5_matching_decide` (`k = 3`, `Fin 10`, kernel `decide` + `cckp_lemma43_fin`)
  - S2: `hairyK_tight` (all `k ≥ 3`, `Fin (4 * k - 2)`, exactness of `2 * k - 1`)
  - S3: `positive_nonvacuity_k3` (`k = 3`, `Fin 12`, inhabits `cckp_lemma43`)
  - S4: `k2_counterexample` (`k = 2`, `Fin 8`, `x₁`-special size-4 matching, `C₄`-free)
  - S5: `subgraph_nonvacuity_k3` (`k = 3`, `Fin 10`, inhabits `cckp_lemma43_subgraph`)
-/

import MathProofs.StrongCliqueMatching.Main

namespace CCKP43

open SimpleGraph

/-! ### 1. Computable Decidable Witnesses (Before `open scoped Classical`) -/

def hairyK5Adj (u v : Fin 10) : Bool :=
  (u.1 < 5 && v.1 < 5 && u != v) ||
  (u.1 < 5 && v.1 == u.1 + 5) ||
  (v.1 < 5 && u.1 == v.1 + 5)

def hairyK5 : SimpleGraph (Fin 10) where
  Adj u v := hairyK5Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

def M5 : Finset (Sym2 (Fin 10)) :=
  [s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)].toFinset

private def edgeInB {N : ℕ} (adj : Fin N → Fin N → Bool) (e : Sym2 (Fin N)) : Bool :=
  (List.finRange N).any fun u =>
    (List.finRange N).any fun v =>
      decide (e = s(u, v)) && adj u v

private lemma edgeSet_of_edgeInB {N : ℕ} {G : SimpleGraph (Fin N)} (adj : Fin N → Fin N → Bool)
    (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) {e : Sym2 (Fin N)}
    (h : edgeInB adj e = true) : e ∈ G.edgeSet := by
  simp only [edgeInB, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, v, rfl, huv⟩ := h
  exact (hadj u v).mpr huv

private def strongAdjB {N : ℕ} (adj : Fin N → Fin N → Bool) (e₁ e₂ : Sym2 (Fin N)) : Bool :=
  (List.finRange N).any fun a =>
    (List.finRange N).any fun b =>
      decide (a ∈ e₁) && decide (b ∈ e₂) && (a == b || adj a b)

private lemma strongAdj_of_strongAdjB {N : ℕ} {G : SimpleGraph (Fin N)} (adj : Fin N → Fin N → Bool)
    (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) {e₁ e₂ : Sym2 (Fin N)}
    (h : strongAdjB adj e₁ e₂ = true) : StrongAdj G e₁ e₂ := by
  simp only [strongAdjB, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  rcases hab with rfl | h'
  · exact Or.inl rfl
  · exact Or.inr ((hadj a b).mpr h')

private lemma M5_card_eq : M5.card = 5 := by decide
private lemma M5_edges_ok : ∀ e ∈ M5, edgeInB hairyK5Adj e = true := by decide
private lemma M5_strong_ok : ∀ e₁ ∈ M5, ∀ e₂ ∈ M5, strongAdjB hairyK5Adj e₁ e₂ = true := by decide
private lemma M5_disj_ok : ∀ e₁ ∈ M5, ∀ e₂ ∈ M5, ∀ v : Fin 10, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
  intro e₁ he₁ e₂ he₂ v hv₁ hv₂
  simp only [M5, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl <;>
  rcases he₂ with rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | (exfalso; revert v hv₁ hv₂; decide)
private lemma hairyK5_deg2_core :
    ∀ x a b : Fin 10, hairyK5Adj x a = true → hairyK5Adj x b = true → a ≠ b → x.1 < 5 := by
  decide
private lemma hairyK5_sub_exists : ∀ v : Fin 10, ∃ w : Fin 10, s(v, w) ∈ M5 := by decide

def hairyK6Adj (u v : Fin 12) : Bool :=
  (u.1 < 6 && v.1 < 6 && u != v) ||
  (u.1 < 6 && v.1 == u.1 + 6) ||
  (v.1 < 6 && u.1 == v.1 + 6)

def hairyK6 : SimpleGraph (Fin 12) where
  Adj u v := hairyK6Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

def M6 : Finset (Sym2 (Fin 12)) :=
  [s(0, 6), s(1, 7), s(2, 8), s(3, 9), s(4, 10), s(5, 11)].toFinset

private lemma M6_card_eq : M6.card = 6 := by decide
private lemma M6_edges_ok : ∀ e ∈ M6, edgeInB hairyK6Adj e = true := by decide
private lemma M6_strong_ok : ∀ e₁ ∈ M6, ∀ e₂ ∈ M6, strongAdjB hairyK6Adj e₁ e₂ = true := by
  intro e₁ he₁ e₂ he₂
  simp only [M6, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide
private lemma M6_disj_ok : ∀ e₁ ∈ M6, ∀ e₂ ∈ M6, ∀ v : Fin 12, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
  intro e₁ he₁ e₂ he₂ v hv₁ hv₂
  simp only [M6, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | (exfalso; revert v hv₁ hv₂; decide)

def k2GraphAdj (u v : Fin 8) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 4 || v == 6)) ||
  (v == 0 && (u == 1 || u == 2 || u == 4 || u == 6)) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 4 && v == 5) || (u == 5 && v == 4) ||
  (u == 6 && v == 7) || (u == 7 && v == 6) ||
  ((u == 3 || u == 5 || u == 7) && (v == 3 || v == 5 || v == 7) && u != v)

def k2Graph : SimpleGraph (Fin 8) where
  Adj u v := k2GraphAdj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

def M4 : Finset (Sym2 (Fin 8)) :=
  [s(0, 1), s(2, 3), s(4, 5), s(6, 7)].toFinset

private lemma M4_card_eq : M4.card = 4 := by decide
private lemma M4_edges_ok : ∀ e ∈ M4, edgeInB k2GraphAdj e = true := by decide
private lemma M4_strong_ok : ∀ e₁ ∈ M4, ∀ e₂ ∈ M4, strongAdjB k2GraphAdj e₁ e₂ = true := by decide
private lemma M4_disj_ok : ∀ e₁ ∈ M4, ∀ e₂ ∈ M4, ∀ v : Fin 8, v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
  decide

private lemma k2_deg2_ne_1 :
    ∀ x a b : Fin 8, k2GraphAdj x a = true → k2GraphAdj x b = true → a ≠ b → x ≠ 1 := by decide

private lemma k2_deg2_no_246 :
    ∀ x a b : Fin 8, x ≠ 1 → a ≠ 0 → b ≠ 0 →
      k2GraphAdj x a = true → k2GraphAdj x b = true → a ≠ b → x ≠ 2 ∧ x ≠ 4 ∧ x ≠ 6 := by decide

private lemma k2_no_0_c4 :
    ∀ a b c : Fin 8, a ≠ b → k2GraphAdj 0 a = true → k2GraphAdj 0 b = true →
      k2GraphAdj a c = true → k2GraphAdj b c = true → c = 0 := by decide

private lemma k2_mem_357 :
    ∀ x : Fin 8, x ≠ 0 → x ≠ 1 → x ≠ 2 → x ≠ 4 → x ≠ 6 → x ∈ ({3, 5, 7} : Finset (Fin 8)) := by
  decide

/-! ### 2. General Hairy-`K_{2k-1}` Construction & S1–S5 Theorems -/

open scoped Classical

/-- General hairy `K_{2k-1}` graph on `Fin (4 * k - 2)`. -/
def hairyK (k : ℕ) : SimpleGraph (Fin (4 * k - 2)) where
  Adj u v :=
    (u.1 < 2 * k - 1 ∧ v.1 < 2 * k - 1 ∧ u ≠ v) ∨
    (u.1 < 2 * k - 1 ∧ v.1 = u.1 + (2 * k - 1)) ∨
    (v.1 < 2 * k - 1 ∧ u.1 = v.1 + (2 * k - 1))
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, huv⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨hv, hu, huv.symm⟩
    · exact Or.inr (Or.inr ⟨hu, hv⟩)
    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, hne⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hne rfl
    · omega
    · omega⟩

def hairyKCore (k : ℕ) (i : Fin (2 * k - 1)) : Fin (4 * k - 2) := ⟨i.1, by omega⟩
def hairyKLeaf (k : ℕ) (i : Fin (2 * k - 1)) : Fin (4 * k - 2) := ⟨i.1 + (2 * k - 1), by omega⟩

noncomputable def hairyKMatching (k : ℕ) : Finset (Sym2 (Fin (4 * k - 2))) :=
  (Finset.univ : Finset (Fin (2 * k - 1))).image fun i => s(hairyKCore k i, hairyKLeaf k i)

/-- **S2 (`hairyK_tight`):** For every `k ≥ 3`, `hairyK k` satisfies all hypotheses of
    `cckp_lemma43_mathlib` and attains the exact upper bound `|M| = 2 * k - 1`. -/
theorem hairyK_tight (k : ℕ) (hk : 3 ≤ k) :
    (hairyKMatching k).card = 2 * k - 1 ∧
    (∀ e ∈ hairyKMatching k, e ∈ (hairyK k).edgeSet) ∧
    (∀ (e₁ : Sym2 (Fin (4 * k - 2))) (_ : e₁ ∈ hairyKMatching k)
       (e₂ : Sym2 (Fin (4 * k - 2))) (_ : e₂ ∈ hairyKMatching k)
       (he₁ : e₁ ∈ (hairyK k).edgeSet) (he₂ : e₂ ∈ (hairyK k).edgeSet),
       (hairyK k).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (∀ e₁ ∈ hairyKMatching k, ∀ e₂ ∈ hairyKMatching k,
      ∀ v : Fin (4 * k - 2), v ∈ e₁ → v ∈ e₂ → e₁ = e₂) ∧
    (¬ ∃ (u : Fin (4 * k - 2)) (p : (hairyK k).Walk u u), p.IsCycle ∧ p.length = 2 * k) := by
  have hinj : Set.InjOn (fun i : Fin (2 * k - 1) => s(hairyKCore k i, hairyKLeaf k i))
      ((Finset.univ : Finset (Fin (2 * k - 1))) : Set (Fin (2 * k - 1))) := by
    intro i _ j _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.ext (congrArg (Fin.val : Fin (4 * k - 2) → ℕ) h1)
    · exfalso
      have h1' := congrArg (Fin.val : Fin (4 * k - 2) → ℕ) h1
      dsimp [hairyKCore, hairyKLeaf] at h1'
      omega
  have hedges : ∀ e ∈ hairyKMatching k, e ∈ (hairyK k).edgeSet := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    rw [mem_edgeSet]
    exact Or.inr (Or.inl ⟨i.isLt, rfl⟩)
  have hstrong : ∀ (e₁ : Sym2 (Fin (4 * k - 2))) (_ : e₁ ∈ hairyKMatching k)
      (e₂ : Sym2 (Fin (4 * k - 2))) (_ : e₂ ∈ hairyKMatching k)
      (he₁ : e₁ ∈ (hairyK k).edgeSet) (he₂ : e₂ ∈ (hairyK k).edgeSet),
      (hairyK k).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := by
    intro e₁ he₁ e₂ he₂ hed₁ hed₂
    refine (strongAdj_iff_lineGraph_edist_le_two (hairyK k) ⟨e₁, hed₁⟩ ⟨e₂, hed₂⟩).mp ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he₂
    by_cases hij : i = j
    · subst hij
      exact ⟨hairyKCore k i, hairyKCore k i, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, Or.inl rfl⟩
    · refine ⟨hairyKCore k i, hairyKCore k j, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _,
        Or.inr (Or.inl ⟨i.isLt, j.isLt,
          fun h => hij (Fin.ext (congrArg (Fin.val : Fin (4 * k - 2) → ℕ) h))⟩)⟩
  have hdisj : ∀ e₁ ∈ hairyKMatching k, ∀ e₂ ∈ hairyKMatching k,
      ∀ v : Fin (4 * k - 2), v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he₂
    rw [Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
    · have := congrArg Fin.val h; dsimp [hairyKCore] at this; have : i = j := Fin.ext this; subst this; rfl
    · exfalso; have := congrArg Fin.val h; dsimp [hairyKCore, hairyKLeaf] at this; omega
    · exfalso; have := congrArg Fin.val h; dsimp [hairyKCore, hairyKLeaf] at this; omega
    · have := congrArg Fin.val h; dsimp [hairyKLeaf] at this; have : i = j := Fin.ext (by omega); subst this; rfl
  have hnocyc : ¬ ∃ (u : Fin (4 * k - 2)) (p : (hairyK k).Walk u u), p.IsCycle ∧ p.length = 2 * k := by
    rintro ⟨u, p, hp, hplen⟩
    have hcore : ∀ i < 2 * k, (p.getVert i).1 < 2 * k - 1 := by
      intro i hi
      obtain ⟨a, b, hab, ha, hb⟩ := isCycle_exists_two_adj hp (p.getVert_mem_support i)
      by_contra hlt
      rcases ha with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨_, ha'⟩
      · exact hlt hv
      · exact hlt hv
      · rcases hb with ⟨hv, _⟩ | ⟨hv, _⟩ | ⟨_, hb'⟩
        · exact hlt hv
        · exact hlt hv
        · exact hab (Fin.ext (by omega))
    let S := (Finset.range (2 * k)).image fun i => (p.getVert i).1
    have hS_inj : Set.InjOn (fun i => (p.getVert i).1) (Finset.range (2 * k) : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega)
        (Fin.ext heq)
    have hS_card : S.card = 2 * k := by
      rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
    have hS_sub : S ⊆ Finset.range (2 * k - 1) := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hcore i (Finset.mem_range.mp hi))
    have hle := Finset.card_le_card hS_sub
    rw [hS_card, Finset.card_range] at hle
    omega
  refine ⟨?_, hedges, hstrong, hdisj, hnocyc⟩
  rw [hairyKMatching, Finset.card_image_of_injOn hinj, Finset.card_fin]

/-- **S1 (`hairyK5_matching_decide`):** Concrete `k = 3`, `Fin 10` witness verified via `decide`,
    feeding directly into `cckp_lemma43_fin`. -/
theorem hairyK5_matching_decide :
    M5.card = 5 ∧
    (∀ e ∈ M5, e ∈ hairyK5.edgeSet) ∧
    (∀ (e₁ : Sym2 (Fin 10)) (_ : e₁ ∈ M5) (e₂ : Sym2 (Fin 10)) (_ : e₂ ∈ M5)
       (he₁ : e₁ ∈ hairyK5.edgeSet) (he₂ : e₂ ∈ hairyK5.edgeSet),
       hairyK5.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (∀ e₁ ∈ M5, ∀ e₂ ∈ M5, ∀ v : Fin 10, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) ∧
    (¬ ∃ (u : Fin 10) (p : hairyK5.Walk u u), p.IsCycle ∧ p.length = 6) ∧
    M5.card ≤ 2 * 3 - 1 := by
  have hedges : ∀ e ∈ M5, e ∈ hairyK5.edgeSet :=
    fun e he => edgeSet_of_edgeInB hairyK5Adj (fun _ _ => Iff.rfl) (M5_edges_ok e he)
  have hstrong : ∀ (e₁ : Sym2 (Fin 10)) (_ : e₁ ∈ M5) (e₂ : Sym2 (Fin 10)) (_ : e₂ ∈ M5)
      (he₁ : e₁ ∈ hairyK5.edgeSet) (he₂ : e₂ ∈ hairyK5.edgeSet),
      hairyK5.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := fun e₁ he₁ e₂ he₂ hed₁ hed₂ =>
    (strongAdj_iff_lineGraph_edist_le_two hairyK5 ⟨e₁, hed₁⟩ ⟨e₂, hed₂⟩).mp
      (strongAdj_of_strongAdjB hairyK5Adj (fun _ _ => Iff.rfl) (M5_strong_ok e₁ he₁ e₂ he₂))
  have hnocyc : ¬ ∃ (u : Fin 10) (p : hairyK5.Walk u u), p.IsCycle ∧ p.length = 6 := by
    rintro ⟨u, p, hp, hplen⟩
    have hcore : ∀ i < 6, (p.getVert i).1 < 5 := by
      intro i _
      obtain ⟨a, b, hab, ha, hb⟩ := isCycle_exists_two_adj hp (p.getVert_mem_support i)
      exact hairyK5_deg2_core (p.getVert i) a b ha hb hab
    let S := (Finset.range 6).image fun i => (p.getVert i).1
    have hS_inj : Set.InjOn (fun i => (p.getVert i).1) (Finset.range 6 : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega)
        (Fin.ext heq)
    have hS_card : S.card = 6 := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
    have hS_sub : S ⊆ Finset.range 5 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr (hcore i (Finset.mem_range.mp hi))
    have hle := Finset.card_le_card hS_sub
    rw [hS_card, Finset.card_range] at hle
    omega
  have hbound : M5.card ≤ 2 * 3 - 1 :=
    cckp_lemma43_fin hairyK5 (by omega) hnocyc M5 M5 hedges hstrong (Finset.Subset.refl M5) M5_disj_ok
  exact ⟨M5_card_eq, hedges, hstrong, M5_disj_ok, hnocyc, hbound⟩

/-- **S3 (`positive_nonvacuity_k3`):** Concrete 12-vertex instance instantiating `cckp_lemma43` at
    `k = 3` (`|M| = 6`) to produce a concrete `Walk.IsCycle` of length `6`. -/
theorem positive_nonvacuity_k3 :
    IsMatchingSet hairyK6 M6 ∧ IsStrongCliqueSet hairyK6 M6 ∧ M6.card = 2 * 3 ∧
    ∃ (u : Fin 12) (p : hairyK6.Walk u u), p.IsCycle ∧ p.length = 6 := by
  have hedges : ∀ e ∈ M6, e ∈ hairyK6.edgeSet :=
    fun e he => edgeSet_of_edgeInB hairyK6Adj (fun _ _ => Iff.rfl) (M6_edges_ok e he)
  have hM : IsMatchingSet hairyK6 M6 := ⟨hedges, M6_disj_ok⟩
  have hS : IsStrongCliqueSet hairyK6 M6 :=
    ⟨hedges, fun e₁ he₁ e₂ he₂ =>
      strongAdj_of_strongAdjB hairyK6Adj (fun _ _ => Iff.rfl) (M6_strong_ok e₁ he₁ e₂ he₂)⟩
  have hcard : M6.card = 2 * 3 := by rw [M6_card_eq]
  exact ⟨hM, hS, hcard, cckp_lemma43 (by omega) hM hS hcard⟩

/-- **S4 (`k2_counterexample`):** Explicit `x₁`-special matching of size `4 = 2 * 2` on `Fin 8`
    that is a strong clique and `C₄`-free, proving `3 ≤ k` is necessary. -/
theorem k2_counterexample :
    M4.card = 4 ∧ 2 * 2 - 1 < M4.card ∧
    (∀ e ∈ M4, e ∈ k2Graph.edgeSet) ∧
    (∀ (e₁ : Sym2 (Fin 8)) (_ : e₁ ∈ M4) (e₂ : Sym2 (Fin 8)) (_ : e₂ ∈ M4)
       (he₁ : e₁ ∈ k2Graph.edgeSet) (he₂ : e₂ ∈ k2Graph.edgeSet),
       k2Graph.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (∀ e₁ ∈ M4, ∀ e₂ ∈ M4, ∀ v : Fin 8, v ∈ e₁ → v ∈ e₂ → e₁ = e₂) ∧
    (¬ ∃ (u : Fin 8) (p : k2Graph.Walk u u), p.IsCycle ∧ p.length = 4) := by
  have hedges : ∀ e ∈ M4, e ∈ k2Graph.edgeSet :=
    fun e he => edgeSet_of_edgeInB k2GraphAdj (fun _ _ => Iff.rfl) (M4_edges_ok e he)
  have hstrong : ∀ (e₁ : Sym2 (Fin 8)) (_ : e₁ ∈ M4) (e₂ : Sym2 (Fin 8)) (_ : e₂ ∈ M4)
      (he₁ : e₁ ∈ k2Graph.edgeSet) (he₂ : e₂ ∈ k2Graph.edgeSet),
      k2Graph.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := fun e₁ he₁ e₂ he₂ hed₁ hed₂ =>
    (strongAdj_iff_lineGraph_edist_le_two k2Graph ⟨e₁, hed₁⟩ ⟨e₂, hed₂⟩).mp
      (strongAdj_of_strongAdjB k2GraphAdj (fun _ _ => Iff.rfl) (M4_strong_ok e₁ he₁ e₂ he₂))
  have hnocyc : ¬ ∃ (u : Fin 8) (p : k2Graph.Walk u u), p.IsCycle ∧ p.length = 4 := by
    rintro ⟨u, p, hp, hplen⟩
    let v : ℕ → Fin 8 := fun i => p.getVert (i % 4)
    have hv_inj : ∀ i < 4, ∀ j < 4, v i = v j → i = j := by
      intro i hi j hj heq
      dsimp [v] at heq
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) heq
    have hv_adj_succ : ∀ i < 4, k2Graph.Adj (v i) (v (i + 1)) := by
      intro i hi
      dsimp [v]
      rw [Nat.mod_eq_of_lt hi]
      have hadj := p.adj_getVert_succ (by omega : i < p.length)
      rcases (by omega : i < 3 ∨ i = 3) with hlt | rfl
      · rwa [Nat.mod_eq_of_lt (by omega)]
      · have h0 : (3 + 1) % 4 = 0 := rfl
        have h34 : p.getVert 4 = p.getVert 0 := by
          rw [show (4 : ℕ) = p.length by omega, p.getVert_length, p.getVert_zero]
        rw [h0, ← h34]
        exact hadj
    have hv_adj_prev : ∀ i < 4, k2Graph.Adj (v i) (v (i + 3)) := by
      intro i hi
      let j := (i + 3) % 4
      have hj : j < 4 := Nat.mod_lt _ (by omega)
      have hsucc := hv_adj_succ j hj
      have hj1 : v (j + 1) = v i := by
        dsimp [v, j]
        congr 1
        omega
      have hj0 : v j = v (i + 3) := by
        dsimp [v, j]
        congr 1
        omega
      rw [hj1, hj0] at hsucc
      exact hsucc.symm
    have hno0 : ∀ i < 4, v i ≠ 0 := by
      intro i hi h0
      let a := v (i + 1)
      let b := v (i + 3)
      let c := v (i + 2)
      have hv_base1 : v ((i + 1) % 4) = a := by dsimp [a, v]; congr 1; omega
      have hv_base3 : v ((i + 3) % 4) = b := by dsimp [b, v]; congr 1; omega
      have hv_base2 : v ((i + 2) % 4) = c := by dsimp [c, v]; congr 1; omega
      have hab : a ≠ b := by
        intro heq
        have heq' : v ((i + 1) % 4) = v ((i + 3) % 4) := by rw [hv_base1, hv_base3, heq]
        have := hv_inj ((i + 1) % 4) (Nat.mod_lt _ (by omega)) ((i + 3) % 4) (Nat.mod_lt _ (by omega)) heq'
        omega
      have h0a : k2GraphAdj 0 a = true := by rw [← h0]; exact hv_adj_succ i hi
      have h0b : k2GraphAdj 0 b = true := by rw [← h0]; exact hv_adj_prev i hi
      have hac : k2GraphAdj a c = true := by
        have h1 : v ((i + 1) % 4 + 1) = c := by dsimp [c, v]; congr 1; omega
        have hadj := hv_adj_succ ((i + 1) % 4) (Nat.mod_lt _ (by omega))
        rw [hv_base1, h1] at hadj
        exact hadj
      have hbc : k2GraphAdj b c = true := by
        have h3 : v ((i + 3) % 4 + 3) = c := by dsimp [c, v]; congr 1; omega
        have hadj := hv_adj_prev ((i + 3) % 4) (Nat.mod_lt _ (by omega))
        rw [hv_base3, h3] at hadj
        exact hadj
      have hc0 := k2_no_0_c4 a b c hab h0a h0b hac hbc
      have hvi : v ((i + 2) % 4) = v i := by rw [hv_base2, hc0, h0]
      have := hv_inj ((i + 2) % 4) (Nat.mod_lt _ (by omega)) i hi hvi
      omega
    have hsub357 : ∀ i < 4, v i ∈ ({3, 5, 7} : Finset (Fin 8)) := by
      intro i hi
      let a := v (i + 1)
      let b := v (i + 3)
      have hv_base1 : v ((i + 1) % 4) = a := by dsimp [a, v]; congr 1; omega
      have hv_base3 : v ((i + 3) % 4) = b := by dsimp [b, v]; congr 1; omega
      have hab : a ≠ b := by
        intro heq
        have heq' : v ((i + 1) % 4) = v ((i + 3) % 4) := by rw [hv_base1, hv_base3, heq]
        have := hv_inj ((i + 1) % 4) (Nat.mod_lt _ (by omega)) ((i + 3) % 4) (Nat.mod_lt _ (by omega)) heq'
        omega
      have ha0 : a ≠ 0 := by rw [← hv_base1]; exact hno0 ((i + 1) % 4) (Nat.mod_lt _ (by omega))
      have hb0 : b ≠ 0 := by rw [← hv_base3]; exact hno0 ((i + 3) % 4) (Nat.mod_lt _ (by omega))
      have hxa : k2GraphAdj (v i) a = true := hv_adj_succ i hi
      have hxb : k2GraphAdj (v i) b = true := hv_adj_prev i hi
      have hne1 : v i ≠ 1 := k2_deg2_ne_1 (v i) a b hxa hxb hab
      obtain ⟨hne2, hne4, hne6⟩ := k2_deg2_no_246 (v i) a b hne1 ha0 hb0 hxa hxb hab
      exact k2_mem_357 (v i) (hno0 i hi) hne1 hne2 hne4 hne6
    let S := (Finset.range 4).image v
    have hS_inj : Set.InjOn v (Finset.range 4 : Set ℕ) := fun i hi j hj =>
      hv_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have hS_card : S.card = 4 := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
    have hS_sub : S ⊆ ({3, 5, 7} : Finset (Fin 8)) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hsub357 i (Finset.mem_range.mp hi)
    have hle := Finset.card_le_card hS_sub
    have h357 : ({3, 5, 7} : Finset (Fin 8)).card = 3 := by decide
    omega
  exact ⟨M4_card_eq, by rw [M4_card_eq]; omega, hedges, hstrong, M4_disj_ok, hnocyc⟩

/-- **S5 (`subgraph_nonvacuity_k3`):** Concrete `S : hairyK5.Subgraph` satisfying `S.IsMatching`
    with `5` edges inside `hairyK5`, confirming `cckp_lemma43_subgraph` is non-vacuous. -/
theorem subgraph_nonvacuity_k3 :
    ∃ S : hairyK5.Subgraph,
      S.IsMatching ∧
      S.edgeSet ⊆ (M5 : Set (Sym2 (Fin 10))) ∧
      (M5.filter fun e => e ∈ S.edgeSet).card = 5 ∧
      (M5.filter fun e => e ∈ S.edgeSet).card ≤ 2 * 3 - 1 := by
  have hedges := hairyK5_matching_decide.2.1
  have hnocyc := hairyK5_matching_decide.2.2.2.2.1
  have hstrong := hairyK5_matching_decide.2.2.1
  let S : hairyK5.Subgraph := {
    verts := Set.univ
    Adj := fun u v => s(u, v) ∈ M5
    adj_sub := fun h => hairyK5.mem_edgeSet.mp (hedges _ h)
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  }
  have hSm : S.IsMatching := by
    intro v _
    obtain ⟨w, hw⟩ := hairyK5_sub_exists v
    refine ⟨w, hw, fun w' hw' => ?_⟩
    have heq := M5_disj_ok _ hw' _ hw v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, _⟩
    · exact h
    · exact False.elim (hairyK5.loopless.irrefl v (hairyK5.mem_edgeSet.mp (hedges _ hw)))
  have hsub : S.edgeSet ⊆ (M5 : Set (Sym2 (Fin 10))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => simpa [S, Subgraph.mem_edgeSet] using he
  have hflt : M5.filter (fun e => e ∈ S.edgeSet) = M5 := by
    rw [Finset.filter_eq_self]
    intro e he
    induction e using Sym2.ind with
    | _ u v => simpa [S, Subgraph.mem_edgeSet] using he
  have hcard : (M5.filter fun e => e ∈ S.edgeSet).card = 5 := by
    rw [hflt, M5_card_eq]
  have hbound : (M5.filter fun e => e ∈ S.edgeSet).card ≤ 2 * 3 - 1 :=
    cckp_lemma43_subgraph hairyK5 (by omega) hnocyc M5 hedges hstrong S hSm hsub
  exact ⟨S, hSm, hsub, hcard, hbound⟩

/-- Among all hosts with no cycle of length `2 * k`, the largest possible size of a
matching that is itself a strong clique is exactly `2 * k - 1`. -/
theorem sharp_matching_bound (k : ℕ) (hk : 3 ≤ k) :
    IsGreatest {n : ℕ | ∃ (V : Type) (G : SimpleGraph V) (M : Finset (Sym2 V)),
      (¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k) ∧
      IsMatchingSet G M ∧ IsStrongCliqueSet G M ∧ M.card = n} (2 * k - 1) := by
  constructor
  · obtain ⟨hc, he, hs, hd, hfree⟩ := hairyK_tight k hk
    refine ⟨_, hairyK k, hairyKMatching k, hfree, ⟨he, hd⟩, ⟨he, ?_⟩, hc⟩
    intro e he' f hf'
    exact (strongAdj_iff_lineGraph_edist_le_two (hairyK k)
      ⟨e, he e he'⟩ ⟨f, he f hf'⟩).mpr (hs e he' f hf' _ _)
  · rintro _ ⟨V, G, M, hfree, hm, hs, rfl⟩
    exact cckp_lemma43_card_le G hk hfree M M hs (Finset.Subset.refl M) hm

end CCKP43
