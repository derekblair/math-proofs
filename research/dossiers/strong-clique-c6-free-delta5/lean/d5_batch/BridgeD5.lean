/-
  `BridgeD5.lean`: Soundness lemmas for all critique-approved `Δ = 5, T = 16` CNF
  components (`c6CutClauses_sound`, `profileUnitClausesD5_sound`, `lightBaseCNF_sound`,
  `b1ZeroClausesD5_sound`, `r10LightBaseCNF_sound`, `cnfD5_sat_of_sorted`).
-/

import CNFC6_D5

namespace Erdos149

open scoped Classical
open SimpleGraph

/-! ### 1. `C6`-Cut Soundness (from `v2_B4/SoundnessC6.lean`, without `CutsD4`) -/

def c6TupleAtD5 (t : C6Tuple) : Fin 6 → ℕ
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1
  | ⟨4, _⟩ => t.2.2.2.2.1
  | ⟨5, _⟩ => t.2.2.2.2.2

private lemma c6Tuple_inj_of_validD5 {n : ℕ} {t : C6Tuple} (ht : validC6Tuple n t = true) :
    (∀ i : Fin 6, c6TupleAtD5 t i < n) ∧ Function.Injective (c6TupleAtD5 t) := by
  rcases t with ⟨v0, v1, v2, v3, v4, v5⟩
  simp only [validC6Tuple, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h01⟩, h02⟩, h03⟩, h04⟩, h05⟩,
    h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩
  refine ⟨?_, ?_⟩
  · intro i
    rcases i with ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro a b hab
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd hab (by assumption)
      | exact absurd hab.symm (by assumption)

private lemma adj_of_evalLit_neg_falseD5 {n u v : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hu : u < n) (hv : v < n)
    (hnot : ¬ evalLit (baseAssign n G C) (-(eLit n u v)) = true) :
    G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hne : eLit n u v ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (eVar_pos n u v))
  rw [evalLit_neg _ hne] at hnot
  have hpos : evalLit (baseAssign n G C) (eLit n u v) = true := by
    cases h : evalLit (baseAssign n G C) (eLit n u v)
    · simp [h] at hnot
    · rfl
  rw [evalLit_eLit_baseAssign G C hu hv, decide_eq_true_eq] at hpos
  exact hpos

theorem c6CutClauseD5_sound {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hC6 : C6Free G) {t : C6Tuple} (ht : validC6Tuple n t = true) :
    evalClause (baseAssign n G C) (c6CutClause n t) = true := by
  by_contra hfalse
  have hnot_ex : ¬ ∃ l ∈ c6CutClause n t, evalLit (baseAssign n G C) l = true := by
    intro h; exact hfalse ((evalClause_iff _ _).mpr h)
  have ⟨hlt, hinj⟩ := c6Tuple_inj_of_validD5 ht
  rcases t with ⟨v0, v1, v2, v3, v4, v5⟩
  have hv0 : v0 < n := hlt ⟨0, by decide⟩
  have hv1 : v1 < n := hlt ⟨1, by decide⟩
  have hv2 : v2 < n := hlt ⟨2, by decide⟩
  have hv3 : v3 < n := hlt ⟨3, by decide⟩
  have hv4 : v4 < n := hlt ⟨4, by decide⟩
  have hv5 : v5 < n := hlt ⟨5, by decide⟩
  have ha01 : G.Adj ⟨v0, hv0⟩ ⟨v1, hv1⟩ :=
    adj_of_evalLit_neg_falseD5 G C hv0 hv1 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha12 : G.Adj ⟨v1, hv1⟩ ⟨v2, hv2⟩ :=
    adj_of_evalLit_neg_falseD5 G C hv1 hv2 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha23 : G.Adj ⟨v2, hv2⟩ ⟨v3, hv3⟩ :=
    adj_of_evalLit_neg_falseD5 G C hv2 hv3 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha34 : G.Adj ⟨v3, hv3⟩ ⟨v4, hv4⟩ :=
    adj_of_evalLit_neg_falseD5 G C hv3 hv4 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha45 : G.Adj ⟨v4, hv4⟩ ⟨v5, hv5⟩ :=
    adj_of_evalLit_neg_falseD5 G C hv4 hv5 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  have ha50 : G.Adj ⟨v5, hv5⟩ ⟨v0, hv0⟩ :=
    adj_of_evalLit_neg_falseD5 G C hv5 hv0 fun h => hnot_ex ⟨_, by simp [c6CutClause], h⟩
  let f : Fin 6 → Fin n := fun i => ⟨c6TupleAtD5 (v0, v1, v2, v3, v4, v5) i, hlt i⟩
  have hf_inj : Function.Injective f := fun a b h => hinj (congrArg Fin.val h)
  have hf_adj : ∀ i : Fin 6, G.Adj (f i) (f ⟨(i.1 + 1) % 6, Nat.mod_lt _ (Fin.pos i)⟩) := by
    intro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha01
    · exact ha12
    · exact ha23
    · exact ha34
    · exact ha45
    · dsimp only [f]
      have hidx0 : (⟨(↑(⟨5, hi⟩ : Fin 6) + 1) % 6, Nat.mod_lt _ (Fin.pos ⟨5, hi⟩)⟩ : Fin 6) = ⟨0, by decide⟩ :=
        Fin.ext (by simp)
      rw [hidx0]; exact ha50
  exact hC6 ⟨by decide, f, hf_inj, hf_adj⟩

theorem c6CutClausesD5_sound {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hC6 : C6Free G) {cuts : List C6Tuple} (hcuts : cuts.all (validC6Tuple n) = true) :
    evalCNF (baseAssign n G C) (c6CutClauses n cuts) = true := by
  rw [evalCNF_iff]
  rw [List.all_eq_true] at hcuts
  intro c hc
  rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
  exact c6CutClauseD5_sound G C hC6 (hcuts t ht)

/-! ### 2. Degree Count, Profile Units, Min-Degree, and `b1ZeroClauses` Soundness -/

lemma countTrue_degLits_eq_base {Δ T : ℕ} (w : ReducedWitness Δ T) {u : ℕ} (hu : u < w.n') :
    countTrue (baseAssign w.n' w.G' w.C') (degLits w.n' w.r₀ u) = w.G'.degree ⟨u, hu⟩ := by
  let σ := baseAssign w.n' w.G' w.C'
  let vs := (List.range w.n').filter fun v =>
    v ≠ u ∧ !((u < 2 && w.r₀ ≤ v) || (v < 2 && w.r₀ ≤ u))
  have hvs_nodup : vs.Nodup := (List.nodup_range).filter _
  let vsT := vs.filter fun v => evalLit σ (eLit w.n' u v)
  have hvsT_nodup : vsT.Nodup := hvs_nodup.filter _
  have hcnt : countTrue σ (degLits w.n' w.r₀ u) = vsT.length := by
    unfold countTrue degLits
    rw [List.filter_map, List.length_map]
    rfl
  rw [hcnt, ← List.toFinset_card_of_nodup hvsT_nodup, ← w.G'.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v hv => ⟨v, by
    have hv' := List.mem_toFinset.mp hv
    exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hv').1).1⟩) ?_ ?_ ?_
  · intro v hv
    have hv' := List.mem_toFinset.mp hv
    have ⟨hv_vs, htrue⟩ := List.mem_filter.mp hv'
    have hv_lt : v < w.n' := List.mem_range.mp (List.mem_filter.mp hv_vs).1
    rw [w.G'.mem_neighborFinset]
    rw [evalLit_eLit_baseAssign w.G' w.C' hu hv_lt] at htrue
    exact of_decide_eq_true htrue
  · intro v₁ _ v₂ _ h; exact congrArg Fin.val h
  · intro v hv
    rw [w.G'.mem_neighborFinset] at hv
    have hne : v.1 ≠ u := fun h => w.G'.ne_of_adj hv (Fin.ext h).symm
    have hnu : ¬ (u < 2 ∧ w.r₀ ≤ v.1) := fun ⟨hu2, hge⟩ => by
      have hout := w.hR₀_out v hge
      by_cases hu0 : u = 0
      · exact hout.1 ((Fin.ext hu0 : ⟨u, hu⟩ = ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) ▸ hv)
      · have hu1 : (⟨u, hu⟩ : Fin w.n') = ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact hout.2 (hu1 ▸ hv)
    have hnv : ¬ (v.1 < 2 ∧ w.r₀ ≤ u) := fun ⟨hv2, hge⟩ => by
      have hout := w.hR₀_out ⟨u, hu⟩ hge
      by_cases hv0 : v.1 = 0
      · exact hout.1 ((Fin.ext hv0 : v = ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) ▸ hv.symm)
      · have hv1 : v = ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact hout.2 (hv1 ▸ hv.symm)
    have hmem : v.1 ∈ vsT := List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨List.mem_range.mpr v.2, by simp [hne]; omega⟩, by
        rw [evalLit_eLit_baseAssign w.G' w.C' hu v.2]; simp [hv]⟩
    exact ⟨v.1, List.mem_toFinset.mpr hmem, Fin.ext rfl⟩

lemma profileUnitClausesD5_sound {Δ T : ℕ} (sw : ProfileSortedWitness Δ T) :
    evalCNF (baseAssign sw.n' sw.G' sw.C')
      (profileUnitClausesD5 sw.n' sw.k11 sw.k10 sw.k01) = true := by
  have h0_lt : 0 < sw.n' := by have := sw.hr₀_ge; have := sw.hr₀_le_n'; omega
  have h1_lt : 1 < sw.n' := by have := sw.hr₀_ge; have := sw.hr₀_le_n'; omega
  rw [evalCNF_iff]
  intro c hc
  unfold profileUnitClausesD5 at hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · rcases List.mem_flatMap.mp hc with ⟨i, hi, hc⟩
    have hi' := List.mem_range.mp hi
    have hlt : 2 + i < sw.n' := by have := sw.hr₀_le_n'; have := sw.hk_sum; omega
    have hadj := sw.hk11_adj i hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [evalClause_iff]
    · exact ⟨eLit sw.n' 0 (2 + i), by simp, by
        rw [evalLit_eLit_baseAssign sw.G' sw.C' h0_lt hlt]; simp [hadj.1]⟩
    · exact ⟨eLit sw.n' 1 (2 + i), by simp, by
        rw [evalLit_eLit_baseAssign sw.G' sw.C' h1_lt hlt]; simp [hadj.2]⟩
  · rcases List.mem_flatMap.mp hc with ⟨i, hi, hc⟩
    have hi' := List.mem_range.mp hi
    have hlt : 2 + sw.k11 + i < sw.n' := by have := sw.hr₀_le_n'; have := sw.hk_sum; omega
    have hadj := sw.hk10_adj i hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [evalClause_iff]
    · exact ⟨eLit sw.n' 0 (2 + sw.k11 + i), by simp, by
        rw [evalLit_eLit_baseAssign sw.G' sw.C' h0_lt hlt]; simp [hadj.1]⟩
    · refine ⟨-(eLit sw.n' 1 (2 + sw.k11 + i)), by simp, ?_⟩
      rw [evalLit_neg _ (eLit_valid h1_lt hlt).ne_zero,
          evalLit_eLit_baseAssign sw.G' sw.C' h1_lt hlt]; simp [hadj.2]
  · rcases List.mem_flatMap.mp hc with ⟨i, hi, hc⟩
    have hi' := List.mem_range.mp hi
    have hlt : 2 + sw.k11 + sw.k10 + i < sw.n' := by have := sw.hr₀_le_n'; have := sw.hk_sum; omega
    have hadj := sw.hk01_adj i hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [evalClause_iff]
    · refine ⟨-(eLit sw.n' 0 (2 + sw.k11 + sw.k10 + i)), by simp, ?_⟩
      rw [evalLit_neg _ (eLit_valid h0_lt hlt).ne_zero,
          evalLit_eLit_baseAssign sw.G' sw.C' h0_lt hlt]; simp [hadj.1]
    · exact ⟨eLit sw.n' 1 (2 + sw.k11 + sw.k10 + i), by simp, by
        rw [evalLit_eLit_baseAssign sw.G' sw.C' h1_lt hlt]; simp [hadj.2]⟩

lemma b1ZeroClausesD5_sound {Δ T : ℕ} (w : ReducedWitness Δ T) (hr₀ : w.r₀ = 2 * Δ) :
    evalCNF (baseAssign w.n' w.G' w.C') (b1ZeroClausesD5 w.n' w.r₀) = true := by
  rw [evalCNF_iff]
  intro c hc
  rcases List.mem_flatMap.mp hc with ⟨⟨u, v⟩, huv, hc⟩
  have ⟨hu, _, hv⟩ := mem_cpairs_iff.mp huv
  have hu_lt : u < w.n' := by have := w.hr₀_le_n'; omega
  rcases List.mem_map.mp hc with ⟨w', hw', rfl⟩
  have hw_lt : w' < w.n' := List.mem_range.mp (List.mem_filter.mp hw').1
  rw [evalClause_iff]
  by_cases hC : s(⟨u, hu_lt⟩, ⟨v, hv⟩) ∈ w.C'
  · have hreg := reduced_regular_at_two_delta w hr₀
    have hinter := hreg.2.1 ⟨u, hu_lt⟩ ⟨v, hv⟩ hC
    by_cases hau : w.G'.Adj ⟨u, hu_lt⟩ ⟨w', hw_lt⟩
    · have hnav : ¬ w.G'.Adj ⟨v, hv⟩ ⟨w', hw_lt⟩ := by
        intro hav
        have hmem : (⟨w', hw_lt⟩ : Fin w.n') ∈
            w.G'.neighborFinset ⟨u, hu_lt⟩ ∩ w.G'.neighborFinset ⟨v, hv⟩ :=
          Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset _ _).mpr hau,
            (w.G'.mem_neighborFinset _ _).mpr hav⟩
        have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
      refine ⟨-(eLit w.n' v w'), by simp, ?_⟩
      rw [evalLit_neg _ (eLit_valid hv hw_lt).ne_zero,
          evalLit_eLit_baseAssign w.G' w.C' hv hw_lt]; simp [hnav]
    · refine ⟨-(eLit w.n' u w'), by simp, ?_⟩
      rw [evalLit_neg _ (eLit_valid hu_lt hw_lt).ne_zero,
          evalLit_eLit_baseAssign w.G' w.C' hu_lt hw_lt]; simp [hau]
  · refine ⟨-(cLit w.n' u v), by simp, ?_⟩
    rw [evalLit_neg _ (cLit_valid hu_lt hv).ne_zero,
        evalLit_cLit_baseAssign w.G' w.C' hu_lt hv]; simp [hC]

lemma lightBaseCNF_sound {Δ T : ℕ} (sw : ProfileSortedWitness Δ T) :
    ∃ σ : ℕ → Bool,
      (∀ v < baseTop sw.n', σ v = baseAssign sw.n' sw.G' sw.C' v) ∧
      evalCNF σ (lightBaseCNF sw.n' sw.r₀ Δ T sw.k11 sw.k10 sw.k01).1 = true := by
  obtain ⟨σ₁, hagree1, hcnf_sat⟩ := sorted_witness_sat_cnfGen_base sw.toSortedWitness
  have ⟨hgen_le, hgen_val⟩ := cnfGen_valid (n := sw.n') (r₀ := sw.r₀) (D := Δ) (T := T)
    sw.hr₀_ge sw.hr₀_le_n'
  set baseTop0 := (cnfGen sw.n' sw.r₀ Δ T).2
  set dMin := max 1 (sw.r₀ - Δ)
  let degBlocks : List (ℕ → CNF × ℕ) :=
    (List.range sw.n').map fun u => fun top => atLeastSeq (degLits sw.n' sw.r₀ u) dMin top
  have hchain := chainBlocks_sound
    (blocks := degBlocks)
    (base0 := baseTop sw.n') (top := baseTop0) (σ₀ := σ₁) hgen_le (by
      intro b hb t ht
      have ht1 : 1 ≤ t := by unfold baseTop at ht; omega
      rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
      have hu' : u < sw.n' := List.mem_range.mp hu
      have hvalid := degLits_valid (r₀ := sw.r₀) hu'
      refine ⟨atLeastSeq_base_le _ _ _,
        atLeastSeq_valid ht1 (fun l hl => (hvalid l hl).mono ht), ?_⟩
      intro σ hσ
      have hagree_base : ∀ v < baseTop sw.n', σ v = baseAssign sw.n' sw.G' sw.C' v := fun v hv =>
        (hσ v hv).trans (hagree1 v hv)
      have hdeg_ge1 : 1 ≤ sw.G'.degree ⟨u, hu'⟩ := by
        rcases sw.hvertex_min ⟨u, hu'⟩ with ⟨e, heC, hue⟩
        obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
        have hadj : sw.G'.Adj x y := (sw.G'.mem_edgeSet).mp (sw.hclique.subset_edges _ heC)
        rw [← sw.G'.card_neighborFinset_eq_degree]
        simp only [Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · exact Finset.card_pos.mpr ⟨y, (sw.G'.mem_neighborFinset _ _).mpr hadj⟩
        · exact Finset.card_pos.mpr ⟨x, (sw.G'.mem_neighborFinset _ _).mpr hadj.symm⟩
      have hdeg_min := reduced_min_degree sw.toReducedWitness ⟨u, hu'⟩
      have hcnt : dMin ≤ countTrue σ (degLits sw.n' sw.r₀ u) := by
        rw [countTrue_congr hvalid hagree_base, countTrue_degLits_eq_base sw.toReducedWitness hu']
        omega
      exact atLeastSeq_sound ht1 (fun l hl => (hvalid l hl).mono ht) hcnt)
  obtain ⟨_, _, σ₂, hagree2, hdeg_sat⟩ := hchain
  have hagree_base2 : ∀ v < baseTop sw.n', σ₂ v = baseAssign sw.n' sw.G' sw.C' v := fun v hv =>
    (hagree2 v (lt_of_lt_of_le hv hgen_le)).trans (hagree1 v hv)
  refine ⟨σ₂, hagree_base2, ?_⟩
  unfold lightBaseCNF
  dsimp only
  rw [evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true]
  have hgen_sat2 : evalCNF σ₂ (cnfGen sw.n' sw.r₀ Δ T).1 = true := by
    rw [evalCNF_congr_lt hgen_val hagree2]
    exact hcnf_sat
  have hprof_sat2 : evalCNF σ₂ (profileUnitClausesD5 sw.n' sw.k11 sw.k10 sw.k01) = true := by
    rw [evalCNF_congr_lt (profileUnitClausesD5_valid sw.hr₀_ge sw.hr₀_le_n' sw.hk_sum) hagree_base2]
    exact profileUnitClausesD5_sound sw
  exact ⟨⟨hgen_sat2, hprof_sat2⟩, hdeg_sat⟩

lemma r10LightBaseCNF_sound {Δ T : ℕ} (sw : ProfileSortedWitness Δ T)
    (hr₀ : sw.r₀ = 2 * Δ) :
    ∃ σ : ℕ → Bool,
      (∀ v < baseTop sw.n', σ v = baseAssign sw.n' sw.G' sw.C' v) ∧
      evalCNF σ (r10LightBaseCNF sw.n' Δ T).1 = true := by
  have hreg := reduced_regular_at_two_delta sw.toReducedWitness hr₀
  have hk11_0 : sw.k11 = 0 := sw.k11_eq_k11_count.trans hreg.2.2
  have hk_sum := sw.hk_sum
  have hk_deg0 := sw.hk_deg0
  have hk_deg1 := sw.hk_deg1
  have hk10_eq : sw.k10 = Δ - 1 := by omega
  have hk01_eq : sw.k01 = Δ - 1 := by omega
  obtain ⟨σ, hagree, hlight_sat⟩ := lightBaseCNF_sound sw
  rw [hr₀, hk11_0, hk10_eq, hk01_eq] at hlight_sat
  refine ⟨σ, hagree, ?_⟩
  unfold r10LightBaseCNF
  dsimp only
  rw [evalCNF_append, Bool.and_eq_true]
  refine ⟨hlight_sat, ?_⟩
  have hb1z : evalCNF σ (b1ZeroClausesD5 sw.n' (2 * Δ)) = true := by
    rw [← hr₀, evalCNF_congr_lt (b1ZeroClausesD5_valid sw.hr₀_le_n') hagree]
    exact b1ZeroClausesD5_sound sw.toReducedWitness hr₀
  exact hb1z

/-! ### 3. Leaf-Level `cnfD5` Soundness -/

def LeafCompat (sw : ProfileSortedWitness 5 16) (p : LeafD5) : Prop :=
  p.n = sw.n' ∧ p.r0 = sw.r₀ ∧
  match p.mode with
  | LeafMode.unsplit _ => True
  | LeafMode.light k11 k10 k01 _ => k11 = sw.k11 ∧ k10 = sw.k10 ∧ k01 = sw.k01
  | LeafMode.r10Light => sw.r₀ = 10

theorem cnfD5_sat_of_sorted (sw : ProfileSortedWitness 5 16) (hC6 : C6Free sw.G')
    (p : LeafD5) (hcompat : LeafCompat sw p) :
    ∃ σ : ℕ → Bool, evalCNF σ (cnfD5 p) = true := by
  rcases hcompat with ⟨hn, hr0, hm⟩
  have hcuts_sound : ∀ (σ : ℕ → Bool),
      (∀ v < baseTop sw.n', σ v = baseAssign sw.n' sw.G' sw.C' v) →
      evalCNF σ (c6CutClauses p.n ((anchorC6Tuples p ++ p.extraCuts).filter (validC6Tuple p.n))) = true := by
    intro σ hagree
    rw [hn]
    have hvalid := filter_validC6Tuple_all sw.n' (anchorC6Tuples p ++ p.extraCuts)
    have hval_cnf := c6CutClauses_valid hvalid
    rw [evalCNF_congr_lt hval_cnf hagree]
    exact c6CutClausesD5_sound sw.G' sw.C' hC6 hvalid
  unfold cnfD5 cnfD5Gen
  dsimp only
  cases hmode : p.mode with
  | unsplit useT2a =>
    obtain ⟨σ, hagree, hbase⟩ := sorted_witness_sat_cnfGen_base sw.toSortedWitness
    refine ⟨σ, ?_⟩
    rw [evalCNF_append, Bool.and_eq_true]
    refine ⟨?_, hcuts_sound σ hagree⟩
    simpa [hn, hr0] using hbase
  | light k11 k10 k01 useT2a =>
    rw [hmode] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    obtain ⟨σ, hagree, hbase⟩ := lightBaseCNF_sound sw
    refine ⟨σ, ?_⟩
    rw [evalCNF_append, Bool.and_eq_true]
    refine ⟨?_, hcuts_sound σ hagree⟩
    simpa [hn, hr0] using hbase
  | r10Light =>
    rw [hmode] at hm
    have hr10 : sw.r₀ = 2 * 5 := by omega
    obtain ⟨σ, hagree, hbase⟩ := r10LightBaseCNF_sound sw hr10
    refine ⟨σ, ?_⟩
    rw [evalCNF_append, Bool.and_eq_true]
    refine ⟨?_, hcuts_sound σ hagree⟩
    simpa [hn] using hbase

#print axioms c6CutClauseD5_sound
#print axioms c6CutClausesD5_sound
#print axioms countTrue_degLits_eq_base
#print axioms profileUnitClausesD5_sound
#print axioms b1ZeroClausesD5_sound
#print axioms lightBaseCNF_sound
#print axioms r10LightBaseCNF_sound
#print axioms cnfD5_sat_of_sorted

end Erdos149
