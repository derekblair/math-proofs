module

public import D6.BridgeD6_Clauses

/-!
# D6.BridgeD6_Main

End-to-end SAT soundness bridge for the `D = 6, T = 21` encoding:
- `reduced_T_le_cpairs`
- `lightBaseCNF_sound` and `r12LightBaseCNF_sound`
- `LeafCompat`, `LeafCompat.validParams`, and `cnfD6_sat_of_sorted`
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

private lemma countTrue_map_nodup {α : Type} [DecidableEq α] (l : List α) (f : α → Lit)
    (a : Nat → Bool) (hl : l.Nodup) :
    countTrue a (l.map f) = ((l.filter fun x => evalLit a (f x)).toFinset).card := by
  induction l with
  | nil => simp [countTrue]
  | cons x rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, countTrue_cons, List.filter_cons]
    by_cases hx : evalLit a (f x) = true
    · have hnotin : x ∉ rest.filter (fun y => evalLit a (f y)) := fun h =>
        hl.1 (List.mem_filter.mp h).1
      simp only [hx, ↓reduceIte, List.toFinset_cons, Finset.card_insert_of_notMem
        (List.mem_toFinset.not.mpr hnotin), ih hl.2]
      omega
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, ih hl.2, Nat.zero_add]

/-- Every `ReducedWitness Δ T` satisfies `T ≤ (cpairs w.n' w.r₀).length`. -/
theorem reduced_T_le_cpairs {Δ T : ℕ} (w : ReducedWitness Δ T) :
    T ≤ (cpairs w.n' w.r₀).length := by
  let canon : Sym2 (Fin w.n') → ℕ × ℕ :=
    Sym2.lift ⟨fun a b => (min a.1 b.1, max a.1 b.1),
      fun a b => Prod.ext (min_comm a.1 b.1) (max_comm a.1 b.1)⟩
  have hcanon_inj : ∀ e₁ e₂ : Sym2 (Fin w.n'), canon e₁ = canon e₂ → e₁ = e₂ := by
    intro e₁ e₂ heq
    obtain ⟨a, b, rfl⟩ := sym2_exists_pair e₁
    obtain ⟨c, d, rfl⟩ := sym2_exists_pair e₂
    simp only [canon, Sym2.lift_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨hmin, hmax⟩
    have hcases : (a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Fin.ext h1, Fin.ext h2]
    · rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap]
  have hsub : w.C'.image canon ⊆ (cpairs w.n' w.r₀).toFinset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, heC, rfl⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
    have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ heC)
    have hxy : x.1 ≠ y.1 := fun h => w.G'.ne_of_adj hadj (Fin.ext h)
    rcases w.hall_meet_R₀ _ heC with ⟨z, hz_mem, hz_lt⟩
    simp only [Sym2.mem_iff] at hz_mem
    have hmin_lt_r0 : min x.1 y.1 < w.r₀ := by
      rcases hz_mem with rfl | rfl <;> omega
    have hmin_max : min x.1 y.1 < max x.1 y.1 := by omega
    have hmax_lt : max x.1 y.1 < w.n' := max_lt x.isLt y.isLt
    exact List.mem_toFinset.mpr (mem_cpairs_iff.mpr ⟨hmin_lt_r0, hmin_max, hmax_lt⟩)
  have hcard_eq : (w.C'.image canon).card = w.C'.card :=
    Finset.card_image_of_injective w.C' (fun _ _ h => hcanon_inj _ _ h)
  have hle : w.C'.card ≤ (cpairs w.n' w.r₀).length := by
    rw [← hcard_eq]
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  exact w.hclique.card_ge.trans hle

/-- Exact vertex-degree equality for `degLits w.n' w.r₀ u` under `baseAssign w`. -/
lemma countTrue_degLits_eq_degree {Δ T : ℕ} (w : ReducedWitness Δ T) {u : ℕ} (hu : u < w.n') :
    countTrue (baseAssign w) (degLits w.n' w.r₀ u) = w.G'.degree ⟨u, hu⟩ := by
  let vs := (List.range w.n').filter fun v =>
    v != u && !((u < 2 && w.r₀ ≤ v) || (v < 2 && w.r₀ ≤ u))
  have hnd : vs.Nodup := List.Nodup.filter _ List.nodup_range
  change countTrue (baseAssign w) (vs.map fun v => eLit w.n' u v) = w.G'.degree ⟨u, hu⟩
  rw [countTrue_map_nodup vs (fun v => eLit w.n' u v) (baseAssign w) hnd,
    ← w.G'.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun v hv => ⟨v, List.mem_range.mp (List.mem_filter.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hv)).1).1⟩)
    (fun v hv => by
      have hv' := List.mem_filter.mp (List.mem_toFinset.mp hv)
      have hv_lt : v < w.n' := List.mem_range.mp (List.mem_filter.mp hv'.1).1
      have heval := hv'.2
      rw [evalLit_baseAssign_eLit w hu hv_lt, decide_eq_true_eq] at heval
      exact (w.G'.mem_neighborFinset _ _).mpr heval)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun x hx => by
      have hadj : w.G'.Adj ⟨u, hu⟩ x := (w.G'.mem_neighborFinset _ _).mp hx
      have hne : x.1 ≠ u := fun h => w.G'.ne_of_adj hadj (Fin.ext h.symm)
      have hno1 : ¬ (u < 2 ∧ w.r₀ ≤ x.1) := by
        rintro ⟨hu2, hxr⟩
        have hno := w.hR₀_out x hxr
        have hcases : u = 0 ∨ u = 1 := by omega
        rcases hcases with rfl | rfl
        · exact hno.1 (by convert hadj)
        · exact hno.2 (by convert hadj)
      have hno2 : ¬ (x.1 < 2 ∧ w.r₀ ≤ u) := by
        rintro ⟨hx2, hur⟩
        have hno := w.hR₀_out ⟨u, hu⟩ hur
        have hcases : x.1 = 0 ∨ x.1 = 1 := by omega
        rcases hcases with hx0 | hx1
        · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
          exact hno.1 (by rw [← hx_eq]; exact hadj.symm)
        · have hx_eq : x = ⟨1, by omega⟩ := Fin.ext hx1
          exact hno.2 (by rw [← hx_eq]; exact hadj.symm)
      refine ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, ?_⟩), rfl⟩
      · refine List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt, ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨hne, ?_, ?_⟩
        · by_cases h1 : u < 2
          · exact Or.inr (fun hx => hno1 ⟨h1, hx⟩)
          · exact Or.inl h1
        · by_cases h2 : x.1 < 2
          · exact Or.inr (fun hu' => hno2 ⟨h2, hu'⟩)
          · exact Or.inl h2
      · rw [evalLit_baseAssign_eLit w hu x.isLt]; exact decide_eq_true hadj)

private lemma reduced_deg_ge_one {Δ T : ℕ} (w : ReducedWitness Δ T) (v : Fin w.n') :
    1 ≤ w.G'.degree v := by
  obtain ⟨e, heC, hve⟩ := w.hvertex_min v
  obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
  have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ heC)
  simp only [Sym2.mem_iff] at hve
  rcases hve with rfl | rfl
  · rw [← w.G'.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (w.G'.mem_neighborFinset _ _).mpr hadj⟩
  · rw [← w.G'.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (w.G'.mem_neighborFinset _ _).mpr hadj.symm⟩

/-- Soundness of `lightBaseCNF` on any `ProfileSortedWitness` with `3 ≤ w.r₀`. -/
theorem lightBaseCNF_sound {Δ T : ℕ} (w : ProfileSortedWitness Δ T) (hr₀ : 3 ≤ w.r₀) :
    ∃ σ : ℕ → Bool,
      (∀ v < baseTop w.n', σ v = baseAssign w.toReducedWitness v) ∧
      evalCNF σ (lightBaseCNF w.n' w.r₀ Δ T w.k11 w.k10 w.k01).1 = true := by
  let a0 := baseAssign w.toReducedWitness
  have hT_cp := reduced_T_le_cpairs w.toReducedWitness
  obtain ⟨σ₁, hσ₁_ag, hσ₁_sat⟩ :=
    sorted_witness_sat_cnfGen_base w.toSortedWitness hr₀ hT_cp
  let g := cnfGen w.n' w.r₀ Δ T
  let dMin := max 1 (w.r₀ - Δ)
  have hbt_pos : 0 < baseTop w.n' := by have := baseTop_eq w.n'; omega
  have hg_ge : baseTop w.n' ≤ g.2 := cnfGen_top_ge w.n' w.r₀ Δ T
  have hmin_ge_deg : ∀ u (hu : u < w.n'), dMin ≤ w.G'.degree ⟨u, hu⟩ := fun u hu => by
    have h1 := reduced_deg_ge_one w.toReducedWitness ⟨u, hu⟩
    have h2 := reduced_min_degree w.toReducedWitness ⟨u, hu⟩
    dsimp only [dMin]; omega
  have hmin_le_len : ∀ u (hu : u < w.n'), dMin ≤ (degLits w.n' w.r₀ u).length := fun u hu => by
    have hcnt : dMin ≤ countTrue a0 (degLits w.n' w.r₀ u) := by
      rw [countTrue_degLits_eq_degree w.toReducedWitness hu]
      exact hmin_ge_deg u hu
    exact hcnt.trans (countTrue_le_length a0 (degLits w.n' w.r₀ u))
  have hb_step := chainBlocks_ext (List.range w.n')
    (fun u top => atLeastSeq (degLits w.n' w.r₀ u) dMin top) (baseTop w.n') a0
    (fun _ _ => atLeastSeq_top_le _ _ _)
    (fun u hu top ht => by
      have hu_lt : u < w.n' := List.mem_range.mp hu
      exact atLeastSeq_valid (by omega) (hmin_le_len u hu_lt) (degLits_valid hu_lt ht))
    (fun u hu top a ht hag0 => by
      have hu_lt : u < w.n' := List.mem_range.mp hu
      have hcnt : dMin ≤ countTrue a (degLits w.n' w.r₀ u) := by
        rw [countTrue_eq_of_agree (degLits_valid hu_lt (Nat.le_refl _)) hag0,
          countTrue_degLits_eq_degree w.toReducedWitness hu_lt]
        exact hmin_ge_deg u hu_lt
      exact atLeastSeq_ext (by omega) (degLits_valid hu_lt ht) hcnt)
    g.2 σ₁ hg_ge hσ₁_ag
  obtain ⟨σ₂, hσ₂_ag, hσ₂_sat⟩ := hb_step
  have hσ₂_ag_bt : ∀ v < baseTop w.n', σ₂ v = a0 v := fun v hv =>
    (hσ₂_ag v (Nat.lt_of_lt_of_le hv hg_ge)).trans (hσ₁_ag v hv)
  refine ⟨σ₂, hσ₂_ag_bt, ?_⟩
  unfold lightBaseCNF
  dsimp only
  change evalCNF σ₂ (g.1 ++ profileUnitClausesD6 w.n' w.k11 w.k10 w.k01 ++ _) = true
  rw [evalCNF_append, evalCNF_append]
  have hg_sat : evalCNF σ₂ g.1 = true := by
    rw [evalCNF_eq_of_agree (cnfGen_valid hr₀ w.hr₀_le_n' hT_cp) hσ₂_ag]
    exact hσ₁_sat
  have hsum_le : 2 + w.k11 + w.k10 + w.k01 ≤ w.n' := by
    have := w.hk_sum; have := w.hr₀_le_n'; omega
  have hprof_sat : evalCNF σ₂ (profileUnitClausesD6 w.n' w.k11 w.k10 w.k01) = true := by
    rw [evalCNF_eq_of_agree (profileUnitClausesD6_valid hsum_le (Nat.le_refl _)) hσ₂_ag_bt]
    exact profileUnitClausesD6_sound w
  rw [hg_sat, hprof_sat, hσ₂_sat]
  rfl

/-- Soundness of `r12LightBaseCNF` on any `ProfileSortedWitness` matching `(2Δ, 0, Δ-1, Δ-1)`. -/
theorem r12LightBaseCNF_sound {Δ T : ℕ} (w : ProfileSortedWitness Δ T)
    (hΔ : 2 ≤ Δ) (hr₀ : w.r₀ = 2 * Δ)
    (hk11 : w.k11 = 0) (hk10 : w.k10 = Δ - 1) (hk01 : w.k01 = Δ - 1) :
    ∃ σ : ℕ → Bool,
      (∀ v < baseTop w.n', σ v = baseAssign w.toReducedWitness v) ∧
      evalCNF σ (r12LightBaseCNF w.n' Δ T).1 = true := by
  obtain ⟨σ, hσ_ag, hσ_sat⟩ := lightBaseCNF_sound w (by omega)
  refine ⟨σ, hσ_ag, ?_⟩
  have hlb_eq : lightBaseCNF w.n' (2 * Δ) Δ T 0 (Δ - 1) (Δ - 1) =
      lightBaseCNF w.n' w.r₀ Δ T w.k11 w.k10 w.k01 := by
    rw [hr₀, hk11, hk10, hk01]
  unfold r12LightBaseCNF
  dsimp only
  rw [evalCNF_append, hlb_eq, ← hr₀]
  have hb1_sat : evalCNF σ (b1ZeroClausesD6 w.n' w.r₀) = true := by
    rw [evalCNF_eq_of_agree (b1ZeroClausesD6_valid w.hr₀_le_n' (Nat.le_refl _)) hσ_ag]
    exact b1ZeroClausesD6_sound w.toReducedWitness hr₀
  rw [hσ_sat, hb1_sat]
  rfl

/-- Structural compatibility between a normalized witness `sw : ProfileSortedWitness 6 21`
    and a `LeafD6` leaf descriptor. -/
def LeafCompat (sw : ProfileSortedWitness 6 21) (leaf : LeafD6) : Prop :=
  leaf.n = sw.n' ∧ leaf.r0 = sw.r₀ ∧
  match leaf.mode with
  | .unsplit => True
  | .light k11 k10 k01 _ => k11 = sw.k11 ∧ k10 = sw.k10 ∧ k01 = sw.k01
  | .r12Light => sw.r₀ = 12 ∧ sw.k11 = 0 ∧ sw.k10 = 5 ∧ sw.k01 = 5

/-- Any compatible witness certifies `ValidLeafParamsD6 6 21 leaf`. -/
theorem LeafCompat.validParams {sw : ProfileSortedWitness 6 21} {leaf : LeafD6}
    (hc : LeafCompat sw leaf) : ValidLeafParamsD6 6 21 leaf := by
  rcases leaf with ⟨n, r0, mode, extra⟩
  rcases hc with ⟨rfl, rfl, hmode⟩
  have hr0_ge := (reduced_bounds_6_21_basic sw.toReducedWitness).1
  have hT_cp := reduced_T_le_cpairs sw.toReducedWitness
  refine ⟨by change 3 ≤ sw.r₀; omega, sw.hr₀_le_n', hT_cp, ?_⟩
  have hdeg : ∀ u (hu : u < sw.n'), max 1 (sw.r₀ - 6) ≤ (degLits sw.n' sw.r₀ u).length :=
    fun u hu => by
      have h1 := reduced_deg_ge_one sw.toReducedWitness ⟨u, hu⟩
      have h2 := reduced_min_degree sw.toReducedWitness ⟨u, hu⟩
      have hcnt : max 1 (sw.r₀ - 6) ≤ countTrue (baseAssign sw.toReducedWitness) (degLits sw.n' sw.r₀ u) := by
        rw [countTrue_degLits_eq_degree sw.toReducedWitness hu]; omega
      exact hcnt.trans (countTrue_le_length _ _)
  cases mode with
  | unsplit => trivial
  | light k11 k10 k01 useT2m =>
    rcases hmode with ⟨rfl, rfl, rfl⟩
    have hsum : 2 + sw.k11 + sw.k10 + sw.k01 ≤ sw.n' := by
      have := sw.hk_sum; have := sw.hr₀_le_n'; omega
    exact ⟨hsum, hdeg⟩
  | r12Light =>
    rcases hmode with ⟨hr12, _, _, _⟩
    refine ⟨by omega, hr12, fun u hu => ?_⟩
    simpa [hr12] using hdeg u hu

/-- Complete encoding soundness: if `sw : ProfileSortedWitness 6 21` is `C₆`-free and
    matches `leaf`, then `cnfD6 leaf` is satisfiable. -/
theorem cnfD6_sat_of_sorted {sw : ProfileSortedWitness 6 21} {leaf : LeafD6}
    (hC6 : C6Free sw.G') (hc : LeafCompat sw leaf) :
    ∃ σ : ℕ → Bool, evalCNF σ (cnfD6 leaf) = true := by
  rcases leaf with ⟨n, r0, mode, extra⟩
  rcases hc with ⟨hn, hr0_eq, hmode⟩
  dsimp only at hn hr0_eq hmode
  subst hn
  subst hr0_eq
  have hr0_ge := (reduced_bounds_6_21_basic sw.toReducedWitness).1
  have hbase : ∃ σ : ℕ → Bool,
      (∀ v < baseTop sw.n', σ v = baseAssign sw.toReducedWitness v) ∧
      evalCNF σ (cnfD6Base 6 21 ⟨sw.n', sw.r₀, mode, extra⟩).1 = true := by
    cases mode with
    | unsplit =>
      exact sorted_witness_sat_cnfGen_base sw.toSortedWitness (by omega)
        (reduced_T_le_cpairs sw.toReducedWitness)
    | light k11 k10 k01 useT2m =>
      rcases hmode with ⟨rfl, rfl, rfl⟩
      obtain ⟨σ, hσ_ag, hσ_lb⟩ := lightBaseCNF_sound sw (by omega)
      refine ⟨σ, hσ_ag, ?_⟩
      unfold cnfD6Base
      dsimp only
      rw [evalCNF_append, hσ_lb]
      have hsum_le : 2 + sw.k11 + sw.k10 + sw.k01 ≤ sw.n' := by
        have := sw.hk_sum; have := sw.hr₀_le_n'; omega
      have hs11 : evalCNF σ (s11BridgeClausesD6 sw.n' sw.r₀ sw.k11 sw.k10 sw.k01) = true := by
        rw [evalCNF_eq_of_agree (s11BridgeClausesD6_valid sw.hr₀_le_n' hsum_le (Nat.le_refl _)) hσ_ag]
        exact s11BridgeClausesD6_sound sw hC6
      rw [hs11]
      rfl
    | r12Light =>
      rcases hmode with ⟨hr12, hk11, hk10, hk01⟩
      exact r12LightBaseCNF_sound sw (by omega) hr12 hk11 hk10 hk01
  obtain ⟨σ, hσ_ag, hbase_sat⟩ := hbase
  refine ⟨σ, ?_⟩
  unfold cnfD6 cnfD6Gen
  dsimp only
  rw [evalCNF_append]
  have hcuts_sat : evalCNF σ (c6CutClauses sw.n'
      ((anchorC6TuplesD6 ⟨sw.n', sw.r₀, mode, extra⟩ ++ extra).filter (validC6Tuple sw.n'))) = true := by
    have hval : ValidCNFLt (baseTop sw.n') (c6CutClauses sw.n'
        ((anchorC6TuplesD6 ⟨sw.n', sw.r₀, mode, extra⟩ ++ extra).filter (validC6Tuple sw.n'))) :=
      c6CutClauses_valid (fun _ ht => (List.mem_filter.mp ht).2) (Nat.le_refl _)
    rw [evalCNF_eq_of_agree hval hσ_ag]
    exact c6CutClauses_sound sw.toReducedWitness hC6 (fun _ ht => (List.mem_filter.mp ht).2)
  rw [hbase_sat, hcuts_sat]
  rfl

end

end D6
