module

public import D6.Core.SortedWitness
public import D6.E2Helpers_D6

/-!
# D6.BridgeD6_Clauses

Clause-family soundness lemmas for the `D = 6` SAT encoding on a
`ReducedWitness` / `ProfileSortedWitness` under `baseAssign`:
- `c6CutClause_sound` / `c6CutClauses_sound`
- `profileUnitClausesD6_sound`
- `b1ZeroClausesD6_sound`
- `s11BridgeClausesD6_sound`
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

private lemma mem_orderedPairs_ne {α : Type} {xs : List α} (hnd : xs.Nodup) {a b : α}
    (h : (a, b) ∈ orderedPairs xs) : a ≠ b := by
  induction xs with
  | nil => simp [orderedPairs] at h
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [orderedPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, heq⟩ | hrest
    · injection heq with h1 h2
      subst h1; subst h2
      intro heq_xy
      subst heq_xy
      exact hnd.1 hy
    · exact ih hnd.2 hrest

/-- Every valid 6-tuple cut clause evaluates to `true` under `baseAssign w` when `C6Free w.G'`. -/
theorem c6CutClause_sound {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {t : C6Tuple} (ht : validC6Tuple w.n' t = true) :
    evalClause (baseAssign w) (c6CutClause w.n' t) = true := by
  rcases t with ⟨v0, v1, v2, v3, v4, v5⟩
  simp only [validC6Tuple, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩,
    h01ne⟩, h02ne⟩, h03ne⟩, h04ne⟩, h05ne⟩, h12ne⟩, h13ne⟩, h14ne⟩, h15ne⟩,
    h23ne⟩, h24ne⟩, h25ne⟩, h34ne⟩, h35ne⟩, h45ne⟩
  by_contra hfalse
  have hneg_false : ∀ l ∈ c6CutClause w.n' (v0, v1, v2, v3, v4, v5),
      evalLit (baseAssign w) l = false := by
    intro l hl
    by_contra htrue
    exact hfalse (evalClause_iff.mpr ⟨l, hl, Bool.eq_true_of_not_eq_false htrue⟩)
  have adj_of_mem : ∀ {u v : ℕ} (hu : u < w.n') (hv : v < w.n'),
      -eLit w.n' u v ∈ c6CutClause w.n' (v0, v1, v2, v3, v4, v5) →
      w.G'.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v hu hv hmem
    have hf := hneg_false _ hmem
    rw [evalLit_baseAssign_neg_eLit w hu hv] at hf
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hf
    exact hf
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne h01ne) (Fin.ne_of_val_ne h02ne) (Fin.ne_of_val_ne h03ne)
    (Fin.ne_of_val_ne h04ne) (Fin.ne_of_val_ne h05ne)
    (Fin.ne_of_val_ne h12ne) (Fin.ne_of_val_ne h13ne) (Fin.ne_of_val_ne h14ne)
    (Fin.ne_of_val_ne h15ne) (Fin.ne_of_val_ne h23ne) (Fin.ne_of_val_ne h24ne)
    (Fin.ne_of_val_ne h25ne) (Fin.ne_of_val_ne h34ne) (Fin.ne_of_val_ne h35ne)
    (Fin.ne_of_val_ne h45ne)
    (adj_of_mem hv0 hv1 (by simp [c6CutClause]))
    (adj_of_mem hv1 hv2 (by simp [c6CutClause]))
    (adj_of_mem hv2 hv3 (by simp [c6CutClause]))
    (adj_of_mem hv3 hv4 (by simp [c6CutClause]))
    (adj_of_mem hv4 hv5 (by simp [c6CutClause]))
    (adj_of_mem hv5 hv0 (by simp [c6CutClause]))

/-- Soundness of `c6CutClauses` under `baseAssign w` when all tuples are valid in `w.n'`. -/
theorem c6CutClauses_sound {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {ts : List C6Tuple} (hts : ∀ t ∈ ts, validC6Tuple w.n' t = true) :
    evalCNF (baseAssign w) (c6CutClauses w.n' ts) = true := by
  apply evalCNF_iff.mpr
  intro c hc
  simp only [c6CutClauses, List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  exact c6CutClause_sound w hC6 (hts t ht)

/-- Profile unit clauses are satisfied by `baseAssign` of a `ProfileSortedWitness`. -/
theorem profileUnitClausesD6_sound {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    evalCNF (baseAssign w.toReducedWitness)
      (profileUnitClausesD6 w.n' w.k11 w.k10 w.k01) = true := by
  have hsum := w.hk_sum
  have hr0 := w.hr₀_ge
  have hle := w.hr₀_le_n'
  have h0_lt : 0 < w.n' := by omega
  have h1_lt : 1 < w.n' := by omega
  apply evalCNF_iff.mpr
  intro c hc
  simp only [profileUnitClausesD6, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (⟨i, hi, hc2⟩ | ⟨i, hi, hc2⟩) | ⟨i, hi, hc2⟩
  · have his : 2 + i < w.n' := by omega
    rcases hc2 with rfl | rfl
    · exact evalClause_iff.mpr ⟨eLit w.n' 0 (2 + i), by simp, by
        rw [evalLit_baseAssign_eLit w.toReducedWitness h0_lt his]
        exact decide_eq_true (w.hk11_adj i hi).1⟩
    · exact evalClause_iff.mpr ⟨eLit w.n' 1 (2 + i), by simp, by
        rw [evalLit_baseAssign_eLit w.toReducedWitness h1_lt his]
        exact decide_eq_true (w.hk11_adj i hi).2⟩
  · have his : 2 + w.k11 + i < w.n' := by omega
    rcases hc2 with rfl | rfl
    · exact evalClause_iff.mpr ⟨eLit w.n' 0 (2 + w.k11 + i), by simp, by
        rw [evalLit_baseAssign_eLit w.toReducedWitness h0_lt his]
        exact decide_eq_true (w.hk10_adj i hi).1⟩
    · exact evalClause_iff.mpr ⟨-eLit w.n' 1 (2 + w.k11 + i), by simp, by
        rw [evalLit_baseAssign_neg_eLit w.toReducedWitness h1_lt his]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact (w.hk10_adj i hi).2⟩
  · have his : 2 + w.k11 + w.k10 + i < w.n' := by omega
    rcases hc2 with rfl | rfl
    · exact evalClause_iff.mpr ⟨-eLit w.n' 0 (2 + w.k11 + w.k10 + i), by simp, by
        rw [evalLit_baseAssign_neg_eLit w.toReducedWitness h0_lt his]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact (w.hk01_adj i hi).1⟩
    · exact evalClause_iff.mpr ⟨eLit w.n' 1 (2 + w.k11 + w.k10 + i), by simp, by
        rw [evalLit_baseAssign_eLit w.toReducedWitness h1_lt his]
        exact decide_eq_true (w.hk01_adj i hi).2⟩

/-- At `r₀ = 2 * Δ`, `C'`-edges have zero common neighbors, making `b1ZeroClausesD6` sound. -/
theorem b1ZeroClausesD6_sound {Δ T : ℕ} (w : ReducedWitness Δ T) (hr₀ : w.r₀ = 2 * Δ) :
    evalCNF (baseAssign w) (b1ZeroClausesD6 w.n' w.r₀) = true := by
  apply evalCNF_iff.mpr
  intro c hc
  simp only [b1ZeroClausesD6, List.mem_flatMap, List.mem_map, commonNbrsD6,
    List.mem_filter, List.mem_range] at hc
  obtain ⟨⟨u, v⟩, hcp, x, ⟨hx, _⟩, rfl⟩ := hc
  obtain ⟨hu, _, hv⟩ := mem_cpairs hcp
  have hu' : u < w.n' := by have := w.hr₀_le_n'; omega
  apply evalClause_iff.mpr
  by_cases hmem : s(⟨u, hu'⟩, ⟨v, hv⟩) ∈ w.C'
  · by_cases hux : w.G'.Adj ⟨u, hu'⟩ ⟨x, hx⟩
    · by_cases hvx : w.G'.Adj ⟨v, hv⟩ ⟨x, hx⟩
      · exfalso
        have hmin := w.hmin_nbhd ⟨u, hu'⟩ ⟨v, hv⟩ hmem
        have hsum := Finset.card_union_add_card_inter
          (w.G'.neighborFinset ⟨u, hu'⟩) (w.G'.neighborFinset ⟨v, hv⟩)
        rw [w.G'.card_neighborFinset_eq_degree, w.G'.card_neighborFinset_eq_degree] at hsum
        have hdu := w.hmaxDeg ⟨u, hu'⟩
        have hdv := w.hmaxDeg ⟨v, hv⟩
        have hx_in : (⟨x, hx⟩ : Fin w.n') ∈
            w.G'.neighborFinset ⟨u, hu'⟩ ∩ w.G'.neighborFinset ⟨v, hv⟩ :=
          Finset.mem_inter.mpr
            ⟨(w.G'.mem_neighborFinset _ _).mpr hux, (w.G'.mem_neighborFinset _ _).mpr hvx⟩
        have hinter_pos : 1 ≤
            (w.G'.neighborFinset ⟨u, hu'⟩ ∩ w.G'.neighborFinset ⟨v, hv⟩).card :=
          Finset.card_pos.mpr ⟨_, hx_in⟩
        omega
      · exact ⟨-eLit w.n' v x, by simp, by
          rw [evalLit_baseAssign_neg_eLit w hv hx]
          simp [hvx]⟩
    · exact ⟨-eLit w.n' u x, by simp, by
        rw [evalLit_baseAssign_neg_eLit w hu' hx]
        simp [hux]⟩
  · exact ⟨-cLit w.n' u v, by simp, by
      rw [evalLit_baseAssign_neg_cLit w hu' hv]
      simp [hmem]⟩

/-- Helper closing any `0 - a - o - b - 1 - x - 0` bridge conflict via `c6free_no_bridge_S`. -/
private lemma bridge_clause_sat_of_C6Free {Δ T : ℕ} (w : ProfileSortedWitness Δ T)
    (hC6 : C6Free w.G') (o a b x : Fin w.n')
    (ho : o ∈ O_set w.toReducedWitness)
    (ha : a ∈ S_set w.toReducedWitness) (hb : b ∈ S_set w.toReducedWitness)
    (hx : x ∈ S_set w.toReducedWitness)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (h0a : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a)
    (hb1 : w.G'.Adj b ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (h1x : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ x)
    (hx0 : w.G'.Adj x ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) :
    evalClause (baseAssign w.toReducedWitness) [-eLit w.n' o.1 a.1, -eLit w.n' o.1 b.1] = true := by
  apply evalClause_iff.mpr
  by_cases hao : w.G'.Adj a o
  · by_cases hob : w.G'.Adj o b
    · exact False.elim
        (c6free_no_bridge_S w.toReducedWitness hC6 ha hb hx hab hax hbx ho h0a hao hob hb1 h1x hx0)
    · exact ⟨-eLit w.n' o.1 b.1, by simp, by
        rw [evalLit_baseAssign_neg_eLit w.toReducedWitness o.isLt b.isLt]
        simp [hob]⟩
  · exact ⟨-eLit w.n' o.1 a.1, by simp, by
      rw [evalLit_baseAssign_neg_eLit w.toReducedWitness o.isLt a.isLt]
      have hoa : ¬ w.G'.Adj o a := fun h => hao h.symm
      simp [hoa]⟩

private lemma s11Bridge_block1_sat {Δ T : ℕ} (w : ProfileSortedWitness Δ T) (hC6 : C6Free w.G')
    (hk1 : 1 ≤ w.k11) {o' : ℕ} (ho' : o' < w.n' - w.r₀) {i j : ℕ} (hi : i < w.k10) (hj : j < w.k01) :
    evalClause (baseAssign w.toReducedWitness)
      [-eLit w.n' (w.r₀ + o') (2 + w.k11 + i),
       -eLit w.n' (w.r₀ + o') (2 + w.k11 + w.k10 + j)] = true := by
  have hsum := w.hk_sum; have hr0 := w.hr₀_ge; have hle := w.hr₀_le_n'
  let o : Fin w.n' := ⟨w.r₀ + o', by omega⟩
  let a : Fin w.n' := ⟨2 + w.k11 + i, by omega⟩
  let b : Fin w.n' := ⟨2 + w.k11 + w.k10 + j, by omega⟩
  let x : Fin w.n' := ⟨2 + 0, by omega⟩
  have hx_adj := w.hk11_adj 0 (by omega)
  exact bridge_clause_sat_of_C6Free w hC6 o a b x
    (mem_O_set.mpr (by show w.r₀ ≤ w.r₀ + o'; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + w.k11 + i ∧ 2 + w.k11 + i < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + w.k11 + w.k10 + j ∧ 2 + w.k11 + w.k10 + j < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + 0 ∧ 2 + 0 < w.r₀; omega))
    (Fin.ne_of_val_ne (by show 2 + w.k11 + i ≠ 2 + w.k11 + w.k10 + j; omega))
    (Fin.ne_of_val_ne (by show 2 + w.k11 + i ≠ 2 + 0; omega))
    (Fin.ne_of_val_ne (by show 2 + w.k11 + w.k10 + j ≠ 2 + 0; omega))
    (w.hk10_adj i hi).1 (w.hk01_adj j hj).2.symm hx_adj.2 hx_adj.1.symm

private lemma s11Bridge_block2a_sat {Δ T : ℕ} (w : ProfileSortedWitness Δ T) (hC6 : C6Free w.G')
    (hk2 : 2 ≤ w.k11) {o' : ℕ} (ho' : o' < w.n' - w.r₀) {i j : ℕ} (hi : i < w.k10) (hj : j < w.k11) :
    evalClause (baseAssign w.toReducedWitness)
      [-eLit w.n' (w.r₀ + o') (2 + w.k11 + i),
       -eLit w.n' (w.r₀ + o') (2 + j)] = true := by
  have hsum := w.hk_sum; have hr0 := w.hr₀_ge; have hle := w.hr₀_le_n'
  let t : ℕ := if j = 0 then 1 else 0
  have ht : t < w.k11 := by dsimp [t]; split <;> omega
  have htj : t ≠ j := by dsimp [t]; split <;> omega
  let o : Fin w.n' := ⟨w.r₀ + o', by omega⟩
  let a : Fin w.n' := ⟨2 + w.k11 + i, by omega⟩
  let b : Fin w.n' := ⟨2 + j, by omega⟩
  let x : Fin w.n' := ⟨2 + t, by omega⟩
  have hb_adj := w.hk11_adj j hj
  have hx_adj := w.hk11_adj t ht
  exact bridge_clause_sat_of_C6Free w hC6 o a b x
    (mem_O_set.mpr (by show w.r₀ ≤ w.r₀ + o'; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + w.k11 + i ∧ 2 + w.k11 + i < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + j ∧ 2 + j < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + t ∧ 2 + t < w.r₀; omega))
    (Fin.ne_of_val_ne (by show 2 + w.k11 + i ≠ 2 + j; omega))
    (Fin.ne_of_val_ne (by show 2 + w.k11 + i ≠ 2 + t; omega))
    (Fin.ne_of_val_ne (by show 2 + j ≠ 2 + t; omega))
    (w.hk10_adj i hi).1 hb_adj.2.symm hx_adj.2 hx_adj.1.symm

private lemma s11Bridge_block2b_sat {Δ T : ℕ} (w : ProfileSortedWitness Δ T) (hC6 : C6Free w.G')
    (hk2 : 2 ≤ w.k11) {o' : ℕ} (ho' : o' < w.n' - w.r₀) {i j : ℕ} (hi : i < w.k01) (hj : j < w.k11) :
    evalClause (baseAssign w.toReducedWitness)
      [-eLit w.n' (w.r₀ + o') (2 + w.k11 + w.k10 + i),
       -eLit w.n' (w.r₀ + o') (2 + j)] = true := by
  have hsum := w.hk_sum; have hr0 := w.hr₀_ge; have hle := w.hr₀_le_n'
  let t : ℕ := if j = 0 then 1 else 0
  have ht : t < w.k11 := by dsimp [t]; split <;> omega
  have htj : t ≠ j := by dsimp [t]; split <;> omega
  let o : Fin w.n' := ⟨w.r₀ + o', by omega⟩
  let a : Fin w.n' := ⟨2 + w.k11 + w.k10 + i, by omega⟩
  let b : Fin w.n' := ⟨2 + j, by omega⟩
  let x : Fin w.n' := ⟨2 + t, by omega⟩
  have hb_adj := w.hk11_adj j hj
  have hx_adj := w.hk11_adj t ht
  have hcl := bridge_clause_sat_of_C6Free w hC6 o b a x
    (mem_O_set.mpr (by show w.r₀ ≤ w.r₀ + o'; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + j ∧ 2 + j < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + w.k11 + w.k10 + i ∧ 2 + w.k11 + w.k10 + i < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + t ∧ 2 + t < w.r₀; omega))
    (Fin.ne_of_val_ne (by show 2 + j ≠ 2 + w.k11 + w.k10 + i; omega))
    (Fin.ne_of_val_ne (by show 2 + j ≠ 2 + t; omega))
    (Fin.ne_of_val_ne (by show 2 + w.k11 + w.k10 + i ≠ 2 + t; omega))
    hb_adj.1 (w.hk01_adj i hi).2.symm hx_adj.2 hx_adj.1.symm
  rw [evalClause_iff] at hcl ⊢
  rcases hcl with ⟨l, hl, hlt⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  rcases hl with hlb | hla
  · exact ⟨l, Or.inr (hlb.trans rfl), hlt⟩
  · exact ⟨l, Or.inl (hla.trans rfl), hlt⟩

private lemma s11Bridge_block3_sat {Δ T : ℕ} (w : ProfileSortedWitness Δ T) (hC6 : C6Free w.G')
    (hk3 : 3 ≤ w.k11) {o' : ℕ} (ho' : o' < w.n' - w.r₀) {i j : ℕ}
    (hi : i < w.k11) (hj : j < w.k11) (hij : i ≠ j) :
    evalClause (baseAssign w.toReducedWitness)
      [-eLit w.n' (w.r₀ + o') (2 + i),
       -eLit w.n' (w.r₀ + o') (2 + j)] = true := by
  have hsum := w.hk_sum; have hr0 := w.hr₀_ge; have hle := w.hr₀_le_n'
  let t : ℕ := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
  have ht : t < w.k11 := by
    dsimp [t]; split
    · omega
    · split <;> omega
  have hti : t ≠ i := by
    dsimp [t]; split
    · omega
    · split <;> omega
  have htj : t ≠ j := by
    dsimp [t]; split
    · omega
    · split <;> omega
  let o : Fin w.n' := ⟨w.r₀ + o', by omega⟩
  let a : Fin w.n' := ⟨2 + i, by omega⟩
  let b : Fin w.n' := ⟨2 + j, by omega⟩
  let x : Fin w.n' := ⟨2 + t, by omega⟩
  have ha_adj := w.hk11_adj i hi
  have hb_adj := w.hk11_adj j hj
  have hx_adj := w.hk11_adj t ht
  exact bridge_clause_sat_of_C6Free w hC6 o a b x
    (mem_O_set.mpr (by show w.r₀ ≤ w.r₀ + o'; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + i ∧ 2 + i < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + j ∧ 2 + j < w.r₀; omega))
    (mem_S_set.mpr (by show 2 ≤ 2 + t ∧ 2 + t < w.r₀; omega))
    (Fin.ne_of_val_ne (by show 2 + i ≠ 2 + j; omega))
    (Fin.ne_of_val_ne (by show 2 + i ≠ 2 + t; omega))
    (Fin.ne_of_val_ne (by show 2 + j ≠ 2 + t; omega))
    ha_adj.1 hb_adj.2.symm hx_adj.2 hx_adj.1.symm

/-- All 4 `S11`-bridge blocks in `s11BridgeClausesD6` evaluate to `true` under `baseAssign`
    when `w` is `C6Free`. -/
theorem s11BridgeClausesD6_sound {Δ T : ℕ} (w : ProfileSortedWitness Δ T) (hC6 : C6Free w.G') :
    evalCNF (baseAssign w.toReducedWitness)
      (s11BridgeClausesD6 w.n' w.r₀ w.k11 w.k10 w.k01) = true := by
  unfold s11BridgeClausesD6
  by_cases hk1 : w.k11 < 1
  · rw [if_pos hk1]; rfl
  · have hk1_ge : 1 ≤ w.k11 := by omega
    rw [if_neg hk1]
    apply evalCNF_iff.mpr
    intro c hc
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨o_val, ⟨o', ho', rfl⟩, hc2⟩ := hc
    simp only [List.mem_append] at hc2
    rcases hc2 with (hB1 | hB2) | hB3
    · rw [if_pos hk1_ge] at hB1
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hB1
      obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩ := hB1
      exact s11Bridge_block1_sat w hC6 hk1_ge ho' hi hj
    · by_cases hk2 : 2 ≤ w.k11
      · rw [if_pos hk2] at hB2
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hB2
        rcases hB2 with ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩ |
            ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
        · exact s11Bridge_block2a_sat w hC6 hk2 ho' hi hj
        · exact s11Bridge_block2b_sat w hC6 hk2 ho' hi hj
      · rw [if_neg hk2] at hB2
        simp at hB2
    · by_cases hk3 : 3 ≤ w.k11
      · rw [if_pos hk3] at hB3
        simp only [List.mem_map] at hB3
        obtain ⟨⟨a_val, b_val⟩, hab, rfl⟩ := hB3
        have hnd : ((List.range w.k11).map (2 + ·)).Nodup :=
          List.Nodup.map (fun _ _ h => by omega) List.nodup_range
        have hab_ne : a_val ≠ b_val := mem_orderedPairs_ne hnd hab
        obtain ⟨ha_mem, hb_mem⟩ := mem_orderedPairs hab
        simp only [List.mem_map, List.mem_range] at ha_mem hb_mem
        obtain ⟨i, hi, rfl⟩ := ha_mem
        obtain ⟨j, hj, rfl⟩ := hb_mem
        exact s11Bridge_block3_sat w hC6 hk3 ho' hi hj (by omega)
      · rw [if_neg hk3] at hB3
        simp at hB3

end

end D6
