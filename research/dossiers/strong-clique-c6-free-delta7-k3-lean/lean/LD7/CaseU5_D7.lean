/-
  `LD7/CaseU5_D7.lean`: Barrier 1 (`|U| = 5`, `Δ ≥ 7`) completion: Lemma D2 (`u5_algebraic_d7`),
  Theorem D3 (`case_U_eq_5_d7_of_del0`, `case_U_eq_5_d7`), `IsExtR3Free`, `isExtR3Free_induce`,
  and Corollary D4 (`extR3_forbidden_d7`) (`PROOF_1D_D7.md` §2.2–§2.3).
-/

import LD7.CaseU5_N3_D7
import LD7.CaseU5_N2_Ord3_D7
import LD8.ExtR3
import LD8.FiveVertGe7
import LD3.CaseU5_Accounting
import LD3.TutteBergeEasy

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10 LD8

/-- **Lemma D2 (`PROOF_1D_D7.md` §2.2):** Pure algebraic trichotomy `(P3W₇) ∨ (P3U₇) ∨ (2K2₇)`
    for `|U| = 5`, `|B| ≥ 2`, `Δ ≥ 7`. -/
theorem u5_algebraic_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ) {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card) :
    HasU5P3W_d7 G U ex ∨ HasU5P3U_d7 G U ex ∨ HasU52K2_d7 G U ex := by
  by_contra hnot
  have hNoP3W : ¬ HasU5P3W_d7 G U ex := fun h => hnot (Or.inl h)
  have hNoP3U : ¬ HasU5P3U_d7 G U ex := fun h => hnot (Or.inr (Or.inl h))
  have hNo2K2 : ¬ HasU52K2_d7 G U ex := fun h => hnot (Or.inr (Or.inr h))
  obtain ⟨c, hcB, hc_min⟩ := Finset.exists_min_image
    (U.filter fun x => 2 ≤ complDegIn G U x) ex (Finset.card_pos.mp (by omega))
  have hec := u5_min_ex_le_one_of_B_ge_two G hU hmG_sum he_le hB2 hc_min
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  have hge2 : 2 ≤ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card := (Finset.mem_filter.mp hcB).2
  have hle4 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card ≤ 4 := by
    have h := degIn_add_complDegIn G hcU
    rw [hU] at h
    change (G.neighborFinset c ∩ U).card + (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card + 1 = 5 at h
    omega
  rcases (by omega :
      (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 4 ∨
      (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 3 ∨
      (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 2) with hN4 | hN3 | hN2
  · exact u5_case_B_ge2_N4_d7 G hU hmG_sum he_le hcB hc_min hec hN4 hNoP3W hNoP3U hNo2K2
  · exact u5_case_B_ge2_N3_d7 G hU hmG_sum he_le hcB hc_min hec hN3 hNoP3W hNoP3U hNo2K2
  · exact u5_case_B_ge2_N2_d7 G hU ex hmG_sum he_le hcB hB2 hc_min hec hN2 hNoP3W hNoP3U hNo2K2

/-- **Theorem D3 (`PROOF_1D_D7.md` §2.3, `del = 0` entry):** Any `5`-vertex cover `U` of `H`
    yields `S.card ≤ 5 * Δ - 10` for `7 ≤ Δ`. Shared by `CaseU5_D7`, `ExtR3`, and `CaseU3_TriFree_D7`. -/
theorem case_U_eq_5_d7_of_del0 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hdel0 : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card = 0) :
    S.card ≤ 5 * Δ - 10 := by
  by_contra hlt
  have hS_lb : 5 * Δ - 9 ≤ S.card := by omega
  have hacc := LD3.step4_u5_accounting hdeg hS hU hdel0
  dsimp only at hacc
  let H := edgeInducedGraph G S hS.1
  let I := Finset.univ \ U
  let dx : V → ℕ := fun x => (G.neighborFinset x ∩ U).card
  let rxI : V → ℕ := fun x => (G.neighborFinset x \ H.neighborFinset x ∩ I).card
  let ex : V → ℕ := fun x => Δ - G.degree x + rxI x
  let eGU := (G.induce (U : Set V)).edgeFinset.card
  let eHU := (H.induce (U : Set V)).edgeFinset.card
  let mG := 10 - eGU
  let m_ex := eGU - eHU
  change eHU ≤ eGU ∧ eGU ≤ 10 ∧
      (∀ x ∈ U, (G.neighborFinset x ∩ I).card + dx x ≤ Δ) ∧
      (∀ x ∈ U, (H.neighborFinset x ∩ I).card + dx x + ex x = Δ) ∧
      S.card + 10 + m_ex + ∑ x ∈ U, ex x = 5 * Δ + mG ∧
      2 * mG = ∑ x ∈ U, complDegIn G U x at hacc
  rcases hacc with ⟨heHU, heGU, hS_ub, hN, hS_eq, hmG_sum⟩
  have hmG_pos : 1 ≤ mG := by omega
  have he_le : ∑ x ∈ U, ex x + 1 ≤ mG := by omega
  have hdisj : Disjoint U I := Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp hx).2
  have hN_trig : ∀ x ∈ U, Δ ≤ (H.neighborFinset x ∩ I).card + (dx x + ex x) := fun x hx => by
    have h := hN x hx
    omega
  have hp3u : ∀ {u a w b : V}, u ∈ U → a ∈ U → w ∈ U → b ∈ U →
      u ≠ a → u ≠ w → u ≠ b → a ≠ w → a ≠ b → w ≠ b →
      G.Adj a w → G.Adj w b → ¬ G.Adj u a → ¬ G.Adj u b →
      max (dx u + ex u) (dx a + ex a) ≤ 4 →
      max (dx u + ex u) (dx b + ex b) ≤ 5 → False := by
    intro u a w b hu ha hw hb hua huw hub haw hab hwb haw_adj hwb_adj hn_ua hn_ub hga hgb
    exact p3_plus_u_trigger hC6 hS hdisj hN_trig hu ha hw hb hua huw hub haw hab hwb
      haw_adj hwb_adj hn_ua hn_ub (by omega) (by omega)
  set B := U.filter fun x => 2 ≤ complDegIn G U x
  rcases (by omega : B.card = 0 ∨ B.card = 1 ∨ 2 ≤ B.card) with hB0 | hB1 | hB2
  · have hdbar1 : ∀ x ∈ U, complDegIn G U x ≤ 1 := fun x hx => by
      by_contra hgt
      have hpos : 1 ≤ (U.filter fun z => 2 ≤ complDegIn G U z).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩⟩
      change 1 ≤ B.card at hpos
      omega
    exact LD3.case_U5_compl_maxdeg_le_one (by omega) hC6 hS hU hN hmG_sum hmG_pos he_le hdbar1
  · obtain ⟨c, hcB1⟩ := Finset.card_eq_one.mp hB1
    have hcU : c ∈ U := (Finset.mem_filter.mp (hcB1 ▸ Finset.mem_singleton_self c)).1
    obtain ⟨u, hu, a, ha, w, hw, b, hb, hua, huw, hub, haw, hab, hwb,
        haw_adj, hwb_adj, hn_ua, hn_ub, hga, hgb⟩ :=
      u5_case_B_card_one_p3u G hU hmG_sum he_le hcU hcB1
    exact hp3u hu ha hw hb hua huw hub haw hab hwb haw_adj hwb_adj hn_ua hn_ub
      (by dsimp only [dx, ex, rxI, I, H] at *; omega)
      (by dsimp only [dx, ex, rxI, I, H] at *; omega)
  · rcases u5_algebraic_d7 G hU ex hmG_sum he_le hB2 with hP3W | hP3U | h2K2
    · rcases hP3W with ⟨c, hcB, u, hu, v, hv, huv, hfuv, hle⟩
      have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
      have hsum := degIn_add_complDegIn G hcU
      have hdc2 : (G.neighborFinset c ∩ U).card ≤ 2 := by
        have := (Finset.mem_filter.mp hcB).2; omega
      have hu_m := Finset.mem_filter.mp hu
      have hv_m := Finset.mem_filter.mp hv
      exact LD3.u5_p3weak_trigger hΔ hC6 hS hS_ub hN hu_m.1 hv_m.1 hcU
        huv hu_m.2.1 hv_m.2.1 hu_m.2.2 hv_m.2.2 hdc2 hfuv
        (by dsimp only [dx, ex, rxI, I, H] at *; omega)
    · rcases hP3U with ⟨u, hu, a, ha, w, hw, b, hb, hua, huw, hub, haw, hab, hwb,
        haw_adj, hwb_adj, hn_ua, hn_ub, hga, hgb⟩
      exact hp3u hu ha hw hb hua huw hub haw hab hwb haw_adj hwb_adj hn_ua hn_ub hga hgb
    · rcases h2K2 with ⟨a₁, ha₁, b₁, hb₁, a₂, ha₂, b₂, hb₂,
        ha1b1, ha1a2, ha1b2, hb1a2, hb1b2, ha2b2, he1, he2, hnaa, hnbb, hga, hgb⟩
      exact twoK2_trigger hC6 hS hdisj hN_trig ha₁ hb₁ ha₂ hb₂
        ha1b1 ha1a2 ha1b2 hb1a2 hb1b2 ha2b2 he1 he2 hnaa hnbb
        (by dsimp only [dx, ex, rxI, I, H] at *; omega)
        (by dsimp only [dx, ex, rxI, I, H] at *; omega)

/-- **Theorem D3 (`PROOF_1D_D7.md` §2.3):** Resolves `|U| = 5` for `7 ≤ Δ`. -/
theorem case_U_eq_5_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  have h0 : compHalfSum (edgeInducedGraph G S hS.1) U = 0 := by omega
  have hdel0 := delGraph_edges_zero_of_compHalfSum_zero (edgeInducedGraph G S hS.1) U h0
  exact case_U_eq_5_d7_of_del0 G hΔ hdeg hC6 hS hU hdel0

/-- `IsExtR3Free F`: no `5`-element subset `C₀` of `W` induces `≥ 8` edges or contains `F₁`/`F₂`. -/
def IsExtR3Free {W : Type*} (F : SimpleGraph W) : Prop :=
  ∀ C₀ : Finset W, C₀.card = 5 →
    (F.induce (C₀ : Set W)).edgeFinset.card ≤ 7 ∧ ¬ ContainsF1 F C₀ ∧ ¬ ContainsF2 F C₀

/-- Induced subgraphs inherit `IsExtR3Free`. -/
lemma isExtR3Free_induce {W : Type*} {F : SimpleGraph W}
    (hExt : IsExtR3Free F) (s : Finset W) :
    IsExtR3Free (F.induce (s : Set W)) := by
  intro C₀ hC₀
  let C₀' : Finset W := C₀.image Subtype.val
  have hC₀' : C₀'.card = 5 := by
    rw [Finset.card_image_of_injective C₀ Subtype.val_injective, hC₀]
  obtain ⟨hle7, hnF1, hnF2⟩ := hExt C₀' hC₀'
  refine ⟨?_, ?_, ?_⟩
  · let f : C₀ → C₀' :=
      fun x => ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
    have hf_inj : Function.Injective f := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : C₀' => z.1) h))
    have hcard_le :
        ((F.induce (s : Set W)).induce (C₀ : Set (s : Set W))).edgeFinset.card ≤
          (F.induce (C₀' : Set W)).edgeFinset.card := by
      refine Finset.card_le_card_of_injOn (Sym2.map f) ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : F.Adj x.1.1 y.1.1 := by
            rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
            exact he
          rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hadj
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective hf_inj heq
    exact hcard_le.trans hle7
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he,
        hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
        eab, eac, ead, eae, ebc, ecd, ede⟩
    exact hnF1 ⟨a.1, Finset.mem_image_of_mem _ ha, b.1, Finset.mem_image_of_mem _ hb,
      c.1, Finset.mem_image_of_mem _ hc, d.1, Finset.mem_image_of_mem _ hd,
      e.1, Finset.mem_image_of_mem _ he,
      fun h => hab (Subtype.ext h), fun h => hac (Subtype.ext h),
      fun h => had (Subtype.ext h), fun h => hae (Subtype.ext h),
      fun h => hbc (Subtype.ext h), fun h => hbd (Subtype.ext h),
      fun h => hbe (Subtype.ext h), fun h => hcd (Subtype.ext h),
      fun h => hce (Subtype.ext h), fun h => hde (Subtype.ext h),
      eab, eac, ead, eae, ebc, ecd, ede⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, e, he,
        hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
        eac, ead, eae, ebc, ebd, ebe, ecd⟩
    exact hnF2 ⟨a.1, Finset.mem_image_of_mem _ ha, b.1, Finset.mem_image_of_mem _ hb,
      c.1, Finset.mem_image_of_mem _ hc, d.1, Finset.mem_image_of_mem _ hd,
      e.1, Finset.mem_image_of_mem _ he,
      fun h => hab (Subtype.ext h), fun h => hac (Subtype.ext h),
      fun h => had (Subtype.ext h), fun h => hae (Subtype.ext h),
      fun h => hbc (Subtype.ext h), fun h => hbd (Subtype.ext h),
      fun h => hbe (Subtype.ext h), fun h => hcd (Subtype.ext h),
      fun h => hce (Subtype.ext h), fun h => hde (Subtype.ext h),
      eac, ead, eae, ebc, ebd, ebe, ecd⟩

/-- **Corollary D4 (`PROOF_1D_D7.md` §2.3):** Any counterexample (`5 * Δ - 9 ≤ S.card`, `7 ≤ Δ`)
    has `ExtR3`-free strong-clique graph `H = edgeInducedGraph G S hS.1`. -/
theorem extR3_forbidden_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    (hS_lb : 5 * Δ - 9 ≤ S.card) :
    IsExtR3Free (edgeInducedGraph G S hS.1) := by
  set H := edgeInducedGraph G S hS.1
  intro C₀ hC₀
  have hno_ext : ¬ ExtR3Props H C₀ := by
    intro hext
    have hdel0 : (delGraph H C₀).edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ p q =>
        have hadj_D := (delGraph H C₀).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        have hpC : p.1 ∉ C₀ := by simpa using p.2
        have hqC : q.1 ∉ C₀ := by simpa using q.2
        have hpq_H : H.Adj p.1 q.1 := (by simpa [delGraph] using hadj_D : p.1 ∉ C₀ ∧ q.1 ∉ C₀ ∧ H.Adj p.1 q.1).2.2
        have hpq_ne : p.1 ≠ q.1 := H.ne_of_adj hpq_H
        have hpq_S : s(p.1, q.1) ∈ S :=
          (edgeInducedGraph_edgeFinset G S hS.1) ▸ (H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hpq_H))
        exact extR3_vertex_cover_criterion hC6 hS hext hpC hqC hpq_ne hpq_S
    have hle := case_U_eq_5_d7_of_del0 G hΔ hdeg hC6 hS hC₀ hdel0
    omega
  have hnF1 : ¬ ContainsF1 H C₀ := fun h => hno_ext (extR3_F1_props H hC₀ h)
  have hnF2 : ¬ ContainsF2 H C₀ := fun h => hno_ext (extR3_F2_props H hC₀ h)
  refine ⟨?_, hnF1, hnF2⟩
  by_contra hgt7
  rcases classify_five_vert_ge7_edges H hC₀ (by omega) with hk4 | hk2 | hf1 | hf2
  · have := hk4.1; omega
  · have := hk2.1; omega
  · exact hnF1 hf1
  · exact hnF2 hf2

end LD7
