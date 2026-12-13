/-
  `LD7/CaseU0_D7.lean`: Barrier 2 (`|U| ∈ {0, 1}`, `Δ = 7`) `t = 5` (`n ≤ 11`, `|E(F)| ≤ 25`),
  `delGraph_edges_le_h7`, and `case_U_le_1_d7` (`PROOF_1D_D7.md` §3.3).
-/

import LD7.CaseU0_Helpers_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

/-- **Lemma D8 (`t = 5`, `PROOF_1D_D7.md` §3.3):** Any `{C₆, ExtR3}`-free graph `F` on `n ≤ 11`
    vertices with `Δ(F) ≤ 7` has `|E(F)| ≤ 25 = h₇(5)`. -/
theorem c6free_extR3_le11_edges_le_25 {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F)
    (hdeg7 : ∀ w : W, F.degree w ≤ 7) (hcard : Fintype.card W ≤ 11) :
    F.edgeFinset.card ≤ 25 := by
  by_cases hne : (Finset.univ : Finset W).Nonempty
  swap
  · have h0 : Fintype.card W = 0 := by
      rw [← Finset.card_univ, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    have hk2 := F.card_edgeFinset_le_card_choose_two
    rw [h0] at hk2; have hc : Nat.choose 0 2 = 0 := by decide
    omega
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun w => F.degree w) hne
  have hdeg_le : ∀ w : W, F.degree w ≤ F.degree v := fun w => hv_max w (Finset.mem_univ w)
  have hdv7 : F.degree v ≤ 7 := hdeg7 v
  have hhand : 2 * F.edgeFinset.card ≤ Fintype.card W * F.degree v := by
    calc 2 * F.edgeFinset.card = ∑ w : W, F.degree w := (SimpleGraph.sum_degrees_eq_twice_card_edges F).symm
      _ ≤ ∑ _w : W, F.degree v := Finset.sum_le_sum fun w _ => hdeg_le w
      _ = Fintype.card W * F.degree v := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
  set N := F.neighborFinset v
  set R := (Finset.univ.erase v) \ N
  have hdisj_NR : Disjoint N R := disjoint_sdiff_self_right
  have hN_card : N.card = F.degree v := F.card_neighborFinset_eq_degree v
  have hNR_card : N.card + R.card + 1 = Fintype.card W := by
    have hN_sub : N ⊆ Finset.univ.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨(F.ne_of_adj ((F.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ _⟩
    have h1 := Finset.card_sdiff_add_card_eq_card hN_sub
    have h2 := Finset.card_erase_of_mem (Finset.mem_univ v)
    rw [Finset.card_univ] at h2
    have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
    change R.card + N.card = (Finset.univ.erase v).card at h1
    omega
  have hdecomp := card_edgeFinset_decomp_at_vertex F v
  change F.edgeFinset.card = F.degree v + (F.induce (N : Set W)).edgeFinset.card +
    (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + (F.induce (R : Set W)).edgeFinset.card at hdecomp
  have hRR : (F.induce (R : Set W)).edgeFinset.card ≤ R.card.choose 2 := by
    have h := (F.induce (R : Set W)).card_edgeFinset_le_card_choose_two
    have hcoe : Fintype.card (R : Set W) = R.card := Fintype.card_coe R
    rwa [hcoe] at h
  have hNR_b := c6free_bipartite_NR_bound F hC6 v
  change (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 2 * R.card ∨
    (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + 4 ≤ N.card + 2 * R.card ∨
    (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + 1 ≤ N.card + R.card at hNR_b
  have hR_disj : ∀ r ∈ R, r ∉ insert v N := fun r hr h => by
    have hr' := Finset.mem_sdiff.mp hr
    rcases Finset.mem_insert.mp h with rfl | hN
    · exact Finset.notMem_erase r Finset.univ hr'.1
    · exact hr'.2 hN
  rcases (by omega : F.degree v ≤ 4 ∨ F.degree v = 5 ∨ F.degree v = 6 ∨ F.degree v = 7) with
    hd4 | hd5 | hd6 | hd7
  · have : Fintype.card W * F.degree v ≤ 11 * 4 := Nat.mul_le_mul hcard hd4
    omega
  · by_cases hR4 : R.card ≤ 4
    · have : Fintype.card W * F.degree v ≤ 10 * 5 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hR5 : R.card = 5 := by omega
      have hNN4 : (F.induce (N : Set W)).edgeFinset.card ≤ 4 := by
        have h := extR3_nbhd_edges_le_of_not_dvd3 hC6 hExt v (by change N.card % 3 ≠ 0; omega)
        change (F.induce (N : Set W)).edgeFinset.card + 1 ≤ N.card at h; omega
      have hRR7 : (F.induce (R : Set W)).edgeFinset.card ≤ 7 := (hExt R hR5).1
      have hNR11 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 11 := by omega
      by_cases hRR5 : (F.induce (R : Set W)).edgeFinset.card ≤ 5
      · omega
      · by_cases hRR6 : (F.induce (R : Set W)).edgeFinset.card = 6
        · have h10 := d5_R5_6edges_nr_le_10 F hC6 v (fun w => by have := hdeg_le w; omega)
            (by change N.card = 5; omega) hR5 (fun r hr => by change r ∉ insert v N; exact hR_disj r hr) hRR6
          change ∑ r ∈ R, (F.neighborFinset r ∩ N).card ≤ 10 at h10
          omega
        · have hRR_eq7 : (F.induce (R : Set W)).edgeFinset.card = 7 := by omega
          have h8 := d5_R5_7edges_nr_le_8 F hC6 hExt v (fun w => by have := hdeg_le w; omega)
            hR5 (fun r hr => by change r ∉ insert v N; exact hR_disj r hr) hRR_eq7
          change ∑ r ∈ R, (F.neighborFinset r ∩ N).card ≤ 8 at h8
          omega
  · by_cases hR3 : R.card ≤ 3
    · have hNN6 : (F.induce (N : Set W)).edgeFinset.card ≤ 6 := by
        rcases extR3_nbhd_edges_le_six hC6 hExt v (by change N.card = 6; omega) with h | ⟨h, _⟩
        · change (F.induce (N : Set W)).edgeFinset.card ≤ 5 at h; omega
        · change (F.induce (N : Set W)).edgeFinset.card = 6 at h; omega
      have hch3 : R.card.choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 hR3
      have hc32 : Nat.choose 3 2 = 3 := by decide
      have hNR8 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 8 := by omega
      omega
    · have hR4 : R.card = 4 := by omega
      have hch4 : R.card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 (by omega)
      have hc42 : Nat.choose 4 2 = 6 := by decide
      have hNR10 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 10 := by omega
      have h6_nbhd := extR3_nbhd_edges_le_six hC6 hExt v (by change N.card = 6; omega)
      change (F.induce (N : Set W)).edgeFinset.card ≤ 5 ∨
        ((F.induce (N : Set W)).edgeFinset.card = 6 ∧
          ∃ T₁ T₂ : Finset W, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = N ∧
            T₁.card = 3 ∧ T₂.card = 3 ∧
            (∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → F.Adj x y) ∧
            (∀ x ∈ T₂, ∀ y ∈ T₂, x ≠ y → F.Adj x y)) at h6_nbhd
      rcases h6_nbhd with hNN5 | ⟨hNN6, T₁, T₂, _, hU, hT1, hT2, hK1, hK2⟩
      · by_cases hRR4 : (F.induce (R : Set W)).edgeFinset.card ≤ 4
        · omega
        · obtain ⟨hPQ, hd2⟩ := four_vert_ge5_p3clique F hR4 (by omega)
          have hM4 : ∀ u ∈ R, (F.neighborFinset u ∩ N).card ≤ 4 := fun u hu => by
            have hsp := deg_split_NR_le F hdisj_NR u
            have hd := hdeg_le u; have := hd2 u hu; omega
          have hNR4 := c6free_p3_clique_nr_bound hC6 v hR_disj hPQ hM4
          change ∑ r ∈ R, (F.neighborFinset r ∩ N).card ≤ max R.card 4 at hNR4
          have hmax : max R.card 4 = 4 := by omega
          omega
      · have hT1_sub : T₁ ⊆ N := hU ▸ Finset.subset_union_left
        have hT2_sub : T₂ ⊆ N := hU ▸ Finset.subset_union_right
        have hM2 : ∀ u ∈ R, (F.neighborFinset u ∩ N).card ≤ 2 := fun u hu => by
          have h1 := extR3_k3_cap hExt v u (hR_disj u hu) hT1_sub hT1 hK1
          have h2 := extR3_k3_cap hExt v u (hR_disj u hu) hT2_sub hT2 hK2
          have hsub : F.neighborFinset u ∩ N ⊆
              (F.neighborFinset u ∩ T₁) ∪ (F.neighborFinset u ∩ T₂) := by
            intro z hz
            have hz' := Finset.mem_inter.mp hz
            rcases Finset.mem_union.mp (hU.symm ▸ hz'.2) with h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz'.1, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz'.1, h⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
        by_cases hRR5 : (F.induce (R : Set W)).edgeFinset.card ≤ 5
        · have hNR8 : (∑ u ∈ R, (F.neighborFinset u ∩ N).card) ≤ 8 := by
            calc ∑ u ∈ R, (F.neighborFinset u ∩ N).card ≤ ∑ _u ∈ R, 2 := Finset.sum_le_sum hM2
              _ = 2 * R.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
              _ = 8 := by omega
          omega
        · obtain ⟨hPQ, _⟩ := four_vert_ge5_p3clique F hR4 (by omega)
          have hNR4 := c6free_p3_clique_nr_bound hC6 v hR_disj hPQ hM2
          change ∑ r ∈ R, (F.neighborFinset r ∩ N).card ≤ max R.card 2 at hNR4
          have hmax : max R.card 2 = 4 := by omega
          omega
  · have hNN6 : (F.induce (N : Set W)).edgeFinset.card ≤ 6 := by
      have h := extR3_nbhd_edges_le_of_not_dvd3 hC6 hExt v (by change N.card % 3 ≠ 0; omega)
      change (F.induce (N : Set W)).edgeFinset.card + 1 ≤ N.card at h; omega
    have hch3 : R.card.choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
    have hc32 : Nat.choose 3 2 = 3 := by decide
    omega

/-- **Lemma D8 (`t ≤ 5`, `PROOF_1D_D7.md` §3.3):** `{C₆, ExtR3}`-free edge bound `h₇`. -/
theorem c6free_extR3_card_edges_le_h7 {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (hExt : IsExtR3Free F) (hdeg7 : ∀ w : W, F.degree w ≤ 7)
    {t : ℕ} (ht : t ≤ 5) (hcard : Fintype.card W ≤ 2 * t + 1) :
    F.edgeFinset.card ≤ h7 t := by
  by_cases ht4 : t ≤ 4
  · exact c6free_extR3_card_edges_le_h7_le4 F hC6 hExt hdeg7 ht4 hcard
  · have ht5 : t = 5 := by omega
    subst ht5; simp only [h7]
    exact c6free_extR3_le11_edges_le_25 F hC6 hExt hdeg7 hcard

private lemma sum_h7_le_h7_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (t : α → ℕ) (hs : ∑ x ∈ s, t x ≤ 5) :
    ∑ x ∈ s, h7 (t x) ≤ h7 (∑ x ∈ s, t x) := by
  induction s using Finset.induction with
  | empty => simp [h7]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ih' := ih (by omega)
    exact (Nat.add_le_add_left ih' _).trans (h7_superadditive hs)

private lemma le_of_subsingleton_edgeFinset {W : Type*} {F : SimpleGraph W}
    {h1 h2 : Fintype F.edgeSet} {k : ℕ}
    (hle : @Finset.card (Sym2 W) (@SimpleGraph.edgeFinset W F h2) ≤ k) :
    @Finset.card (Sym2 W) (@SimpleGraph.edgeFinset W F h1) ≤ k := by
  obtain rfl : h1 = h2 := Subsingleton.elim h1 h2
  exact hle

private lemma degree_le_of_subsingleton {W : Type*} {F : SimpleGraph W} {w : W}
    {h1 h2 : Fintype (F.neighborSet w)} {k : ℕ}
    (hle : @SimpleGraph.degree W F w h2 ≤ k) :
    @SimpleGraph.degree W F w h1 ≤ k := by
  obtain rfl : h1 = h2 := Subsingleton.elim h1 h2
  exact hle

/-- **Lemma D9(a) (`PROOF_1D_D7.md` §3.3):** Component edge bound `|E(H - U)| ≤ h₇(d)`. -/
theorem delGraph_edges_le_h7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    (hExt : IsExtR3Free (edgeInducedGraph G S hS.1))
    (U : Finset V) {d : ℕ} (hd5 : d ≤ 5)
    (hsum : compHalfSum (edgeInducedGraph G S hS.1) U ≤ d) :
    (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card ≤ h7 d := by
  set H := edgeInducedGraph G S hS.1
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  rw [card_edgeFinset_delGraph_eq_sum_components H U]
  refine (Finset.sum_le_sum fun c _ => ?_).trans
    ((sum_h7_le_h7_sum Finset.univ (fun c : (delGraph H U).ConnectedComponent => c.supp.ncard / 2)
      (by change compHalfSum H U ≤ 5; omega)).trans (h7_mono hsum))
  have hc_le : c.supp.ncard / 2 ≤ 5 := by
    have hs := Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2)) (Finset.mem_univ c)
    change c.supp.ncard / 2 ≤ compHalfSum H U at hs; omega
  have hc_c6 : IsC6Free ((delGraph H U).induce c.supp) := by
    let f : ((delGraph H U).induce c.supp) →g G :=
      { toFun := fun x => x.1.1, map_rel' := fun hadj => hH_le hadj.2.2 }
    rintro ⟨u, p, hp, hlen⟩
    exact hC6 ⟨f u, p.map f, hp.map (fun x y h => Subtype.ext (Subtype.ext h)), by simpa using hlen⟩
  have hc_ext : IsExtR3Free ((delGraph H U).induce c.supp) := fun C₀ hC₀ => by
    let C₀' : Finset V := C₀.image (fun x => x.1.1)
    have hinj : Function.Injective (fun x : c.supp => x.1.1) := fun x y h => Subtype.ext (Subtype.ext h)
    obtain ⟨hle7, hnF1, hnF2⟩ := hExt C₀' (by rw [Finset.card_image_of_injective C₀ hinj, hC₀])
    refine ⟨?_, ?_, ?_⟩
    · let f : C₀ → C₀' := fun x => ⟨x.1.1.1, Finset.mem_image_of_mem _ x.2⟩
      have hf_inj : Function.Injective f := fun x y h =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : C₀' => z.1) h)))
      have hcard_le : ((delGraph H U).induce c.supp |>.induce (C₀ : Set c.supp)).edgeFinset.card ≤
          (H.induce (C₀' : Set V)).edgeFinset.card := by
        refine Finset.card_le_card_of_injOn (Sym2.map f) ?_
          (fun _ _ _ _ heq => Sym2.map.injective hf_inj heq)
        intro e he
        induction e using Sym2.ind with | _ x y =>
          have hadj : H.Adj x.1.1.1 y.1.1.1 := by
            rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he; exact he.2.2
          rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hadj
      exact le_of_subsingleton_edgeFinset (hcard_le.trans hle7)
    · rintro ⟨a, ha, b, hb, c₁, hc₁, d₁, hd₁, e, he,
          hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
          eab, eac, ead, eae, ebc, ecd, ede⟩
      exact hnF1 ⟨a.1.1, Finset.mem_image_of_mem _ ha, b.1.1, Finset.mem_image_of_mem _ hb,
        c₁.1.1, Finset.mem_image_of_mem _ hc₁, d₁.1.1, Finset.mem_image_of_mem _ hd₁,
        e.1.1, Finset.mem_image_of_mem _ he,
        fun h => hab (hinj h), fun h => hac (hinj h), fun h => had (hinj h), fun h => hae (hinj h),
        fun h => hbc (hinj h), fun h => hbd (hinj h), fun h => hbe (hinj h), fun h => hcd (hinj h),
        fun h => hce (hinj h), fun h => hde (hinj h),
        eab.2.2, eac.2.2, ead.2.2, eae.2.2, ebc.2.2, ecd.2.2, ede.2.2⟩
    · rintro ⟨a, ha, b, hb, c₁, hc₁, d₁, hd₁, e, he,
          hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
          eac, ead, eae, ebc, ebd, ebe, ecd⟩
      exact hnF2 ⟨a.1.1, Finset.mem_image_of_mem _ ha, b.1.1, Finset.mem_image_of_mem _ hb,
        c₁.1.1, Finset.mem_image_of_mem _ hc₁, d₁.1.1, Finset.mem_image_of_mem _ hd₁,
        e.1.1, Finset.mem_image_of_mem _ he,
        fun h => hab (hinj h), fun h => hac (hinj h), fun h => had (hinj h), fun h => hae (hinj h),
        fun h => hbc (hinj h), fun h => hbd (hinj h), fun h => hbe (hinj h), fun h => hcd (hinj h),
        fun h => hce (hinj h), fun h => hde (hinj h),
        eac.2.2, ead.2.2, eae.2.2, ebc.2.2, ebd.2.2, ebe.2.2, ecd.2.2⟩
  have hc_deg7 : ∀ w : c.supp, ((delGraph H U).induce c.supp).degree w ≤ 7 := fun w => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hinj : Function.Injective (fun x : c.supp => x.1.1) := fun x y h => Subtype.ext (Subtype.ext h)
    have hsub : (((delGraph H U).induce c.supp).neighborFinset w).image (fun x => x.1.1) ⊆
        G.neighborFinset w.1.1 := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (G.mem_neighborFinset _ _).mpr (hH_le ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).2.2)
    calc (((delGraph H U).induce c.supp).neighborFinset w).card
        = ((((delGraph H U).induce c.supp).neighborFinset w).image (fun x => x.1.1)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (G.neighborFinset w.1.1).card := Finset.card_le_card hsub
      _ = G.degree w.1.1 := G.card_neighborFinset_eq_degree _
      _ ≤ 7 := hdeg7 w.1.1
  have hcard_eq : Fintype.card c.supp = c.supp.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hbound := c6free_extR3_card_edges_le_h7 ((delGraph H U).induce c.supp) hc_c6 hc_ext
    (fun w => degree_le_of_subsingleton (hc_deg7 w)) hc_le (by omega)
  exact le_of_subsingleton_edgeFinset hbound

/-- **Theorem D9 (`|U| ∈ {0, 1}`, `PROOF_1D_D7.md` §3.3):** Full refutation of `|U| ≤ 1` for `7 ≤ Δ`. -/
theorem case_U_le_1_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card ≤ 1)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  by_cases hΔ8 : 8 ≤ Δ
  · exact case_U_le_2_d8 hΔ8 hdeg hC6 hS (by omega) hTB
  · have hΔ7 : Δ = 7 := by omega
    subst hΔ7
    by_cases hlt26 : S.card < 26
    · omega
    · set H := edgeInducedGraph G S hS.1
      have hExt : IsExtR3Free H := extR3_forbidden_d7 G (by omega) hdeg hC6 hS (by omega)
      have hS_eq : S.card = H.edgeFinset.card :=
        congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
      have hsplit := card_edgeFinset_le_sum_deg_add_del H U
      have hsum_deg : ∑ x ∈ U, H.degree x ≤ U.card * 7 := by
        calc ∑ x ∈ U, H.degree x ≤ ∑ _x ∈ U, 7 :=
              Finset.sum_le_sum fun x _ => (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg x)
          _ = U.card * 7 := Finset.sum_const_nat (fun _ _ => rfl)
      have hdel := delGraph_edges_le_h7 hdeg hC6 hS hExt U (d := 5 - U.card) (by omega)
        (by change compHalfSum H U ≤ 5 - U.card; omega)
      change (delGraph H U).edgeFinset.card ≤ h7 (5 - U.card) at hdel
      rcases (by omega : U.card = 0 ∨ U.card = 1) with h0 | h1
      · rw [h0] at hsum_deg hdel
        have hh : h7 (5 - 0) = 25 := rfl
        simp only [zero_mul] at hsum_deg; omega
      · rw [h1] at hsum_deg hdel
        have hh : h7 (5 - 1) = 18 := rfl
        omega

end LD7
