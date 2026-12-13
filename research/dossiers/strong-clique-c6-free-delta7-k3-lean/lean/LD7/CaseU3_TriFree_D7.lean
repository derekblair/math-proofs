/-
  `LD7/CaseU3_TriFree_D7.lean`: Barrier 4 (`|U| = 3`, `Δ = 7`) triangle-free `H - U` refutation
  (`PROOF_1D_D7.md` §5 Lemma D13: `K₂,₃` / `K₂,₃ - e` via `case_U_eq_5_d7_of_del0`, `C₅` via `u4_three_indep_sum`).
-/

import LD7.CaseU3_TriFree_Comp_D7
import LD8.CaseU4_Tools_D8

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma c5_ind_pair_le_one {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hC6 : IsC6Free G) (hHG : H ≤ G) {C₀ : Finset V} {u a b c d e : V}
    (hUC : ∀ v ∈ C₀, u ≠ v) (haC : a ∈ C₀) (hbC : b ∈ C₀) (hcC : c ∈ C₀) (hdC : d ∈ C₀) (heC : e ∈ C₀)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hae_H : H.Adj a e) (hed_H : H.Adj e d) (hdc_H : H.Adj d c) (hcb_H : H.Adj c b) :
    (if a ∈ H.neighborFinset u ∩ C₀ then 1 else 0) +
      (if b ∈ H.neighborFinset u ∩ C₀ then 1 else 0) ≤ 1 := by
  by_contra hgt
  by_cases haN : a ∈ H.neighborFinset u ∩ C₀
  · by_cases hbN : b ∈ H.neighborFinset u ∩ C₀
    · have hGa : G.Adj u a := hHG ((H.mem_neighborFinset u a).mp (Finset.mem_inter.mp haN).1)
      have hGb : G.Adj u b := hHG ((H.mem_neighborFinset u b).mp (Finset.mem_inter.mp hbN).1)
      exact false_of_six_cycle_ld8 hC6 u a e d c b
        (hUC a haC) (hUC e heC) (hUC d hdC) (hUC c hcC) (hUC b hbC)
        hae had hac hab hde.symm hce.symm hbe.symm hcd.symm hbd.symm hbc.symm
        hGa (hHG hae_H) (hHG hed_H) (hHG hdc_H) (hHG hcb_H) hGb.symm
    · simp [haN, hbN] at hgt
  · simp [haN] at hgt
    split_ifs at hgt <;> omega

private lemma u3_c5_contra_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 3) (hdisj : Disjoint U C₀) (_hC₀ : C₀.card = 5)
    (hS_lb : 26 ≤ S.card)
    (hdel5_eq : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card = 5)
    {v₀ v₁ v₂ v₃ v₄ : V} (hC_eq : C₀ = {v₀, v₁, v₂, v₃, v₄})
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e01 : (edgeInducedGraph G S hS.1).Adj v₀ v₁) (e12 : (edgeInducedGraph G S hS.1).Adj v₁ v₂)
    (e23 : (edgeInducedGraph G S hS.1).Adj v₂ v₃) (e34 : (edgeInducedGraph G S hS.1).Adj v₃ v₄)
    (e40 : (edgeInducedGraph G S hS.1).Adj v₄ v₀) : False := by
  let H := edgeInducedGraph G S hS.1
  have hHG := edgeInducedGraph_le G S hS.1
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hU_eq⟩ := Finset.card_eq_three.mp hU
  have hu1 : u₁ ∈ U := by rw [hU_eq]; simp
  have hu2 : u₂ ∈ U := by rw [hU_eq]; simp
  have hu3 : u₃ ∈ U := by rw [hU_eq]; simp
  have hS_eq : S.card = H.edgeFinset.card := congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hsplit := card_edgeFinset_add_induce_eq H U
  have hsumU : ∑ u ∈ U, H.degree u = H.degree u₁ + H.degree u₂ + H.degree u₃ := by
    rw [hU_eq, Finset.sum_insert (by simp [hu12, hu13]), Finset.sum_pair hu23]; omega
  have h1 : H.degree u₁ ≤ 7 := (edgeInducedGraph_degree_le G S hS.1 u₁).trans (hdeg7 u₁)
  have h2 : H.degree u₂ ≤ 7 := (edgeInducedGraph_degree_le G S hS.1 u₂).trans (hdeg7 u₂)
  have h3 : H.degree u₃ ≤ 7 := (edgeInducedGraph_degree_le G S hS.1 u₃).trans (hdeg7 u₃)
  change (delGraph H U).edgeFinset.card = 5 at hdel5_eq
  have heU0 : (H.induce (U : Set V)).edgeFinset.card = 0 := by omega
  have hdeg7_H : ∀ u ∈ U, H.degree u = 7 := fun u hu => by
    have hu' : u = u₁ ∨ u = u₂ ∨ u = u₃ := by simpa [hU_eq] using hu
    rcases hu' with rfl | rfl | rfl <;> omega
  have hGH_eq : ∀ u ∈ U, G.neighborFinset u = H.neighborFinset u := fun u hu => by
    have hsub : H.neighborFinset u ⊆ G.neighborFinset u := fun w hw =>
      (G.mem_neighborFinset u w).mpr (hHG ((H.mem_neighborFinset u w).mp hw))
    have hc : (G.neighborFinset u).card ≤ (H.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree, hdeg7_H u hu]
      exact hdeg7 u
    exact (Finset.eq_of_subset_of_card_le hsub hc).symm
  have hn_U : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v := fun u hu v hv hadj => by
    rw [← G.mem_neighborFinset, hGH_eq u hu, H.mem_neighborFinset] at hadj
    have hm : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ (H.induce (U : Set V)).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet, induce_adj]; exact hadj
    rw [Finset.card_eq_zero.mp heU0] at hm; exact Finset.notMem_empty _ hm
  have hC0_le2 : ∀ u ∈ U, (H.neighborFinset u ∩ C₀).card ≤ 2 := fun u hu => by
    have hUC : ∀ v ∈ C₀, u ≠ v := fun v hv heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
    have hv0C : v₀ ∈ C₀ := by rw [hC_eq]; simp
    have hv1C : v₁ ∈ C₀ := by rw [hC_eq]; simp
    have hv2C : v₂ ∈ C₀ := by rw [hC_eq]; simp
    have hv3C : v₃ ∈ C₀ := by rw [hC_eq]; simp
    have hv4C : v₄ ∈ C₀ := by rw [hC_eq]; simp
    change H.Adj v₀ v₁ at e01; change H.Adj v₁ v₂ at e12
    change H.Adj v₂ v₃ at e23; change H.Adj v₃ v₄ at e34; change H.Adj v₄ v₀ at e40
    have p01 := c5_ind_pair_le_one hC6 hHG hUC hv0C hv1C hv2C hv3C hv4C
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e40.symm e34.symm e23.symm e12.symm
    have p12 := c5_ind_pair_le_one hC6 hHG hUC hv1C hv2C hv3C hv4C hv0C
      h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm e01.symm e40.symm e34.symm e23.symm
    have p23 := c5_ind_pair_le_one hC6 hHG hUC hv2C hv3C hv4C hv0C hv1C
      h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01 e12.symm e01.symm e40.symm e34.symm
    have p34 := c5_ind_pair_le_one hC6 hHG hUC hv3C hv4C hv0C hv1C hv2C
      h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12 e23.symm e12.symm e01.symm e40.symm
    have p40 := c5_ind_pair_le_one hC6 hHG hUC hv4C hv0C hv1C hv2C hv3C
      h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23 e34.symm e23.symm e12.symm e01.symm
    have hsum_ind : (H.neighborFinset u ∩ C₀).card =
        (if v₀ ∈ H.neighborFinset u ∩ C₀ then 1 else 0) +
        (if v₁ ∈ H.neighborFinset u ∩ C₀ then 1 else 0) +
        (if v₂ ∈ H.neighborFinset u ∩ C₀ then 1 else 0) +
        (if v₃ ∈ H.neighborFinset u ∩ C₀ then 1 else 0) +
        (if v₄ ∈ H.neighborFinset u ∩ C₀ then 1 else 0) := by
      calc (H.neighborFinset u ∩ C₀).card
          = ∑ v ∈ C₀, if v ∈ H.neighborFinset u ∩ C₀ then 1 else 0 := by
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
        _ = _ := by
            rw [hC_eq, Finset.sum_insert (by simp [h01, h02, h03, h04]),
              Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
              Finset.sum_pair h34]; omega
    dsimp only [H] at p01 p12 p23 p34 p40 hsum_ind ⊢
    omega
  let I₀ := Finset.univ \ (U ∪ C₀)
  have hdisj_UI : Disjoint U I₀ := Finset.disjoint_left.mpr fun u hu hI =>
    (Finset.mem_sdiff.mp hI).2 (Finset.mem_union_left C₀ hu)
  have hI_ge5 : ∀ u ∈ U, 5 ≤ (H.neighborFinset u ∩ I₀).card := fun u hu => by
    have hsub : H.neighborFinset u ⊆ (H.neighborFinset u ∩ C₀) ∪ (H.neighborFinset u ∩ I₀) := fun w hw => by
      by_cases hwU : w ∈ U
      · exact absurd (hHG ((H.mem_neighborFinset u w).mp hw)) (hn_U u hu w hwU)
      · by_cases hwC : w ∈ C₀
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim hwU hwC⟩⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [H.card_neighborFinset_eq_degree, hdeg7_H u hu] at hc
    have h2' := hC0_le2 u hu; omega
  have hex0 : ∀ u ∈ U, ((G.neighborFinset u \ H.neighborFinset u) ∩ I₀).card = 0 := fun u hu => by
    rw [hGH_eq u hu, Finset.sdiff_self, Finset.empty_inter, Finset.card_empty]
  have hI1 := hI_ge5 u₁ hu1; have hI2 := hI_ge5 u₂ hu2; have hI3 := hI_ge5 u₃ hu3
  dsimp only [H] at hI1 hI2 hI3
  exact u4_three_indep_sum hC6 hS hdisj_UI hu1 hu2 hu3 hu12 hu13 hu23
    (hn_U u₁ hu1 u₂ hu2) (hn_U u₂ hu2 u₃ hu3) (hn_U u₁ hu1 u₃ hu3)
    hI1 hI2 hI3
    (by
      have ex1 := hex0 u₁ hu1; have ex2 := hex0 u₂ hu2; have ex3 := hex0 u₃ hu3
      dsimp only [H] at ex1 ex2 ex3
      rw [ex1, ex2, ex3]; omega)

/-- **Lemma D13 (`PROOF_1D_D7.md` §5):** `|U| = 3`, `Δ = 7`, triangle-free `H - U` gives `|S| ≤ 25`. -/
theorem u3_trifree_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 3)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5)
    (htri : ∀ x y z : V, x ∉ U → y ∉ U → z ∉ U →
      (edgeInducedGraph G S hS.1).Adj x y → (edgeInducedGraph G S hS.1).Adj y z →
      ¬ (edgeInducedGraph G S hS.1).Adj x z) :
    S.card ≤ 25 := by
  let H := edgeInducedGraph G S hS.1
  by_contra hlt
  have hS_lb : 26 ≤ S.card := by omega
  have hS_eq : S.card = H.edgeFinset.card := congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hsplit := card_edgeFinset_le_sum_deg_add_del H U
  have hsum_deg : ∑ x ∈ U, H.degree x ≤ 21 := by
    calc ∑ x ∈ U, H.degree x ≤ ∑ _x ∈ U, 7 :=
          Finset.sum_le_sum fun x _ => (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg7 x)
      _ = U.card * 7 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 21 := by rw [hU]
  have hdel5 : 5 ≤ (delGraph H U).edgeFinset.card := by omega
  obtain ⟨C₀, hdisj, hC₀_5, hC₀_e5, hdel_eq, hall⟩ := exists_trifree_comp_five_d7 hTB hU htri hdel5
  have htri_C0 : ∀ x ∈ C₀, ∀ y ∈ C₀, ∀ z ∈ C₀, H.Adj x y → H.Adj y z → ¬ H.Adj x z := fun x hx y hy z hz =>
    htri x y z (Finset.disjoint_right.mp hdisj hx) (Finset.disjoint_right.mp hdisj hy) (Finset.disjoint_right.mp hdisj hz)
  by_cases hex3 : ∃ a ∈ C₀, 3 ≤ (H.neighborFinset a ∩ C₀).card
  · obtain ⟨a, haC, ha3⟩ := hex3
    have hlt4 : (H.neighborFinset a ∩ C₀).card ≤ 3 := by
      by_contra hgt4
      have hsub : H.neighborFinset a ∩ C₀ ⊆ C₀.erase a := fun w hw =>
        Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1)).symm, (Finset.mem_inter.mp hw).2⟩
      have heq : H.neighborFinset a ∩ C₀ = C₀.erase a :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem haC, hC₀_5]; omega)
      have hsum_er : ∑ w ∈ C₀.erase a, (H.neighborFinset w ∩ C₀).card ≤ 4 := by
        have hw1 : ∀ w ∈ C₀.erase a, (H.neighborFinset w ∩ C₀).card ≤ 1 := fun w hw => by
          have hsub_w : H.neighborFinset w ∩ C₀ ⊆ {a} := fun z hz => by
            by_contra hza
            have hz_er : z ∈ C₀.erase a := Finset.mem_erase.mpr ⟨fun h => hza (Finset.mem_singleton.mpr h), (Finset.mem_inter.mp hz).2⟩
            exact htri_C0 a haC w (Finset.mem_erase.mp hw).2 z (Finset.mem_inter.mp hz).2
              ((H.mem_neighborFinset a w).mp (Finset.mem_inter.mp (heq ▸ hw)).1)
              ((H.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1)
              ((H.mem_neighborFinset a z).mp (Finset.mem_inter.mp (heq ▸ hz_er)).1)
          exact (Finset.card_le_card hsub_w).trans (by simp)
        calc ∑ w ∈ C₀.erase a, (H.neighborFinset w ∩ C₀).card ≤ ∑ _w ∈ C₀.erase a, 1 := Finset.sum_le_sum hw1
          _ = (C₀.erase a).card * 1 := Finset.sum_const_nat (fun _ _ => rfl)
          _ = 4 := by rw [Finset.card_erase_of_mem haC, hC₀_5]
      have hsum_e := sum_degIn_eq_twice_card_induce H C₀
      have hsum_s := (Finset.add_sum_erase C₀ (fun w => (H.neighborFinset w ∩ C₀).card) haC).symm
      have hle4 := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem haC, hC₀_5])
      dsimp only [H] at hsum_e hsum_s hsum_er hle4; omega
    have hdiff1 : (C₀ \ insert a (H.neighborFinset a ∩ C₀)).card = 1 := by
      have ha_n : a ∉ H.neighborFinset a ∩ C₀ := fun h => H.loopless.irrefl a ((H.mem_neighborFinset a a).mp (Finset.mem_inter.mp h).1)
      have hsub_i : insert a (H.neighborFinset a ∩ C₀) ⊆ C₀ :=
        Finset.insert_subset_iff.mpr ⟨haC, Finset.inter_subset_right⟩
      have hs := Finset.card_sdiff_add_card_eq_card hsub_i
      rw [Finset.card_insert_of_notMem ha_n, hC₀_5] at hs
      omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hb_m : b ∈ C₀ \ insert a (H.neighborFinset a ∩ C₀) := by rw [hb_eq]; exact Finset.mem_singleton_self b
    have hbC : b ∈ C₀ := (Finset.mem_sdiff.mp hb_m).1
    have hba : b ≠ a := fun h => (Finset.mem_sdiff.mp hb_m).2 (h ▸ Finset.mem_insert_self _ _)
    let U' := insert a (insert b U)
    have hU'5 : U'.card = 5 := by
      have hbU : b ∉ U := Finset.disjoint_right.mp hdisj hbC
      have ha_n : a ∉ insert b U := fun h => (Finset.mem_insert.mp h).elim hba.symm (Finset.disjoint_right.mp hdisj haC)
      rw [Finset.card_insert_of_notMem ha_n, Finset.card_insert_of_notMem hbU, hU]
    have hdel0 : (delGraph H U').edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ x y =>
      have hadj : H.Adj x.1 y.1 := (mem_edgeFinset.mp he).2.2
      have hxU' : x.1 ∉ U' := by simpa using x.2
      have hyU' : y.1 ∉ U' := by simpa using y.2
      have hmemH : s(x.1, y.1) ∈ H.edgeFinset := mem_edgeFinset.mpr hadj
      rcases hall s(x.1, y.1) hmemH with ⟨u, huU, hue⟩ | hC_xy
      · rw [Sym2.mem_iff] at hue
        rcases hue with rfl | rfl <;> [exact hxU' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU));
          exact hyU' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU))]
      · have hxC : x.1 ∈ C₀ := hC_xy x.1 (Sym2.mem_mk_left _ _)
        have hyC : y.1 ∈ C₀ := hC_xy y.1 (Sym2.mem_mk_right _ _)
        have hxa : x.1 ≠ a := fun h => hxU' (h ▸ Finset.mem_insert_self _ _)
        have hya : y.1 ≠ a := fun h => hyU' (h ▸ Finset.mem_insert_self _ _)
        have hxb : x.1 ≠ b := fun h => hxU' (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
        have hyb : y.1 ≠ b := fun h => hyU' (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))
        have hxN : x.1 ∈ H.neighborFinset a ∩ C₀ := by
          by_contra hxN
          have hx_in : x.1 ∈ C₀ \ insert a (H.neighborFinset a ∩ C₀) := Finset.mem_sdiff.mpr ⟨hxC, fun h => (Finset.mem_insert.mp h).elim hxa hxN⟩
          rw [hb_eq, Finset.mem_singleton] at hx_in; exact hxb hx_in
        have hyN : y.1 ∈ H.neighborFinset a ∩ C₀ := by
          by_contra hyN
          have hy_in : y.1 ∈ C₀ \ insert a (H.neighborFinset a ∩ C₀) := Finset.mem_sdiff.mpr ⟨hyC, fun h => (Finset.mem_insert.mp h).elim hya hyN⟩
          rw [hb_eq, Finset.mem_singleton] at hy_in; exact hyb hy_in
        exact htri_C0 a haC x.1 hxC y.1 hyC ((H.mem_neighborFinset a x.1).mp (Finset.mem_inter.mp hxN).1)
          hadj ((H.mem_neighborFinset a y.1).mp (Finset.mem_inter.mp hyN).1)
    have hle25 := case_U_eq_5_d7_of_del0 G (by omega : 7 ≤ 7) hdeg7 hC6 hS hU'5 hdel0
    omega
  · push Not at hex3
    have hsum_e := sum_degIn_eq_twice_card_induce H C₀
    have hsum_le10 : ∑ v ∈ C₀, (H.neighborFinset v ∩ C₀).card ≤ 10 := by
      calc ∑ v ∈ C₀, (H.neighborFinset v ∩ C₀).card ≤ ∑ _v ∈ C₀, 2 :=
            Finset.sum_le_sum fun v hv => Nat.le_of_lt_succ (hex3 v hv)
        _ = C₀.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 10 := by rw [hC₀_5]
    have hreg2 : ∀ v ∈ C₀, (H.neighborFinset v ∩ C₀).card = 2 := fun v hv => by
      by_contra hne2
      have hlt2 : (H.neighborFinset v ∩ C₀).card ≤ 1 := by have := hex3 v hv; omega
      have hsum_s := (Finset.add_sum_erase C₀ (fun w => (H.neighborFinset w ∩ C₀).card) hv).symm
      have hsum_er : ∑ w ∈ C₀.erase v, (H.neighborFinset w ∩ C₀).card ≤ 8 := by
        calc ∑ w ∈ C₀.erase v, (H.neighborFinset w ∩ C₀).card ≤ ∑ _w ∈ C₀.erase v, 2 :=
              Finset.sum_le_sum fun w hw => Nat.le_of_lt_succ (hex3 w (Finset.mem_erase.mp hw).2)
          _ = (C₀.erase v).card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
          _ = 8 := by rw [Finset.card_erase_of_mem hv, hC₀_5]
      have h9 : 2 * (H.induce (C₀ : Set V)).edgeFinset.card ≤ 9 := by
        rw [← hsum_e, hsum_s]; omega
      dsimp only [H] at h9 hC₀_e5; omega
    have hC₀_eq5 : (H.induce (C₀ : Set V)).edgeFinset.card = 5 := by
      have h10 : 2 * (H.induce (C₀ : Set V)).edgeFinset.card ≤ 10 := by
        rw [← hsum_e]; exact hsum_le10
      dsimp only [H] at h10 hC₀_e5 ⊢; omega
    obtain ⟨v₀, v₁, v₂, v₃, v₄, hC_eq, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, e01, e12, e23, e34, e40⟩ :=
      c5_2reg_extract_d7 H hC₀_5 htri_C0 hreg2
    exact u3_c5_contra_d7 G hdeg7 hC6 hS hU hdisj hC₀_5 hS_lb (hdel_eq.trans hC₀_eq5)
      hC_eq h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34 e40

end LD7