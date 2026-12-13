/-
  `LD8/CaseU5_D8.lean`: Barrier 4 (`P8-D`) `|U| = 5` completion (`PROOF_1C_D8.md` §5,
  Lemma C17 (`ord3`, `|B| ≥ 2`) & Theorem C18).
-/

import LD8.CaseU5_N2
import LD8.CaseU_Le2_D8

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

/-- **Lemma C17 Case 2 Subcase 2.3 (`e_c = 1`):** when `|N| = 2` and `ex c = 1`, `hc_min`
    gives an immediate contradiction via `r₁ ∈ B` and `ex r₁ = 0`. -/
theorem u5_case_B_ge2_N2_ord3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ) {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v)
    (hec1 : ex c = 1)
    (hN2 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 2)
    (hNoP3W : ¬ HasU5P3W G U ex) :
    False := by
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  obtain ⟨a, b, r₁, r₂, ha, hb, hab, hN_eq, hfab, hr₁R, hr₂R, hr12, hR_eq⟩ :=
    u5_N2_extract_AB G hU ex hcU hN2
  have hbound := u5_compl_nbr_sum_bound_exact G hU hmG_sum he_le hcU
  dsimp only at hbound
  have hN_sum :
      ∑ x ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y), ((G.neighborFinset x ∩ U).card + ex x) =
        ((G.neighborFinset a ∩ U).card + ex a) + ((G.neighborFinset b ∩ U).card + ex b) := by
    rw [hN_eq, Finset.sum_pair hab]
  have hR_sum :
      ∑ x ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y), ex x = ex r₁ + ex r₂ := by
    rw [hR_eq, Finset.sum_pair hr12]
  have hRR :
      nonEdgeCount G ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y))
        ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)) =
        if G.Adj r₁ r₂ then 0 else 2 :=
    nonEdgeCount_pair G hr12 hR_eq
  rw [hN_sum, hR_sum, hN2, hec1, hRR] at hbound
  have hdc : (G.neighborFinset c ∩ U).card = 2 := by
    have h := degIn_add_complDegIn G hcU
    change (G.neighborFinset c ∩ U).card + (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card + 1 = U.card at h
    omega
  have hMaMb :
      8 ≤ max 3 ((G.neighborFinset a ∩ U).card + ex a) +
          max 3 ((G.neighborFinset b ∩ U).card + ex b) := by
    by_contra hlt
    exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by omega⟩
  have hRR_le2 : (if G.Adj r₁ r₂ then 0 else 2) ≤ 2 := by split_ifs <;> omega
  have hfa_le2 : (G.neighborFinset a ∩ U).card + ex a ≤ 2 := by omega
  have haU : a ∈ U := (Finset.mem_filter.mp ha).1
  have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
  have hda_sum := degIn_add_complDegIn G haU
  have haB : a ∈ U.filter fun x => 2 ≤ complDegIn G U x := Finset.mem_filter.mpr ⟨haU, by omega⟩
  have hea_ge1 : 1 ≤ ex a := by have h := hc_min a haB; omega
  have har1_disj : a ≠ r₁ := fun h => (Finset.mem_sdiff.mp hr₁R).2 (h ▸ ha)
  have har2_disj : a ≠ r₂ := fun h => (Finset.mem_sdiff.mp hr₂R).2 (h ▸ ha)
  have hbr1 : b ≠ r₁ := fun h => (Finset.mem_sdiff.mp hr₁R).2 (h ▸ hb)
  have hr₁U : r₁ ∈ U := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hr₁R).1
  have hr₂U : r₂ ∈ U := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hr₂R).1
  have hn_ar1 : ¬ G.Adj a r₁ := by
    by_contra hadj
    have hda_pos : 1 ≤ (G.neighborFinset a ∩ U).card := Finset.card_pos.mpr
      ⟨r₁, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr hadj, hr₁U⟩⟩
    have hfa2 : (G.neighborFinset a ∩ U).card + ex a = 2 := by omega
    have hNN0 :
        nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
          (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = 0 := by
      by_contra hne0
      obtain ⟨x, hx, y, hy, hxy, hn⟩ :
          ∃ x ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y,
          ∃ y ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra hall; push Not at hall
        exact hne0 ((nonEdgeCount_eq_zero_iff G _).mpr hall)
      have h2 := two_le_nonEdgeCount_of_nonAdj G hx hy hxy hn
      omega
    have hab_adj : G.Adj a b := (nonEdgeCount_eq_zero_iff G _).mp hNN0 a ha b hb hab
    have hsub : ({b, r₁} : Finset V) ⊆ G.neighborFinset a ∩ U := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab_adj, hbU⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr hadj, hr₁U⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hbr1] at h2; omega
  have hn_r1r2 : ¬ G.Adj r₁ r₂ := by
    by_contra hadj
    rw [if_pos hadj] at hbound
    have hda0 : (G.neighborFinset a ∩ U).card = 0 := by omega
    have hab_nadj : ¬ G.Adj a b := fun h => by
      have hpos := Finset.card_pos.mpr
        ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩⟩
      omega
    have h2 := two_le_nonEdgeCount_of_nonAdj G ha hb hab hab_nadj
    omega
  rw [if_neg hn_r1r2] at hbound
  have hex_r1_0 : ex r₁ = 0 := by
    by_cases hfa1 : (G.neighborFinset a ∩ U).card + ex a = 1
    · have hda0 : (G.neighborFinset a ∩ U).card = 0 := by omega
      have hab_nadj : ¬ G.Adj a b := fun h => by
        have hpos := Finset.card_pos.mpr
          ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩⟩
        omega
      have h2 := two_le_nonEdgeCount_of_nonAdj G ha hb hab hab_nadj
      omega
    · omega
  have hr₁B := (u5_degIn_le_of_nonAdj_pair G hU hr₁U haU hr₂U har1_disj hr12.symm har2_disj
    (fun h => hn_ar1 h.symm) hn_r1r2).2
  have hmin := hc_min r₁ hr₁B
  omega

/-- **Lemma C17 Case 2 (`|B| ≥ 2`):** combines `|N| = 4`, `|N| = 3`, and `|N| = 2` (`e_c = 0, 1`). -/
theorem u5_case_B_card_ge_two_d8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ) {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    (hNoP3W : ¬ HasU5P3W G U ex) (hNoP3U : ¬ HasU5P3U G U ex) :
    False := by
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
  · exact u5_case_B_ge2_N4 G hU hmG_sum he_le hcB hec hN4 hNoP3W hNoP3U
  · exact u5_case_B_ge2_N3 G hU hmG_sum he_le hcB hc_min hec hN3 hNoP3W hNoP3U
  · rcases (by omega : ex c = 0 ∨ ex c = 1) with hec0 | hec1
    · exact u5_case_B_ge2_N2_ord2 G hU hmG_sum he_le hcB hB2 hec0 hN2 hNoP3W hNoP3U
    · exact u5_case_B_ge2_N2_ord3 G hU ex hmG_sum he_le hcB hc_min hec1 hN2 hNoP3W

/-- `|U| = 5` with `del = 0` (`E(H - U) = ∅`): shared entry point for both `CaseU5_D8`
    and `CaseU3_D8` (via `F₁`/`F₂` vertex covers). -/
theorem case_U_eq_5_d8_of_del0 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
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
      max (dx u + ex u) (dx a + ex a) ≤ 5 →
      max (dx u + ex u) (dx b + ex b) ≤ 6 → False := by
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
  · have hNoP3W : ¬ HasU5P3W G U ex := by
      rintro ⟨c, hcB, u, hu, v, hv, huv, hfuv, hle⟩
      have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
      have hsum := degIn_add_complDegIn G hcU
      have hdc2 : (G.neighborFinset c ∩ U).card ≤ 2 := by
        have := (Finset.mem_filter.mp hcB).2; omega
      have hu_m := Finset.mem_filter.mp hu
      have hv_m := Finset.mem_filter.mp hv
      exact LD3.u5_p3weak_trigger (by omega) hC6 hS hS_ub hN hu_m.1 hv_m.1 hcU
        huv hu_m.2.1 hv_m.2.1 hu_m.2.2 hv_m.2.2 hdc2 hfuv
        (by dsimp only [dx, ex, rxI, I, H] at *; omega)
    have hNoP3U : ¬ HasU5P3U G U ex := by
      rintro ⟨u, hu, a, ha, w, hw, b, hb, hua, huw, hub, haw, hab, hwb,
        haw_adj, hwb_adj, hn_ua, hn_ub, hga, hgb⟩
      exact hp3u hu ha hw hb hua huw hub haw hab hwb haw_adj hwb_adj hn_ua hn_ub hga hgb
    exact u5_case_B_card_ge_two_d8 G hU ex hmG_sum he_le hB2 hNoP3W hNoP3U

/-- **Theorem C18 (`PROOF_1C_D8.md` §5):** Resolves `|U| = 5` for `8 ≤ Δ`. -/
theorem case_U_eq_5_d8 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  have hdel_le := delGraph_edges_le_h8 hS hC6 U (d := 0) (by omega) (by omega)
  have h0 : h8 0 = 0 := rfl
  have hdel0 : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card = 0 := by omega
  exact case_U_eq_5_d8_of_del0 G hΔ hdeg hC6 hS hU hdel0

end LD8
