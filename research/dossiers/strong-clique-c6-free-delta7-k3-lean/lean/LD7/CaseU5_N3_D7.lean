/-
  `LD7/CaseU5_N3_D7.lean`: Barrier 1 (`|U| = 5`, `Δ ≥ 7`) Lemma D2 Subcase 2 (`|N| = 3`,
  `d_c = 1, R = {r}`) (`PROOF_1D_D7.md` §2.2), split from `CaseU5_N43_D7` to stay `≤ 420` LOC.
-/

import LD7.CaseU5_N43_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10 LD8

private lemma N3_two_edges_contra {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U N : Finset V} {ex : V → ℕ} {c r : V} (hcU : c ∈ U) (hrU : r ∈ U) (hrc : r ≠ c)
    (hcr_adj : G.Adj c r) (hrN_not : r ∉ N) (hN3 : N.card = 3)
    (hN_eq_flt : N = U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hU_eq : U = insert c (insert r N))
    (hfz3 : ∀ z ∈ N, (G.neighborFinset z ∩ U).card + ex z = 3)
    (hec0 : ex c = 0) (her0 : ex r = 0) (hdc1 : (G.neighborFinset c ∩ U).card = 1)
    (hNN_le4 : nonEdgeCount G N N ≤ 4)
    (hNoP3U : ¬ HasU5P3U_d7 G U ex) (hNo2K2 : ¬ HasU52K2_d7 G U ex) :
    False := by
  by_cases hrN_ge2 : 2 ≤ (G.neighborFinset r ∩ N).card
  · obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset r ∩ N).card)
    have hz₁N := (Finset.mem_inter.mp hz₁).2; have hz₂N := (Finset.mem_inter.mp hz₂).2
    have hrz1 : G.Adj r z₁ := (G.mem_neighborFinset r z₁).mp (Finset.mem_inter.mp hz₁).1
    have hrz2 : G.Adj r z₂ := (G.mem_neighborFinset r z₂).mp (Finset.mem_inter.mp hz₂).1
    have hz₁r : z₁ ≠ r := (G.ne_of_adj hrz1).symm
    have hz₂r : z₂ ≠ r := (G.ne_of_adj hrz2).symm
    have hz1_mem := Finset.mem_filter.mp (hN_eq_flt ▸ hz₁N)
    have hz2_mem := Finset.mem_filter.mp (hN_eq_flt ▸ hz₂N)
    have hfz1 := hfz3 z₁ hz₁N; have hfz2 := hfz3 z₂ hz₂N
    exact hNoP3U ⟨c, hcU, z₁, hz1_mem.1, r, hrU, z₂, hz2_mem.1,
      hz1_mem.2.1.symm, hrc.symm, hz2_mem.2.1.symm, hz₁r, hz12, hz₂r.symm,
      hrz1.symm, hrz2, hz1_mem.2.2, hz2_mem.2.2, by omega, by omega⟩
  · have hrN_le1 : (G.neighborFinset r ∩ N).card ≤ 1 := by omega
    have hdr_le2 : (G.neighborFinset r ∩ U).card ≤ 2 := by
      have hsub : G.neighborFinset r ∩ U ⊆ insert c (G.neighborFinset r ∩ N) := by
        intro z hz
        have hz' := Finset.mem_inter.mp hz
        have hz_mem : z ∈ insert c (insert r N) := hU_eq ▸ hz'.2
        simp only [Finset.mem_insert] at hz_mem
        rcases hz_mem with hzc | hzr | hzN
        · rw [hzc]; exact Finset.mem_insert_self c _
        · exact absurd (hzr ▸ (G.mem_neighborFinset r z).mp hz'.1) (G.loopless.irrefl r)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz'.1, hzN⟩)
      have hcard := Finset.card_le_card hsub
      have hc_not : c ∉ G.neighborFinset r ∩ N := fun h =>
        (Finset.mem_filter.mp (hN_eq_flt ▸ (Finset.mem_inter.mp h).2)).2.1 rfl
      rw [Finset.card_insert_of_notMem hc_not] at hcard
      omega
    have hex_edge : ∃ u ∈ N, ∃ v ∈ N, u ≠ v ∧ G.Adj u v := by
      by_contra hnone
      push Not at hnone
      have h6 : 6 ≤ nonEdgeCount G N N := by
        calc 6 = ∑ _x ∈ N, 2 := by rw [Finset.sum_const_nat (fun _ _ => rfl), hN3]
          _ ≤ nonEdgeCount G N N := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hsub : N.erase x ⊆ N.filter fun y => y ≠ x ∧ ¬ G.Adj x y := fun y hy =>
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1,
                  hnone x hx y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm⟩
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hx, hN3] at hcard
              exact hcard
      omega
    obtain ⟨u, huN, v, hvN, huv, huv_adj⟩ := hex_edge
    have hur : u ≠ r := fun h => hrN_not (h ▸ huN)
    have hvr : v ≠ r := fun h => hrN_not (h ▸ hvN)
    have hfu3 := hfz3 u huN; have hfv3 := hfz3 v hvN
    have hu_mem := Finset.mem_filter.mp (hN_eq_flt ▸ huN)
    have hv_mem := Finset.mem_filter.mp (hN_eq_flt ▸ hvN)
    by_cases hrv : G.Adj r v
    · have hru_nadj : ¬ G.Adj r u := fun hru => by
        have h2 : ({u, v} : Finset V) ⊆ G.neighborFinset r ∩ N := fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h <;> rw [h]
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r u).mpr hru, huN⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r v).mpr hrv, hvN⟩
        have hcard := Finset.card_le_card h2; rw [Finset.card_pair huv] at hcard; omega
      exact hNo2K2 ⟨c, hcU, r, hrU, v, hv_mem.1, u, hu_mem.1,
        hrc.symm, hv_mem.2.1.symm, hu_mem.2.1.symm, hvr.symm, hur.symm, huv.symm,
        hcr_adj, huv_adj.symm, hv_mem.2.2, hru_nadj, by omega, by omega⟩
    · exact hNo2K2 ⟨c, hcU, r, hrU, u, hu_mem.1, v, hv_mem.1,
        hrc.symm, hu_mem.2.1.symm, hv_mem.2.1.symm, hur.symm, hvr.symm, huv,
        hcr_adj, huv_adj, hu_mem.2.2, hrv, by omega, by omega⟩

/-- **Lemma D2 Subcase 2 (`PROOF_1D_D7.md` §2.2):** `|N| = 3` (`d_c = 1, R = {r}`). -/
theorem u5_case_B_ge2_N3_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v)
    (hec : ex c ≤ 1)
    (hN3 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 3)
    (hNoP3W : ¬ HasU5P3W_d7 G U ex) (hNoP3U : ¬ HasU5P3U_d7 G U ex)
    (hNo2K2 : ¬ HasU52K2_d7 G U ex) :
    False := by
  set N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
  set R := (U.erase c) \ N
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  have hN_sub : N ⊆ U.erase c := fun y hy =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).1⟩
  have hR_card : R.card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hN_sub
    change R.card + N.card = (U.erase c).card at h
    rw [Finset.card_erase_of_mem hcU, hU, hN3] at h
    omega
  obtain ⟨r, hrR⟩ := Finset.card_eq_one.mp hR_card
  have hr_memR : r ∈ R := hrR ▸ Finset.mem_singleton_self r
  have hr_er := Finset.mem_sdiff.mp hr_memR
  have hrc : r ≠ c := (Finset.mem_erase.mp hr_er.1).1
  have hrU : r ∈ U := (Finset.mem_erase.mp hr_er.1).2
  have hcr_adj : G.Adj c r := by
    by_contra hn; exact hr_er.2 (Finset.mem_filter.mpr ⟨hrU, hrc, hn⟩)
  have hRR0 : nonEdgeCount G R R = 0 := by
    have h := nonEdgeCount_self_le G R; rw [hR_card] at h; omega
  have hR_sum : ∑ x ∈ R, ex x = ex r := by rw [hrR, Finset.sum_singleton]
  have hbound := u5_compl_nbr_sum_bound_exact G hU hmG_sum he_le hcU
  change 2 * (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + 2 * ex c +
      2 * (∑ x ∈ R, ex x) + nonEdgeCount G N N + 2 ≤ 8 * N.card + nonEdgeCount G R R at hbound
  rw [hN3, hRR0, hR_sum] at hbound
  let f : V → ℕ := fun x => (G.neighborFinset x ∩ U).card + ex x
  have hdc : (G.neighborFinset c ∩ U).card = 1 := by
    have h := degIn_add_complDegIn G hcU
    change (G.neighborFinset c ∩ U).card + N.card + 1 = U.card at h
    omega
  have hfc_eq : f c = 1 + ex c := by dsimp [f]; rw [hdc]
  obtain ⟨a, ha, b, hb, hab, hfab, hmin_rest⟩ := exists_two_min_image N f (by omega : 2 ≤ N.card)
  have her_card : ((N.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hN3]
  obtain ⟨x₃, hx₃_er⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase a).erase b).card)
  have hx₃b : x₃ ≠ b := (Finset.mem_erase.mp hx₃_er).1
  have hx₃a : x₃ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).1
  have hx₃N : x₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).2
  have hfbx₃ : f b ≤ f x₃ := hmin_rest x₃ hx₃N hx₃a hx₃b
  have hsum3 : f a + f b + f x₃ ≤ ∑ x ∈ N, f x := by
    have hsub : ({a, b, x₃} : Finset V) ⊆ N := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h3 : ∑ x ∈ ({a, b, x₃} : Finset V), f x = f a + f b + f x₃ := by
      rw [Finset.sum_insert (by simp [hab, hx₃a.symm]), Finset.sum_pair hx₃b.symm]; omega
    have hle := Finset.sum_le_sum_of_subset (f := f) hsub
    omega
  have hsum_le : 2 * (f a + f b + f x₃) + 2 * ex c + 2 * ex r + nonEdgeCount G N N ≤ 22 := by
    dsimp [f] at hsum3 ⊢; omega
  have hMaMb : 6 ≤ max (f c) (f a) + max (f c) (f b) := by
    by_contra hlt
    exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by dsimp [f] at *; omega⟩
  have hfa_ge_fc : f c ≤ f a := by
    by_contra hlt
    have haU : a ∈ U := (Finset.mem_filter.mp ha).1
    have hda_eq0 : (G.neighborFinset a ∩ N).card = 0 := by
      by_contra hne0
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a ∩ N).card)
      have hw_mem := Finset.mem_inter.mp hw
      have hwU := (Finset.mem_filter.mp hw_mem.2).1
      have hpos : 1 ≤ (G.neighborFinset a ∩ U).card := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw_mem.1, hwU⟩⟩
      by_cases hec0 : ex c = 0
      · dsimp [f] at *; omega
      · have hec1 : ex c = 1 := by omega
        have hda_le1 : (G.neighborFinset a ∩ U).card ≤ 1 := by dsimp [f] at *; omega
        have ha_dbar : 3 ≤ complDegIn G U a := by
          have h := degIn_add_complDegIn G haU; rw [hU] at h; omega
        have haB : a ∈ U.filter fun x => 2 ≤ complDegIn G U x := Finset.mem_filter.mpr ⟨haU, by omega⟩
        have hmin := hc_min a haB
        dsimp [f] at *; omega
    have hsumN := degIn_add_complDegIn G ha
    have hcd2 : 2 ≤ complDegIn G N a := by omega
    have hne4 := two_mul_complDegIn_le_nonEdgeCount G ha
    by_cases hec0 : ex c = 0
    · omega
    · have hec1 : ex c = 1 := by omega
      have hda_le1 : (G.neighborFinset a ∩ U).card ≤ 1 := by dsimp [f] at *; omega
      have ha_dbar : 3 ≤ complDegIn G U a := by
        have h := degIn_add_complDegIn G haU; rw [hU] at h; omega
      have haB : a ∈ U.filter fun x => 2 ≤ complDegIn G U x := Finset.mem_filter.mpr ⟨haU, by omega⟩
      have hmin := hc_min a haB
      dsimp [f] at *; omega
  have hfb_le4 : f b ≤ 4 := by
    by_contra hge5
    have hfa1 : f a = 1 := by omega
    have hNN0 : nonEdgeCount G N N = 0 := by omega
    have hN_adj := (nonEdgeCount_eq_zero_iff G N).mp hNN0
    have haU : a ∈ U := (Finset.mem_filter.mp ha).1
    have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
    have hx3U : x₃ ∈ U := (Finset.mem_filter.mp hx₃N).1
    have hsub : ({b, x₃} : Finset V) ⊆ G.neighborFinset a ∩ U := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr (hN_adj a ha b hb hab), hbU⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a x₃).mpr (hN_adj a ha x₃ hx₃N hx₃a.symm), hx3U⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hx₃b.symm] at h2
    dsimp [f] at hfa1; omega
  have ha_mem := Finset.mem_filter.mp ha
  have hb_mem := Finset.mem_filter.mp hb
  have hx3_mem := Finset.mem_filter.mp hx₃N
  by_cases hNN2 : nonEdgeCount G N N ≤ 2
  · have hfx3_le4 : f x₃ ≤ 4 := by
      by_cases hNN0 : nonEdgeCount G N N = 0
      · have hN_adj := (nonEdgeCount_eq_zero_iff G N).mp hNN0
        exfalso
        exact hNoP3U ⟨c, hcU, a, ha_mem.1, x₃, hx3_mem.1, b, hb_mem.1,
          ha_mem.2.1.symm, hx3_mem.2.1.symm, hb_mem.2.1.symm, hx₃a.symm, hab, hx₃b,
          hN_adj a ha x₃ hx₃N hx₃a.symm, hN_adj x₃ hx₃N b hb hx₃b,
          ha_mem.2.2, hb_mem.2.2, by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
      · have hNN_ge2 : 2 ≤ nonEdgeCount G N N := by
          obtain ⟨u, hu, v, hv, huv, hnadj⟩ : ∃ u ∈ N, ∃ v ∈ N, u ≠ v ∧ ¬ G.Adj u v := by
            by_contra hall; push Not at hall; exact hNN0 ((nonEdgeCount_eq_zero_iff G N).mpr hall)
          exact two_le_nonEdgeCount_of_nonAdj_d7 G hu hv huv hnadj
        omega
    obtain ⟨u, hu, v, hv, huv, hnadj⟩ : ∃ u ∈ N, ∃ v ∈ N, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra hall; push Not at hall
      have hN_adj := hall
      exact hNoP3U ⟨c, hcU, a, ha_mem.1, x₃, hx3_mem.1, b, hb_mem.1,
        ha_mem.2.1.symm, hx3_mem.2.1.symm, hb_mem.2.1.symm, hx₃a.symm, hab, hx₃b,
        hN_adj a ha x₃ hx₃N hx₃a.symm, hN_adj x₃ hx₃N b hb hx₃b,
        ha_mem.2.2, hb_mem.2.2, by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
    have hN_eq3 : N = {a, b, x₃} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption) ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hab, hx₃a.symm]), Finset.card_pair hx₃b.symm, hN3]
    have hfu4 : f u ≤ 4 := by
      rw [hN_eq3] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    have hfv4 : f v ≤ 4 := by
      rw [hN_eq3] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> omega
    have hw_card : ((N.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu, hN3]
    obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp hw_card
    have hw_er : w ∈ (N.erase u).erase v := hw_sing ▸ Finset.mem_singleton_self w
    have hwv : w ≠ v := (Finset.mem_erase.mp hw_er).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).1
    have hwN : w ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).2
    have hcd_u : complDegIn G N u ≤ 1 := by
      have h2 := two_mul_complDegIn_le_nonEdgeCount G hu; omega
    have hcd_v : complDegIn G N v ≤ 1 := by
      have h2 := two_mul_complDegIn_le_nonEdgeCount G hv; omega
    have huw_adj : G.Adj u w := by
      by_contra hn
      have hsub : ({v, w} : Finset V) ⊆ N.filter fun y => y ≠ u ∧ ¬ G.Adj u y := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv, huv.symm, hnadj⟩
        · exact Finset.mem_filter.mpr ⟨hwN, hwu, hn⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hwv.symm] at h2
      change 2 ≤ complDegIn G N u at h2; omega
    have hwv_adj : G.Adj w v := by
      by_contra hn
      have hsub : ({u, w} : Finset V) ⊆ N.filter fun y => y ≠ v ∧ ¬ G.Adj v y := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hu, huv, fun h => hnadj h.symm⟩
        · exact Finset.mem_filter.mpr ⟨hwN, hwv, fun h => hn h.symm⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hwu.symm] at h2
      change 2 ≤ complDegIn G N v at h2; omega
    have hu_mem := Finset.mem_filter.mp hu
    have hv_mem := Finset.mem_filter.mp hv
    have hw_mem := Finset.mem_filter.mp hwN
    exact hNoP3U ⟨c, hcU, u, hu_mem.1, w, hw_mem.1, v, hv_mem.1,
      hu_mem.2.1.symm, hw_mem.2.1.symm, hv_mem.2.1.symm, hwu.symm, huv, hwv,
      huw_adj, hwv_adj, hu_mem.2.2, hv_mem.2.2,
      by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
  · have hNN_ge3 : 3 ≤ nonEdgeCount G N N := by omega
    have htight : f a = 3 ∧ f b = 3 ∧ f x₃ = 3 ∧ ex c = 0 ∧ ex r = 0 ∧ nonEdgeCount G N N ≤ 4 := by
      omega
    have hN_eq3 : N = {a, b, x₃} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption) ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hab, hx₃a.symm]), Finset.card_pair hx₃b.symm, hN3]
    have hfz3 : ∀ z ∈ N, (G.neighborFinset z ∩ U).card + ex z = 3 := fun z hz => by
      rw [hN_eq3] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> dsimp [f] at htight <;> omega
    have hU_eq : U = insert c (insert r N) := by
      ext z
      simp only [Finset.mem_insert]
      constructor
      · intro hzU
        by_cases hzc : z = c
        · exact Or.inl hzc
        · by_cases hzN : z ∈ N
          · exact Or.inr (Or.inr hzN)
          · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzc, hzU⟩, hzN⟩
            rw [hrR, Finset.mem_singleton] at hzR
            exact Or.inr (Or.inl hzR)
      · rintro (rfl | rfl | hzN)
        · exact hcU
        · exact hrU
        · exact (Finset.mem_filter.mp hzN).1
    exact N3_two_edges_contra G hcU hrU hrc hcr_adj hr_er.2 hN3
      rfl hU_eq hfz3 htight.2.2.2.1 htight.2.2.2.2.1
      hdc htight.2.2.2.2.2 hNoP3U hNo2K2

end LD7
