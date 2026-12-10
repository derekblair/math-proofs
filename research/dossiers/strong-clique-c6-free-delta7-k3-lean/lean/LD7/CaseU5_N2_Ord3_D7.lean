/-
  `LD7/CaseU5_N2_Ord3_D7.lean`: Barrier 1 (`|U| = 5`, `Δ ≥ 7`) Lemma D2 Subcase 3 (`|N| = 2`,
  Ordering (iii) `f a < f c ≤ f b`, plus unified `u5_case_B_ge2_N2_d7`) (`PROOF_1D_D7.md` §2.2).
-/

import LD7.CaseU5_N2_Ord2_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10 LD8

private lemma N2_ord3_ec1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ)
    {c a b r₁ r₂ : V} (hcU : c ∈ U) (haU : a ∈ U) (hbU : b ∈ U)
    (hr₁U : r₁ ∈ U) (hr₂U : r₂ ∈ U)
    (hN2 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 2)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v)
    (ha : a ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hb : b ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (hab : a ≠ b)
    (hr12 : r₁ ≠ r₂) (hr₁c : r₁ ≠ c) (hr₂c : r₂ ≠ c)
    (hr₁a : r₁ ≠ a) (hr₂a : r₂ ≠ a) (hr₁b : r₁ ≠ b) (hr₂b : r₂ ≠ b)
    (hcr₁ : G.Adj c r₁)
    (hec1 : ex c = 1) (hea1 : 1 ≤ ex a)
    (hfa2 : (G.neighborFinset a ∩ U).card + ex a ≤ 2)
    (hboundR : 2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r₁ + ex r₂) +
      nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
        (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤ 4 + (if G.Adj r₁ r₂ then 0 else 2))
    (hNoP3U : ¬ HasU5P3U_d7 G U ex) :
    False := by
  have hda1 : (G.neighborFinset a ∩ U).card ≤ 1 := by omega
  have ha_m := Finset.mem_filter.mp ha
  have hrr_adj : G.Adj r₁ r₂ := by
    by_contra hnrr
    rw [if_neg hnrr] at hboundR
    have hnotB1 : ex r₁ = 0 → ¬ G.Adj a r₁ → False := fun her hnar => by
      have ⟨_, hrB⟩ := u5_degIn_le_of_nonAdj_pair_d7 G hU hr₁U hr₂U haU hr12.symm hr₁a.symm
        hr₂a hnrr (fun h => hnar h.symm)
      have hmin := hc_min r₁ hrB; omega
    have hnotB2 : ex r₂ = 0 → ¬ G.Adj a r₂ → False := fun her hnar => by
      have ⟨_, hrB⟩ := u5_degIn_le_of_nonAdj_pair_d7 G hU hr₂U hr₁U haU hr12 hr₂a.symm
        hr₁a (fun h => hnrr h.symm) (fun h => hnar h.symm)
      have hmin := hc_min r₂ hrB; omega
    by_cases hfa1 : (G.neighborFinset a ∩ U).card + ex a = 1
    · have hda0 : (G.neighborFinset a ∩ U).card = 0 := by omega
      have hn_ab : ¬ G.Adj a b := fun h => by
        have hpos := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩⟩
        omega
      have hna_r1 : ¬ G.Adj a r₁ := fun h => by
        have hpos := Finset.card_pos.mpr ⟨r₁, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr h, hr₁U⟩⟩
        omega
      have hna_r2 : ¬ G.Adj a r₂ := fun h => by
        have hpos := Finset.card_pos.mpr ⟨r₂, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr h, hr₂U⟩⟩
        omega
      have hNN2 := two_le_nonEdgeCount_of_nonAdj_d7 G ha hb hab hn_ab
      by_cases her1 : ex r₁ = 0
      · exact hnotB1 her1 hna_r1
      · exact hnotB2 (by omega) hna_r2
    · have hfa_eq2 : (G.neighborFinset a ∩ U).card + ex a = 2 := by omega
      by_cases her1 : ex r₁ = 0
      · by_cases har1 : G.Adj a r₁
        · have hda_pos : 1 ≤ (G.neighborFinset a ∩ U).card := Finset.card_pos.mpr
            ⟨r₁, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr har1, hr₁U⟩⟩
          have hda_eq1 : (G.neighborFinset a ∩ U).card = 1 := by omega
          have hn_ab : ¬ G.Adj a b := fun h => by
            have h2 := Finset.card_le_card (show ({r₁, b} : Finset V) ⊆ G.neighborFinset a ∩ U by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h' | h' <;> rw [h']
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr har1, hr₁U⟩
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩)
            rw [Finset.card_pair hr₁b] at h2; omega
          have hNN2 := two_le_nonEdgeCount_of_nonAdj_d7 G ha hb hab hn_ab
          have hna_r2 : ¬ G.Adj a r₂ := fun h => by
            have h2 := Finset.card_le_card (show ({r₁, r₂} : Finset V) ⊆ G.neighborFinset a ∩ U by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h' | h' <;> rw [h']
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr har1, hr₁U⟩
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr h, hr₂U⟩)
            rw [Finset.card_pair hr12] at h2; omega
          exact hnotB2 (by omega) hna_r2
        · exact hnotB1 her1 har1
      · have her2 : ex r₂ = 0 := by omega
        have hNN_lt2 : nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
            (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) < 2 := by omega
        have hab_adj : G.Adj a b := by
          by_contra hn; have h2 := two_le_nonEdgeCount_of_nonAdj_d7 G ha hb hab hn; omega
        have hna_r2 : ¬ G.Adj a r₂ := fun h => by
          have h2 := Finset.card_le_card (show ({b, r₂} : Finset V) ⊆ G.neighborFinset a ∩ U by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with h' | h' <;> rw [h']
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab_adj, hbU⟩
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr h, hr₂U⟩)
          rw [Finset.card_pair hr₂b.symm] at h2; omega
        exact hnotB2 her2 hna_r2
  rw [if_pos hrr_adj] at hboundR
  have hna_r1 : ¬ G.Adj a r₁ := fun h => by
    have hda_pos : 1 ≤ (G.neighborFinset a ∩ U).card := Finset.card_pos.mpr
      ⟨r₁, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr h, hr₁U⟩⟩
    have hfa2_eq : (G.neighborFinset a ∩ U).card + ex a = 2 := by omega
    have hNN0 : nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
        (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = 0 := by omega
    have hab_adj := (nonEdgeCount_eq_zero_iff G _).mp hNN0 a ha b hb hab
    have h2 := Finset.card_le_card (show ({r₁, b} : Finset V) ⊆ G.neighborFinset a ∩ U by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h' | h' <;> rw [h']
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr h, hr₁U⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab_adj, hbU⟩)
    rw [Finset.card_pair hr₁b] at h2; omega
  have hna_r2 : ¬ G.Adj a r₂ := fun h => by
    have hda_pos : 1 ≤ (G.neighborFinset a ∩ U).card := Finset.card_pos.mpr
      ⟨r₂, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr h, hr₂U⟩⟩
    have hfa2_eq : (G.neighborFinset a ∩ U).card + ex a = 2 := by omega
    have hNN0 : nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
        (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = 0 := by omega
    have hab_adj := (nonEdgeCount_eq_zero_iff G _).mp hNN0 a ha b hb hab
    have h2 := Finset.card_le_card (show ({r₂, b} : Finset V) ⊆ G.neighborFinset a ∩ U by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h' | h' <;> rw [h']
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr h, hr₂U⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab_adj, hbU⟩)
    rw [Finset.card_pair hr₂b] at h2; omega
  have hex_r0 : ex r₁ = 0 ∧ ex r₂ = 0 := by
    by_cases hda0 : (G.neighborFinset a ∩ U).card = 0
    · have hn_ab : ¬ G.Adj a b := fun h => by
        have hpos := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩⟩
        omega
      have hNN2 := two_le_nonEdgeCount_of_nonAdj_d7 G ha hb hab hn_ab
      omega
    · have hfa2_eq : (G.neighborFinset a ∩ U).card + ex a = 2 := by omega
      omega
  have hdr2 := u5_degIn_le3_of_nonAdj_d7 G hU hr₂U haU hr₂a.symm (fun h => hna_r2 h.symm)
  have hdc2 : (G.neighborFinset c ∩ U).card = 2 := by
    have h := degIn_add_complDegIn G hcU
    change (G.neighborFinset c ∩ U).card + (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card + 1 = U.card at h
    omega
  exact hNoP3U ⟨a, haU, c, hcU, r₁, hr₁U, r₂, hr₂U,
    ha_m.2.1, hr₁a.symm, hr₂a.symm, hr₁c.symm, hr₂c.symm, hr12,
    hcr₁, hrr_adj, fun h => ha_m.2.2 h.symm, hna_r2, by omega, by omega⟩

private lemma N2_ord3_ec0 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ)
    {c a b r₁ r₂ : V} (hcU : c ∈ U) (haU : a ∈ U) (hbU : b ∈ U)
    (hr₁U : r₁ ∈ U) (hr₂U : r₂ ∈ U)
    (ha : a ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hb : b ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (hab : a ≠ b)
    (hr12 : r₁ ≠ r₂) (hr₁c : r₁ ≠ c) (hr₂c : r₂ ≠ c)
    (hr₁a : r₁ ≠ a) (hr₂a : r₂ ≠ a) (hr₁b : r₁ ≠ b) (hr₂b : r₂ ≠ b)
    (hcr₁ : G.Adj c r₁) (hcr₂ : G.Adj c r₂)
    (hec0 : ex c = 0) (hdc2 : (G.neighborFinset c ∩ U).card = 2)
    (hfa1 : (G.neighborFinset a ∩ U).card + ex a ≤ 1)
    (hboundR : 2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r₁ + ex r₂) +
      nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
        (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤ 4 + (if G.Adj r₁ r₂ then 0 else 2))
    (hNoP3W : ¬ HasU5P3W_d7 G U ex) (hNoP3U : ¬ HasU5P3U_d7 G U ex) :
    False := by
  have ha_m := Finset.mem_filter.mp ha
  have hex_sum : ex r₁ + ex r₂ ≤ 1 + (if G.Adj r₁ r₂ then 0 else 1) := by
    by_cases hfa0 : (G.neighborFinset a ∩ U).card + ex a = 0
    · have hda0 : (G.neighborFinset a ∩ U).card = 0 := by omega
      have hn_ab : ¬ G.Adj a b := fun h => by
        have hpos := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩⟩
        omega
      have hNN2 := two_le_nonEdgeCount_of_nonAdj_d7 G ha hb hab hn_ab
      split_ifs at hboundR ⊢ <;> omega
    · split_ifs at hboundR ⊢ <;> omega
  by_cases hboth_nadj : ¬ G.Adj a r₁ ∧ ¬ G.Adj a r₂
  · have hp3u_r : ∀ r r' : V, r ∈ U → r' ∈ U → r ≠ c → r' ≠ c → r ≠ r' → r ≠ a → r' ≠ a →
        G.Adj c r → G.Adj c r' → ¬ G.Adj a r → ¬ G.Adj a r' →
        ex r + ex r' ≤ 1 + (if G.Adj r r' then 0 else 1) → ex r ≤ ex r' → False := by
      intro r r' hrU hr'U hrc hr'c hrr' hra hr'a hcr hcr' hnar hnar' hsum herle
      have hfr : (G.neighborFinset r ∩ U).card + ex r ≤ 4 := by
        by_cases hadj : G.Adj r r'
        · rw [if_pos hadj] at hsum
          have hdr3 := u5_degIn_le3_of_nonAdj_d7 G hU hrU haU hra.symm (fun h => hnar h.symm)
          omega
        · rw [if_neg hadj] at hsum
          have hdr2 := (u5_degIn_le_of_nonAdj_pair_d7 G hU hrU hr'U haU hrr'.symm hra.symm hr'a
            hadj (fun h => hnar h.symm)).1
          omega
      have hfr' : (G.neighborFinset r' ∩ U).card + ex r' ≤ 5 := by
        by_cases hadj : G.Adj r r'
        · rw [if_pos hadj] at hsum
          have hdr'3 := u5_degIn_le3_of_nonAdj_d7 G hU hr'U haU hr'a.symm (fun h => hnar' h.symm)
          omega
        · rw [if_neg hadj] at hsum
          have hdr'2 := (u5_degIn_le_of_nonAdj_pair_d7 G hU hr'U hrU haU hrr' hr'a.symm hra
            (fun h => hadj h.symm) (fun h => hnar' h.symm)).1
          omega
      exact hNoP3U ⟨a, haU, r, hrU, c, hcU, r', hr'U,
        hra.symm, ha_m.2.1, hr'a.symm, hrc, hrr', hr'c.symm,
        hcr.symm, hcr', hnar, hnar', by omega, by omega⟩
    by_cases hle : ex r₁ ≤ ex r₂
    · exact hp3u_r r₁ r₂ hr₁U hr₂U hr₁c hr₂c hr12 hr₁a hr₂a hcr₁ hcr₂
        hboth_nadj.1 hboth_nadj.2 hex_sum hle
    · have hsum_sw : ex r₂ + ex r₁ ≤ 1 + (if G.Adj r₂ r₁ then 0 else 1) := by
        by_cases hadj : G.Adj r₁ r₂
        · rw [if_pos hadj] at hex_sum; rw [if_pos hadj.symm]; omega
        · rw [if_neg hadj] at hex_sum; rw [if_neg (fun h => hadj h.symm)]; omega
      exact hp3u_r r₂ r₁ hr₂U hr₁U hr₂c hr₁c hr12.symm hr₂a hr₁a hcr₂ hcr₁
        hboth_nadj.2 hboth_nadj.1 hsum_sw (by omega)
  · have hkill_hit : ∀ r r' : V, r ∈ U → r' ∈ U → r ≠ c → r' ≠ c → r ≠ r' →
        r ≠ a → r' ≠ a → r ≠ b → G.Adj a r →
        (2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r + ex r') +
          nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
            (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤ 4 + (if G.Adj r r' then 0 else 2)) →
        False := by
      intro r r' hrU hr'U hrc hr'c hrr' hra hr'a hrb har hbd_sw
      have hda_pos : 1 ≤ (G.neighborFinset a ∩ U).card := Finset.card_pos.mpr
        ⟨r, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r).mpr har, hrU⟩⟩
      have hda1 : (G.neighborFinset a ∩ U).card = 1 := by omega
      have hea0 : ex a = 0 := by omega
      have hna_b : ¬ G.Adj a b := fun h => by
        have h2 := Finset.card_le_card (show ({r, b} : Finset V) ⊆ G.neighborFinset a ∩ U by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h' | h' <;> rw [h']
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r).mpr har, hrU⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩)
        rw [Finset.card_pair hrb] at h2; omega
      have hna_r' : ¬ G.Adj a r' := fun h => by
        have h2 := Finset.card_le_card (show ({r, r'} : Finset V) ⊆ G.neighborFinset a ∩ U by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h' | h' <;> rw [h']
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r).mpr har, hrU⟩
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r').mpr h, hr'U⟩)
        rw [Finset.card_pair hrr'] at h2; omega
      have hNN2 := two_le_nonEdgeCount_of_nonAdj_d7 G ha hb hab hna_b
      have hfr'3 : (G.neighborFinset r' ∩ U).card + ex r' ≤ 3 := by
        by_cases hadj : G.Adj r r'
        · rw [if_pos hadj] at hbd_sw
          have hdr'3 := u5_degIn_le3_of_nonAdj_d7 G hU hr'U haU hr'a.symm (fun h => hna_r' h.symm)
          omega
        · rw [if_neg hadj] at hbd_sw
          have hdr'2 := (u5_degIn_le_of_nonAdj_pair_d7 G hU hr'U hrU haU hrr' hr'a.symm hra
            (fun h => hadj h.symm) (fun h => hna_r' h.symm)).1
          omega
      have ⟨_, haB⟩ := u5_degIn_le_of_nonAdj_pair_d7 G hU haU hcU hr'U ha_m.2.1.symm hr'a
        hr'c.symm (fun h => ha_m.2.2 h.symm) hna_r'
      have hcN : c ∈ U.filter fun y => y ≠ a ∧ ¬ G.Adj a y :=
        Finset.mem_filter.mpr ⟨hcU, ha_m.2.1.symm, fun h => ha_m.2.2 h.symm⟩
      have hr'N : r' ∈ U.filter fun y => y ≠ a ∧ ¬ G.Adj a y :=
        Finset.mem_filter.mpr ⟨hr'U, hr'a, hna_r'⟩
      exact hNoP3W (hasU5P3W_d7_of_pair G haB hcN hr'N hr'c.symm (by omega))
    have hor : G.Adj a r₁ ∨ G.Adj a r₂ := by tauto
    rcases hor with har1 | har2
    · exact hkill_hit r₁ r₂ hr₁U hr₂U hr₁c hr₂c hr12 hr₁a hr₂a hr₁b har1 hboundR
    · have hbd_sw : 2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r₂ + ex r₁) +
          nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
            (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤ 4 + (if G.Adj r₂ r₁ then 0 else 2) := by
        have hRR' : (if G.Adj r₁ r₂ then 0 else 2) = if G.Adj r₂ r₁ then 0 else 2 := by
          simp only [adj_comm]
        rw [← hRR']; omega
      exact hkill_hit r₂ r₁ hr₂U hr₁U hr₂c hr₁c hr12.symm hr₂a hr₁a hr₂b har2 hbd_sw

/-- **Lemma D2 Subcase 3 (`|N| = 2`, all orderings):** combines Ordering (i), Ordering (ii),
    and Ordering (iii) (`e_c = 1` and `e_c = 0`) (`PROOF_1D_D7.md` §2.2). -/
theorem u5_case_B_ge2_N2_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ) {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v)
    (hec : ex c ≤ 1)
    (hN2 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 2)
    (hNoP3W : ¬ HasU5P3W_d7 G U ex) (hNoP3U : ¬ HasU5P3U_d7 G U ex)
    (hNo2K2 : ¬ HasU52K2_d7 G U ex) :
    False := by
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  obtain ⟨a, b, r₁, r₂, ha, hb, hab, hN_eq, hfab, hr₁R, hr₂R, hr12, hR_eq⟩ :=
    u5_N2_extract_AB_d7 G hU ex hcU hN2
  have hdc : (G.neighborFinset c ∩ U).card = 2 := by
    have h := degIn_add_complDegIn G hcU
    change (G.neighborFinset c ∩ U).card + (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card + 1 = U.card at h
    omega
  by_cases hfb_lt : (G.neighborFinset b ∩ U).card + ex b < (G.neighborFinset c ∩ U).card + ex c
  · exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by omega⟩
  · by_cases hfc_fa : (G.neighborFinset c ∩ U).card + ex c ≤ (G.neighborFinset a ∩ U).card + ex a
    · exact u5_case_B_ge2_N2_ord2_d7 G hU ex hmG_sum he_le hcB hB2 hc_min hec hN2
        ha hb hab hN_eq hfab hr₁R hr₂R hr12 hR_eq hfc_fa hNoP3W hNoP3U hNo2K2
    · have haU : a ∈ U := (Finset.mem_filter.mp ha).1
      have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
      have hr₁_er := Finset.mem_sdiff.mp hr₁R
      have hr₂_er := Finset.mem_sdiff.mp hr₂R
      have hr₁U : r₁ ∈ U := Finset.mem_of_mem_erase hr₁_er.1
      have hr₂U : r₂ ∈ U := Finset.mem_of_mem_erase hr₂_er.1
      have hr₁c : r₁ ≠ c := (Finset.mem_erase.mp hr₁_er.1).1
      have hr₂c : r₂ ≠ c := (Finset.mem_erase.mp hr₂_er.1).1
      have hcr₁ : G.Adj c r₁ := by by_contra hn; exact hr₁_er.2 (Finset.mem_filter.mpr ⟨hr₁U, hr₁c, hn⟩)
      have hcr₂ : G.Adj c r₂ := by by_contra hn; exact hr₂_er.2 (Finset.mem_filter.mpr ⟨hr₂U, hr₂c, hn⟩)
      have hr₁a : r₁ ≠ a := fun h => hr₁_er.2 (h ▸ ha)
      have hr₁b : r₁ ≠ b := fun h => hr₁_er.2 (h ▸ hb)
      have hr₂a : r₂ ≠ a := fun h => hr₂_er.2 (h ▸ ha)
      have hr₂b : r₂ ≠ b := fun h => hr₂_er.2 (h ▸ hb)
      have hbound := u5_compl_nbr_sum_bound_exact G hU hmG_sum he_le hcU
      dsimp only at hbound
      have hN_sum :
          ∑ x ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y), ((G.neighborFinset x ∩ U).card + ex x) =
            ((G.neighborFinset a ∩ U).card + ex a) + ((G.neighborFinset b ∩ U).card + ex b) := by
        rw [hN_eq, Finset.sum_pair hab]
      have hR_sum :
          ∑ x ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y), ex x = ex r₁ + ex r₂ := by
        rw [hR_eq, Finset.sum_pair hr12]
      have hRR := nonEdgeCount_pair G hr12 hR_eq
      rw [hN_sum, hR_sum, hN2, hRR] at hbound
      have hMaMb :
          7 ≤ max (2 + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
              max (2 + ex c) ((G.neighborFinset b ∩ U).card + ex b) := by
        by_contra hlt
        exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by omega⟩
      have hfa_lt : (G.neighborFinset a ∩ U).card + ex a ≤ 1 + ex c := by omega
      have ha_dbar : 2 ≤ complDegIn G U a := by
        have h := degIn_add_complDegIn G haU; rw [hU] at h; omega
      have haB : a ∈ U.filter fun x => 2 ≤ complDegIn G U x := Finset.mem_filter.mpr ⟨haU, ha_dbar⟩
      have hea_ge : ex c ≤ ex a := hc_min a haB
      rcases (by omega : ex c = 1 ∨ ex c = 0) with hec1 | hec0
      · have hboundR : 2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r₁ + ex r₂) +
            nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
              (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤ 4 + (if G.Adj r₁ r₂ then 0 else 2) := by
          omega
        exact N2_ord3_ec1 G hU ex hcU haU hbU hr₁U hr₂U hN2 hc_min ha hb hab hr12 hr₁c hr₂c
          hr₁a hr₂a hr₁b hr₂b hcr₁ hec1 (by omega) (by omega) hboundR hNoP3U
      · have hboundR : 2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r₁ + ex r₂) +
            nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
              (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤ 4 + (if G.Adj r₁ r₂ then 0 else 2) := by
          omega
        exact N2_ord3_ec0 G hU ex hcU haU hbU hr₁U hr₂U ha hb hab hr12 hr₁c hr₂c
          hr₁a hr₂a hr₁b hr₂b hcr₁ hcr₂ hec0 hdc (by omega) hboundR hNoP3W hNoP3U

end LD7
