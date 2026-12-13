/-
  `LD8/CaseU5_N2.lean`: Barrier 4 (`P8-D`) `|B| ≥ 2` Subcase 2.3 (`|N| = 2`, `e_c = 0`)
  and N2 helpers (`PROOF_1C_D8.md` §5.2, upfront `MAJOR-1` split).
-/

import LD8.CaseU5_N43

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

lemma u5_degIn_le_of_nonAdj_pair {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {x y z : V} (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U)
    (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z) (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) :
    (G.neighborFinset x ∩ U).card ≤ 2 ∧ x ∈ U.filter fun w => 2 ≤ complDegIn G U w := by
  have hsub : ({y, z} : Finset V) ⊆ U.filter fun w => w ≠ x ∧ ¬ G.Adj x w := fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h <;> rw [h]
    · exact Finset.mem_filter.mpr ⟨hyU, hyx, hxy⟩
    · exact Finset.mem_filter.mpr ⟨hzU, hzx, hxz⟩
  have h2 : 2 ≤ complDegIn G U x := by
    have h := Finset.card_le_card hsub; rw [Finset.card_pair hyz] at h; exact h
  have hsum := degIn_add_complDegIn G hxU
  exact ⟨by omega, Finset.mem_filter.mpr ⟨hxU, h2⟩⟩

lemma u5_degIn_le1_of_nonAdj_triple {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {x y z w : V}
    (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U) (hwU : w ∈ U)
    (hyx : y ≠ x) (hzx : z ≠ x) (hwx : w ≠ x) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hxw : ¬ G.Adj x w) :
    (G.neighborFinset x ∩ U).card ≤ 1 := by
  have hsub : ({y, z, w} : Finset V) ⊆ U.filter fun u => u ≠ x ∧ ¬ G.Adj x u := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h | h <;> rw [h]
    · exact Finset.mem_filter.mpr ⟨hyU, hyx, hxy⟩
    · exact Finset.mem_filter.mpr ⟨hzU, hzx, hxz⟩
    · exact Finset.mem_filter.mpr ⟨hwU, hwx, hxw⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hyz, hyw]), Finset.card_pair hzw] at h3
  change 3 ≤ complDegIn G U x at h3
  have hsum := degIn_add_complDegIn G hxU
  omega

lemma u5_degIn_le3_of_nonAdj {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {x y : V}
    (hxU : x ∈ U) (hyU : y ∈ U) (hyx : y ≠ x) (hxy : ¬ G.Adj x y) :
    (G.neighborFinset x ∩ U).card ≤ 3 := by
  have h1 : 1 ≤ complDegIn G U x := Finset.card_pos.mpr
    ⟨y, Finset.mem_filter.mpr ⟨hyU, hyx, hxy⟩⟩
  have hsum := degIn_add_complDegIn G hxU
  omega

lemma hasU5P3W_of_pair {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} {ex : V → ℕ} {c u v : V}
    (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hu : u ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hv : v ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (huv : u ≠ v)
    (hle : max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset u ∩ U).card + ex u) +
           max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset v ∩ U).card + ex v) ≤
           (G.neighborFinset c ∩ U).card + 5) :
    HasU5P3W G U ex := by
  by_cases h :
      (G.neighborFinset u ∩ U).card + ex u ≤ (G.neighborFinset v ∩ U).card + ex v
  · exact ⟨c, hcB, u, hu, v, hv, huv, h, hle⟩
  · exact ⟨c, hcB, v, hv, u, hu, huv.symm, by omega, by omega⟩

lemma u5_N2_extract_AB {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ) {c : V} (hcU : c ∈ U)
    (hN2 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 2) :
    ∃ a b r₁ r₂ : V,
      a ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y) ∧
      b ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y) ∧
      a ≠ b ∧
      (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = {a, b} ∧
      (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b ∧
      r₁ ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ∧
      r₂ ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ∧
      r₁ ≠ r₂ ∧
      ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)) = {r₁, r₂} := by
  have hN_sub : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ⊆ U.erase c := fun y hy =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).1⟩
  have hR_card : ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)).card = 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hN_sub
    rw [Finset.card_erase_of_mem hcU, hU, hN2] at h
    omega
  obtain ⟨p, q, hpq, hN_eq⟩ := Finset.card_eq_two.mp hN2
  obtain ⟨r₁, r₂, hr12, hR_eq⟩ := Finset.card_eq_two.mp hR_card
  have hpN : p ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y := by
    rw [hN_eq]; exact Finset.mem_insert_self p {q}
  have hqN : q ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y := by
    rw [hN_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hr1R : r₁ ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) := by
    rw [hR_eq]; exact Finset.mem_insert_self r₁ {r₂}
  have hr2R : r₂ ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) := by
    rw [hR_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
  by_cases hle : (G.neighborFinset p ∩ U).card + ex p ≤ (G.neighborFinset q ∩ U).card + ex q
  · exact ⟨p, q, r₁, r₂, hpN, hqN, hpq, hN_eq, hle, hr1R, hr2R, hr12, hR_eq⟩
  · refine ⟨q, p, r₁, r₂, hqN, hpN, hpq.symm, ?_, by omega, hr1R, hr2R, hr12, hR_eq⟩
    rw [hN_eq, Finset.pair_comm]

private lemma u5_N2_ord2_ge2_R_in_B {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ)
    {c a b r r' : V} (hcU : c ∈ U) (ha : a ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hb : b ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (hab : a ≠ b)
    (hrU : r ∈ U) (hr'U : r' ∈ U) (hrr' : r ≠ r')
    (hra : r ≠ a) (hrb : r ≠ b) (hr'a : r' ≠ a) (hr'b : r' ≠ b)
    (hcr : G.Adj c r) (hcr' : G.Adj c r') (hnrr' : ¬ G.Adj r r') (hab_adj : G.Adj a b)
    (hfa_ge2 : 2 ≤ (G.neighborFinset a ∩ U).card + ex a)
    (hsum8 : (G.neighborFinset a ∩ U).card + ex a + ((G.neighborFinset b ∩ U).card + ex b) = 8)
    (hfab : (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b)
    (her0 : ex r = 0) (her'0 : ex r' = 0)
    (hrB : r ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hNoP3W : ¬ HasU5P3W G U ex) (hNoP3U : ¬ HasU5P3U G U ex) :
    False := by
  have haU : a ∈ U := (Finset.mem_filter.mp ha).1
  have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
  have hac : a ≠ c := (Finset.mem_filter.mp ha).2.1
  have hbc : b ≠ c := (Finset.mem_filter.mp hb).2.1
  have hdr_le2 : (G.neighborFinset r ∩ U).card ≤ 2 := by
    have hsum := degIn_add_complDegIn G hrU
    have hdbar := (Finset.mem_filter.mp hrB).2
    omega
  have hdr'_le3 := u5_degIn_le3_of_nonAdj G hU hr'U hrU hrr' fun h => hnrr' h.symm
  have hfa4 : (G.neighborFinset a ∩ U).card + ex a ≤ 4 := by omega
  have hfb6 : (G.neighborFinset b ∩ U).card + ex b ≤ 6 := by omega
  have hr'N : r' ∈ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y :=
    Finset.mem_filter.mpr ⟨hr'U, hrr'.symm, hnrr'⟩
  by_cases har : G.Adj r a
  · have hsub_r : ({c, a} : Finset V) ⊆ G.neighborFinset r ∩ U := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G r c).mpr hcr.symm, hcU⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G r a).mpr har, haU⟩
    have hdr_eq2 : (G.neighborFinset r ∩ U).card = 2 := by
      have h := Finset.card_le_card hsub_r; rw [Finset.card_pair hac.symm] at h; omega
    have hnbr : ¬ G.Adj r b := fun h => by
      have hsub3 : ({c, a, b} : Finset V) ⊆ G.neighborFinset r ∩ U := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h' | h' | h' <;> rw [h']
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G r c).mpr hcr.symm, hcU⟩
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G r a).mpr har, haU⟩
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G r b).mpr h, hbU⟩
      have h3 := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hac.symm, hbc.symm]), Finset.card_pair hab] at h3
      omega
    have hbN : b ∈ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y :=
      Finset.mem_filter.mpr ⟨hbU, hrb.symm, hnbr⟩
    by_cases har' : G.Adj r' a
    · exact hNoP3U ⟨r, hrU, r', hr'U, a, haU, b, hbU,
        hrr', hra, hrb, hr'a, hr'b, hab, har', hab_adj, hnrr', hnbr, by omega, by omega⟩
    · have h5_fb : 5 ≤ (G.neighborFinset b ∩ U).card + ex b := by
        by_contra hlt
        exact hNoP3W (hasU5P3W_of_pair G hrB hr'N hbN hr'b (by omega))
      have hfa3 : (G.neighborFinset a ∩ U).card + ex a ≤ 3 := by omega
      have ⟨hdr'_le2, hr'B⟩ := u5_degIn_le_of_nonAdj_pair G hU hr'U hrU haU hrr' hr'a.symm hra
        (fun h => hnrr' h.symm) har'
      have hdr'_ge1 : 1 ≤ (G.neighborFinset r' ∩ U).card := Finset.card_pos.mpr
        ⟨c, Finset.mem_inter.mpr ⟨(mem_neighborFinset G r' c).mpr hcr'.symm, hcU⟩⟩
      have hrN : r ∈ U.filter fun y => y ≠ r' ∧ ¬ G.Adj r' y :=
        Finset.mem_filter.mpr ⟨hrU, hrr', fun h => hnrr' h.symm⟩
      have haN : a ∈ U.filter fun y => y ≠ r' ∧ ¬ G.Adj r' y :=
        Finset.mem_filter.mpr ⟨haU, hr'a.symm, har'⟩
      exact hNoP3W (hasU5P3W_of_pair G hr'B hrN haN hra (by omega))
  · have haN : a ∈ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y :=
      Finset.mem_filter.mpr ⟨haU, hra.symm, har⟩
    by_cases hbr : G.Adj r b
    · have hsub_r : ({c, b} : Finset V) ⊆ G.neighborFinset r ∩ U := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h <;> rw [h]
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G r c).mpr hcr.symm, hcU⟩
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G r b).mpr hbr, hbU⟩
      have hdr_eq2 : (G.neighborFinset r ∩ U).card = 2 := by
        have h := Finset.card_le_card hsub_r; rw [Finset.card_pair hbc.symm] at h; omega
      exact hNoP3W (hasU5P3W_of_pair G hrB hr'N haN hr'a (by omega))
    · have hdr_le1 := u5_degIn_le1_of_nonAdj_triple G hU hrU hr'U haU hbU
        hrr'.symm hra.symm hrb.symm hr'a hr'b hab hnrr' har hbr
      have hdr_ge1 : 1 ≤ (G.neighborFinset r ∩ U).card := Finset.card_pos.mpr
        ⟨c, Finset.mem_inter.mpr ⟨(mem_neighborFinset G r c).mpr hcr.symm, hcU⟩⟩
      by_cases har' : G.Adj r' a
      · exact hNoP3U ⟨r, hrU, r', hr'U, a, haU, b, hbU,
          hrr', hra, hrb, hr'a, hr'b, hab, har', hab_adj, hnrr', hbr, by omega, by omega⟩
      · by_cases hbr' : G.Adj r' b
        · exact hNoP3U ⟨r, hrU, r', hr'U, b, hbU, a, haU,
            hrr', hrb, hra, hr'b, hr'a, hab.symm, hbr', hab_adj.symm, hnrr', har, by omega, by omega⟩
        · have hdr'_le1 := u5_degIn_le1_of_nonAdj_triple G hU hr'U hrU haU hbU
            hrr' hr'a.symm hr'b.symm hra hrb hab (fun h => hnrr' h.symm) har' hbr'
          exact hNoP3W (hasU5P3W_of_pair G hrB hr'N haN hr'a (by omega))

private lemma u5_N2_ord2_fa_le1_R {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ)
    {c a b r r' : V} (ha : a ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hb : b ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (hab : a ≠ b)
    (hrU : r ∈ U) (hr'U : r' ∈ U) (hrr' : r ≠ r')
    (hra : r ≠ a) (hrb : r ≠ b) (hr'a : r' ≠ a) (har : G.Adj a r)
    (hfa_le1 : (G.neighborFinset a ∩ U).card + ex a ≤ 1)
    (hboundR : 2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r + ex r') +
               nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤
               2 + (if G.Adj r r' then 0 else 2))
    (hNoP3W : ¬ HasU5P3W G U ex) :
    False := by
  have haU : a ∈ U := (Finset.mem_filter.mp ha).1
  have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
  have hda_pos : 1 ≤ (G.neighborFinset a ∩ U).card := Finset.card_pos.mpr
    ⟨r, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r).mpr har, hrU⟩⟩
  have hda1 : (G.neighborFinset a ∩ U).card = 1 := by omega
  have hea0 : ex a = 0 := by omega
  have har'_nadj : ¬ G.Adj a r' := fun h => by
    have hsub : ({r, r'} : Finset V) ⊆ G.neighborFinset a ∩ U := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h' | h' <;> rw [h']
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r).mpr har, hrU⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r').mpr h, hr'U⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hrr'] at h2; omega
  have hab_nadj : ¬ G.Adj a b := fun h => by
    have hsub : ({r, b} : Finset V) ⊆ G.neighborFinset a ∩ U := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h' | h' <;> rw [h']
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r).mpr har, hrU⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hrb] at h2; omega
  have hN2_ne := two_le_nonEdgeCount_of_nonAdj G ha hb hab hab_nadj
  have hrr'_nadj : ¬ G.Adj r r' := by by_contra hadj; rw [if_pos hadj] at hboundR; omega
  rw [if_neg hrr'_nadj] at hboundR
  have ⟨hdr'_le2, hr'B⟩ := u5_degIn_le_of_nonAdj_pair G hU hr'U hrU haU hrr' hr'a.symm hra
    (fun h => hrr'_nadj h.symm) (fun h => har'_nadj h.symm)
  have hdr_le3 := u5_degIn_le3_of_nonAdj G hU hrU hr'U hrr'.symm hrr'_nadj
  have haN : a ∈ U.filter fun y => y ≠ r' ∧ ¬ G.Adj r' y :=
    Finset.mem_filter.mpr ⟨haU, hr'a.symm, fun h => har'_nadj h.symm⟩
  have hrN : r ∈ U.filter fun y => y ≠ r' ∧ ¬ G.Adj r' y :=
    Finset.mem_filter.mpr ⟨hrU, hrr', fun h => hrr'_nadj h.symm⟩
  exact hNoP3W (hasU5P3W_of_pair G hr'B haN hrN hra.symm (by omega))

private lemma u5_N2_ord2_adj_of_notB {V : Type*} (G : SimpleGraph V)
    {U : Finset V} {a b r r' : V} (haU : a ∈ U) (hbU : b ∈ U) (hrU : r ∈ U) (hr'U : r' ∈ U)
    (hrr' : r ≠ r') (hra : r ≠ a) (hrb : r ≠ b) (hr'a : r' ≠ a) (hr'b : r' ≠ b)
    (hnrr : ¬ G.Adj r r') (hr_notB : r ∉ U.filter fun x => 2 ≤ complDegIn G U x) :
    G.Adj r a ∧ G.Adj r b := by
  have hc2 : ∀ z ∈ U, z ≠ r → r' ≠ z → G.Adj r z := fun z hzU hzr hr'z => by
    by_contra hn
    have hsub : ({r', z} : Finset V) ⊆ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h <;> rw [h]
      · exact Finset.mem_filter.mpr ⟨hr'U, hrr'.symm, hnrr⟩
      · exact Finset.mem_filter.mpr ⟨hzU, hzr, hn⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hr'z] at h2
    exact hr_notB (Finset.mem_filter.mpr ⟨hrU, h2⟩)
  exact ⟨hc2 a haU hra.symm hr'a, hc2 b hbU hrb.symm hr'b⟩

private lemma u5_N2_ord2_fr_le3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ) {c a b r r' : V}
    (ha : a ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hb : b ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (hab : a ≠ b)
    (hrU : r ∈ U) (hr'U : r' ∈ U) (hrr' : r ≠ r') (hra : r ≠ a) (hr'a : r' ≠ a)
    (har : ¬ G.Adj a r)
    (hboundR : 2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r + ex r') +
               nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤
               2 + (if G.Adj r r' then 0 else 2)) :
    (G.neighborFinset r ∩ U).card + ex r ≤ 3 := by
  have haU : a ∈ U := (Finset.mem_filter.mp ha).1
  have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
  have hdr_le3 := u5_degIn_le3_of_nonAdj G hU hrU haU hra.symm (fun h => har h.symm)
  have hne2_or :
      1 ≤ (G.neighborFinset a ∩ U).card + ex a ∨
      2 ≤ nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) := by
    by_cases h0 : (G.neighborFinset a ∩ U).card + ex a = 0
    · right
      have hn_ab : ¬ G.Adj a b := fun h => by
        have hpos := Finset.card_pos.mpr
          ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr h, hbU⟩⟩
        omega
      exact two_le_nonEdgeCount_of_nonAdj G ha hb hab hn_ab
    · left; omega
  by_cases hadj : G.Adj r r'
  · rw [if_pos hadj] at hboundR
    rcases hne2_or with h1 | h2 <;> omega
  · rw [if_neg hadj] at hboundR
    have ⟨hdr_le2, _⟩ := u5_degIn_le_of_nonAdj_pair G hU hrU haU hr'U hra.symm hrr'.symm hr'a.symm
      (fun h => har h.symm) hadj
    rcases hne2_or with h1 | h2 <;> omega

/-- **Lemma C17 Case 2 Subcase 2.3 (`e_c = 0`):** `|N| = 2`, `ex c = 0`, `|B| ≥ 2`. -/
theorem u5_case_B_ge2_N2_ord2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    (hec0 : ex c = 0)
    (hN2 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 2)
    (hNoP3W : ¬ HasU5P3W G U ex) (hNoP3U : ¬ HasU5P3U G U ex) :
    False := by
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  obtain ⟨a, b, r₁, r₂, ha, hb, hab, hN_eq, hfab, hr₁R, hr₂R, hr12, hR_eq⟩ :=
    u5_N2_extract_AB G hU ex hcU hN2
  have haU : a ∈ U := (Finset.mem_filter.mp ha).1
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
  have hRR :
      nonEdgeCount G ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y))
        ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)) =
        if G.Adj r₁ r₂ then 0 else 2 :=
    nonEdgeCount_pair G hr12 hR_eq
  rw [hN_sum, hR_sum, hN2, hec0, hRR] at hbound
  have hdc : (G.neighborFinset c ∩ U).card = 2 := by
    have h := degIn_add_complDegIn G hcU
    change (G.neighborFinset c ∩ U).card + (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card + 1 = U.card at h
    omega
  have hMaMb :
      8 ≤ max 2 ((G.neighborFinset a ∩ U).card + ex a) +
          max 2 ((G.neighborFinset b ∩ U).card + ex b) := by
    by_contra hlt
    exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by omega⟩
  have hRR_le2 : (if G.Adj r₁ r₂ then 0 else 2) ≤ 2 := by split_ifs <;> omega
  by_cases hfa2 : 2 ≤ (G.neighborFinset a ∩ U).card + ex a
  · have hsum8 : (G.neighborFinset a ∩ U).card + ex a + ((G.neighborFinset b ∩ U).card + ex b) = 8 := by
      omega
    have hnrr : ¬ G.Adj r₁ r₂ := by by_contra hadj; rw [if_pos hadj] at hbound; omega
    rw [if_neg hnrr] at hbound
    have hNN0 :
        nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
          (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = 0 := by omega
    have hab_adj : G.Adj a b := (nonEdgeCount_eq_zero_iff G _).mp hNN0 a ha b hb hab
    by_cases hr1B : r₁ ∈ U.filter fun x => 2 ≤ complDegIn G U x
    · exact u5_N2_ord2_ge2_R_in_B G hU ex hcU ha hb hab hr₁U hr₂U hr12
        hr₁a hr₁b hr₂a hr₂b hcr₁ hcr₂ hnrr hab_adj hfa2 hsum8 hfab (by omega) (by omega) hr1B hNoP3W hNoP3U
    · by_cases hr2B : r₂ ∈ U.filter fun x => 2 ≤ complDegIn G U x
      · exact u5_N2_ord2_ge2_R_in_B G hU ex hcU ha hb hab hr₂U hr₁U hr12.symm
          hr₂a hr₂b hr₁a hr₁b hcr₂ hcr₁ (fun h => hnrr h.symm) hab_adj hfa2 hsum8 hfab
          (by omega) (by omega) hr2B hNoP3W hNoP3U
      · obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp hB2
        obtain ⟨z, hzB, hzc⟩ : ∃ z ∈ U.filter (fun w => 2 ≤ complDegIn G U w), z ≠ c := by
          by_cases hxc : x = c
          · exact ⟨y, hyB, fun h => hxy (hxc ▸ h.symm)⟩
          · exact ⟨x, hxB, hxc⟩
        have hdr1_adj := u5_N2_ord2_adj_of_notB G haU hbU hr₁U hr₂U hr12 hr₁a hr₁b hr₂a hr₂b hnrr hr1B
        have hdr2_adj := u5_N2_ord2_adj_of_notB G haU hbU hr₂U hr₁U hr12.symm hr₂a hr₂b hr₁a hr₁b
          (fun h => hnrr h.symm) hr2B
        have hz_er : z ∈ U.erase c := Finset.mem_erase.mpr ⟨hzc, (Finset.mem_filter.mp hzB).1⟩
        have hU_eq : U.erase c = {a, b, r₁, r₂} := by
          have hN_sub : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ⊆ U.erase c := fun w hw =>
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).1⟩
          have h1 := Finset.sdiff_union_of_subset hN_sub
          rw [hR_eq, hN_eq] at h1
          rw [← h1]
          ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [hU_eq] at hz_er
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_er
        have hdbar_z := (Finset.mem_filter.mp hzB).2
        rcases hz_er with hza | hzb | hzr1 | hzr2
        · rw [hza] at hdbar_z
          have hsub : ({b, r₁, r₂} : Finset V) ⊆ G.neighborFinset a ∩ U := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with h | h | h <;> rw [h]
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab_adj, hbU⟩
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr hdr1_adj.1.symm, hr₁U⟩
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr hdr2_adj.1.symm, hr₂U⟩
          have h3 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hr₁b.symm, hr₂b.symm]), Finset.card_pair hr12] at h3
          have hsum := degIn_add_complDegIn G haU; omega
        · rw [hzb] at hdbar_z
          have hsub : ({a, r₁, r₂} : Finset V) ⊆ G.neighborFinset b ∩ U := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with h | h | h <;> rw [h]
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G b a).mpr hab_adj.symm, haU⟩
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G b r₁).mpr hdr1_adj.2.symm, hr₁U⟩
            · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G b r₂).mpr hdr2_adj.2.symm, hr₂U⟩
          have h3 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hr₁a.symm, hr₂a.symm]), Finset.card_pair hr12] at h3
          have hsum := degIn_add_complDegIn G hbU; omega
        · exact hr1B (hzr1 ▸ hzB)
        · exact hr2B (hzr2 ▸ hzB)
  · have hfa1 : (G.neighborFinset a ∩ U).card + ex a ≤ 1 := by omega
    have hfb6 : 6 ≤ (G.neighborFinset b ∩ U).card + ex b := by omega
    have hboundR :
        2 * ((G.neighborFinset a ∩ U).card + ex a) + 2 * (ex r₁ + ex r₂) +
          nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ≤
          2 + (if G.Adj r₁ r₂ then 0 else 2) := by omega
    by_cases har1 : G.Adj a r₁
    · exact u5_N2_ord2_fa_le1_R G hU ex ha hb hab hr₁U hr₂U hr12 hr₁a hr₁b hr₂a har1 hfa1 hboundR hNoP3W
    · by_cases har2 : G.Adj a r₂
      · have hRR' : (if G.Adj r₁ r₂ then 0 else 2) = if G.Adj r₂ r₁ then 0 else 2 := by
          simp only [adj_comm]
        rw [hRR'] at hboundR
        exact u5_N2_ord2_fa_le1_R G hU ex ha hb hab hr₂U hr₁U hr12.symm hr₂a hr₂b hr₁a har2 hfa1
          (by omega) hNoP3W
      · have hfr1_le3 := u5_N2_ord2_fr_le3 G hU ex ha hb hab hr₁U hr₂U hr12 hr₁a hr₂a har1 hboundR
        have hRR' : (if G.Adj r₁ r₂ then 0 else 2) = if G.Adj r₂ r₁ then 0 else 2 := by
          simp only [adj_comm]
        rw [hRR'] at hboundR
        have hfr2_le3 := u5_N2_ord2_fr_le3 G hU ex ha hb hab hr₂U hr₁U hr12.symm hr₂a hr₁a har2
          (by omega)
        exact hNoP3U ⟨a, haU, r₁, hr₁U, c, hcU, r₂, hr₂U,
          hr₁a.symm, (Finset.mem_filter.mp ha).2.1, hr₂a.symm, hr₁c, hr12, hr₂c.symm,
          hcr₁.symm, hcr₂, har1, har2, by omega, by omega⟩

end LD8
