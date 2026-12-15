/-
  `LD7/CaseU5_N2_Ord2_D7.lean`: Barrier 1 (`|U| = 5`, `Δ ≥ 7`) Lemma D2 Subcase 3 (`|N| = 2`,
  Ordering (ii) `f c ≤ f a ≤ f b`) (`PROOF_1D_D7.md` §2.2), plus N2 helpers forked from
  `LD8/CaseU5_N2.lean:13-102` under `LD7` `_d7` names (avoiding loading `LD8.CaseU5_N2.olean`).
-/

import LD7.CaseU5_N43_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10 LD8

lemma u5_degIn_le_of_nonAdj_pair_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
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

lemma u5_degIn_le3_of_nonAdj_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {x y : V}
    (hxU : x ∈ U) (hyU : y ∈ U) (hyx : y ≠ x) (hxy : ¬ G.Adj x y) :
    (G.neighborFinset x ∩ U).card ≤ 3 := by
  have h1 : 1 ≤ complDegIn G U x := Finset.card_pos.mpr
    ⟨y, Finset.mem_filter.mpr ⟨hyU, hyx, hxy⟩⟩
  have hsum := degIn_add_complDegIn G hxU
  omega

lemma hasU5P3W_d7_of_pair {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} {ex : V → ℕ} {c u v : V}
    (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hu : u ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hv : v ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (huv : u ≠ v)
    (hle : max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset u ∩ U).card + ex u) +
           max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset v ∩ U).card + ex v) ≤
           (G.neighborFinset c ∩ U).card + 4) :
    HasU5P3W_d7 G U ex := by
  by_cases h :
      (G.neighborFinset u ∩ U).card + ex u ≤ (G.neighborFinset v ∩ U).card + ex v
  · exact ⟨c, hcB, u, hu, v, hv, huv, h, hle⟩
  · exact ⟨c, hcB, v, hv, u, hu, huv.symm, by omega, by omega⟩

lemma u5_N2_extract_AB_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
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

private lemma N2_ord2_ec_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ)
    {c a b r₁ r₂ : V} (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v) (hec : ex c ≤ 1)
    (ha : a ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hb : b ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (hab : a ≠ b)
    (hN_eq : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = {a, b})
    (hR_eq : ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)) = {r₁, r₂})
    (hr₁U : r₁ ∈ U) (hr₂U : r₂ ∈ U) (hr12 : r₁ ≠ r₂)
    (hr₁a : r₁ ≠ a) (hr₁b : r₁ ≠ b)
    (hr₂a : r₂ ≠ a) (hr₂b : r₂ ≠ b)
    (hbound : 2 * (((G.neighborFinset a ∩ U).card + ex a) + ((G.neighborFinset b ∩ U).card + ex b)) +
        2 * ex c + 2 * (ex r₁ + ex r₂) +
        nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
          (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) + 2 ≤
        16 + (if G.Adj r₁ r₂ then 0 else 2))
    (hfa_fb : 7 ≤ ((G.neighborFinset a ∩ U).card + ex a) + ((G.neighborFinset b ∩ U).card + ex b)) :
    ex c = 0 := by
  by_contra hec_ne
  have hec1 : ex c = 1 := by omega
  have hrr_le2 : (if G.Adj r₁ r₂ then 0 else 2) ≤ 2 := by split_ifs <;> omega
  have her1 : ex r₁ = 0 := by omega
  have her2 : ex r₂ = 0 := by omega
  have hNN0 : nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
      (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = 0 := by omega
  have hnrr : ¬ G.Adj r₁ r₂ := by by_contra h; rw [if_pos h] at hbound; omega
  have hab_adj : G.Adj a b := (nonEdgeCount_eq_zero_iff G _).mp hNN0 a ha b hb hab
  have haU : a ∈ U := (Finset.mem_filter.mp ha).1
  have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
  have hr₁_notB : r₁ ∉ U.filter fun x => 2 ≤ complDegIn G U x := fun h => by
    have := hc_min r₁ h; omega
  have hr₂_notB : r₂ ∉ U.filter fun x => 2 ≤ complDegIn G U x := fun h => by
    have := hc_min r₂ h; omega
  have hall_adj : ∀ r ∈ ({r₁, r₂} : Finset V), ∀ r' ∈ ({r₁, r₂} : Finset V),
      r ≠ r' → ¬ G.Adj r r' → G.Adj r a ∧ G.Adj r b := by
    intro r hr r' hr' hrr' hn
    have hrU : r ∈ U := by rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
    have hr'U : r' ∈ U := by rcases Finset.mem_insert.mp hr' with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
    have hr_notB : r ∉ U.filter fun x => 2 ≤ complDegIn G U x := by
      rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
    have hra : r ≠ a := by rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
    have hrb : r ≠ b := by rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
    have hr'a : r' ≠ a := by rcases Finset.mem_insert.mp hr' with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
    have hr'b : r' ≠ b := by rcases Finset.mem_insert.mp hr' with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
    have hhit : ∀ z ∈ U, z ≠ r → r' ≠ z → G.Adj r z := fun z hzU hzr hr'z => by
      by_contra hnrz
      have hsub : ({r', z} : Finset V) ⊆ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw1 | hw2 <;> [rw [hw1]; rw [hw2]]
        · exact Finset.mem_filter.mpr ⟨hr'U, hrr'.symm, hn⟩
        · exact Finset.mem_filter.mpr ⟨hzU, hzr, hnrz⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hr'z] at h2
      exact hr_notB (Finset.mem_filter.mpr ⟨hrU, h2⟩)
    exact ⟨hhit a haU hra.symm hr'a, hhit b hbU hrb.symm hr'b⟩
  have hr1ab := hall_adj r₁ (Finset.mem_insert_self r₁ _) r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)) hr12 hnrr
  have hr2ab := hall_adj r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)) r₁ (Finset.mem_insert_self r₁ _) hr12.symm (fun h => hnrr h.symm)
  obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp hB2
  obtain ⟨z, hzB, hzc⟩ : ∃ z ∈ U.filter (fun w => 2 ≤ complDegIn G U w), z ≠ c := by
    by_cases hxc : x = c
    · exact ⟨y, hyB, fun h => hxy (hxc ▸ h.symm)⟩
    · exact ⟨x, hxB, hxc⟩
  have hzU : z ∈ U := (Finset.mem_filter.mp hzB).1
  have hdbar_z := (Finset.mem_filter.mp hzB).2
  have hU_eq : U.erase c = {a, b, r₁, r₂} := by
    have hN_sub : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) ⊆ U.erase c := fun w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).1⟩
    have h1 := Finset.sdiff_union_of_subset hN_sub
    rw [hR_eq, hN_eq] at h1
    rw [← h1]
    ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hz_er : z ∈ U.erase c := Finset.mem_erase.mpr ⟨hzc, hzU⟩
  rw [hU_eq] at hz_er
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_er
  rcases hz_er with hza | hzb | hzr1 | hzr2
  · rw [hza] at hdbar_z
    have hsub : ({b, r₁, r₂} : Finset V) ⊆ G.neighborFinset a ∩ U := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab_adj, hbU⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr hr1ab.1.symm, hr₁U⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr hr2ab.1.symm, hr₂U⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hr₁b.symm, hr₂b.symm]), Finset.card_pair hr12] at h3
    have hsum := degIn_add_complDegIn G haU; omega
  · rw [hzb] at hdbar_z
    have hsub : ({a, r₁, r₂} : Finset V) ⊆ G.neighborFinset b ∩ U := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G b a).mpr hab_adj.symm, haU⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G b r₁).mpr hr1ab.2.symm, hr₁U⟩
      · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G b r₂).mpr hr2ab.2.symm, hr₂U⟩
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hr₁a.symm, hr₂a.symm]), Finset.card_pair hr12] at h3
    have hsum := degIn_add_complDegIn G hbU; omega
  · exact hr₁_notB (hzr1 ▸ hzB)
  · exact hr₂_notB (hzr2 ▸ hzB)

/-- **Lemma D2 Subcase 3 Ordering (ii) (`PROOF_1D_D7.md` §2.2):** `|N| = 2`, `f c ≤ f a ≤ f b`. -/
theorem u5_case_B_ge2_N2_ord2_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) (ex : V → ℕ) {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c a b r₁ r₂ : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v)
    (hec : ex c ≤ 1)
    (hN2 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 2)
    (ha : a ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
    (hb : b ∈ U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) (hab : a ≠ b)
    (hN_eq : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = {a, b})
    (hfab : (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b)
    (hr₁R : r₁ ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y))
    (hr₂R : r₂ ∈ (U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y))
    (hr12 : r₁ ≠ r₂)
    (hR_eq : ((U.erase c) \ (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)) = {r₁, r₂})
    (hfc_fa : (G.neighborFinset c ∩ U).card + ex c ≤ (G.neighborFinset a ∩ U).card + ex a)
    (hNoP3W : ¬ HasU5P3W_d7 G U ex) (hNoP3U : ¬ HasU5P3U_d7 G U ex)
    (hNo2K2 : ¬ HasU52K2_d7 G U ex) :
    False := by
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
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
  rw [hN_sum, hR_sum, hN2, hRR] at hbound
  have hdc : (G.neighborFinset c ∩ U).card = 2 := by
    have h := degIn_add_complDegIn G hcU
    change (G.neighborFinset c ∩ U).card + (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card + 1 = U.card at h
    omega
  have hMaMb :
      7 ≤ max (2 + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
          max (2 + ex c) ((G.neighborFinset b ∩ U).card + ex b) := by
    by_contra hlt
    exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by omega⟩
  have hfa_fb : 7 ≤ ((G.neighborFinset a ∩ U).card + ex a) + ((G.neighborFinset b ∩ U).card + ex b) := by
    omega
  have hec0 : ex c = 0 :=
    N2_ord2_ec_zero G hU ex hB2 hc_min hec ha hb hab hN_eq hR_eq hr₁U hr₂U hr12
      hr₁a hr₁b hr₂a hr₂b hbound hfa_fb
  rw [hec0] at hbound
  have hRR_le2 : (if G.Adj r₁ r₂ then 0 else 2) ≤ 2 := by split_ifs <;> omega
  by_cases hfb6 : 6 ≤ (G.neighborFinset b ∩ U).card + ex b
  · have hfa2 : (G.neighborFinset a ∩ U).card + ex a = 2 := by omega
    have her1 : ex r₁ = 0 := by omega
    have her2 : ex r₂ = 0 := by omega
    have hnrr : ¬ G.Adj r₁ r₂ := by by_contra h; rw [if_pos h] at hbound; omega
    have hNN0 : nonEdgeCount G (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y)
        (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = 0 := by rw [if_neg hnrr] at hbound; omega
    have hab_adj : G.Adj a b := (nonEdgeCount_eq_zero_iff G _).mp hNN0 a ha b hb hab
    have hmiss : ¬ G.Adj a r₁ ∨ ¬ G.Adj a r₂ := by
      by_contra hboth
      push Not at hboth
      have hsub : ({b, r₁, r₂} : Finset V) ⊆ G.neighborFinset a ∩ U := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h | h <;> rw [h]
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a b).mpr hab_adj, hbU⟩
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₁).mpr hboth.1, hr₁U⟩
        · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G a r₂).mpr hboth.2, hr₂U⟩
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hr₁b.symm, hr₂b.symm]), Finset.card_pair hr12] at h3
      omega
    have hP3W_miss : ∀ r r' : V, r ∈ U → r' ∈ U → r ≠ c → r ≠ r' → r ≠ a → r' ≠ a →
        G.Adj c r → ¬ G.Adj r r' → ¬ G.Adj r a → ex r = 0 → ex r' = 0 → False := by
      intro r r' hrU hr'U hrc hrr' hra hr'a hcr hnrr hnra her her'
      have ⟨hdr_le2, hrB⟩ := u5_degIn_le_of_nonAdj_pair_d7 G hU hrU hr'U haU hrr'.symm hra.symm
        hr'a hnrr hnra
      have hdr_pos : 1 ≤ (G.neighborFinset r ∩ U).card := Finset.card_pos.mpr
        ⟨c, Finset.mem_inter.mpr ⟨(mem_neighborFinset G r c).mpr hcr.symm, hcU⟩⟩
      have hdr'_le3 := u5_degIn_le3_of_nonAdj_d7 G hU hr'U hrU hrr' (fun h => hnrr h.symm)
      have hr'N : r' ∈ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y :=
        Finset.mem_filter.mpr ⟨hr'U, hrr'.symm, hnrr⟩
      have haN : a ∈ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y :=
        Finset.mem_filter.mpr ⟨haU, hra.symm, hnra⟩
      exact hNoP3W (hasU5P3W_d7_of_pair G hrB hr'N haN hr'a (by omega))
    rcases hmiss with h1 | h2
    · exact hP3W_miss r₁ r₂ hr₁U hr₂U hr₁c hr12 hr₁a hr₂a hcr₁ hnrr (fun h => h1 h.symm) her1 her2
    · exact hP3W_miss r₂ r₁ hr₂U hr₁U hr₂c hr12.symm hr₂a hr₁a hcr₂ (fun h => hnrr h.symm) (fun h => h2 h.symm) her2 her1
  · have hfb5 : (G.neighborFinset b ∩ U).card + ex b ≤ 5 := by omega
    have hfa4 : (G.neighborFinset a ∩ U).card + ex a ≤ 4 := by omega
    have hno_both : ∀ r ∈ ({r₁, r₂} : Finset V), ¬ (G.Adj r a ∧ G.Adj r b) := by
      intro r hr ⟨hra_adj, hrb_adj⟩
      have hrU : r ∈ U := by rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
      have hrc : r ≠ c := by rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
      have hra : r ≠ a := by rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
      have hrb : r ≠ b := by rcases Finset.mem_insert.mp hr with h | h <;> [rw [h]; rw [Finset.mem_singleton.mp h]] <;> assumption
      have ha_m := Finset.mem_filter.mp ha
      have hb_m := Finset.mem_filter.mp hb
      exact hNoP3U ⟨c, hcU, a, haU, r, hrU, b, hbU,
        ha_m.2.1.symm, hrc.symm, hb_m.2.1.symm, hra.symm, hab, hrb,
        hra_adj.symm, hrb_adj, ha_m.2.2, hb_m.2.2, by omega, by omega⟩
    have hr1_no := hno_both r₁ (Finset.mem_insert_self r₁ _)
    have hr2_no := hno_both r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))
    have ha_m := Finset.mem_filter.mp ha
    have hb_m := Finset.mem_filter.mp hb
    by_cases hab_adj : G.Adj a b
    · have hex_le1 : ex r₁ + ex r₂ ≤ 1 := by omega
      have hkill_r0 : ∀ r : V, r ∈ U → r ≠ c → r ≠ a → r ≠ b →
          G.Adj c r → ex r = 0 → ¬ (G.Adj r a ∧ G.Adj r b) → False := by
        intro r hrU hrc hra hrb hcr her hno
        have hmiss_ab : ¬ G.Adj r a ∨ ¬ G.Adj r b := by tauto
        rcases hmiss_ab with hnra | hnrb
        · have hdr3 := u5_degIn_le3_of_nonAdj_d7 G hU hrU haU hra.symm hnra
          -- `MINOR-2`: ordered `(r, c, a, b)` for `HasU52K2_d7`
          exact hNo2K2 ⟨r, hrU, c, hcU, a, haU, b, hbU,
            hrc, hra, hrb, ha_m.2.1.symm, hb_m.2.1.symm, hab,
            hcr.symm, hab_adj, hnra, hb_m.2.2, by omega, by omega⟩
        · have hdr3 := u5_degIn_le3_of_nonAdj_d7 G hU hrU hbU hrb.symm hnrb
          exact hNo2K2 ⟨c, hcU, r, hrU, a, haU, b, hbU,
            hrc.symm, ha_m.2.1.symm, hb_m.2.1.symm, hra, hrb, hab,
            hcr, hab_adj, ha_m.2.2, hnrb, by omega, by omega⟩
      by_cases her1_0 : ex r₁ = 0
      · exact hkill_r0 r₁ hr₁U hr₁c hr₁a hr₁b hcr₁ her1_0 hr1_no
      · exact hkill_r0 r₂ hr₂U hr₂c hr₂a hr₂b hcr₂ (by omega) hr2_no
    · have hNN2 := two_le_nonEdgeCount_of_nonAdj_d7 G ha hb hab hab_adj
      have hnrr : ¬ G.Adj r₁ r₂ := by by_contra h; rw [if_pos h] at hbound; omega
      rw [if_neg hnrr] at hbound
      have hfa3 : (G.neighborFinset a ∩ U).card + ex a ≤ 3 := by omega
      have her1 : ex r₁ = 0 := by omega
      have her2 : ex r₂ = 0 := by omega
      have hr_miss_a : ∀ r r' : V, r ∈ U → r' ∈ U → r ≠ c → r' ≠ c → r ≠ r' →
          r ≠ a → r' ≠ a → r ≠ b → r' ≠ b →
          G.Adj c r → ¬ G.Adj r r' → ¬ G.Adj r a → ex r = 0 → ex r' = 0 → ¬ (G.Adj r' a ∧ G.Adj r' b) → False := by
        intro r r' hrU hr'U hrc hr'c hrr' hra hr'a hrb hr'b hcr hnrr hnra her her' hno'
        have ⟨hdr_le2, hrB⟩ := u5_degIn_le_of_nonAdj_pair_d7 G hU hrU hr'U haU hrr'.symm hra.symm hr'a hnrr hnra
        have hdr_pos : 1 ≤ (G.neighborFinset r ∩ U).card := Finset.card_pos.mpr
          ⟨c, Finset.mem_inter.mpr ⟨(mem_neighborFinset G r c).mpr hcr.symm, hcU⟩⟩
        have hr'B_le2 : (G.neighborFinset r' ∩ U).card ≤ 2 := by
          by_cases hn' : G.Adj r' a
          · have hn'b : ¬ G.Adj r' b := fun hb' => hno' ⟨hn', hb'⟩
            exact (u5_degIn_le_of_nonAdj_pair_d7 G hU hr'U hrU hbU hrr' hr'b.symm
              hrb (fun h => hnrr h.symm) hn'b).1
          · exact (u5_degIn_le_of_nonAdj_pair_d7 G hU hr'U hrU haU hrr' hr'a.symm
              hra (fun h => hnrr h.symm) hn').1
        have hr'N : r' ∈ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y :=
          Finset.mem_filter.mpr ⟨hr'U, hrr'.symm, hnrr⟩
        have haN : a ∈ U.filter fun y => y ≠ r ∧ ¬ G.Adj r y :=
          Finset.mem_filter.mpr ⟨haU, hra.symm, hnra⟩
        exact hNoP3W (hasU5P3W_d7_of_pair G hrB hr'N haN hr'a (by omega))
      by_cases har1 : G.Adj r₁ a
      · by_cases har2 : G.Adj r₂ a
        · have hdr1_le2 : (G.neighborFinset r₁ ∩ U).card ≤ 2 := by
            have hnb : ¬ G.Adj r₁ b := fun hb' => hr1_no ⟨har1, hb'⟩
            exact (u5_degIn_le_of_nonAdj_pair_d7 G hU hr₁U hr₂U hbU hr12.symm hr₁b.symm hr₂b hnrr hnb).1
          have hdr2_le2 : (G.neighborFinset r₂ ∩ U).card ≤ 2 := by
            have hnb : ¬ G.Adj r₂ b := fun hb' => hr2_no ⟨har2, hb'⟩
            exact (u5_degIn_le_of_nonAdj_pair_d7 G hU hr₂U hr₁U hbU hr12 hr₂b.symm hr₁b
              (fun h => hnrr h.symm) hnb).1
          exact hNo2K2 ⟨c, hcU, r₁, hr₁U, a, haU, r₂, hr₂U,
            hr₁c.symm, ha_m.2.1.symm, hr₂c.symm, hr₁a, hr12, hr₂a.symm,
            hcr₁, har2.symm, ha_m.2.2, hnrr, by omega, by omega⟩
        · exact hr_miss_a r₂ r₁ hr₂U hr₁U hr₂c hr₁c hr12.symm hr₂a hr₁a hr₂b hr₁b
            hcr₂ (fun h => hnrr h.symm) har2 her2 her1 hr1_no
      · exact hr_miss_a r₁ r₂ hr₁U hr₂U hr₁c hr₂c hr12 hr₁a hr₂a hr₁b hr₂b hcr₁ hnrr har1 her1 her2 hr2_no

end LD7
