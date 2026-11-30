/-
  `LD8/FiveVertGe7.lean`: Barrier 3 (`P8-C`) 5-vertex graphs with `≥ 7` edges
  classification (`PROOF_1C_D8.md` §3, Lemma C10, `MAJOR-2` fixes).
-/

import LD8.ExtR3
import LD3.CaseU5_Accounting
import Mathlib.Data.Finset.Max

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- `IsK4Pendant H C₀`: `H[C₀]` has `7` edges forming a `K₄` (`{a, b, c, d}`) plus
    pendant edge `{d, p}` (explicit `edgeFinset.card = 7` per `CRITIQUE_1C` `MAJOR-2`). -/
def IsK4Pendant {V : Type*} (H : SimpleGraph V) (C₀ : Finset V) : Prop :=
  (H.induce (C₀ : Set V)).edgeFinset.card = 7 ∧
  ∃ a ∈ C₀, ∃ b ∈ C₀, ∃ c ∈ C₀, ∃ d ∈ C₀, ∃ p ∈ C₀,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ p ∧ b ≠ c ∧ b ≠ d ∧ b ≠ p ∧ c ≠ d ∧ c ≠ p ∧ d ≠ p ∧
    H.Adj a b ∧ H.Adj a c ∧ H.Adj a d ∧ H.Adj b c ∧ H.Adj b d ∧ H.Adj c d ∧
    H.Adj d p

/-- `IsK2Join3K1 H C₀`: `H[C₀]` has `7` edges forming `K₂ ∨ 3K₁` (`{v₁, v₂}` joined to
    `{x, y, z}`) (explicit `edgeFinset.card = 7` per `CRITIQUE_1C` `MAJOR-2`). -/
def IsK2Join3K1 {V : Type*} (H : SimpleGraph V) (C₀ : Finset V) : Prop :=
  (H.induce (C₀ : Set V)).edgeFinset.card = 7 ∧
  ∃ v₁ ∈ C₀, ∃ v₂ ∈ C₀, ∃ x ∈ C₀, ∃ y ∈ C₀, ∃ z ∈ C₀,
    v₁ ≠ v₂ ∧ v₁ ≠ x ∧ v₁ ≠ y ∧ v₁ ≠ z ∧ v₂ ≠ x ∧ v₂ ≠ y ∧ v₂ ≠ z ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    H.Adj v₁ v₂ ∧
    H.Adj v₁ x ∧ H.Adj v₁ y ∧ H.Adj v₁ z ∧
    H.Adj v₂ x ∧ H.Adj v₂ y ∧ H.Adj v₂ z

lemma sum_degIn_eq_twice_card_induce {V : Type*} [Fintype V] (H : SimpleGraph V) (C₀ : Finset V) :
    ∑ v ∈ C₀, (H.neighborFinset v ∩ C₀).card = 2 * (H.induce (C₀ : Set V)).edgeFinset.card := by
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (H.induce (C₀ : Set V))
  have hdeg : ∀ v : C₀, (H.neighborFinset v.1 ∩ C₀).card = (H.induce (C₀ : Set V)).degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
    · intro w hw
      have hw' := Finset.mem_inter.mp hw
      exact (mem_neighborFinset _ v ⟨w, hw'.2⟩).mpr ((mem_neighborFinset H v.1 w).mp hw'.1)
    · intro _ _ _ _ heq
      exact congrArg Subtype.val heq
    · intro w hw
      have hadj : H.Adj v.1 w.1 := (mem_neighborFinset _ v w).mp hw
      exact ⟨w.1, Finset.mem_inter.mpr ⟨(mem_neighborFinset H v.1 w.1).mpr hadj, w.2⟩, rfl⟩
  calc ∑ v ∈ C₀, (H.neighborFinset v ∩ C₀).card
      = ∑ v : C₀, (H.neighborFinset v.1 ∩ C₀).card :=
        (Finset.sum_coe_sort C₀ (fun v => (H.neighborFinset v ∩ C₀).card)).symm
    _ = ∑ v : C₀, (H.induce (C₀ : Set V)).degree v := Finset.sum_congr rfl fun v _ => hdeg v
    _ = ∑ v : (C₀ : Set V), (H.induce (C₀ : Set V)).degree v :=
        Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
    _ = 2 * (H.induce (C₀ : Set V)).edgeFinset.card := h1

private lemma compl_adj_of_eq_one {V : Type*} (H : SimpleGraph V) {C₀ : Finset V}
    {x y z : V} (hyC : y ∈ C₀) (hzC : z ∈ C₀) (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z)
    (hnxy : ¬ H.Adj x y) (hcd1 : complDegIn H C₀ x = 1) : H.Adj x z := by
  by_contra hnxz
  have hsub : ({y, z} : Finset V) ⊆ C₀.filter fun w => w ≠ x ∧ ¬ H.Adj x w := fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h <;> rw [h]
    · exact Finset.mem_filter.mpr ⟨hyC, hyx, hnxy⟩
    · exact Finset.mem_filter.mpr ⟨hzC, hzx, hnxz⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hyz] at h2
  change 2 ≤ complDegIn H C₀ x at h2
  omega

private lemma adj_of_compl_zero {V : Type*} (H : SimpleGraph V) {C₀ : Finset V}
    {x z : V} (hzC : z ∈ C₀) (hzx : z ≠ x) (hcd0 : complDegIn H C₀ x = 0) : H.Adj x z := by
  by_contra hn
  have hpos : 1 ≤ complDegIn H C₀ x :=
    Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzC, hzx, hn⟩⟩
  omega

private lemma classify_five_ge3_compl {V : Type*} [Fintype V] (H : SimpleGraph V) {C₀ : Finset V}
    (hC₀ : C₀.card = 5) (hcsum : ∑ v ∈ C₀, complDegIn H C₀ v ≤ 6)
    (hsum20 : ∑ v ∈ C₀, complDegIn H C₀ v + 2 * (H.induce (C₀ : Set V)).edgeFinset.card = 20)
    {e : V} (heC : e ∈ C₀) (he3 : 3 ≤ complDegIn H C₀ e) :
    IsK4Pendant H C₀ := by
  set N := C₀.filter fun y => y ≠ e ∧ ¬ H.Adj e y
  have heN : e ∉ N := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hsub : insert e N ⊆ C₀ := Finset.insert_subset_iff.mpr ⟨heC, Finset.filter_subset _ C₀⟩
  have hge1 : ∀ w ∈ N, 1 ≤ complDegIn H C₀ w := fun w hw => by
    have hw' := Finset.mem_filter.mp hw
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, hw'.2.1.symm, fun h => hw'.2.2 h.symm⟩⟩
  have hN_sum_ge : N.card ≤ ∑ w ∈ N, complDegIn H C₀ w := by
    calc N.card = ∑ _w ∈ N, 1 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
      _ ≤ ∑ w ∈ N, complDegIn H C₀ w := Finset.sum_le_sum hge1
  have hins_le := Finset.sum_le_sum_of_subset (f := complDegIn H C₀) hsub
  rw [Finset.sum_insert heN] at hins_le
  have he_eq : N.card = complDegIn H C₀ e := rfl
  have hNeq3 : N.card = 3 := by omega
  have hcsum6 : ∑ v ∈ C₀, complDegIn H C₀ v = 6 := by omega
  have he_card7 : (H.induce (C₀ : Set V)).edgeFinset.card = 7 := by omega
  have hR_card : (C₀.erase e \ N).card = 1 := by
    have hN_sub : N ⊆ C₀.erase e := fun w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).1⟩
    have h := Finset.card_sdiff_add_card_eq_card hN_sub
    rw [Finset.card_erase_of_mem heC, hC₀, hNeq3] at h
    omega
  obtain ⟨d, hd_sing⟩ := Finset.card_eq_one.mp hR_card
  have hd_mem : d ∈ C₀.erase e \ N := hd_sing ▸ Finset.mem_singleton_self d
  have hde : d ≠ e := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hd_mem).1).1
  have hdC : d ∈ C₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hd_mem).1).2
  have edp : H.Adj d e := by
    by_contra hn
    exact (Finset.mem_sdiff.mp hd_mem).2 (Finset.mem_filter.mpr ⟨hdC, hde, fun h => hn h.symm⟩)
  obtain ⟨a, b, c, hab, hac, hbc, hN_eq⟩ := Finset.card_eq_three.mp hNeq3
  have haN : a ∈ N := by rw [hN_eq]; simp
  have hbN : b ∈ N := by rw [hN_eq]; simp
  have hcN : c ∈ N := by rw [hN_eq]; simp
  have haC : a ∈ C₀ := (Finset.mem_filter.mp haN).1; have hbC : b ∈ C₀ := (Finset.mem_filter.mp hbN).1
  have hcC : c ∈ C₀ := (Finset.mem_filter.mp hcN).1; have hae : a ≠ e := (Finset.mem_filter.mp haN).2.1
  have hbe : b ≠ e := (Finset.mem_filter.mp hbN).2.1; have hce : c ≠ e := (Finset.mem_filter.mp hcN).2.1
  have hna : ¬ H.Adj a e := fun h => (Finset.mem_filter.mp haN).2.2 h.symm
  have hnb : ¬ H.Adj b e := fun h => (Finset.mem_filter.mp hbN).2.2 h.symm
  have hnc : ¬ H.Adj c e := fun h => (Finset.mem_filter.mp hcN).2.2 h.symm
  have had : a ≠ d := fun h => (Finset.mem_sdiff.mp hd_mem).2 (h ▸ haN)
  have hbd : b ≠ d := fun h => (Finset.mem_sdiff.mp hd_mem).2 (h ▸ hbN)
  have hcd : c ≠ d := fun h => (Finset.mem_sdiff.mp hd_mem).2 (h ▸ hcN)
  have hN_sum3 : ∑ w ∈ N, complDegIn H C₀ w = 3 := by omega
  have hN_all1 : ∀ w ∈ N, complDegIn H C₀ w = 1 := fun w hw => by
    have hsum1 : ∑ z ∈ N.erase w, 1 ≤ ∑ z ∈ N.erase w, complDegIn H C₀ z :=
      Finset.sum_le_sum fun z hz => hge1 z (Finset.mem_erase.mp hz).2
    have hcard_er : (N.erase w).card = 2 := by rw [Finset.card_erase_of_mem hw, hNeq3]
    have hsum_c : ∑ _z ∈ N.erase w, 1 = 2 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hcard_er]
    have hadd := Finset.add_sum_erase N (complDegIn H C₀) hw
    have h1 := hge1 w hw
    omega
  have hd0 : complDegIn H C₀ d = 0 := by
    have hsub2 : insert d (insert e N) ⊆ C₀ := Finset.insert_subset_iff.mpr ⟨hdC, hsub⟩
    have hd_not : d ∉ insert e N := by
      simp only [Finset.mem_insert]
      rintro (rfl | h); exact hde rfl; exact (Finset.mem_sdiff.mp hd_mem).2 h
    have hle := Finset.sum_le_sum_of_subset (f := complDegIn H C₀) hsub2
    rw [Finset.sum_insert hd_not, Finset.sum_insert heN] at hle
    omega
  exact ⟨he_card7, a, haC, b, hbC, c, hcC, d, hdC, e, heC,
    hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
    compl_adj_of_eq_one H heC hbC hae.symm hab.symm hbe.symm hna (hN_all1 a haN),
    compl_adj_of_eq_one H heC hcC hae.symm hac.symm hce.symm hna (hN_all1 a haN),
    (adj_of_compl_zero H haC had hd0).symm,
    compl_adj_of_eq_one H heC hcC hbe.symm hbc.symm hce.symm hnb (hN_all1 b hbN),
    (adj_of_compl_zero H hbC hbd hd0).symm,
    (adj_of_compl_zero H hcC hcd hd0).symm,
    edp⟩

private lemma two_le_complDegIn_of_pair {V : Type*} (H : SimpleGraph V) {C₀ : Finset V}
    {x y z : V} (hyC : y ∈ C₀) (hzC : z ∈ C₀) (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z)
    (hn1 : ¬ H.Adj x y) (hn2 : ¬ H.Adj x z) : 2 ≤ complDegIn H C₀ x := by
  have hsub : ({y, z} : Finset V) ⊆ C₀.filter fun w => w ≠ x ∧ ¬ H.Adj x w := fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h <;> rw [h]
    · exact Finset.mem_filter.mpr ⟨hyC, hyx, hn1⟩
    · exact Finset.mem_filter.mpr ⟨hzC, hzx, hn2⟩
  have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hyz] at h2; exact h2

private lemma classify_five_has_univ {V : Type*} [Fintype V] (H : SimpleGraph V) {C₀ : Finset V}
    (hC₀ : C₀.card = 5) (hmax2 : ∀ v ∈ C₀, complDegIn H C₀ v ≤ 2)
    (h7 : 7 ≤ (H.induce (C₀ : Set V)).edgeFinset.card)
    (hsum20 : ∑ v ∈ C₀, complDegIn H C₀ v + 2 * (H.induce (C₀ : Set V)).edgeFinset.card = 20)
    {a : V} (haC : a ∈ C₀) (ha0 : complDegIn H C₀ a = 0) :
    IsK2Join3K1 H C₀ ∨ ContainsF1 H C₀ := by
  set R := C₀.erase a
  have hR4 : R.card = 4 := by rw [Finset.card_erase_of_mem haC, hC₀]
  have ha_adj : ∀ z ∈ R, H.Adj a z := fun z hz =>
    adj_of_compl_zero H (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1 ha0
  have hR_deg_ge1 : ∀ v ∈ R, 1 ≤ (H.neighborFinset v ∩ R).card := fun v hv => by
    have hvC : v ∈ C₀ := (Finset.mem_erase.mp hv).2
    have hva : v ≠ a := (Finset.mem_erase.mp hv).1
    have hsum := degIn_add_complDegIn H hvC
    have hm := hmax2 v hvC
    have hsub : (H.neighborFinset v ∩ C₀).erase a ⊆ H.neighborFinset v ∩ R := fun w hw => by
      have hw1 := Finset.mem_erase.mp hw
      have hw2 := Finset.mem_inter.mp hw1.2
      exact Finset.mem_inter.mpr ⟨hw2.1, Finset.mem_erase.mpr ⟨hw1.1, hw2.2⟩⟩
    have ha_in : a ∈ H.neighborFinset v ∩ C₀ :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset H v a).mpr (ha_adj v hv).symm, haC⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha_in] at hcard
    omega
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hbR, hb_max⟩ := Finset.exists_max_image R (fun v => (H.neighborFinset v ∩ R).card) hR_ne
  by_cases hb3 : (H.neighborFinset b ∩ R).card = 3
  · have hb_sub_er : H.neighborFinset b ∩ R ⊆ R.erase b := fun w hw => by
      have hw' := Finset.mem_inter.mp hw
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ((mem_neighborFinset H b w).mp hw'.1)).symm, hw'.2⟩
    have hM3 : (R.erase b).card = 3 := by rw [Finset.card_erase_of_mem hbR, hR4]
    have hM_eq : H.neighborFinset b ∩ R = R.erase b :=
      Finset.eq_of_subset_of_card_le hb_sub_er (by rw [hM3, hb3])
    obtain ⟨c, d, e, hcd, hce, hde, hM_set⟩ := Finset.card_eq_three.mp hM3
    have hcM : c ∈ R.erase b := by rw [hM_set]; simp
    have hdM : d ∈ R.erase b := by rw [hM_set]; simp
    have heM : e ∈ R.erase b := by rw [hM_set]; simp
    have hbc : b ≠ c := (Finset.mem_erase.mp hcM).1.symm
    have hbd : b ≠ d := (Finset.mem_erase.mp hdM).1.symm
    have hbe : b ≠ e := (Finset.mem_erase.mp heM).1.symm
    have hcR : c ∈ R := (Finset.mem_erase.mp hcM).2
    have hdR : d ∈ R := (Finset.mem_erase.mp hdM).2
    have heR : e ∈ R := (Finset.mem_erase.mp heM).2
    have hbC : b ∈ C₀ := (Finset.mem_erase.mp hbR).2
    have hcC : c ∈ C₀ := (Finset.mem_erase.mp hcR).2
    have hdC : d ∈ C₀ := (Finset.mem_erase.mp hdR).2
    have heC : e ∈ C₀ := (Finset.mem_erase.mp heR).2
    have hab : a ≠ b := (Finset.mem_erase.mp hbR).1.symm
    have hac : a ≠ c := (Finset.mem_erase.mp hcR).1.symm
    have had : a ≠ d := (Finset.mem_erase.mp hdR).1.symm
    have hae : a ≠ e := (Finset.mem_erase.mp heR).1.symm
    have ebc : H.Adj b c := (mem_neighborFinset H b c).mp (Finset.mem_inter.mp (hM_eq ▸ hcM)).1
    have ebd : H.Adj b d := (mem_neighborFinset H b d).mp (Finset.mem_inter.mp (hM_eq ▸ hdM)).1
    have ebe : H.Adj b e := (mem_neighborFinset H b e).mp (Finset.mem_inter.mp (hM_eq ▸ heM)).1
    by_cases h_cd : H.Adj c d
    · exact Or.inr ⟨a, haC, e, heC, b, hbC, c, hcC, d, hdC,
        hae, hab, hac, had, hbe.symm, hce.symm, hde.symm, hbc, hbd, hcd,
        ha_adj e heR, ha_adj b hbR, ha_adj c hcR, ha_adj d hdR, ebe.symm, ebc, h_cd⟩
    · by_cases h_ce : H.Adj c e
      · exact Or.inr ⟨a, haC, d, hdC, b, hbC, c, hcC, e, heC,
          had, hab, hac, hae, hbd.symm, hcd.symm, hde, hbc, hbe, hce,
          ha_adj d hdR, ha_adj b hbR, ha_adj c hcR, ha_adj e heR, ebd.symm, ebc, h_ce⟩
      · by_cases h_de : H.Adj d e
        · exact Or.inr ⟨a, haC, c, hcC, b, hbC, d, hdC, e, heC,
            hac, hab, had, hae, hbc.symm, hcd, hce, hbd, hbe, hde,
            ha_adj c hcR, ha_adj b hbR, ha_adj d hdR, ha_adj e heR, ebc.symm, ebd, h_de⟩
        · have hcc2 := two_le_complDegIn_of_pair H hdC heC hcd.symm hce.symm hde h_cd h_ce
          have hdd2 := two_le_complDegIn_of_pair H hcC heC hcd hde.symm hce (fun h => h_cd h.symm) h_de
          have hee2 := two_le_complDegIn_of_pair H hcC hdC hce hde hcd (fun h => h_ce h.symm) (fun h => h_de h.symm)
          have hsum6 : 6 ≤ ∑ v ∈ C₀, complDegIn H C₀ v := by
            have hsub3 : ({c, d, e} : Finset V) ⊆ C₀ := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with h | h | h <;> rw [h] <;> assumption
            have hle := Finset.sum_le_sum_of_subset (f := complDegIn H C₀) hsub3
            rw [Finset.sum_insert (by simp [hcd, hce]), Finset.sum_pair hde] at hle
            omega
          have hcard7 : (H.induce (C₀ : Set V)).edgeFinset.card = 7 := by omega
          exact Or.inl ⟨hcard7, a, haC, b, hbC, c, hcC, d, hdC, e, heC,
            hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
            ha_adj b hbR, ha_adj c hcR, ha_adj d hdR, ha_adj e heR, ebc, ebd, ebe⟩
  · have hb_le2 : (H.neighborFinset b ∩ R).card ≤ 2 := by
      have h1 : H.neighborFinset b ∩ R ⊆ R.erase b := fun w hw =>
        Finset.mem_erase.mpr ⟨(H.ne_of_adj ((mem_neighborFinset H b w).mp (Finset.mem_inter.mp hw).1)).symm,
          (Finset.mem_inter.mp hw).2⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem hbR, hR4] at h2
      omega
    have hR_le2 : ∀ v ∈ R, (H.neighborFinset v ∩ R).card ≤ 2 := fun v hv => (hb_max v hv).trans hb_le2
    have hR_sum_ge6 : 6 ≤ ∑ v ∈ R, (H.neighborFinset v ∩ R).card := by
      have hR_all := sum_degIn_eq_twice_card_induce H C₀
      have h1 : ∀ v ∈ R, (H.neighborFinset v ∩ C₀).card = (H.neighborFinset v ∩ R).card + 1 := fun v hv => by
        have hv_mem : a ∈ H.neighborFinset v ∩ C₀ :=
          Finset.mem_inter.mpr ⟨(mem_neighborFinset H v a).mpr (ha_adj v hv).symm, haC⟩
        have h_er : (H.neighborFinset v ∩ C₀).erase a = H.neighborFinset v ∩ R := by
          dsimp [R]; ext w; simp only [Finset.mem_erase, Finset.mem_inter]; tauto
        rw [← h_er, Finset.card_erase_of_mem hv_mem]
        have hpos := Finset.card_pos.mpr ⟨a, hv_mem⟩; omega
      have ha_deg : (H.neighborFinset a ∩ C₀).card = 4 := by
        have h := degIn_add_complDegIn H haC; omega
      have hadd := Finset.add_sum_erase C₀ (fun v => (H.neighborFinset v ∩ C₀).card) haC
      change (H.neighborFinset a ∩ C₀).card + ∑ v ∈ R, (H.neighborFinset v ∩ C₀).card = _ at hadd
      have hsum_R : ∑ v ∈ R, (H.neighborFinset v ∩ C₀).card =
          ∑ v ∈ R, (H.neighborFinset v ∩ R).card + 4 := by
        calc ∑ v ∈ R, (H.neighborFinset v ∩ C₀).card
            = ∑ v ∈ R, ((H.neighborFinset v ∩ R).card + 1) := Finset.sum_congr rfl h1
          _ = ∑ v ∈ R, (H.neighborFinset v ∩ R).card + ∑ _v ∈ R, 1 := Finset.sum_add_distrib
          _ = ∑ v ∈ R, (H.neighborFinset v ∩ R).card + 4 := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hR4]
      omega
    have hx2_ex : ∃ x ∈ R, (H.neighborFinset x ∩ R).card = 2 := by
      by_contra hnone
      push Not at hnone
      have hsum4 : ∑ v ∈ R, (H.neighborFinset v ∩ R).card ≤ 4 := by
        calc ∑ v ∈ R, (H.neighborFinset v ∩ R).card ≤ ∑ _v ∈ R, 1 :=
              Finset.sum_le_sum fun v hv => by have hle := hR_le2 v hv; have hne := hnone v hv; omega
          _ = 4 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hR4]
      omega
    obtain ⟨x, hxR, hx2⟩ := hx2_ex
    obtain ⟨y, z, hyz, hNx_eq⟩ := Finset.card_eq_two.mp hx2
    have hyN : y ∈ H.neighborFinset x ∩ R := by rw [hNx_eq]; simp
    have hzN : z ∈ H.neighborFinset x ∩ R := by rw [hNx_eq]; simp
    have hyR : y ∈ R := (Finset.mem_inter.mp hyN).2
    have hzR : z ∈ R := (Finset.mem_inter.mp hzN).2
    have hxy : x ≠ y := H.ne_of_adj ((mem_neighborFinset H x y).mp (Finset.mem_inter.mp hyN).1)
    have hxz : x ≠ z := H.ne_of_adj ((mem_neighborFinset H x z).mp (Finset.mem_inter.mp hzN).1)
    have exy : H.Adj x y := (mem_neighborFinset H x y).mp (Finset.mem_inter.mp hyN).1
    have exz : H.Adj x z := (mem_neighborFinset H x z).mp (Finset.mem_inter.mp hzN).1
    have hw_card : (((R.erase x).erase y).erase z).card = 1 := by
      have hz_er : z ∈ (R.erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, hzR⟩⟩
      have hy_er : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyR⟩
      rw [Finset.card_erase_of_mem hz_er, Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxR, hR4]
    obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp hw_card
    have hw_mem : w ∈ ((R.erase x).erase y).erase z := hw_sing ▸ Finset.mem_singleton_self w
    have hwz : w ≠ z := (Finset.mem_erase.mp hw_mem).1
    have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
    have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2).1
    have hwR : w ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2).2
    have hR_eq4 : R = {x, y, z, w} := by
      refine (Finset.eq_of_subset_of_card_le (fun u hu => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h | h | h <;> rw [h] <;> assumption) ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hwx.symm]),
        Finset.card_insert_of_notMem (by simp [hyz, hwy.symm]), Finset.card_pair hwz.symm, hR4]
    obtain ⟨u, hu_nbr⟩ := Finset.card_pos.mp (by have := hR_deg_ge1 w hwR; omega : 0 < (H.neighborFinset w ∩ R).card)
    have huR : u ∈ R := (Finset.mem_inter.mp hu_nbr).2
    have ewu : H.Adj w u := (mem_neighborFinset H w u).mp (Finset.mem_inter.mp hu_nbr).1
    have huw : u ≠ w := (H.ne_of_adj ewu).symm
    have hax : a ≠ x := (Finset.mem_erase.mp hxR).1.symm
    have hay : a ≠ y := (Finset.mem_erase.mp hyR).1.symm
    have haz : a ≠ z := (Finset.mem_erase.mp hzR).1.symm
    have haw : a ≠ w := (Finset.mem_erase.mp hwR).1.symm
    have hxC : x ∈ C₀ := (Finset.mem_erase.mp hxR).2
    have hyC : y ∈ C₀ := (Finset.mem_erase.mp hyR).2
    have hzC : z ∈ C₀ := (Finset.mem_erase.mp hzR).2
    have hwC : w ∈ C₀ := (Finset.mem_erase.mp hwR).2
    rw [hR_eq4] at huR
    simp only [Finset.mem_insert, Finset.mem_singleton] at huR
    rcases huR with hux | huy | huz | h_eq
    · have hw_in : w ∈ H.neighborFinset x ∩ R := Finset.mem_inter.mpr
        ⟨(mem_neighborFinset H x w).mpr (hux ▸ ewu).symm, hwR⟩
      rw [hNx_eq] at hw_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with h | h
      · exact absurd h hwy
      · exact absurd h hwz
    · exact Or.inr ⟨a, haC, z, hzC, x, hxC, y, hyC, w, hwC,
        haz, hax, hay, haw, hxz.symm, hyz.symm, hwz.symm, hxy, hwx.symm, hwy.symm,
        ha_adj z hzR, ha_adj x hxR, ha_adj y hyR, ha_adj w hwR, exz.symm, exy, (huy ▸ ewu).symm⟩
    · exact Or.inr ⟨a, haC, y, hyC, x, hxC, z, hzC, w, hwC,
        hay, hax, haz, haw, hxy.symm, hyz, hwy.symm, hxz, hwx.symm, hwz.symm,
        ha_adj y hyR, ha_adj x hxR, ha_adj z hzR, ha_adj w hwR, exy.symm, exz, (huz ▸ ewu).symm⟩
    · exact absurd h_eq huw

/-- **Lemma C10 (`PROOF_1C_D8.md` §3):** Every 5-vertex graph with `≥ 7` edges is `K₄ + e`,
    `K₂ ∨ 3K₁`, or contains `F₁` or `F₂`. -/
theorem classify_five_vert_ge7_edges {V : Type*} [Fintype V] (H : SimpleGraph V) {C₀ : Finset V}
    (hC₀ : C₀.card = 5) (h7 : 7 ≤ (H.induce (C₀ : Set V)).edgeFinset.card) :
    IsK4Pendant H C₀ ∨ IsK2Join3K1 H C₀ ∨ ContainsF1 H C₀ ∨ ContainsF2 H C₀ := by
  have hdeg_sum := sum_degIn_eq_twice_card_induce H C₀
  have hsum25 : ∑ v ∈ C₀, (H.neighborFinset v ∩ C₀).card + ∑ v ∈ C₀, complDegIn H C₀ v + 5 = 25 := by
    calc ∑ v ∈ C₀, (H.neighborFinset v ∩ C₀).card + ∑ v ∈ C₀, complDegIn H C₀ v + 5
        = ∑ v ∈ C₀, ((H.neighborFinset v ∩ C₀).card + complDegIn H C₀ v + 1) := by
          rw [← Finset.sum_add_distrib, show (5 : ℕ) = ∑ _v ∈ C₀, 1 by
            rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hC₀], ← Finset.sum_add_distrib]
      _ = ∑ _v ∈ C₀, 5 := Finset.sum_congr rfl fun v hv => by rw [degIn_add_complDegIn H hv, hC₀]
      _ = 25 := by rw [Finset.sum_const_nat (fun _ _ => rfl), hC₀]
  have hsum20 : ∑ v ∈ C₀, complDegIn H C₀ v + 2 * (H.induce (C₀ : Set V)).edgeFinset.card = 20 := by omega
  have hcsum : ∑ v ∈ C₀, complDegIn H C₀ v ≤ 6 := by omega
  by_cases h_ge3 : ∃ e ∈ C₀, 3 ≤ complDegIn H C₀ e
  · obtain ⟨e, heC, he3⟩ := h_ge3
    exact Or.inl (classify_five_ge3_compl H hC₀ hcsum hsum20 heC he3)
  · push Not at h_ge3
    have hmax2 : ∀ v ∈ C₀, complDegIn H C₀ v ≤ 2 := fun v hv => Nat.lt_succ_iff.mp (h_ge3 v hv)
    by_cases h0 : ∃ a ∈ C₀, complDegIn H C₀ a = 0
    · obtain ⟨a, haC, ha0⟩ := h0
      rcases classify_five_has_univ H hC₀ hmax2 h7 hsum20 haC ha0 with hk2 | hf1
      · exact Or.inr (Or.inl hk2)
      · exact Or.inr (Or.inr (Or.inl hf1))
    · push Not at h0
      have hcd12 : ∀ v ∈ C₀, 1 ≤ complDegIn H C₀ v ∧ complDegIn H C₀ v ≤ 2 := fun v hv =>
        ⟨Nat.pos_of_ne_zero (h0 v hv), hmax2 v hv⟩
      have h5_le : 5 ≤ ∑ v ∈ C₀, complDegIn H C₀ v := by
        calc 5 = ∑ _v ∈ C₀, 1 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hC₀]
          _ ≤ ∑ v ∈ C₀, complDegIn H C₀ v := Finset.sum_le_sum fun v hv => (hcd12 v hv).1
      have hcsum6 : ∑ v ∈ C₀, complDegIn H C₀ v = 6 := by omega
      have he2 : ∃ e ∈ C₀, complDegIn H C₀ e = 2 := by
        by_contra hno
        push Not at hno
        have hall1 : ∑ v ∈ C₀, complDegIn H C₀ v = 5 := by
          calc ∑ v ∈ C₀, complDegIn H C₀ v = ∑ _v ∈ C₀, 1 := Finset.sum_congr rfl fun v hv => by
                have := (hcd12 v hv); have := hno v hv; omega
            _ = 5 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hC₀]
        omega
      obtain ⟨e, heC, he2⟩ := he2
      have hrest1 : ∀ v ∈ C₀.erase e, complDegIn H C₀ v = 1 := fun v hv => by
        have hve : v ≠ e := (Finset.mem_erase.mp hv).1
        have hvC : v ∈ C₀ := (Finset.mem_erase.mp hv).2
        have hsum_er : ∑ w ∈ (C₀.erase e).erase v, 1 ≤ ∑ w ∈ (C₀.erase e).erase v, complDegIn H C₀ w :=
          Finset.sum_le_sum fun w hw => (hcd12 w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2).1
        have hc3 : ((C₀.erase e).erase v).card = 3 := by
          rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem heC, hC₀]
        have hsum3 : ∑ _w ∈ (C₀.erase e).erase v, 1 = 3 := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hc3]
        have h1 := Finset.add_sum_erase C₀ (complDegIn H C₀) heC
        have h2 := Finset.add_sum_erase (C₀.erase e) (complDegIn H C₀) hv
        have := (hcd12 v hvC).1
        omega
      set N := C₀.filter fun y => y ≠ e ∧ ¬ H.Adj e y
      have hN2 : N.card = 2 := he2
      have hN_sub : N ⊆ C₀.erase e := fun y hy =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).1⟩
      have hM2 : ((C₀.erase e) \ N).card = 2 := by
        have h := Finset.card_sdiff_add_card_eq_card hN_sub
        rw [Finset.card_erase_of_mem heC, hC₀, hN2] at h
        omega
      obtain ⟨c, d, hcd, hN_eq⟩ := Finset.card_eq_two.mp hN2
      obtain ⟨a, b, hab, hM_eq⟩ := Finset.card_eq_two.mp hM2
      have hcN : c ∈ N := by rw [hN_eq]; simp
      have hdN : d ∈ N := by rw [hN_eq]; simp
      have haM : a ∈ (C₀.erase e) \ N := by rw [hM_eq]; simp
      have hbM : b ∈ (C₀.erase e) \ N := by rw [hM_eq]; simp
      have hcC : c ∈ C₀ := (Finset.mem_filter.mp hcN).1; have hdC : d ∈ C₀ := (Finset.mem_filter.mp hdN).1
      have haC : a ∈ C₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haM).1).2; have hbC : b ∈ C₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hbM).1).2
      have hae : a ≠ e := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haM).1).1; have hbe : b ≠ e := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hbM).1).1
      have hce : c ≠ e := (Finset.mem_filter.mp hcN).2.1; have hde : d ≠ e := (Finset.mem_filter.mp hdN).2.1
      have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp haM).2 (h ▸ hcN); have had : a ≠ d := fun h => (Finset.mem_sdiff.mp haM).2 (h ▸ hdN)
      have hbc : b ≠ c := fun h => (Finset.mem_sdiff.mp hbM).2 (h ▸ hcN); have hbd : b ≠ d := fun h => (Finset.mem_sdiff.mp hbM).2 (h ▸ hdN)
      have eae : H.Adj a e := by by_contra hn; exact (Finset.mem_sdiff.mp haM).2 (Finset.mem_filter.mpr ⟨haC, hae, fun h => hn h.symm⟩)
      have ebe : H.Adj b e := by by_contra hn; exact (Finset.mem_sdiff.mp hbM).2 (Finset.mem_filter.mpr ⟨hbC, hbe, fun h => hn h.symm⟩)
      have hnc : ¬ H.Adj c e := fun h => (Finset.mem_filter.mp hcN).2.2 h.symm
      have hnd : ¬ H.Adj d e := fun h => (Finset.mem_filter.mp hdN).2.2 h.symm
      have hc1 := hrest1 c (hN_sub hcN); have hd1 := hrest1 d (hN_sub hdN)
      exact Or.inr (Or.inr (Or.inr ⟨a, haC, b, hbC, c, hcC, d, hdC, e, heC,
        hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
        (compl_adj_of_eq_one H heC haC hce.symm hac hae.symm hnc hc1).symm,
        (compl_adj_of_eq_one H heC haC hde.symm had hae.symm hnd hd1).symm, eae,
        (compl_adj_of_eq_one H heC hbC hce.symm hbc hbe.symm hnc hc1).symm,
        (compl_adj_of_eq_one H heC hbC hde.symm hbd hbe.symm hnd hd1).symm, ebe,
        compl_adj_of_eq_one H heC hdC hce.symm hcd.symm hde.symm hnc hc1⟩))

end LD8
