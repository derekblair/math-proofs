/-
  `LD8/CaseU5_SumExact.lean`: Barrier 4 (`P8-D`) exact double counting and `|B| = 1` closure
  (`PROOF_1C_D8.md` §5.1–§5.2 Case 1). Forked from `LD10/CaseU5_SumBound.lean:79–193` and
  `LD10/CaseU5_Algebra_D10.lean:16–256`, importing `LD10.CaseU5_SumBound` to reuse `nonEdgeCount`
  and `exists_two_min_image` verbatim.
-/

import LD10.CaseU5_SumBound

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

lemma nonEdgeCount_eq_zero_iff {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    nonEdgeCount G A A = 0 ↔ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y := by
  unfold nonEdgeCount
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h x hx y hy hxy
    have hcard0 : (A.filter fun z => z ≠ x ∧ ¬ G.Adj x z).card = 0 := h x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    by_contra hnadj
    exact hcard0 hy ⟨hxy.symm, hnadj⟩
  · intro h x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy ⟨hyx, hnadj⟩
    exact hnadj (h x hx y hy hyx.symm)

lemma nonEdgeCount_pair {V : Type*} (G : SimpleGraph V) {R : Finset V} {r₁ r₂ : V}
    (h12 : r₁ ≠ r₂) (hR : R = {r₁, r₂}) :
    nonEdgeCount G R R = if G.Adj r₁ r₂ then 0 else 2 := by
  rw [hR]
  unfold nonEdgeCount
  rw [Finset.sum_pair h12]
  by_cases hadj : G.Adj r₁ r₂
  · rw [if_pos hadj]
    have h1 : (({r₁, r₂} : Finset V).filter fun y => y ≠ r₁ ∧ ¬ G.Adj r₁ y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy ⟨hy1, hna⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hy1 rfl
      · exact hna hadj
    have h2 : (({r₁, r₂} : Finset V).filter fun y => y ≠ r₂ ∧ ¬ G.Adj r₂ y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy ⟨hy2, hna⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hna hadj.symm
      · exact hy2 rfl
    rw [h1, h2, Finset.card_empty]
  · rw [if_neg hadj]
    have h1 : (({r₁, r₂} : Finset V).filter fun y => y ≠ r₁ ∧ ¬ G.Adj r₁ y) = {r₂} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hy1, _⟩
        · exact absurd rfl hy1
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, h12.symm, hadj⟩
    have h2 : (({r₁, r₂} : Finset V).filter fun y => y ≠ r₂ ∧ ¬ G.Adj r₂ y) = {r₁} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hy2, _⟩
        · rfl
        · exact absurd rfl hy2
      · rintro rfl
        exact ⟨Or.inl rfl, h12, fun h => hadj h.symm⟩
    rw [h1, h2, Finset.card_singleton, Finset.card_singleton]

/-- **Lemma C16 (`PROOF_1C_D8.md` §5.1):** Exact complement-neighborhood double-counting bound
    retaining `2 * ∑ r ∈ R, ex r` and exact `nonEdgeCount G R R`. -/
theorem u5_compl_nbr_sum_bound_exact {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    let R := (U.erase c) \ N
    2 * (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + 2 * ex c +
      2 * (∑ r ∈ R, ex r) + nonEdgeCount G N N + 2 ≤
      8 * N.card + nonEdgeCount G R R := by
  intro N R
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hcN_disj : Disjoint ({c} : Finset V) N := by
    rw [Finset.disjoint_singleton_left]
    intro hcN
    exact (Finset.mem_filter.mp hcN).2.1 rfl
  have hcR_disj : Disjoint ({c} : Finset V) R := by
    rw [Finset.disjoint_singleton_left]
    intro hcR
    exact Finset.notMem_erase c U (Finset.mem_sdiff.mp hcR).1
  have hU_eq : U = {c} ∪ (N ∪ R) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_singleton, R, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · intro hyU
      by_cases hyc : y = c
      · exact Or.inl hyc
      · by_cases hyN : y ∈ N
        · exact Or.inr (Or.inl hyN)
        · exact Or.inr (Or.inr ⟨⟨hyc, hyU⟩, hyN⟩)
    · rintro (rfl | hyN | ⟨⟨_, hyU⟩, _⟩)
      · exact hc
      · exact (Finset.mem_filter.mp hyN).1
      · exact hyU
  have hc_NR_disj : Disjoint ({c} : Finset V) (N ∪ R) :=
    Finset.disjoint_union_right.mpr ⟨hcN_disj, hcR_disj⟩
  have hmG_eq : 2 * mG = nonEdgeCount G U U := by
    rw [hmG_sum]; rfl
  have hne_cc : nonEdgeCount G {c} {c} = 0 := by unfold nonEdgeCount; simp
  have hne_cN : nonEdgeCount G {c} N = N.card := by
    unfold nonEdgeCount
    rw [Finset.sum_singleton]
    have hflt : (N.filter fun y => y ≠ c ∧ ¬ G.Adj c y) = N := by
      rw [Finset.filter_eq_self]
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    rw [hflt]
  have hne_cR : nonEdgeCount G {c} R = 0 := by
    unfold nonEdgeCount
    rw [Finset.sum_singleton, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy hy_cond
    have hy_er := (Finset.mem_sdiff.mp hy).1
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy_er, hy_cond⟩)
  have hne_UU :
      nonEdgeCount G U U =
        2 * N.card + nonEdgeCount G N N + 2 * nonEdgeCount G N R + nonEdgeCount G R R := by
    conv_lhs => rw [hU_eq]
    simp only [nonEdgeCount_union_left G hc_NR_disj, nonEdgeCount_union_right G hc_NR_disj,
      nonEdgeCount_union_left G hNR_disj, nonEdgeCount_union_right G hNR_disj]
    rw [hne_cc, hne_cN, hne_cR, nonEdgeCount_comm G N {c}, hne_cN,
      nonEdgeCount_comm G R {c}, hne_cR, nonEdgeCount_comm G R N]
    omega
  have hne_NU :
      (∑ x ∈ N, complDegIn G U x) = N.card + nonEdgeCount G N N + nonEdgeCount G N R := by
    change nonEdgeCount G N U = _
    conv_lhs => rw [hU_eq]
    simp only [nonEdgeCount_union_right G hc_NR_disj, nonEdgeCount_union_right G hNR_disj]
    rw [nonEdgeCount_comm G N {c}, hne_cN]
    omega
  have hdeg_sum :
      (∑ x ∈ N, (G.neighborFinset x ∩ U).card) + (∑ x ∈ N, complDegIn G U x) = 4 * N.card := by
    calc
      (∑ x ∈ N, (G.neighborFinset x ∩ U).card) + (∑ x ∈ N, complDegIn G U x)
          = ∑ x ∈ N, ((G.neighborFinset x ∩ U).card + complDegIn G U x) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ _x ∈ N, 4 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
        have hd := degIn_add_complDegIn G hxU
        omega
      _ = 4 * N.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
  have hex_sum : (∑ x ∈ N, ex x) + ex c + (∑ r ∈ R, ex r) = ∑ x ∈ U, ex x := by
    conv_rhs => rw [hU_eq]
    rw [Finset.sum_union hc_NR_disj, Finset.sum_union hNR_disj, Finset.sum_singleton]
    omega
  have hsplit_sum :
      (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) =
        (∑ x ∈ N, (G.neighborFinset x ∩ U).card) + ∑ x ∈ N, ex x :=
    Finset.sum_add_distrib
  omega

/-- Shared `|B| ≥ 2` bound: minimizing `ex` over `B` gives `ex c ≤ 1`. -/
lemma u5_min_ex_le_one_of_B_ge_two {V : Type*} (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    {c : V} (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v) :
    ex c ≤ 1 := by
  set B := U.filter fun x => 2 ≤ complDegIn G U x
  have hB_sub : B ⊆ U := Finset.filter_subset _ U
  have hB_le5 : B.card ≤ 5 := (Finset.card_le_card hB_sub).trans (le_of_eq hU)
  let UB := U \ B
  have hUB_card : UB.card = 5 - B.card := by
    have h := Finset.card_sdiff_add_card_eq_card hB_sub
    rw [hU] at h
    change UB.card + B.card = 5 at h
    omega
  have hmG_split :
      2 * mG = nonEdgeCount G B B + nonEdgeCount G B UB + nonEdgeCount G UB U := by
    rw [hmG_sum]
    change nonEdgeCount G U U = _
    have h1 : nonEdgeCount G U U = nonEdgeCount G UB U + nonEdgeCount G B U := by
      unfold nonEdgeCount
      exact (Finset.sum_sdiff hB_sub).symm
    have h2 : nonEdgeCount G B U = nonEdgeCount G UB B + nonEdgeCount G B B := by
      rw [nonEdgeCount_comm G B U]
      unfold nonEdgeCount
      exact (Finset.sum_sdiff hB_sub).symm
    rw [h1, h2, nonEdgeCount_comm G UB B]
    omega
  have hUB_U_le : nonEdgeCount G UB U ≤ 5 - B.card := by
    unfold nonEdgeCount
    calc
      ∑ x ∈ UB, (U.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card
          ≤ ∑ _x ∈ UB, 1 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
        have hnotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
        change complDegIn G U x ≤ 1
        by_contra hgt
        exact hnotB (Finset.mem_filter.mpr ⟨hxU, by omega⟩)
      _ = 5 - B.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hUB_card]
  have hB_UB_le : nonEdgeCount G B UB ≤ 5 - B.card := by
    rw [nonEdgeCount_comm]
    have hle : nonEdgeCount G UB B ≤ nonEdgeCount G UB U := by
      unfold nonEdgeCount
      refine Finset.sum_le_sum fun x _ => Finset.card_le_card fun y hy => ?_
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hB_sub hy'.1, hy'.2⟩
    exact hle.trans hUB_U_le
  have hBB_le : nonEdgeCount G B B ≤ B.card * (B.card - 1) := nonEdgeCount_self_le G B
  have hmG_le_2B : mG ≤ 2 * B.card := by
    rcases (by omega : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5) with hB | hB | hB | hB <;>
      · rw [hB] at hBB_le hUB_U_le hB_UB_le; omega
  have hsumB : B.card * ex c ≤ ∑ v ∈ B, ex v := by
    calc
      B.card * ex c = ∑ _v ∈ B, ex c := by rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
      _ ≤ ∑ v ∈ B, ex v := Finset.sum_le_sum fun v hv => hc_min v hv
  have hsumU : ∑ v ∈ B, ex v ≤ ∑ v ∈ U, ex v := Finset.sum_le_sum_of_subset hB_sub
  by_contra hge2
  have hmul : 2 * B.card ≤ B.card * ex c := by
    calc
      2 * B.card = B.card * 2 := Nat.mul_comm _ _
      _ ≤ B.card * ex c := Nat.mul_le_mul_left B.card (by omega)
  omega

/-- **Lemma C17 Case 1 (`PROOF_1C_D8.md` §5.2):** When `|B| = 1`, `(P3U)` holds cleanly
    (even with bounds `≤ 4, ≤ 5`, valid for `Δ ≥ 7`). -/
theorem u5_case_B_card_one_p3u {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) (hB1 : (U.filter fun x => 2 ≤ complDegIn G U x) = {c}) :
    ∃ u ∈ U, ∃ a ∈ U, ∃ w ∈ U, ∃ b ∈ U,
      u ≠ a ∧ u ≠ w ∧ u ≠ b ∧ a ≠ w ∧ a ≠ b ∧ w ≠ b ∧
      G.Adj a w ∧ G.Adj w b ∧ ¬ G.Adj u a ∧ ¬ G.Adj u b ∧
      max ((G.neighborFinset u ∩ U).card + ex u) ((G.neighborFinset a ∩ U).card + ex a) ≤ 4 ∧
      max ((G.neighborFinset u ∩ U).card + ex u) ((G.neighborFinset b ∩ U).card + ex b) ≤ 5 := by
  let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
  have hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x := by
    rw [hB1]; exact Finset.mem_singleton_self c
  have hN_ge2 : 2 ≤ N.card := (Finset.mem_filter.mp hcB).2
  have hN_sub : N ⊆ U.erase c := fun y hy =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).1⟩
  have hN_le4 : N.card ≤ 4 := by
    have h := Finset.card_le_card hN_sub
    rw [Finset.card_erase_of_mem hc, hU] at h
    exact h
  have hother_le1 : ∀ x ∈ U, x ≠ c → complDegIn G U x ≤ 1 := by
    intro x hx hxc
    by_contra hgt
    have hxB : x ∈ U.filter fun z => 2 ≤ complDegIn G U z := Finset.mem_filter.mpr ⟨hx, by omega⟩
    rw [hB1, Finset.mem_singleton] at hxB
    exact hxc hxB
  have hN_deg1 : ∀ x ∈ N, complDegIn G U x = 1 ∧ (G.neighborFinset x ∩ U).card = 3 := by
    intro x hx
    have hx_mem := Finset.mem_filter.mp hx
    have hpos : 1 ≤ complDegIn G U x := Finset.card_pos.mpr
      ⟨c, Finset.mem_filter.mpr ⟨hc, hx_mem.2.1.symm, fun h => hx_mem.2.2 h.symm⟩⟩
    have hle1 := hother_le1 x hx_mem.1 hx_mem.2.1
    have hcd : complDegIn G U x = 1 := by omega
    have hsum := degIn_add_complDegIn G hx_mem.1
    omega
  have hN_adj_other : ∀ x ∈ N, ∀ y ∈ U, y ≠ c → y ≠ x → G.Adj x y := by
    intro x hx y hyU hyc hyx
    by_contra hnadj
    have hx_mem := Finset.mem_filter.mp hx
    have hsub : ({c, y} : Finset V) ⊆ U.filter fun z => z ≠ x ∧ ¬ G.Adj x z := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hc, hx_mem.2.1.symm, fun h => hx_mem.2.2 h.symm⟩
      · exact Finset.mem_filter.mpr ⟨hyU, hyx, hnadj⟩
    have h2 : ({c, y} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hyc.symm]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have h1 := (hN_deg1 x hx).1
    change (U.filter fun z => z ≠ x ∧ ¬ G.Adj x z).card = 1 at h1
    omega
  let R := (U.erase c) \ N
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hU_er : U.erase c = N ∪ R := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_union, R, Finset.mem_sdiff]
    constructor
    · intro hy; by_cases hyN : y ∈ N <;> [exact Or.inl hyN; exact Or.inr ⟨hy, hyN⟩]
    · rintro (hyN | ⟨hy_er, _⟩) <;> [exact Finset.mem_erase.mp (hN_sub hyN); exact hy_er]
  have hR_card : R.card = 4 - N.card := by
    have h := congrArg Finset.card hU_er
    rw [Finset.card_erase_of_mem hc, hU, Finset.card_union_of_disjoint hNR_disj] at h
    omega
  have hsum_dbar : 2 * mG ≤ 2 * N.card + (4 - N.card) := by
    have hsplit : ∑ x ∈ U, complDegIn G U x =
        complDegIn G U c + (∑ x ∈ N, complDegIn G U x) + ∑ x ∈ R, complDegIn G U x := by
      have h1 := (Finset.add_sum_erase U (complDegIn G U) hc).symm
      rw [hU_er, Finset.sum_union hNR_disj] at h1
      omega
    have hc_val : complDegIn G U c = N.card := rfl
    have hN_val : ∑ x ∈ N, complDegIn G U x = N.card := by
      calc
        ∑ x ∈ N, complDegIn G U x = ∑ _x ∈ N, 1 := Finset.sum_congr rfl fun x hx => (hN_deg1 x hx).1
        _ = N.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    have hR_val : ∑ x ∈ R, complDegIn G U x ≤ 4 - N.card := by
      calc
        ∑ x ∈ R, complDegIn G U x ≤ ∑ _x ∈ R, 1 := Finset.sum_le_sum fun r hr => by
          have hr_er := (Finset.mem_sdiff.mp hr).1
          exact hother_le1 r (Finset.mem_of_mem_erase hr_er) (Finset.mem_erase.mp hr_er).1
        _ = 4 - N.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, hR_card]
    omega
  have hdc : (G.neighborFinset c ∩ U).card + N.card + 1 = 5 := by
    have h := degIn_add_complDegIn G hc
    rw [hU] at h
    exact h
  obtain ⟨a, ha, b, hb, hab, hfab, hmin_rest⟩ :=
    exists_two_min_image N (fun x => (G.neighborFinset x ∩ U).card + ex x) hN_ge2
  have ha_mem := Finset.mem_filter.mp ha
  have hb_mem := Finset.mem_filter.mp hb
  have hw_pos : 0 < (((U.erase c).erase a).erase b).card := by
    have hb_er : b ∈ (U.erase c).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hb_mem.2.1, hb_mem.1⟩⟩
    have ha_er : a ∈ U.erase c := Finset.mem_erase.mpr ⟨ha_mem.2.1, ha_mem.1⟩
    rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha_er, Finset.card_erase_of_mem hc, hU]
    omega
  obtain ⟨w, hw_er⟩ := Finset.card_pos.mp hw_pos
  have hwb : w ≠ b := (Finset.mem_erase.mp hw_er).1
  have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).1
  have hwc : w ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).2).1
  have hwU : w ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_er).2).2).2
  refine ⟨c, hc, a, ha_mem.1, w, hwU, b, hb_mem.1,
    ha_mem.2.1.symm, hwc.symm, hb_mem.2.1.symm, hwa.symm, hab, hwb,
    hN_adj_other a ha w hwU hwc hwa, (hN_adj_other b hb w hwU hwc hwb).symm,
    ha_mem.2.2, hb_mem.2.2, ?_⟩
  have hda : (G.neighborFinset a ∩ U).card = 3 := (hN_deg1 a ha).2
  have hdb : (G.neighborFinset b ∩ U).card = 3 := (hN_deg1 b hb).2
  have hex_sub_N : (∑ x ∈ N, ex x) + ex c ≤ ∑ x ∈ U, ex x := by
    have h1 := Finset.sum_le_sum_of_subset (f := ex) hN_sub
    have h2 := Finset.add_sum_erase U ex hc
    omega
  rcases (by omega : N.card = 2 ∨ N.card = 3 ∨ N.card = 4) with hN2 | hN3 | hN4
  · have hsum_abc : ex a + ex b + ex c ≤ ∑ x ∈ N, ex x + ex c := by
      have hsub : ({a, b} : Finset V) ⊆ N := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hsum2 : ∑ x ∈ ({a, b} : Finset V), ex x = ex a + ex b := Finset.sum_pair hab
      have hle := Finset.sum_le_sum_of_subset (f := ex) hsub
      omega
    omega
  · have her_card : ((N.erase a).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hN3]
    obtain ⟨x₃, hx₃_er⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase a).erase b).card)
    have hx₃b : x₃ ≠ b := (Finset.mem_erase.mp hx₃_er).1
    have hx₃a : x₃ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).1
    have hx₃N : x₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).2
    have hdx₃ : (G.neighborFinset x₃ ∩ U).card = 3 := (hN_deg1 x₃ hx₃N).2
    have hfbx₃ : ex b ≤ ex x₃ := by have h := hmin_rest x₃ hx₃N hx₃a hx₃b; omega
    have hsum3 : ex a + ex b + ex x₃ ≤ ∑ x ∈ N, ex x := by
      have hsub : ({a, b, x₃} : Finset V) ⊆ N := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3sum : ∑ x ∈ ({a, b, x₃} : Finset V), ex x = ex a + ex b + ex x₃ := by
        rw [Finset.sum_insert (by simp [hab, hx₃a.symm]), Finset.sum_pair hx₃b.symm]; omega
      have hle := Finset.sum_le_sum_of_subset (f := ex) hsub
      omega
    omega
  · have her_card : ((N.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hN4]
    obtain ⟨x₃, hx₃_er, x₄, hx₄_er, hx34⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((N.erase a).erase b).card)
    have hx₃b : x₃ ≠ b := (Finset.mem_erase.mp hx₃_er).1
    have hx₃a : x₃ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).1
    have hx₃N : x₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).2
    have hx₄b : x₄ ≠ b := (Finset.mem_erase.mp hx₄_er).1
    have hx₄a : x₄ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₄_er).2).1
    have hx₄N : x₄ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₄_er).2).2
    have hdx₃ : (G.neighborFinset x₃ ∩ U).card = 3 := (hN_deg1 x₃ hx₃N).2
    have hdx₄ : (G.neighborFinset x₄ ∩ U).card = 3 := (hN_deg1 x₄ hx₄N).2
    have hfbx₃ : ex b ≤ ex x₃ := by have h := hmin_rest x₃ hx₃N hx₃a hx₃b; omega
    have hfbx₄ : ex b ≤ ex x₄ := by have h := hmin_rest x₄ hx₄N hx₄a hx₄b; omega
    have hsum4 : ex a + ex b + ex x₃ + ex x₄ ≤ ∑ x ∈ N, ex x := by
      have hsub : ({a, b, x₃, x₄} : Finset V) ⊆ N := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4sum : ∑ x ∈ ({a, b, x₃, x₄} : Finset V), ex x = ex a + ex b + ex x₃ + ex x₄ := by
        rw [Finset.sum_insert (by simp [hab, hx₃a.symm, hx₄a.symm]),
          Finset.sum_insert (by simp [hx₃b.symm, hx₄b.symm]), Finset.sum_pair hx34]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := ex) hsub
      omega
    omega

end LD8
