/-
  `LD8/CaseU5_N43.lean`: Barrier 4 (`P8-D`) `|B| ≥ 2` Subcases 2.1 (`|N| = 4`) and 2.2 (`|N| = 3`)
  (`PROOF_1C_D8.md` §5.2, upfront `MAJOR-1` split).
-/

import LD8.CaseU5_SumExact

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

/-- `(P3W)` pattern in `U` for `|U| = 5`: `c ∈ B` and distinct `u, v ∈ N_{overline{G[U]}}(c)`
    with `f u ≤ f v` and `max (f c) (f u) + max (f c) (f v) ≤ d_c + 5`. -/
def HasU5P3W {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (ex : V → ℕ) : Prop :=
  ∃ c ∈ U.filter (fun x => 2 ≤ complDegIn G U x),
    ∃ u ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y),
    ∃ v ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y),
      u ≠ v ∧
      (G.neighborFinset u ∩ U).card + ex u ≤ (G.neighborFinset v ∩ U).card + ex v ∧
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset u ∩ U).card + ex u) +
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset v ∩ U).card + ex v) ≤
      (G.neighborFinset c ∩ U).card + 5

/-- `(P3U)` pattern in `U` for `|U| = 5`: pairwise distinct `u, a, w, b ∈ U` with `a-w-b`,
    `u` non-adjacent to `a, b`, `max (f u) (f a) ≤ 5`, `max (f u) (f b) ≤ 6`. -/
def HasU5P3U {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (ex : V → ℕ) : Prop :=
  ∃ u ∈ U, ∃ a ∈ U, ∃ w ∈ U, ∃ b ∈ U,
    u ≠ a ∧ u ≠ w ∧ u ≠ b ∧ a ≠ w ∧ a ≠ b ∧ w ≠ b ∧
    G.Adj a w ∧ G.Adj w b ∧ ¬ G.Adj u a ∧ ¬ G.Adj u b ∧
    max ((G.neighborFinset u ∩ U).card + ex u) ((G.neighborFinset a ∩ U).card + ex a) ≤ 5 ∧
    max ((G.neighborFinset u ∩ U).card + ex u) ((G.neighborFinset b ∩ U).card + ex b) ≤ 6

/-- Helper: if `x ≠ y` in `A` are non-adjacent, then `2 ≤ nonEdgeCount G A A`. -/
lemma two_le_nonEdgeCount_of_nonAdj {V : Type*} (G : SimpleGraph V) {A : Finset V}
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    2 ≤ nonEdgeCount G A A := by
  have hsub : ({x, y} : Finset V) ⊆ A := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsum_le :
      ∑ z ∈ ({x, y} : Finset V), (A.filter fun w => w ≠ z ∧ ¬ G.Adj z w).card ≤
        nonEdgeCount G A A :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hsum_le
  have hy_pos : 1 ≤ (A.filter fun w => w ≠ x ∧ ¬ G.Adj x w).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hne.symm, hnadj⟩⟩
  have hx_pos : 1 ≤ (A.filter fun w => w ≠ y ∧ ¬ G.Adj y w).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hne, fun h => hnadj h.symm⟩⟩
  omega

/-- **Lemma C17 Case 2 Subcase 2.1 (`PROOF_1C_D8.md` §5.2):** `|N| = 4` (`d_c = 0, R = ∅`). -/
theorem u5_case_B_ge2_N4 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x) (hec : ex c ≤ 1)
    (hN4 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 4)
    (hNoP3W : ¬ HasU5P3W G U ex) (hNoP3U : ¬ HasU5P3U G U ex) :
    False := by
  set N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
  set R := (U.erase c) \ N
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  have hN_sub : N ⊆ U.erase c := fun y hy =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).1⟩
  have hN_eq_er : N = U.erase c :=
    Finset.eq_of_subset_of_card_le hN_sub (by rw [Finset.card_erase_of_mem hcU, hU, hN4])
  have hR_empty : R = ∅ := by change (U.erase c) \ N = ∅; rw [hN_eq_er, sdiff_self]; rfl
  have hbound := u5_compl_nbr_sum_bound_exact G hU hmG_sum he_le hcU
  change 2 * (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + 2 * ex c +
      2 * (∑ r ∈ R, ex r) + nonEdgeCount G N N + 2 ≤ 8 * N.card + nonEdgeCount G R R at hbound
  have hRR0 : nonEdgeCount G R R = 0 := by rw [hR_empty]; unfold nonEdgeCount; simp
  have hR_sum0 : ∑ r ∈ R, ex r = 0 := by rw [hR_empty, Finset.sum_empty]
  rw [hN4, hRR0, hR_sum0] at hbound
  let f : V → ℕ := fun x => (G.neighborFinset x ∩ U).card + ex x
  have hdc : (G.neighborFinset c ∩ U).card = 0 := by
    have h := degIn_add_complDegIn G hcU
    change (G.neighborFinset c ∩ U).card + N.card + 1 = U.card at h
    omega
  have hfc_eq : f c = ex c := by dsimp [f]; rw [hdc, zero_add]
  have hsum_le15 : (∑ x ∈ N, f x) + ex c ≤ 15 := by dsimp [f]; omega
  obtain ⟨a, ha, b, hb, hab, hfab, hmin_rest⟩ := exists_two_min_image N f (by omega : 2 ≤ N.card)
  have her_card : ((N.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hN4]
  obtain ⟨p₃, hp₃_er, p₄, hp₄_er, hp34⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((N.erase a).erase b).card)
  have hp₃b : p₃ ≠ b := (Finset.mem_erase.mp hp₃_er).1
  have hp₃a : p₃ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃_er).2).1
  have hp₃N : p₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃_er).2).2
  have hp₄b : p₄ ≠ b := (Finset.mem_erase.mp hp₄_er).1
  have hp₄a : p₄ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₄_er).2).1
  have hp₄N : p₄ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₄_er).2).2
  have hord34 : ∃ x₃ x₄ : V, x₃ ∈ N ∧ x₄ ∈ N ∧ x₃ ≠ a ∧ x₃ ≠ b ∧ x₄ ≠ a ∧ x₄ ≠ b ∧
      x₃ ≠ x₄ ∧ f b ≤ f x₃ ∧ f x₃ ≤ f x₄ ∧ f a + f b + f x₃ + f x₄ ≤ ∑ x ∈ N, f x := by
    have hsum4 : f a + f b + f p₃ + f p₄ ≤ ∑ x ∈ N, f x := by
      have hsub : ({a, b, p₃, p₄} : Finset V) ⊆ N := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4 : ∑ x ∈ ({a, b, p₃, p₄} : Finset V), f x = f a + f b + f p₃ + f p₄ := by
        rw [Finset.sum_insert (by simp [hab, hp₃a.symm, hp₄a.symm]),
          Finset.sum_insert (by simp [hp₃b.symm, hp₄b.symm]), Finset.sum_pair hp34]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := f) hsub
      omega
    by_cases hle : f p₃ ≤ f p₄
    · exact ⟨p₃, p₄, hp₃N, hp₄N, hp₃a, hp₃b, hp₄a, hp₄b, hp34,
        hmin_rest p₃ hp₃N hp₃a hp₃b, hle, hsum4⟩
    · exact ⟨p₄, p₃, hp₄N, hp₃N, hp₄a, hp₄b, hp₃a, hp₃b, hp34.symm,
        hmin_rest p₄ hp₄N hp₄a hp₄b, by omega, by omega⟩
  obtain ⟨x₃, x₄, hx₃N, hx₄N, hx₃a, hx₃b, hx₄a, hx₄b, hx34, hfbx₃, hx34_le, hsum4⟩ := hord34
  have hMaMb : 6 ≤ max (f c) (f a) + max (f c) (f b) := by
    by_contra hlt
    exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by dsimp [f] at *; omega⟩
  have hfc_le_fa : f c ≤ f a := by omega
  have htight : 2 ≤ f a ∧ f a ≤ 3 ∧ 3 ≤ f b ∧ f b ≤ 4 ∧ 3 ≤ f x₃ ∧ f x₃ ≤ 4 ∧ f x₄ ≤ 6 := by
    omega
  have hN_eq4 : N = {a, b, x₃, x₄} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hab, hx₃a.symm, hx₄a.symm]),
      Finset.card_insert_of_notMem (by simp [hx₃b.symm, hx₄b.symm]),
      Finset.card_insert_of_notMem (by simp [hx34]), Finset.card_singleton, hN4]
  have hf_le_6 : ∀ z ∈ N, f z ≤ 6 := fun z hz => by
    rw [hN_eq4] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  have hf_min_le4 : ∀ u v : V, u ∈ N → v ∈ N → u ≠ v → f u ≤ f v → f u ≤ 4 := by
    intro u v hu hv huv hfuv
    by_cases hux4 : u = x₄
    · have hv3 : v ∈ ({a, b, x₃} : Finset V) := by
        rw [hN_eq4] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> [tauto; tauto; tauto; exact absurd hux4 huv]
      have hfv4 : f v ≤ 4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | rfl <;> omega
      omega
    · have hu3 : u ∈ ({a, b, x₃} : Finset V) := by
        rw [hN_eq4] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl <;> [tauto; tauto; tauto; exact absurd rfl hux4]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
      rcases hu3 with rfl | rfl | rfl <;> omega
  have hdw_le1 : ∀ w ∈ N, (G.neighborFinset w ∩ U).card ≤ 1 := by
    intro w hwN
    by_contra hge2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ U).card)
    have hu_mem := Finset.mem_inter.mp hu
    have hv_mem := Finset.mem_inter.mp hv
    have huw_adj : G.Adj u w := ((G.mem_neighborFinset w u).mp hu_mem.1).symm
    have hvw_adj : G.Adj w v := (G.mem_neighborFinset w v).mp hv_mem.1
    have huw : u ≠ w := G.ne_of_adj huw_adj
    have hvw : w ≠ v := G.ne_of_adj hvw_adj
    have hw_mem := Finset.mem_filter.mp hwN
    have hu_ne_c : u ≠ c := fun h => hw_mem.2.2 (h ▸ huw_adj)
    have hv_ne_c : v ≠ c := fun h => hw_mem.2.2 (h ▸ hvw_adj.symm)
    have huN : u ∈ N := hN_eq_er ▸ Finset.mem_erase.mpr ⟨hu_ne_c, hu_mem.2⟩
    have hvN : v ∈ N := hN_eq_er ▸ Finset.mem_erase.mpr ⟨hv_ne_c, hv_mem.2⟩
    have hu_mem' := Finset.mem_filter.mp huN
    have hv_mem' := Finset.mem_filter.mp hvN
    by_cases hfuv : f u ≤ f v
    · have hfu4 := hf_min_le4 u v huN hvN huv hfuv
      have hfv6 := hf_le_6 v hvN
      exact hNoP3U ⟨c, hcU, u, hu_mem.2, w, hw_mem.1, v, hv_mem.2,
        hu_ne_c.symm, hw_mem.2.1.symm, hv_ne_c.symm, huw, huv, hvw,
        huw_adj, hvw_adj, hu_mem'.2.2, hv_mem'.2.2,
        by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
    · have hfvu4 := hf_min_le4 v u hvN huN huv.symm (by omega)
      have hfu6 := hf_le_6 u huN
      exact hNoP3U ⟨c, hcU, v, hv_mem.2, w, hw_mem.1, u, hu_mem.2,
        hv_ne_c.symm, hw_mem.2.1.symm, hu_ne_c.symm, hvw.symm, huv.symm, huw.symm,
        hvw_adj.symm, huw_adj.symm, hv_mem'.2.2, hu_mem'.2.2,
        by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
  have hsum_degU : ∑ x ∈ U, (G.neighborFinset x ∩ U).card ≤ 4 := by
    rw [← Finset.add_sum_erase U (fun x => (G.neighborFinset x ∩ U).card) hcU, ← hN_eq_er, hdc,
      zero_add]
    calc
      ∑ x ∈ N, (G.neighborFinset x ∩ U).card ≤ ∑ _x ∈ N, 1 := Finset.sum_le_sum hdw_le1
      _ = 4 := by rw [Finset.sum_const_nat (fun _ _ => rfl), hN4, mul_one]
  have hsum_dc : (∑ x ∈ U, (G.neighborFinset x ∩ U).card) +
      (∑ x ∈ U, complDegIn G U x) + U.card = 5 * U.card := by
    calc
      (∑ x ∈ U, (G.neighborFinset x ∩ U).card) + (∑ x ∈ U, complDegIn G U x) + U.card
          = ∑ x ∈ U, ((G.neighborFinset x ∩ U).card + complDegIn G U x + 1) := by
        conv_lhs =>
          rw [← Finset.sum_add_distrib, show U.card = ∑ _x ∈ U, 1 by simp, ← Finset.sum_add_distrib]
      _ = ∑ _x ∈ U, U.card := Finset.sum_congr rfl fun x hx => degIn_add_complDegIn G hx
      _ = 5 * U.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), hU, Nat.mul_comm]
  have hex_N : ∑ x ∈ N, ex x ≤ ∑ x ∈ U, ex x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ U)
  have hd_N : ∑ x ∈ N, (G.neighborFinset x ∩ U).card ≤ ∑ x ∈ U, (G.neighborFinset x ∩ U).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ U)
  have hf_sum_eq : ∑ x ∈ N, f x = (∑ x ∈ N, (G.neighborFinset x ∩ U).card) + ∑ x ∈ N, ex x :=
    Finset.sum_add_distrib
  omega

/-- **Lemma C17 Case 2 Subcase 2.2 (`PROOF_1C_D8.md` §5.2):** `|N| = 3` (`d_c = 1, R = {r}`). -/
theorem u5_case_B_ge2_N3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v)
    (hec : ex c ≤ 1)
    (hN3 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 3)
    (hNoP3W : ¬ HasU5P3W G U ex) (hNoP3U : ¬ HasU5P3U G U ex) :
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
  have hRR0 : nonEdgeCount G R R = 0 := by
    have h := nonEdgeCount_self_le G R
    rw [hR_card] at h
    omega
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
  have hMaMb : 7 ≤ max (f c) (f a) + max (f c) (f b) := by
    by_contra hlt
    exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by dsimp [f] at *; omega⟩
  have hfa_ge_hec : ex c ≤ f a := by
    by_contra hlt
    have hec1 : ex c = 1 := by omega
    have hfa0 : f a = 0 := by omega
    have haU : a ∈ U := (Finset.mem_filter.mp ha).1
    have hda0 : (G.neighborFinset a ∩ U).card = 0 := by dsimp [f] at hfa0; omega
    have hea0 : ex a = 0 := by dsimp [f] at hfa0; omega
    have ha_dbar : complDegIn G U a = 4 := by
      have h := degIn_add_complDegIn G haU; rw [hU] at h; omega
    have haB : a ∈ U.filter fun x => 2 ≤ complDegIn G U x := Finset.mem_filter.mpr ⟨haU, by omega⟩
    have hmin := hc_min a haB
    omega
  have hvals : f a = 3 ∧ f b = 4 ∧ f x₃ = 4 ∧ ex c = 0 ∧ nonEdgeCount G N N ≤ 1 := by
    dsimp [f] at *; omega
  have hNN0 : nonEdgeCount G N N = 0 := by
    by_contra hne0
    obtain ⟨x, hx, y, hy, hxy, hnadj⟩ :
        ∃ x ∈ N, ∃ y ∈ N, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hall
      push Not at hall
      exact hne0 ((nonEdgeCount_eq_zero_iff G N).mpr hall)
    have h2 := two_le_nonEdgeCount_of_nonAdj G hx hy hxy hnadj
    omega
  have hN_adj : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → G.Adj x y := (nonEdgeCount_eq_zero_iff G N).mp hNN0
  have ha_mem := Finset.mem_filter.mp ha
  have hb_mem := Finset.mem_filter.mp hb
  have hx3_mem := Finset.mem_filter.mp hx₃N
  exact hNoP3U ⟨c, hcU, a, ha_mem.1, x₃, hx3_mem.1, b, hb_mem.1,
    ha_mem.2.1.symm, hx3_mem.2.1.symm, hb_mem.2.1.symm, hx₃a.symm, hab, hx₃b,
    hN_adj a ha x₃ hx₃N hx₃a.symm, hN_adj x₃ hx₃N b hb hx₃b,
    ha_mem.2.2, hb_mem.2.2, by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩

end LD8
