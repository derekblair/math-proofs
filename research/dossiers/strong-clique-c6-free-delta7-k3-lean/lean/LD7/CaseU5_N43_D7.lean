/-
  `LD7/CaseU5_N43_D7.lean`: Barrier 1 (`|U| = 5`, `Δ ≥ 7`) algebraic definitions (`HasU5P3W_d7`,
  `HasU5P3U_d7`, `HasU52K2_d7`), shared `nonEdgeCount` helpers, and Lemma D2 Subcase 1 (`|N| = 4`)
  (`PROOF_1D_D7.md` §2.2). Subcase 2 (`|N| = 3`) is split into `LD7/CaseU5_N3_D7.lean` to keep
  all modules `≤ 420` LOC. Forks `two_le_nonEdgeCount_of_nonAdj` from `LD8/CaseU5_N43.lean:35-50`.
-/

import LD7.Common2K2
import LD8.CaseU5_SumExact

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10 LD8

/-- `(P3W₇)` pattern in `U` for `|U| = 5`: `c ∈ B` and distinct `u, v ∈ N_{overline{G[U]}}(c)`
    with `f u ≤ f v` and `max (f c) (f u) + max (f c) (f v) ≤ d_c + 4`. -/
def HasU5P3W_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (ex : V → ℕ) : Prop :=
  ∃ c ∈ U.filter (fun x => 2 ≤ complDegIn G U x),
    ∃ u ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y),
    ∃ v ∈ U.filter (fun y => y ≠ c ∧ ¬ G.Adj c y),
      u ≠ v ∧
      (G.neighborFinset u ∩ U).card + ex u ≤ (G.neighborFinset v ∩ U).card + ex v ∧
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset u ∩ U).card + ex u) +
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset v ∩ U).card + ex v) ≤
      (G.neighborFinset c ∩ U).card + 4

/-- `(P3U₇)` pattern in `U` for `|U| = 5`: pairwise distinct `u, a, w, b ∈ U` with `a-w-b`,
    `u` non-adjacent to `a, b`, `max (f u) (f a) ≤ 4`, `max (f u) (f b) ≤ 5`. -/
def HasU5P3U_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (ex : V → ℕ) : Prop :=
  ∃ u ∈ U, ∃ a ∈ U, ∃ w ∈ U, ∃ b ∈ U,
    u ≠ a ∧ u ≠ w ∧ u ≠ b ∧ a ≠ w ∧ a ≠ b ∧ w ≠ b ∧
    G.Adj a w ∧ G.Adj w b ∧ ¬ G.Adj u a ∧ ¬ G.Adj u b ∧
    max ((G.neighborFinset u ∩ U).card + ex u) ((G.neighborFinset a ∩ U).card + ex a) ≤ 4 ∧
    max ((G.neighborFinset u ∩ U).card + ex u) ((G.neighborFinset b ∩ U).card + ex b) ≤ 5

/-- `(2K2₇)` pattern in `U` for `|U| = 5`: pairwise distinct `a₁, b₁, a₂, b₂ ∈ U` with
    `a₁-b₁`, `a₂-b₂`, `¬Adj a₁ a₂`, `¬Adj b₁ b₂`, `max (f a₁) (f a₂) ≤ 4`, `max (f b₁) (f b₂) ≤ 5`. -/
def HasU52K2_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) (ex : V → ℕ) : Prop :=
  ∃ a₁ ∈ U, ∃ b₁ ∈ U, ∃ a₂ ∈ U, ∃ b₂ ∈ U,
    a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₂ ≠ b₂ ∧
    G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ ¬ G.Adj a₁ a₂ ∧ ¬ G.Adj b₁ b₂ ∧
    max ((G.neighborFinset a₁ ∩ U).card + ex a₁) ((G.neighborFinset a₂ ∩ U).card + ex a₂) ≤ 4 ∧
    max ((G.neighborFinset b₁ ∩ U).card + ex b₁) ((G.neighborFinset b₂ ∩ U).card + ex b₂) ≤ 5

/-- Forked from `LD8/CaseU5_N43.lean:35-50`: one non-edge in `A` gives `2 ≤ nonEdgeCount G A A`. -/
lemma two_le_nonEdgeCount_of_nonAdj_d7 {V : Type*} (G : SimpleGraph V) {A : Finset V}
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

/-- Each vertex `w ∈ A` contributes `2 * complDegIn G A w` to `nonEdgeCount G A A`. -/
lemma two_mul_complDegIn_le_nonEdgeCount {V : Type*} (G : SimpleGraph V) {A : Finset V}
    {w : V} (hw : w ∈ A) :
    2 * complDegIn G A w ≤ nonEdgeCount G A A := by
  let M := A.filter fun y => y ≠ w ∧ ¬ G.Adj w y
  have hM_sub : M ⊆ A := Finset.filter_subset _ A
  have hwM : w ∉ M := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hsub : insert w M ⊆ A := Finset.insert_subset_iff.mpr ⟨hw, hM_sub⟩
  have hsum_le :
      ∑ z ∈ insert w M, (A.filter fun y => y ≠ z ∧ ¬ G.Adj z y).card ≤ nonEdgeCount G A A :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hwM] at hsum_le
  have hge1 : ∀ y ∈ M, 1 ≤ (A.filter fun z => z ≠ y ∧ ¬ G.Adj y z).card := fun y hy => by
    have hy' := Finset.mem_filter.mp hy
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hy'.2.1.symm, fun h => hy'.2.2 h.symm⟩⟩
  have hM_sum : M.card ≤ ∑ y ∈ M, (A.filter fun z => z ≠ y ∧ ¬ G.Adj y z).card := by
    calc M.card = ∑ _y ∈ M, 1 := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
      _ ≤ ∑ y ∈ M, (A.filter fun z => z ≠ y ∧ ¬ G.Adj y z).card := Finset.sum_le_sum hge1
  unfold complDegIn
  change 2 * M.card ≤ nonEdgeCount G A A
  dsimp only [M] at hsum_le hM_sum ⊢
  omega

private lemma N4_twoK2_from_one_reg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U N : Finset V} {ex : V → ℕ} (hN_sub : N ⊆ U) (hN4 : N.card = 4)
    (hf4 : ∀ z ∈ N, (G.neighborFinset z ∩ U).card + ex z ≤ 4)
    (hdw1 : ∀ w ∈ N, (G.neighborFinset w ∩ N).card = 1)
    {a : V} (ha : a ∈ N) :
    HasU52K2_d7 G U ex := by
  obtain ⟨v₁, hv₁_mem⟩ := Finset.card_eq_one.mp (hdw1 a ha)
  have hv₁_in : v₁ ∈ G.neighborFinset a ∩ N := hv₁_mem ▸ Finset.mem_singleton_self v₁
  have hav₁ : G.Adj a v₁ := (G.mem_neighborFinset a v₁).mp (Finset.mem_inter.mp hv₁_in).1
  have hv₁N : v₁ ∈ N := (Finset.mem_inter.mp hv₁_in).2
  have hav1_ne : a ≠ v₁ := G.ne_of_adj hav₁
  have hR2_card : ((N.erase a).erase v₁).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hav1_ne.symm, hv₁N⟩),
      Finset.card_erase_of_mem ha, hN4]
  obtain ⟨u₂, v₂, hu2v2, hR2_eq⟩ := Finset.card_eq_two.mp hR2_card
  have hu₂_er : u₂ ∈ (N.erase a).erase v₁ := hR2_eq ▸ Finset.mem_insert_self u₂ {v₂}
  have hv₂_er : v₂ ∈ (N.erase a).erase v₁ :=
    hR2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
  have hu2v1 : u₂ ≠ v₁ := (Finset.mem_erase.mp hu₂_er).1
  have hu2a : u₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂_er).2).1
  have hu2N : u₂ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂_er).2).2
  have hv2v1 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂_er).1
  have hv2a : v₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₂_er).2).1
  have hv2N : v₂ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₂_er).2).2
  have hv₁_nbr_eq : G.neighborFinset v₁ ∩ N = {a} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hdw1 v₁ hv₁N)
    have ha_in : a ∈ G.neighborFinset v₁ ∩ N :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ a).mpr hav₁.symm, ha⟩
    rw [hz, Finset.mem_singleton] at ha_in
    rw [hz, ← ha_in]
  obtain ⟨w, hw_sing⟩ := Finset.card_eq_one.mp (hdw1 u₂ hu2N)
  have hw_in : w ∈ G.neighborFinset u₂ ∩ N := hw_sing ▸ Finset.mem_singleton_self w
  have hu2w : G.Adj u₂ w := (G.mem_neighborFinset u₂ w).mp (Finset.mem_inter.mp hw_in).1
  have hwN : w ∈ N := (Finset.mem_inter.mp hw_in).2
  have hwa : w ≠ a := fun h => by
    have hu2_in : u₂ ∈ G.neighborFinset a ∩ N :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a u₂).mpr (h ▸ hu2w).symm, hu2N⟩
    rw [hv₁_mem, Finset.mem_singleton] at hu2_in
    exact hu2v1 hu2_in
  have hwv1 : w ≠ v₁ := fun h => by
    have hu2_in : u₂ ∈ G.neighborFinset v₁ ∩ N :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ u₂).mpr (h ▸ hu2w).symm, hu2N⟩
    rw [hv₁_nbr_eq, Finset.mem_singleton] at hu2_in
    exact hu2a hu2_in
  have hw_eq_v2 : w = v₂ := by
    have hw_er : w ∈ (N.erase a).erase v₁ :=
      Finset.mem_erase.mpr ⟨hwv1, Finset.mem_erase.mpr ⟨hwa, hwN⟩⟩
    rw [hR2_eq] at hw_er
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_er
    rcases hw_er with hw_u2 | hw_v2
    · exact absurd (hw_u2 ▸ hu2w) (G.loopless.irrefl u₂)
    · exact hw_v2
  have hu2v2_adj : G.Adj u₂ v₂ := hw_eq_v2 ▸ hu2w
  have hn_au2 : ¬ G.Adj a u₂ := fun h => by
    have hu2_in : u₂ ∈ G.neighborFinset a ∩ N :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a u₂).mpr h, hu2N⟩
    rw [hv₁_mem, Finset.mem_singleton] at hu2_in
    exact hu2v1 hu2_in
  have hn_v1v2 : ¬ G.Adj v₁ v₂ := fun h => by
    have hv2_in : v₂ ∈ G.neighborFinset v₁ ∩ N :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ v₂).mpr h, hv2N⟩
    rw [hv₁_nbr_eq, Finset.mem_singleton] at hv2_in
    exact hv2a hv2_in
  have hfa := hf4 a ha; have hfv1 := hf4 v₁ hv₁N
  have hfu2 := hf4 u₂ hu2N; have hfv2 := hf4 v₂ hv2N
  exact ⟨a, hN_sub ha, v₁, hN_sub hv₁N, u₂, hN_sub hu2N, v₂, hN_sub hv2N,
    hav1_ne, hu2a.symm, hv2a.symm, hu2v1.symm, hv2v1.symm, hu2v2,
    hav₁, hu2v2_adj, hn_au2, hn_v1v2, by omega, by omega⟩

/-- **Lemma D2 Subcase 1 (`PROOF_1D_D7.md` §2.2):** `|N| = 4` (`d_c = 0, R = ∅`). -/
theorem u5_case_B_ge2_N4_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v)
    (hec : ex c ≤ 1)
    (hN4 : (U.filter fun y => y ≠ c ∧ ¬ G.Adj c y).card = 4)
    (hNoP3W : ¬ HasU5P3W_d7 G U ex) (hNoP3U : ¬ HasU5P3U_d7 G U ex)
    (hNo2K2 : ¬ HasU52K2_d7 G U ex) :
    False := by
  set N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
  set R := (U.erase c) \ N
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  have hN_subU : N ⊆ U := Finset.filter_subset _ U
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
  have hsum_le : 2 * (f a + f b + f x₃ + f x₄) + 2 * f c + nonEdgeCount G N N ≤ 30 := by
    dsimp [f] at hsum4 hfc_eq ⊢; omega
  have hMaMb : 5 ≤ max (f c) (f a) + max (f c) (f b) := by
    by_contra hlt
    exact hNoP3W ⟨c, hcB, a, ha, b, hb, hab, hfab, by dsimp [f] at *; omega⟩
  have hfc_le_fa : f c ≤ f a := by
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
  have hN_deg_eq : ∀ w ∈ N, (G.neighborFinset w ∩ N).card = (G.neighborFinset w ∩ U).card := by
    intro w hw
    have hw_mem := Finset.mem_filter.mp hw
    congr 1
    ext z
    simp only [Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hwz, hzN⟩; exact ⟨hwz, (Finset.mem_filter.mp hzN).1⟩
    · rintro ⟨hwz, hzU⟩
      refine ⟨hwz, ?_⟩
      have hzc : z ≠ c := fun h => hw_mem.2.2 (h ▸ hwz.symm)
      exact hN_eq_er ▸ Finset.mem_erase.mpr ⟨hzc, hzU⟩
  have ha_ge1 : 1 ≤ f a := by
    by_contra hlt
    have hfa0 : f a = 0 := by omega
    have hda0 : (G.neighborFinset a ∩ N).card = 0 := by
      rw [hN_deg_eq a ha]; dsimp [f] at hfa0; omega
    have hsumN := degIn_add_complDegIn G ha
    have hcd3 : complDegIn G N a = 3 := by omega
    have hne6 := two_mul_complDegIn_le_nonEdgeCount G ha
    omega
  have hfb_le4 : f b ≤ 4 := by
    by_contra hlt
    have hda_ge2 : 2 ≤ (G.neighborFinset a ∩ N).card := by
      by_contra hle1
      have hsumN := degIn_add_complDegIn G ha
      have hcd2 : 2 ≤ complDegIn G N a := by omega
      have hne4 := two_mul_complDegIn_le_nonEdgeCount G ha
      omega
    have hfa2 : 2 ≤ f a := by dsimp [f]; rw [← hN_deg_eq a ha]; omega
    omega
  -- `MINOR-1`: derive `f a ≤ 3` directly from `4 * f a ≤ 15`
  have hfa_le3 : f a ≤ 3 := by omega
  have hfx3_le4 : f x₃ ≤ 4 := by
    by_contra hgt
    have hNN0 : nonEdgeCount G N N = 0 := by omega
    have hN_adj := (nonEdgeCount_eq_zero_iff G N).mp hNN0
    have ha_mem := Finset.mem_filter.mp ha
    have hb_mem := Finset.mem_filter.mp hb
    have hx4_mem := Finset.mem_filter.mp hx₄N
    exact hNoP3U ⟨c, hcU, a, ha_mem.1, x₄, hx4_mem.1, b, hb_mem.1,
      ha_mem.2.1.symm, hx4_mem.2.1.symm, hb_mem.2.1.symm, hx₄a.symm, hab, hx₄b,
      hN_adj a ha x₄ hx₄N hx₄a.symm, hN_adj x₄ hx₄N b hb hx₄b,
      ha_mem.2.2, hb_mem.2.2, by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
  have hN_eq4 : N = {a, b, x₃, x₄} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hab, hx₃a.symm, hx₄a.symm]),
      Finset.card_insert_of_notMem (by simp [hx₃b.symm, hx₄b.symm]),
      Finset.card_insert_of_notMem (by simp [hx34]), Finset.card_singleton, hN4]
  have hfx4_le5 : f x₄ ≤ 5 := by
    by_contra hgt
    have hNN_le2 : nonEdgeCount G N N ≤ 2 := by omega
    have hcd_x4 : complDegIn G N x₄ ≤ 1 := by
      have h2 := two_mul_complDegIn_le_nonEdgeCount G hx₄N; omega
    have hdx4_ge2 : 2 ≤ (G.neighborFinset x₄ ∩ N).card := by
      have hsumN := degIn_add_complDegIn G hx₄N; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset x₄ ∩ N).card)
    have huN := (Finset.mem_inter.mp hu).2
    have hvN := (Finset.mem_inter.mp hv).2
    have hx4_mem := Finset.mem_filter.mp hx₄N
    have hu_mem := Finset.mem_filter.mp huN
    have hv_mem := Finset.mem_filter.mp hvN
    have hux4_adj : G.Adj u x₄ := ((G.mem_neighborFinset x₄ u).mp (Finset.mem_inter.mp hu).1).symm
    have hx4v_adj : G.Adj x₄ v := (G.mem_neighborFinset x₄ v).mp (Finset.mem_inter.mp hv).1
    have hux4 : u ≠ x₄ := G.ne_of_adj hux4_adj
    have hx4v : x₄ ≠ v := G.ne_of_adj hx4v_adj
    have hfu4 : f u ≤ 4 := by
      rw [hN_eq4] at huN; simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with rfl | rfl | rfl | h_eq <;> [omega; omega; omega; exact absurd h_eq hux4]
    have hfv4 : f v ≤ 4 := by
      rw [hN_eq4] at hvN; simp only [Finset.mem_insert, Finset.mem_singleton] at hvN
      rcases hvN with rfl | rfl | rfl | h_eq <;> [omega; omega; omega; exact absurd h_eq hx4v.symm]
    exact hNoP3U ⟨c, hcU, u, hu_mem.1, x₄, hx4_mem.1, v, hv_mem.1,
      hu_mem.2.1.symm, hx4_mem.2.1.symm, hv_mem.2.1.symm, hux4, huv, hx4v,
      hux4_adj, hx4v_adj, hu_mem.2.2, hv_mem.2.2,
      by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
  have hf_le_5 : ∀ z ∈ N, f z ≤ 5 := fun z hz => by
    rw [hN_eq4] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  have hf_min_le4 : ∀ u v : V, u ∈ N → v ∈ N → u ≠ v → f u ≤ f v → f u ≤ 4 := by
    intro u v hu hv huv hfuv
    by_cases hux4 : u = x₄
    · rw [hN_eq4] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact absurd hux4 huv]
    · rw [hN_eq4] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact absurd rfl hux4]
  have hdw_le1 : ∀ w ∈ N, (G.neighborFinset w ∩ N).card ≤ 1 := by
    intro w hwN
    by_contra hge2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ N).card)
    have huN := (Finset.mem_inter.mp hu).2
    have hvN := (Finset.mem_inter.mp hv).2
    have huw_adj : G.Adj u w := ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hu).1).symm
    have hvw_adj : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1
    have huw : u ≠ w := G.ne_of_adj huw_adj
    have hvw : w ≠ v := G.ne_of_adj hvw_adj
    have hw_mem := Finset.mem_filter.mp hwN
    have hu_mem := Finset.mem_filter.mp huN
    have hv_mem := Finset.mem_filter.mp hvN
    by_cases hfuv : f u ≤ f v
    · have hfu4 := hf_min_le4 u v huN hvN huv hfuv
      have hfv5 := hf_le_5 v hvN
      exact hNoP3U ⟨c, hcU, u, hu_mem.1, w, hw_mem.1, v, hv_mem.1,
        hu_mem.2.1.symm, hw_mem.2.1.symm, hv_mem.2.1.symm, huw, huv, hvw,
        huw_adj, hvw_adj, hu_mem.2.2, hv_mem.2.2,
        by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
    · have hfvu4 := hf_min_le4 v u hvN huN huv.symm (by omega)
      have hfu5 := hf_le_5 u huN
      exact hNoP3U ⟨c, hcU, v, hv_mem.1, w, hw_mem.1, u, hu_mem.1,
        hv_mem.2.1.symm, hw_mem.2.1.symm, hu_mem.2.1.symm, hvw.symm, huv.symm, huw.symm,
        hvw_adj.symm, huw_adj.symm, hv_mem.2.2, hu_mem.2.2,
        by dsimp [f] at *; omega, by dsimp [f] at *; omega⟩
  have hcd_ge2 : ∀ w ∈ N, 2 ≤ complDegIn G N w := fun w hw => by
    have h1 := hdw_le1 w hw
    have hsumN := degIn_add_complDegIn G hw
    omega
  have hNN_ge8 : 8 ≤ nonEdgeCount G N N := by
    calc 8 = ∑ _w ∈ N, 2 := by rw [Finset.sum_const_nat (fun _ _ => rfl), hN4]
      _ ≤ ∑ w ∈ N, complDegIn G N w := Finset.sum_le_sum hcd_ge2
  have hfx4_le4 : f x₄ ≤ 4 := by omega
  have hdw_eq1 : ∀ w ∈ N, (G.neighborFinset w ∩ N).card = 1 := fun w hw => by
    by_contra hne1
    have hlt1 : (G.neighborFinset w ∩ N).card = 0 := by have h := hdw_le1 w hw; omega
    have hsumN := degIn_add_complDegIn G hw
    have hcd3 : complDegIn G N w = 3 := by omega
    have her := (Finset.add_sum_erase N (complDegIn G N) hw).symm
    have her_ge : 6 ≤ ∑ z ∈ N.erase w, complDegIn G N z := by
      calc 6 = ∑ _z ∈ N.erase w, 2 := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_erase_of_mem hw, hN4]
        _ ≤ ∑ z ∈ N.erase w, complDegIn G N z :=
            Finset.sum_le_sum fun z hz => hcd_ge2 z (Finset.mem_of_mem_erase hz)
    have hne_sum : nonEdgeCount G N N = ∑ z ∈ N, complDegIn G N z := rfl
    omega
  have hf_le4_all : ∀ z ∈ N, (G.neighborFinset z ∩ U).card + ex z ≤ 4 := fun z hz => by
    rw [hN_eq4] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> dsimp [f] at * <;> omega
  exact hNo2K2 (N4_twoK2_from_one_reg G hN_subU hN4 hf_le4_all hdw_eq1 ha)

end LD7
