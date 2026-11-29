/-
  `LD3/CaseU5_Accounting.lean`: Decoupled Step 4 vertex-cover accounting at `|U| = 5`
  (`PROOF_1A.md` §7.1), Case 7A (`Δ(overline{G[U]}) ≤ 1` explicit 4-edge Hamiltonian path —
  zero Ore's theorem, §7.2), and single-inequality `P3_weak_C6` trigger (`Lemma 7.3`).
-/

import LD3.CommonC6
import LD3.TutteBergeEasy

namespace LD3

open scoped Classical
open SimpleGraph CCKP43

/-- Complement degree of `x ∈ U` inside `U`: `dbar_G U x = |{y ∈ U | y ≠ x ∧ ¬ G.Adj x y}|`. -/
noncomputable def complDegIn {V : Type*} (G : SimpleGraph V) (U : Finset V) (x : V) : ℕ :=
  (U.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card

lemma degIn_add_complDegIn {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V} {x : V}
    (hx : x ∈ U) :
    (G.neighborFinset x ∩ U).card + complDegIn G U x + 1 = U.card := by
  let A := G.neighborFinset x ∩ U
  let B := U.filter fun y => y ≠ x ∧ ¬ G.Adj x y
  let C : Finset V := {x}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    have hadj := (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hyA).1
    exact (Finset.mem_filter.mp hyB).2.2 hadj
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_singleton_right]
    intro hyA
    exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp hyA).1)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_singleton_right]
    intro hyB
    exact (Finset.mem_filter.mp hyB).2.1 rfl
  have hunion : U = A ∪ (B ∪ C) := by
    ext y
    simp only [A, B, C, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hyU
      by_cases hyx : y = x
      · exact Or.inr (Or.inr hyx)
      · by_cases hadj : G.Adj x y
        · exact Or.inl ⟨hadj, hyU⟩
        · exact Or.inr (Or.inl ⟨hyU, hyx, hadj⟩)
    · rintro (⟨_, hyU⟩ | ⟨hyU, _⟩ | rfl) <;> assumption
  conv_rhs => rw [hunion]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
    Finset.card_union_of_disjoint hBC, Finset.card_singleton]
  rfl

/-- **Lemma 7.1 (`PROOF_1A.md`, decoupled Finding F5):**
    Exact accounting for ANY `5`-vertex cover `U` of `H` (`delGraph H U` edgeless). -/
theorem step4_u5_accounting {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hdel0 : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card = 0) :
    let H := edgeInducedGraph G S hS.1
    let I := Finset.univ \ U
    let dx := fun x => (G.neighborFinset x ∩ U).card
    let rxI := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ I).card
    let ex := fun x => (Δ - G.degree x) + rxI x
    let eGU := (G.induce (U : Set V)).edgeFinset.card
    let eHU := (H.induce (U : Set V)).edgeFinset.card
    let mG := 10 - eGU
    let m_ex := eGU - eHU
    eHU ≤ eGU ∧ eGU ≤ 10 ∧
    (∀ x ∈ U, (G.neighborFinset x ∩ I).card + dx x ≤ Δ) ∧
    (∀ x ∈ U, (H.neighborFinset x ∩ I).card + dx x + ex x = Δ) ∧
    S.card + 10 + m_ex + (∑ x ∈ U, ex x) = 5 * Δ + mG ∧
    2 * mG = ∑ x ∈ U, complDegIn G U x := by
  intro H I dx rxI ex eGU eHU mG m_ex
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hnbr_sub : ∀ x : V, H.neighborFinset x ⊆ G.neighborFinset x := fun x y hy =>
    (G.mem_neighborFinset x y).mpr (hH_le ((H.mem_neighborFinset x y).mp hy))
  have heHU_le : eHU ≤ eGU := by
    refine Finset.card_le_card (SimpleGraph.edgeFinset_mono ?_)
    intro a b hab
    exact hH_le hab
  have heGU_le : eGU ≤ 10 := by
    have hk2 : eGU ≤ (Fintype.card (U : Set V)).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    have hcard_coe : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
    rw [hcard_coe, hU] at hk2
    have h52 : Nat.choose 5 2 = 10 := by decide
    omega
  have hpart_set : ∀ (N : Finset V), N.card = (N ∩ U).card + (N ∩ I).card := by
    intro N
    have hUI : Disjoint (N ∩ U) (N ∩ I) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have heq : N = (N ∩ U) ∪ (N ∩ I) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, I, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    conv_lhs => rw [heq]
    exact Finset.card_union_of_disjoint hUI
  have hG_deg_split : ∀ x : V, G.degree x = dx x + (G.neighborFinset x ∩ I).card := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact hpart_set (G.neighborFinset x)
  have hSub_split : ∀ (x : V) (A : Finset V),
      (G.neighborFinset x ∩ A).card =
        (H.neighborFinset x ∩ A).card + ((G.neighborFinset x \ H.neighborFinset x) ∩ A).card := by
    intro x A
    have hsub : H.neighborFinset x ∩ A ⊆ G.neighborFinset x ∩ A :=
      Finset.inter_subset_inter_right (hnbr_sub x)
    have hsdiff : (G.neighborFinset x ∩ A) \ (H.neighborFinset x ∩ A) =
        (G.neighborFinset x \ H.neighborFinset x) ∩ A := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hsum := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff] at hsum
    omega
  have hS_ub : ∀ x ∈ U, (G.neighborFinset x ∩ I).card + dx x ≤ Δ := fun x _ => by
    have hd := hdeg x
    have hsp := hG_deg_split x
    omega
  have hN_eq : ∀ x ∈ U, (H.neighborFinset x ∩ I).card + dx x + ex x = Δ := fun x _ => by
    have hd := hdeg x
    have hsp := hG_deg_split x
    have hI := hSub_split x I
    dsimp [ex, rxI]
    omega
  have hsum_degH :
      (∑ x ∈ U, H.degree x) + (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) +
        (∑ x ∈ U, ex x) = 5 * Δ := by
    have hpt : ∀ x ∈ U,
        H.degree x + ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card + ex x = Δ := by
      intro x _
      have hHsp : H.degree x =
          (H.neighborFinset x ∩ U).card + (H.neighborFinset x ∩ I).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact hpart_set (H.neighborFinset x)
      have hU_sp := hSub_split x U
      have hI_sp := hSub_split x I
      have hGsp := hG_deg_split x
      have hd := hdeg x
      dsimp [ex, rxI, dx] at *
      omega
    calc
      (∑ x ∈ U, H.degree x) +
          (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) +
          (∑ x ∈ U, ex x)
          = ∑ x ∈ U, (H.degree x +
              ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card + ex x) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = ∑ _x ∈ U, Δ := Finset.sum_congr rfl hpt
      _ = 5 * Δ := by rw [Finset.sum_const_nat (fun _ _ => rfl), hU, Nat.mul_comm]
  have hind_deg : ∀ (F : SimpleGraph V),
      (∑ x ∈ U, (F.neighborFinset x ∩ U).card) = 2 * (F.induce (U : Set V)).edgeFinset.card := by
    intro F
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (F.induce (U : Set V))]
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
      exact (F.mem_neighborFinset x.1 y).mp (Finset.mem_inter.mp hy).1
    · intro _ _ _ _ heq
      exact congrArg Subtype.val heq
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hy
      exact ⟨y.1, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩,
        Subtype.ext rfl⟩
  have hsum_dxEx :
      2 * eHU + (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) = 2 * eGU := by
    have hG2 := hind_deg G
    have hH2 := hind_deg H
    have hadd : (∑ x ∈ U, (H.neighborFinset x ∩ U).card) +
        (∑ x ∈ U, ((G.neighborFinset x \ H.neighborFinset x) ∩ U).card) =
        ∑ x ∈ U, (G.neighborFinset x ∩ U).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => (hSub_split x U).symm
    dsimp [eHU, eGU]
    omega
  have hsplit := card_edgeFinset_add_induce_eq H U
  have hS_card : S.card = H.edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hdel0' : (delGraph H U).edgeFinset.card = 0 := hdel0
  have h2mG : 2 * mG = ∑ x ∈ U, complDegIn G U x := by
    have hsum_dc :
        (∑ x ∈ U, dx x) + (∑ x ∈ U, complDegIn G U x) + U.card = 5 * U.card := by
      calc
        (∑ x ∈ U, dx x) + (∑ x ∈ U, complDegIn G U x) + U.card
            = (∑ x ∈ U, (dx x + complDegIn G U x + 1)) := by
          conv_lhs =>
            rw [← Finset.sum_add_distrib,
              show U.card = ∑ _x ∈ U, 1 by simp,
              ← Finset.sum_add_distrib]
        _ = ∑ _x ∈ U, U.card := Finset.sum_congr rfl fun x hx => degIn_add_complDegIn G hx
        _ = 5 * U.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), hU, Nat.mul_comm]
    have hG2 := hind_deg G
    dsimp [mG, eGU, dx] at *
    omega
  refine ⟨heHU_le, heGU_le, hS_ub, hN_eq, ?_, h2mG⟩
  dsimp [mG, m_ex, eGU, eHU] at *
  omega

/-- **Lemma 7.2 (`PROOF_1A.md`, Case 7A):** If `Δ(overline{G[U]}) ≤ 1` and `mG ≥ 1, e + 1 ≤ mG, Δ ≥ 6`,
    then `G` contains `C₆` via an explicit 4-edge Hamiltonian path (ZERO Ore's theorem!). -/
theorem case_U5_compl_maxdeg_le_one {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 6 ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    {ex : V → ℕ} {mG : ℕ}
    (hN : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ (Finset.univ \ U)).card +
                   (G.neighborFinset x ∩ U).card + ex x = Δ)
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (hmG_pos : 1 ≤ mG) (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    (hdbar : ∀ x ∈ U, complDegIn G U x ≤ 1) :
    False := by
  have hsum_le5 : ∑ x ∈ U, complDegIn G U x ≤ 5 := by
    calc
      ∑ x ∈ U, complDegIn G U x ≤ ∑ _x ∈ U, 1 := Finset.sum_le_sum hdbar
      _ = 5 := by rw [Finset.sum_const_nat (fun _ _ => rfl), hU, mul_one]
  have hmG_le2 : mG ≤ 2 := by omega
  have he_le1 : ∑ x ∈ U, ex x ≤ 1 := by omega
  have hex_pos : ∃ u ∈ U, 0 < complDegIn G U u := by
    by_contra h0
    push Not at h0
    have hz : ∑ x ∈ U, complDegIn G U x = 0 :=
      Finset.sum_eq_zero fun x hx => Nat.le_zero.mp (h0 x hx)
    omega
  obtain ⟨u, huU, hu_pos⟩ := hex_pos
  obtain ⟨v, hv_flt⟩ := Finset.card_pos.mp hu_pos
  obtain ⟨hvU, hvu_ne, hnadj_uv⟩ := Finset.mem_filter.mp hv_flt
  have huv_ne : u ≠ v := hvu_ne.symm
  let W := (U.erase u).erase v
  have hv_er : v ∈ U.erase u := Finset.mem_erase.mpr ⟨hvu_ne, hvU⟩
  have hW_card : W.card = 3 := by
    dsimp [W]
    rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huU, hU]
  obtain ⟨w₁, hw₁W, w₂, hw₂W, w₃, hw₃W, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < W.card)
  have hwW_mem : ∀ w ∈ W, w ∈ U ∧ w ≠ u ∧ w ≠ v := fun w hw => by
    have h1 := Finset.mem_erase.mp hw
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨h2.2, h2.1, h1.1⟩
  obtain ⟨hw₁U, hw₁u, hw₁v⟩ := hwW_mem w₁ hw₁W
  obtain ⟨hw₂U, hw₂u, hw₂v⟩ := hwW_mem w₂ hw₂W
  obtain ⟨hw₃U, hw₃u, hw₃v⟩ := hwW_mem w₃ hw₃W
  have hu_only_v : ∀ w ∈ U, w ≠ u → ¬ G.Adj u w → w = v := by
    intro w hwU hwu hnadj
    by_contra hwv
    have h2 : ({v, w} : Finset V) ⊆ U.filter fun y => y ≠ u ∧ ¬ G.Adj u y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hvU, hvu_ne, hnadj_uv⟩
      · exact Finset.mem_filter.mpr ⟨hwU, hwu, hnadj⟩
    have hcard2 : ({v, w} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hwv]), Finset.card_singleton]
    have hle := Finset.card_le_card h2
    have hdb := hdbar u huU
    change (U.filter fun y => y ≠ u ∧ ¬ G.Adj u y).card ≤ 1 at hdb
    omega
  have hv_only_u : ∀ w ∈ U, w ≠ v → ¬ G.Adj v w → w = u := by
    intro w hwU hwv hnadj
    by_contra hwu
    have h2 : ({u, w} : Finset V) ⊆ U.filter fun y => y ≠ v ∧ ¬ G.Adj v y := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨huU, huv_ne, fun h => hnadj_uv h.symm⟩
      · exact Finset.mem_filter.mpr ⟨hwU, hwv, hnadj⟩
    have hcard2 : ({u, w} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hwu]), Finset.card_singleton]
    have hle := Finset.card_le_card h2
    have hdb := hdbar v hvU
    change (U.filter fun y => y ≠ v ∧ ¬ G.Adj v y).card ≤ 1 at hdb
    omega
  have huw₁ : G.Adj u w₁ := by by_contra h; exact hw₁v (hu_only_v w₁ hw₁U hw₁u h)
  have huw₂ : G.Adj u w₂ := by by_contra h; exact hw₂v (hu_only_v w₂ hw₂U hw₂u h)
  have huw₃ : G.Adj u w₃ := by by_contra h; exact hw₃v (hu_only_v w₃ hw₃U hw₃u h)
  have hvw₁ : G.Adj v w₁ := by by_contra h; exact hw₁u (hv_only_u w₁ hw₁U hw₁v h)
  have hvw₂ : G.Adj v w₂ := by by_contra h; exact hw₂u (hv_only_u w₂ hw₂U hw₂v h)
  have hvw₃ : G.Adj v w₃ := by by_contra h; exact hw₃u (hv_only_u w₃ hw₃U hw₃v h)
  have hdu : (G.neighborFinset u ∩ U).card = 3 := by
    have hdb_pos : 1 ≤ complDegIn G U u := hu_pos
    have hdb_le : complDegIn G U u ≤ 1 := hdbar u huU
    have hsum := degIn_add_complDegIn G huU
    omega
  have hdv : (G.neighborFinset v ∩ U).card = 3 := by
    have hmem : u ∈ U.filter fun y => y ≠ v ∧ ¬ G.Adj v y :=
      Finset.mem_filter.mpr ⟨huU, huv_ne, fun h => hnadj_uv h.symm⟩
    have hdb_pos : 1 ≤ complDegIn G U v := Finset.card_pos.mpr ⟨u, hmem⟩
    have hdb_le : complDegIn G U v ≤ 1 := hdbar v hvU
    have hsum := degIn_add_complDegIn G hvU
    omega
  have hp_ex : ∃ p₁ p₂ p₃ : V,
      p₁ ∈ W ∧ p₂ ∈ W ∧ p₃ ∈ W ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      G.Adj p₁ p₂ ∧ G.Adj p₂ p₃ := by
    by_cases e12 : G.Adj w₁ w₂ <;> by_cases e23 : G.Adj w₂ w₃ <;> by_cases e13 : G.Adj w₁ w₃
    · exact ⟨w₁, w₂, w₃, hw₁W, hw₂W, hw₃W, h12, h13, h23, e12, e23⟩
    · exact ⟨w₁, w₂, w₃, hw₁W, hw₂W, hw₃W, h12, h13, h23, e12, e23⟩
    · exact ⟨w₂, w₁, w₃, hw₂W, hw₁W, hw₃W, h12.symm, h23, h13, e12.symm, e13⟩
    · exfalso
      have h2 : ({w₁, w₂} : Finset V) ⊆ U.filter fun y => y ≠ w₃ ∧ ¬ G.Adj w₃ y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hw₁U, h13, fun h => e13 h.symm⟩
        · exact Finset.mem_filter.mpr ⟨hw₂U, h23, fun h => e23 h.symm⟩
      have hcard2 : ({w₁, w₂} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have hle := Finset.card_le_card h2
      have hdb := hdbar w₃ hw₃U
      change (U.filter fun y => y ≠ w₃ ∧ ¬ G.Adj w₃ y).card ≤ 1 at hdb
      omega
    · exact ⟨w₁, w₃, w₂, hw₁W, hw₃W, hw₂W, h13, h12, h23.symm, e13, e23.symm⟩
    · exfalso
      have h2 : ({w₂, w₃} : Finset V) ⊆ U.filter fun y => y ≠ w₁ ∧ ¬ G.Adj w₁ y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hw₂U, h12.symm, e12⟩
        · exact Finset.mem_filter.mpr ⟨hw₃U, h13.symm, e13⟩
      have hcard2 : ({w₂, w₃} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hle := Finset.card_le_card h2
      have hdb := hdbar w₁ hw₁U
      change (U.filter fun y => y ≠ w₁ ∧ ¬ G.Adj w₁ y).card ≤ 1 at hdb
      omega
    · exfalso
      have h2 : ({w₁, w₃} : Finset V) ⊆ U.filter fun y => y ≠ w₂ ∧ ¬ G.Adj w₂ y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hw₁U, h12, fun h => e12 h.symm⟩
        · exact Finset.mem_filter.mpr ⟨hw₃U, h23.symm, e23⟩
      have hcard2 : ({w₁, w₃} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h13]), Finset.card_singleton]
      have hle := Finset.card_le_card h2
      have hdb := hdbar w₂ hw₂U
      change (U.filter fun y => y ≠ w₂ ∧ ¬ G.Adj w₂ y).card ≤ 1 at hdb
      omega
    · exfalso
      have h2 : ({w₂, w₃} : Finset V) ⊆ U.filter fun y => y ≠ w₁ ∧ ¬ G.Adj w₁ y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hw₂U, h12.symm, e12⟩
        · exact Finset.mem_filter.mpr ⟨hw₃U, h13.symm, e13⟩
      have hcard2 : ({w₂, w₃} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hle := Finset.card_le_card h2
      have hdb := hdbar w₁ hw₁U
      change (U.filter fun y => y ≠ w₁ ∧ ¬ G.Adj w₁ y).card ≤ 1 at hdb
      omega
  obtain ⟨p₁, p₂, p₃, hp₁W, hp₂W, hp₃W, hp12, hp13, hp23, hadj12, hadj23⟩ := hp_ex
  have hp_adj_u : ∀ p ∈ W, G.Adj u p := fun p hp => by
    obtain ⟨hpU, hpu, hpv⟩ := hwW_mem p hp
    by_contra h
    exact hpv (hu_only_v p hpU hpu h)
  have hp_adj_v : ∀ p ∈ W, G.Adj v p := fun p hp => by
    obtain ⟨hpU, hpu, hpv⟩ := hwW_mem p hp
    by_contra h
    exact hpu (hv_only_u p hpU hpv h)
  have hup₁ : G.Adj u p₁ := hp_adj_u p₁ hp₁W
  have hp₃v : G.Adj p₃ v := (hp_adj_v p₃ hp₃W).symm
  let I := Finset.univ \ U
  have hdisj_UI : Disjoint U I := Finset.disjoint_left.mpr fun x hx hxI =>
    (Finset.mem_sdiff.mp hxI).2 hx
  have hs5 := (step5_bipartite_C6_common_nbrs hS hC6 hdisj_UI huU hvU huv_ne hnadj_uv).2
  have hNu := hN u huU
  have hNv := hN v hvU
  change ((edgeInducedGraph G S hS.1).neighborFinset u ∩ I).card +
      (G.neighborFinset u ∩ U).card + ex u = Δ at hNu
  change ((edgeInducedGraph G S hS.1).neighborFinset v ∩ I).card +
      (G.neighborFinset v ∩ U).card + ex v = Δ at hNv
  have heu : ex u ≤ 1 :=
    (Finset.single_le_sum (fun x _ => Nat.zero_le (ex x)) huU).trans he_le1
  have hev : ex v ≤ 1 :=
    (Finset.single_le_sum (fun x _ => Nat.zero_le (ex x)) hvU).trans he_le1
  have hI_pos : 0 < ((G.neighborFinset u ∩ I) ∩ (G.neighborFinset v ∩ I)).card := by
    change min ((edgeInducedGraph G S hS.1).neighborFinset u ∩ I).card
      ((edgeInducedGraph G S hS.1).neighborFinset v ∩ I).card ≤
      ((G.neighborFinset u ∩ I) ∩ (G.neighborFinset v ∩ I)).card + 1 at hs5
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hI_pos
  have hz_mem := Finset.mem_inter.mp hz
  have hzI : z ∈ I := (Finset.mem_inter.mp hz_mem.1).2
  have hz_U : z ∉ U := (Finset.mem_sdiff.mp hzI).2
  have hzv : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_mem.2).1
  have hzu : G.Adj z u := ((G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz_mem.1).1).symm
  obtain ⟨hp₁U, hp₁u, hp₁v⟩ := hwW_mem p₁ hp₁W
  obtain ⟨hp₂U, hp₂u, hp₂v⟩ := hwW_mem p₂ hp₂W
  obtain ⟨hp₃U, hp₃u, hp₃v'⟩ := hwW_mem p₃ hp₃W
  have hnd : [u, p₁, p₂, p₃, v, z].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hp₁u.symm, hp₂u.symm, hp₃u.symm, huv_ne, fun h => hz_U (h ▸ huU)⟩,
      ⟨hp12, hp13, hp₁v, fun h => hz_U (h ▸ hp₁U)⟩,
      ⟨hp23, hp₂v, fun h => hz_U (h ▸ hp₂U)⟩,
      ⟨hp₃v', fun h => hz_U (h ▸ hp₃U)⟩,
      fun h => hz_U (h ▸ hvU)⟩
  have hchain : [u, p₁, p₂, p₃, v, z].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hup₁, hadj12, hadj23, hp₃v, hzv⟩
  have hclose : G.Adj
      ([u, p₁, p₂, p₃, v, z].getLast (by simp))
      ([u, p₁, p₂, p₃, v, z].head (by simp)) := by
    simpa using hzu
  exact hC6 (list_to_isCycle [u, p₁, p₂, p₃, v, z] (by simp) hnd hchain hclose)

/-- **Lemma 7.3 (`PROOF_1A.md`):** Single-inequality `P3_weak_C6` trigger for `Δ ≥ 7`. -/
theorem u5_p3weak_trigger {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} {ex : V → ℕ}
    (hS_ub : ∀ x ∈ U, (G.neighborFinset x ∩ (Finset.univ \ U)).card + (G.neighborFinset x ∩ U).card ≤ Δ)
    (hN : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ (Finset.univ \ U)).card +
                   (G.neighborFinset x ∩ U).card + ex x = Δ)
    {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hca : ¬ G.Adj c a) (hcb : ¬ G.Adj c b)
    (hdc : (G.neighborFinset c ∩ U).card ≤ 2)
    (hfab : (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b)
    (htrig : max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
             max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) + 3 ≤
             Δ + (G.neighborFinset c ∩ U).card) :
    False := by
  let I := Finset.univ \ U
  have hdisj : Disjoint U I := Finset.disjoint_left.mpr fun x hx hxI =>
    (Finset.mem_sdiff.mp hxI).2 hx
  have hsa := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hc ha hac.symm hca).2
  have hsb := (step5_bipartite_C6_common_nbrs hS hC6 hdisj hc hb hbc.symm hcb).2
  have hNa := hN a ha
  have hNb := hN b hb
  have hNc := hN c hc
  have hSc := hS_ub c hc
  have htri := card_inter_tri_bound (G.neighborFinset a \ U) (G.neighborFinset b \ U)
    (G.neighborFinset c \ U)
  have h_sdiff_inter : ∀ x : V, G.neighborFinset x ∩ I = G.neighborFinset x \ U := by
    intro x
    ext z
    simp [I]
  have h_tri_eq : (G.neighborFinset a \ U) ∩ (G.neighborFinset b \ U) ∩ (G.neighborFinset c \ U) =
      (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) \ U := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h_cb_eq : (G.neighborFinset c \ U) ∩ (G.neighborFinset b \ U) =
      (G.neighborFinset c ∩ G.neighborFinset b) \ U := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h_ca_eq : (G.neighborFinset c \ U) ∩ (G.neighborFinset a \ U) =
      (G.neighborFinset c ∩ G.neighborFinset a) \ U := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [h_tri_eq, h_cb_eq, h_ca_eq] at htri
  change min ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I).card
      ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I).card ≤
      ((G.neighborFinset c ∩ I) ∩ (G.neighborFinset a ∩ I)).card + 1 at hsa
  change min ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I).card
      ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I).card ≤
      ((G.neighborFinset c ∩ I) ∩ (G.neighborFinset b ∩ I)).card + 1 at hsb
  rw [h_sdiff_inter c, h_sdiff_inter a, h_ca_eq] at hsa
  rw [h_sdiff_inter c, h_sdiff_inter b, h_cb_eq] at hsb
  change (G.neighborFinset c ∩ I).card + (G.neighborFinset c ∩ U).card ≤ Δ at hSc
  rw [h_sdiff_inter c] at hSc
  change ((edgeInducedGraph G S hS.1).neighborFinset a ∩ I).card +
      (G.neighborFinset a ∩ U).card + ex a = Δ at hNa
  change ((edgeInducedGraph G S hS.1).neighborFinset b ∩ I).card +
      (G.neighborFinset b ∩ U).card + ex b = Δ at hNb
  change ((edgeInducedGraph G S hS.1).neighborFinset c ∩ I).card +
      (G.neighborFinset c ∩ U).card + ex c = Δ at hNc
  set fc := (G.neighborFinset c ∩ U).card + ex c
  set fa := (G.neighborFinset a ∩ U).card + ex a
  set fb := (G.neighborFinset b ∩ U).card + ex b
  set Ma := max fc fa
  set Mb := max fc fb
  have hle_a : Δ ≤ ((G.neighborFinset c ∩ G.neighborFinset a) \ U).card + Ma + 1 := by omega
  have hle_b : Δ ≤ ((G.neighborFinset c ∩ G.neighborFinset b) \ U).card + Mb + 1 := by omega
  have h1 : 1 ≤ ((G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) \ U).card := by
    omega
  have h2 : 2 ≤ ((G.neighborFinset c ∩ G.neighborFinset b) \ U).card := by
    omega
  have h3 : 3 ≤ ((G.neighborFinset c ∩ G.neighborFinset a) \ U).card := by
    omega
  exact P3_weak_C6 ha hb hc hab hac hbc h1 h2 h3 hC6

end LD3
