/-
  `LD3/CaseU5_Algebra.lean`: Uniform, graph-enumeration-free algebraic refutation of `|U| = 5`
  for `Δ ≥ 11` (`PROOF_1A.md` §7.3: Lemma 7.4 + Theorem 7.5). Uses `omega`/`rcases` (`MAJOR-1`)
  and `delGraph_edges_zero_of_compHalfSum_zero` from `TutteBergeEasy` (`MAJOR-2`).
-/

import LD3.CaseU5_Accounting
import Mathlib.Data.Finset.Max

namespace LD3

open scoped Classical
open SimpleGraph CCKP43

/-- Helper: extract the two smallest elements `a ≠ b` of a `Finset` of cardinality `≥ 2`. -/
lemma exists_two_min_image {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a ≤ f b ∧ ∀ x ∈ s, x ≠ a → x ≠ b → f b ≤ f x := by
  obtain ⟨a, ha, ha_min⟩ := Finset.exists_min_image s f (Finset.card_pos.mp (by omega))
  have hne : (s.erase a).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨b, hb_er, hb_min⟩ := Finset.exists_min_image (s.erase a) f hne
  have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
  have hb : b ∈ s := (Finset.mem_erase.mp hb_er).2
  refine ⟨a, ha, b, hb, hba.symm, ha_min b hb, fun x hx hxa hxb => ?_⟩
  exact hb_min x (Finset.mem_erase.mpr ⟨hxa, hx⟩)

private noncomputable def nonEdgeCount {V : Type*} (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card

private lemma nonEdgeCount_comm {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    nonEdgeCount G A B = nonEdgeCount G B A := by
  unfold nonEdgeCount
  have hrewrite : ∀ (X Y : Finset V),
      (∑ x ∈ X, (Y.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card) =
      ∑ x ∈ X, ∑ y ∈ Y, (if y ≠ x ∧ ¬ G.Adj x y then 1 else 0) := by
    intro X Y
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hrewrite A B, hrewrite B A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hiff : (y ≠ x ∧ ¬ G.Adj x y) ↔ (x ≠ y ∧ ¬ G.Adj y x) := by
    simp only [ne_comm, G.adj_comm]
  by_cases h : (y ≠ x ∧ ¬ G.Adj x y)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private lemma nonEdgeCount_union_left {V : Type*} (G : SimpleGraph V) {A₁ A₂ B : Finset V}
    (hdisj : Disjoint A₁ A₂) :
    nonEdgeCount G (A₁ ∪ A₂) B = nonEdgeCount G A₁ B + nonEdgeCount G A₂ B := by
  unfold nonEdgeCount
  exact Finset.sum_union hdisj

private lemma nonEdgeCount_union_right {V : Type*} (G : SimpleGraph V) {A B₁ B₂ : Finset V}
    (hdisj : Disjoint B₁ B₂) :
    nonEdgeCount G A (B₁ ∪ B₂) = nonEdgeCount G A B₁ + nonEdgeCount G A B₂ := by
  rw [nonEdgeCount_comm G A (B₁ ∪ B₂), nonEdgeCount_union_left G hdisj,
    nonEdgeCount_comm G B₁ A, nonEdgeCount_comm G B₂ A]

private lemma nonEdgeCount_self_le {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    nonEdgeCount G A A ≤ A.card * (A.card - 1) := by
  unfold nonEdgeCount
  calc
    ∑ x ∈ A, (A.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card
        ≤ ∑ x ∈ A, (A.erase x).card := by
      refine Finset.sum_le_sum fun x _ => Finset.card_le_card fun y hy => ?_
      have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨hy'.2.1, hy'.1⟩
    _ = ∑ _x ∈ A, (A.card - 1) :=
      Finset.sum_congr rfl fun x hx => Finset.card_erase_of_mem hx
    _ = A.card * (A.card - 1) := by rw [Finset.sum_const_nat (fun _ _ => rfl)]

/-- **Lemma 7.4 (`PROOF_1A.md`):** Complement-neighborhood double-counting identity on `U` (`|U| = 5`). -/
theorem u5_compl_nbr_sum_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + ex c + 1 ≤
      4 * N.card + (4 - N.card).choose 2 := by
  intro N
  let R := (U.erase c) \ N
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hcN_disj : Disjoint ({c} : Finset V) N := by
    rw [Finset.disjoint_singleton_left]
    intro hcN
    exact (Finset.mem_filter.mp hcN).2.1 rfl
  have hcR_disj : Disjoint ({c} : Finset V) R := by
    rw [Finset.disjoint_singleton_left]
    intro hcR
    exact Finset.notMem_erase c U (Finset.mem_sdiff.mp hcR).1
  have hN_sub_er : N ⊆ U.erase c := fun y hy =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).1⟩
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
  have hU_card : 5 = 1 + N.card + R.card := by
    have h := congrArg Finset.card hU_eq
    rw [hU, Finset.card_union_of_disjoint hc_NR_disj,
      Finset.card_union_of_disjoint hNR_disj, Finset.card_singleton] at h
    omega
  have hmG_eq : 2 * mG = nonEdgeCount G U U := by
    rw [hmG_sum]
    rfl
  have hne_cc : nonEdgeCount G {c} {c} = 0 := by
    unfold nonEdgeCount
    simp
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
    have hy_notN := (Finset.mem_sdiff.mp hy).2
    exact hy_notN (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy_er, hy_cond⟩)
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
  have hRR_le : nonEdgeCount G R R ≤ 2 * (4 - N.card).choose 2 := by
    have hle := nonEdgeCount_self_le G R
    have hR_eq : R.card = 4 - N.card := by omega
    rw [hR_eq] at hle
    have hchoose : (4 - N.card) * (4 - N.card - 1) = 2 * (4 - N.card).choose 2 := by
      rcases (by omega : 4 - N.card = 0 ∨ 4 - N.card = 1 ∨ 4 - N.card = 2 ∨
          4 - N.card = 3 ∨ 4 - N.card = 4) with h | h | h | h | h <;>
        · rw [h]; decide
    omega
  have hmG_ub : mG ≤ (∑ x ∈ N, complDegIn G U x) + (4 - N.card).choose 2 := by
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
  have hex_sum : (∑ x ∈ N, ex x) + ex c ≤ ∑ x ∈ U, ex x := by
    have hN_sub : N ⊆ U.erase c := hN_sub_er
    have h1 := Finset.sum_le_sum_of_subset (f := ex) hN_sub
    have h2 := Finset.add_sum_erase U ex hc
    omega
  have hsplit_sum :
      (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) =
        (∑ x ∈ N, (G.neighborFinset x ∩ U).card) + ∑ x ∈ N, ex x :=
    Finset.sum_add_distrib
  omega

/-- **Subcase 7B.1 (`|B| = 1`):** `M_a + M_b ≤ d_c + 8`. -/
lemma u5_subcase_B_card_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) (hB1 : (U.filter fun x => 2 ≤ complDegIn G U x) = {c}) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
      (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b ∧
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) ≤
      (G.neighborFinset c ∩ U).card + 8 := by
  intro N
  have hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x := by
    rw [hB1]
    exact Finset.mem_singleton_self c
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
    have hxB : x ∈ U.filter fun z => 2 ≤ complDegIn G U z :=
      Finset.mem_filter.mpr ⟨hx, by omega⟩
    rw [hB1, Finset.mem_singleton] at hxB
    exact hxc hxB
  have hN_deg1 : ∀ x ∈ N, complDegIn G U x = 1 ∧ (G.neighborFinset x ∩ U).card = 3 := by
    intro x hx
    have hx_mem := Finset.mem_filter.mp hx
    have hxU : x ∈ U := hx_mem.1
    have hxc : x ≠ c := hx_mem.2.1
    have hnadj : ¬ G.Adj x c := fun h => hx_mem.2.2 h.symm
    have hc_flt : c ∈ U.filter fun y => y ≠ x ∧ ¬ G.Adj x y :=
      Finset.mem_filter.mpr ⟨hc, hxc.symm, hnadj⟩
    have hpos : 1 ≤ complDegIn G U x := Finset.card_pos.mpr ⟨c, hc_flt⟩
    have hle1 : complDegIn G U x ≤ 1 := hother_le1 x hxU hxc
    have hcd : complDegIn G U x = 1 := by omega
    have hsum := degIn_add_complDegIn G hxU
    omega
  let R := (U.erase c) \ N
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hU_er : U.erase c = N ∪ R := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_union, R, Finset.mem_sdiff]
    constructor
    · intro hy
      by_cases hyN : y ∈ N
      · exact Or.inl hyN
      · exact Or.inr ⟨hy, hyN⟩
    · rintro (hyN | ⟨hy_er, _⟩)
      · exact Finset.mem_erase.mp (hN_sub hyN)
      · exact hy_er
  have hR_card : R.card = 4 - N.card := by
    have h := congrArg Finset.card hU_er
    rw [Finset.card_erase_of_mem hc, hU, Finset.card_union_of_disjoint hNR_disj] at h
    omega
  have hsum_split :
      ∑ x ∈ U, complDegIn G U x =
        complDegIn G U c + (∑ x ∈ N, complDegIn G U x) + ∑ x ∈ R, complDegIn G U x := by
    have h1 := (Finset.add_sum_erase U (complDegIn G U) hc).symm
    rw [hU_er, Finset.sum_union hNR_disj] at h1
    omega
  have hsum_dbar :
      2 * mG ≤ 2 * N.card + (4 - N.card) := by
    have hc_val : complDegIn G U c = N.card := rfl
    have hN_val : ∑ x ∈ N, complDegIn G U x = N.card := by
      calc
        ∑ x ∈ N, complDegIn G U x = ∑ _x ∈ N, 1 :=
          Finset.sum_congr rfl fun x hx => (hN_deg1 x hx).1
        _ = N.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    have hR_val : ∑ x ∈ R, complDegIn G U x ≤ 4 - N.card := by
      calc
        ∑ x ∈ R, complDegIn G U x ≤ ∑ _x ∈ R, 1 := by
          refine Finset.sum_le_sum fun r hr => ?_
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
  refine ⟨a, ha, b, hb, hab, hfab, ?_⟩
  have hda : (G.neighborFinset a ∩ U).card = 3 := (hN_deg1 a ha).2
  have hdb : (G.neighborFinset b ∩ U).card = 3 := (hN_deg1 b hb).2
  have hex_sub_N : (∑ x ∈ N, ex x) + ex c ≤ ∑ x ∈ U, ex x := by
    have h1 := Finset.sum_le_sum_of_subset (f := ex) hN_sub
    have h2 := Finset.add_sum_erase U ex hc
    omega
  rcases (by omega : N.card = 2 ∨ N.card = 3 ∨ N.card = 4) with hN2 | hN3 | hN4
  · have hmG_le : mG ≤ 3 := by omega
    have hsum_abc : ex a + ex b + ex c ≤ ∑ x ∈ N, ex x + ex c := by
      have hsub : ({a, b} : Finset V) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hsum2 : ∑ x ∈ ({a, b} : Finset V), ex x = ex a + ex b := by
        rw [Finset.sum_pair hab]
      have hle := Finset.sum_le_sum_of_subset (f := ex) hsub
      omega
    omega
  · have hmG_le : mG ≤ 3 := by omega
    have her_card : ((N.erase a).erase b).card = 1 := by
      have hb_er : b ∈ N.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha, hN3]
    obtain ⟨x₃, hx₃_er⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase a).erase b).card)
    have hx₃b : x₃ ≠ b := (Finset.mem_erase.mp hx₃_er).1
    have hx₃a : x₃ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).1
    have hx₃N : x₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).2
    have hdx₃ : (G.neighborFinset x₃ ∩ U).card = 3 := (hN_deg1 x₃ hx₃N).2
    have hfbx₃ : ex b ≤ ex x₃ := by
      have h := hmin_rest x₃ hx₃N hx₃a hx₃b
      omega
    have hsum3 : ex a + ex b + ex x₃ ≤ ∑ x ∈ N, ex x := by
      have hsub : ({a, b, x₃} : Finset V) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3sum : ∑ x ∈ ({a, b, x₃} : Finset V), ex x = ex a + ex b + ex x₃ := by
        rw [Finset.sum_insert (by simp [hab, hx₃a.symm]), Finset.sum_pair hx₃b.symm]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := ex) hsub
      omega
    omega
  · have hmG_le : mG ≤ 4 := by omega
    have her_card : ((N.erase a).erase b).card = 2 := by
      have hb_er : b ∈ N.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha, hN4]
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
      have hsub : ({a, b, x₃, x₄} : Finset V) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4sum : ∑ x ∈ ({a, b, x₃, x₄} : Finset V), ex x = ex a + ex b + ex x₃ + ex x₄ := by
        rw [Finset.sum_insert (by simp [hab, hx₃a.symm, hx₄a.symm]),
          Finset.sum_insert (by simp [hx₃b.symm, hx₄b.symm]), Finset.sum_pair hx34]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := ex) hsub
      omega
    omega

/-- **Subcase 7B.2 (`|B| ≥ 2`):** `e_c ≤ 1` and `M_a + M_b ≤ d_c + 8`. -/
lemma u5_subcase_B_card_ge_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
      (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b ∧
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) ≤
      (G.neighborFinset c ∩ U).card + 8 := by
  intro N
  set B := U.filter fun x => 2 ≤ complDegIn G U x
  have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
  have hN_ge2 : 2 ≤ N.card := (Finset.mem_filter.mp hcB).2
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
        change (complDegIn G U x) ≤ 1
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
    rcases (by omega : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5) with
      hB | hB | hB | hB
    · rw [hB] at hBB_le hUB_U_le hB_UB_le
      omega
    · rw [hB] at hBB_le hUB_U_le hB_UB_le
      omega
    · rw [hB] at hBB_le hUB_U_le hB_UB_le
      omega
    · rw [hB] at hBB_le hUB_U_le hB_UB_le
      omega
  have hex_c_le1 : ex c ≤ 1 := by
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
  have hN_sub : N ⊆ U.erase c := fun y hy =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hy).2.1, (Finset.mem_filter.mp hy).1⟩
  have hN_le4 : N.card ≤ 4 := by
    have h := Finset.card_le_card hN_sub
    rw [Finset.card_erase_of_mem hcU, hU] at h
    exact h
  have hdc : (G.neighborFinset c ∩ U).card + N.card + 1 = 5 := by
    have h := degIn_add_complDegIn G hcU
    rw [hU] at h
    exact h
  have hbound := u5_compl_nbr_sum_bound G hU hmG_sum he_le hcU
  change (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + ex c + 1 ≤
      4 * N.card + (4 - N.card).choose 2 at hbound
  obtain ⟨a, ha, b, hb, hab, hfab, hmin_rest⟩ :=
    exists_two_min_image N (fun x => (G.neighborFinset x ∩ U).card + ex x) hN_ge2
  refine ⟨a, ha, b, hb, hab, hfab, ?_⟩
  let f : V → ℕ := fun x => (G.neighborFinset x ∩ U).card + ex x
  rcases (by omega : N.card = 2 ∨ N.card = 3 ∨ N.card = 4) with hN2 | hN3 | hN4
  · rw [hN2] at hbound hdc
    have hch : (4 - 2).choose 2 = 1 := by decide
    have hsum2 : f a + f b ≤ ∑ x ∈ N, f x := by
      have hsub : ({a, b} : Finset V) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hpair : ∑ x ∈ ({a, b} : Finset V), f x = f a + f b := Finset.sum_pair hab
      have hle := Finset.sum_le_sum_of_subset (f := f) hsub
      omega
    change max (f c) (f a) + max (f c) (f b) ≤ (G.neighborFinset c ∩ U).card + 8
    dsimp [f] at *
    omega
  · rw [hN3] at hbound hdc
    have hch : (4 - 3).choose 2 = 0 := by decide
    have her_card : ((N.erase a).erase b).card = 1 := by
      have hb_er : b ∈ N.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha, hN3]
    obtain ⟨x₃, hx₃_er⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase a).erase b).card)
    have hx₃b : x₃ ≠ b := (Finset.mem_erase.mp hx₃_er).1
    have hx₃a : x₃ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).1
    have hx₃N : x₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).2
    have hfbx₃ : f b ≤ f x₃ := hmin_rest x₃ hx₃N hx₃a hx₃b
    have hsum3 : f a + f b + f x₃ ≤ ∑ x ∈ N, f x := by
      have hsub : ({a, b, x₃} : Finset V) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3sum : ∑ x ∈ ({a, b, x₃} : Finset V), f x = f a + f b + f x₃ := by
        rw [Finset.sum_insert (by simp [hab, hx₃a.symm]), Finset.sum_pair hx₃b.symm]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := f) hsub
      omega
    change max (f c) (f a) + max (f c) (f b) ≤ (G.neighborFinset c ∩ U).card + 8
    dsimp [f] at *
    omega
  · rw [hN4] at hbound hdc
    have hch : (4 - 4).choose 2 = 0 := by decide
    have her_card : ((N.erase a).erase b).card = 2 := by
      have hb_er : b ∈ N.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha, hN4]
    obtain ⟨x₃, hx₃_er, x₄, hx₄_er, hx34⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((N.erase a).erase b).card)
    have hx₃b : x₃ ≠ b := (Finset.mem_erase.mp hx₃_er).1
    have hx₃a : x₃ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).1
    have hx₃N : x₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃_er).2).2
    have hx₄b : x₄ ≠ b := (Finset.mem_erase.mp hx₄_er).1
    have hx₄a : x₄ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₄_er).2).1
    have hx₄N : x₄ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₄_er).2).2
    have hfbx₃ : f b ≤ f x₃ := hmin_rest x₃ hx₃N hx₃a hx₃b
    have hfbx₄ : f b ≤ f x₄ := hmin_rest x₄ hx₄N hx₄a hx₄b
    have hsum4 : f a + f b + f x₃ + f x₄ ≤ ∑ x ∈ N, f x := by
      have hsub : ({a, b, x₃, x₄} : Finset V) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4sum : ∑ x ∈ ({a, b, x₃, x₄} : Finset V), f x = f a + f b + f x₃ + f x₄ := by
        rw [Finset.sum_insert (by simp [hab, hx₃a.symm, hx₄a.symm]),
          Finset.sum_insert (by simp [hx₃b.symm, hx₄b.symm]), Finset.sum_pair hx34]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := f) hsub
      omega
    change max (f c) (f a) + max (f c) (f b) ≤ (G.neighborFinset c ∩ U).card + 8
    dsimp [f] at *
    omega

/-- **Theorem 7.5 (`PROOF_1A.md`):** Full refutation of `|U| = 5` for all `Δ ≥ 11`. -/
theorem case_U_eq_5 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 11 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hTB : compHalfSum (edgeInducedGraph G S hS.1) U = 0) :
    S.card ≤ 5 * Δ - 10 := by
  by_contra hlt
  have hbig : 5 * Δ ≤ S.card + 9 := by omega
  set H := edgeInducedGraph G S hS.1
  have hdel0 := delGraph_edges_zero_of_compHalfSum_zero H U hTB
  have hacc := step4_u5_accounting hdeg hS hU hdel0
  let I := Finset.univ \ U
  let dx : V → ℕ := fun x => (G.neighborFinset x ∩ U).card
  let rxI : V → ℕ := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ I).card
  let ex : V → ℕ := fun x => (Δ - G.degree x) + rxI x
  let eGU := (G.induce (U : Set V)).edgeFinset.card
  let eHU := (H.induce (U : Set V)).edgeFinset.card
  let mG := 10 - eGU
  let m_ex := eGU - eHU
  change eHU ≤ eGU ∧ eGU ≤ 10 ∧
    (∀ x ∈ U, (G.neighborFinset x ∩ I).card + dx x ≤ Δ) ∧
    (∀ x ∈ U, (H.neighborFinset x ∩ I).card + dx x + ex x = Δ) ∧
    S.card + 10 + m_ex + (∑ x ∈ U, ex x) = 5 * Δ + mG ∧
    2 * mG = ∑ x ∈ U, complDegIn G U x at hacc
  rcases hacc with ⟨heHU_le, heGU_le, hS_ub, hN_eq, h_eq, hmG_sum⟩
  have hmG_pos : 1 ≤ mG := by omega
  have he_le : (∑ x ∈ U, ex x) + 1 ≤ mG := by omega
  let B := U.filter fun x => 2 ≤ complDegIn G U x
  by_cases hB : B.Nonempty
  · obtain ⟨c, hcB, hc_min⟩ := Finset.exists_min_image B ex hB
    have hcU : c ∈ U := (Finset.mem_filter.mp hcB).1
    have hdc_comp : 2 ≤ complDegIn G U c := (Finset.mem_filter.mp hcB).2
    have hdc : (G.neighborFinset c ∩ U).card ≤ 2 := by
      have h := degIn_add_complDegIn G hcU
      omega
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    have htrigger :
        ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
          (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b ∧
          max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
          max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) ≤
          (G.neighborFinset c ∩ U).card + 8 := by
      have hB_pos : 1 ≤ B.card := Finset.Nonempty.card_pos hB
      rcases (by omega : B.card = 1 ∨ 2 ≤ B.card) with hB1_card | hB2
      · obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp hB1_card
        have hcc' : c = c' := Finset.mem_singleton.mp (hc' ▸ hcB)
        subst hcc'
        exact u5_subcase_B_card_one G hU hmG_sum he_le hcU hc'
      · exact u5_subcase_B_card_ge_two G hU hmG_sum he_le hB2 hcB hc_min
    obtain ⟨a, haN, b, hbN, hab, hfab, hMaMb⟩ := htrigger
    have ha_mem := Finset.mem_filter.mp haN
    have hb_mem := Finset.mem_filter.mp hbN
    exact u5_p3weak_trigger (by omega : 7 ≤ Δ) hC6 hS hS_ub hN_eq
      ha_mem.1 hb_mem.1 hcU hab ha_mem.2.1 hb_mem.2.1 ha_mem.2.2 hb_mem.2.2
      hdc hfab (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    have hdbar : ∀ x ∈ U, complDegIn G U x ≤ 1 := by
      intro x hx
      by_contra hgt
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, by omega⟩
      rw [hB] at hxB
      exact Finset.notMem_empty x hxB
    exact case_U5_compl_maxdeg_le_one (by omega : 6 ≤ Δ) hC6 hS hU hN_eq hmG_sum hmG_pos
      he_le hdbar

end LD3
