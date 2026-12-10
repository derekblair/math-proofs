/-
  `LD10/CaseU5_SumBound.lean`: Forked from `LD3/CaseU5_Algebra.lean` lines 1–185 (`MAJOR-2`
  upfront split), providing `exists_two_min_image`, public `nonEdgeCount` + algebraic helpers,
  and Lemma B9 (`u5_compl_nbr_sum_bound_strong`, division-free P10-A Part (a) retaining
  `nonEdgeCount G N N = 2 * |E_in|`).
-/

import LD3.CaseU5_Accounting
import Mathlib.Data.Finset.Max

namespace LD10

open scoped Classical
open SimpleGraph CCKP43 LD3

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

/-- Ordered non-edge count `∑_{x ∈ A} |{y ∈ B | y ≠ x ∧ ¬ G.Adj x y}|`
    (= `2 * |E_in|` when `A = B = N`). Made public for Lemma B9 (`u5_compl_nbr_sum_bound_strong`). -/
noncomputable def nonEdgeCount {V : Type*} (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card

lemma nonEdgeCount_comm {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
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

lemma nonEdgeCount_union_left {V : Type*} (G : SimpleGraph V) {A₁ A₂ B : Finset V}
    (hdisj : Disjoint A₁ A₂) :
    nonEdgeCount G (A₁ ∪ A₂) B = nonEdgeCount G A₁ B + nonEdgeCount G A₂ B := by
  unfold nonEdgeCount
  exact Finset.sum_union hdisj

lemma nonEdgeCount_union_right {V : Type*} (G : SimpleGraph V) {A B₁ B₂ : Finset V}
    (hdisj : Disjoint B₁ B₂) :
    nonEdgeCount G A (B₁ ∪ B₂) = nonEdgeCount G A B₁ + nonEdgeCount G A B₂ := by
  rw [nonEdgeCount_comm G A (B₁ ∪ B₂), nonEdgeCount_union_left G hdisj,
    nonEdgeCount_comm G B₁ A, nonEdgeCount_comm G B₂ A]

lemma nonEdgeCount_self_le {V : Type*} (G : SimpleGraph V) (A : Finset V) :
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

/-- **Lemma B9 (`PROOF_1B_D10.md` §4.1, P10-A Part (a)):**
    Division-free strengthened complement-neighborhood double-counting bound retaining
    `nonEdgeCount G N N = 2 * |E_in|`. -/
theorem u5_compl_nbr_sum_bound_strong {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    2 * (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + 2 * ex c +
      nonEdgeCount G N N + 2 ≤ 8 * N.card + 2 * (4 - N.card).choose 2 := by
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
  have hmG_ub :
      2 * mG + nonEdgeCount G N N ≤
        2 * (∑ x ∈ N, complDegIn G U x) + 2 * (4 - N.card).choose 2 := by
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

end LD10