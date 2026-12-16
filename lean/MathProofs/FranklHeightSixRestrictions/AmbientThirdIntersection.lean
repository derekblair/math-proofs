import MathProofs.FranklHeightSixRestrictions.PlaneOccupancyCap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ambient Third-Intersection Bounds and Long Rank-Two Lines

Formalization of the ambient third-intersection and weighted rank-4 star moment
arguments from `frankl-ambient-third-intersection.md`, `frankl-23000-cutoff.md`,
and `Frankl23000Ambient.lean`, coupled with `PlaneOccupancyCap` to obtain
unconditional long rank-2 lines at `n ≥ 23,000`.

## Main results

* `trace_marginal_bound`: double-counting point occurrences over any `X ∈ F`
  gives `(t - g(X)) * |X| ≤ (2t - g(X)) * K` whenever every proper closed
  subset of `X` has size at most `K`.
* `ordered_triple_inter_sum_ge`: half-frequency on `U` forces the total
  intersection size over all ordered distinct triples of `F` to be at least
  `|U| * t * (t - 1) * (t - 2)`.
* `star_bonferroni_sum_le`, `star_cauchy_schwarz_sum`,
  `star_triple_prob_heavy_light`, `weighted_star_triple_bound`: abstract
  linear-overlap (`|S_i ∩ S_j| ≤ 1`) star-system upper bounds.
* `exists_large_low_rank_low` (`t ≥ 2n - 1`, `> 0.113 n`),
  `exists_large_low_rank_middle` (`t ≥ 12n`, `> 0.1242 n`),
  `exists_large_low_rank_high` (`10t ≥ 159n`, `> 0.12477 n`): unconditional
  existence of a member of rank at most `3` exceeding the regime threshold at
  `n ≥ 23,000`.
* `isMinimum_exists_long_line_low` (`> 0.02607 n`),
  `isMinimum_exists_long_line_middle` (`> 0.02925 n`),
  `isMinimum_exists_long_line_high` (`> 0.02952 n`): direct unconditional
  corollaries on `FranklHeightSix.IsMinimum 6 F` at `n ≥ 23,000`, combining
  point separation (`IsMinimum.separating`), `PlaneOccupancyCap`, and the
  ambient third-intersection theorems.
-/

namespace FranklHeightSixRestrictions

namespace AmbientThirdIntersection

open Finset

variable {α : Type*} [DecidableEq α]

/-! ## Elementary Cauchy–Schwarz and quadratic root helpers -/

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      calc ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ j ∈ s, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) :=
              sum_congr rfl fun j _ => by ring
        _ = (∑ _ ∈ s, (f i) ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, (f j) ^ 2 := by
              rw [sum_add_distrib, sum_sub_distrib]
        _ = (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
              rw [sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← sum_mul, ← mul_sum]; ring
    rw [hmid]
    ring
  linarith

/-- Quadratic root elimination from `Frankl23000Ambient.weightedRoot`. -/
theorem weighted_root_lt {p d2 b l : ℝ}
    (hm : p * p ≤ d2 * p + b) (hl : d2 < 2 * l) (hb : b < l * l - d2 * l) :
    p < l := by
  by_contra hp
  push Not at hp
  have hq : 0 ≤ (p - l) * (p + l - d2) :=
    mul_nonneg (sub_nonneg.mpr hp) (by linarith)
  nlinarith only [hq, hm, hb]

/-! ## Trace propagation inequality -/

/-- Double-counting point occurrences over `X ∈ F`: if every proper closed subset
`Y ∈ F` (`Y ⊂ X`) has size at most `K`, then `(t - occurs F X) * |X| ≤ (2t - occurs F X) * K`. -/
theorem trace_marginal_bound
    {F : Finset (Finset α)} {U X : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hX : X ∈ F) {K : ℝ} (hK : ∀ Y ∈ F, Y ⊂ X → (Y.card : ℝ) ≤ K) :
    ((t : ℝ) - (occurs F X : ℝ)) * (X.card : ℝ) ≤
      (2 * (t : ℝ) - (occurs F X : ℝ)) * K := by
  have hfreq : ∀ x ∈ X, t ≤ pointOccurs F x := fun x hx => by
    have := hnorm.half x (hnorm.subset X hX hx); omega
  have hsum_ge : (t : ℝ) * (X.card : ℝ) ≤ ∑ x ∈ X, (pointOccurs F x : ℝ) := by
    calc (t : ℝ) * (X.card : ℝ)
        = ∑ _ ∈ X, (t : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ X, (pointOccurs F x : ℝ) :=
            sum_le_sum fun x hx => by exact_mod_cast hfreq x hx
  have hdc_nat : ∑ x ∈ X, pointOccurs F x = ∑ A ∈ F, (A ∩ X).card := by
    calc ∑ x ∈ X, pointOccurs F x
        = ∑ x ∈ X, ∑ A ∈ F, (if x ∈ A then 1 else 0) :=
            sum_congr rfl fun x _ => by simp only [pointOccurs, card_filter]
      _ = ∑ A ∈ F, ∑ x ∈ X, (if x ∈ A then 1 else 0) := sum_comm
      _ = ∑ A ∈ F, (A ∩ X).card :=
            sum_congr rfl fun A _ => by
              rw [← card_filter]
              congr 1
              ext x
              simp only [mem_filter, mem_inter]
              tauto
  let C := F.filter (X ⊆ ·)
  have hC_sub : C ⊆ F := filter_subset _ _
  have hC_card : C.card = occurs F X := rfl
  have hC_le : C.card ≤ 2 * t := hFcard ▸ card_le_card hC_sub
  have hsplit : ∑ A ∈ F, ((A ∩ X).card : ℝ) =
      (∑ A ∈ C, ((A ∩ X).card : ℝ)) + ∑ A ∈ F \ C, ((A ∩ X).card : ℝ) := by
    rw [add_comm, sum_sdiff hC_sub]
  have h1 : ∑ A ∈ C, ((A ∩ X).card : ℝ) = (occurs F X : ℝ) * (X.card : ℝ) := by
    calc ∑ A ∈ C, ((A ∩ X).card : ℝ)
        = ∑ _ ∈ C, (X.card : ℝ) :=
            sum_congr rfl fun A hA => by
              rw [inter_eq_right.2 (mem_filter.1 hA).2]
      _ = (C.card : ℝ) * (X.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ = (occurs F X : ℝ) * (X.card : ℝ) := rfl
  have h2 : ∑ A ∈ F \ C, ((A ∩ X).card : ℝ) ≤ (2 * (t : ℝ) - (occurs F X : ℝ)) * K := by
    calc ∑ A ∈ F \ C, ((A ∩ X).card : ℝ)
        ≤ ∑ _ ∈ F \ C, K := by
            refine sum_le_sum fun A hA => ?_
            have hAF : A ∈ F := (mem_sdiff.1 hA).1
            have hAnC : A ∉ C := (mem_sdiff.1 hA).2
            have hAXF : A ∩ X ∈ F := hnorm.closed hAF hX
            have hss : A ∩ X ⊂ X := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun hEq =>
              hAnC (mem_filter.2 ⟨hAF, hEq ▸ inter_subset_left⟩)⟩
            exact hK (A ∩ X) hAXF hss
      _ = ((F \ C).card : ℝ) * K := by rw [sum_const, nsmul_eq_mul]
      _ = (2 * (t : ℝ) - (occurs F X : ℝ)) * K := by
            have hsc : (F \ C).card = 2 * t - occurs F X := by
              rw [card_sdiff_of_subset hC_sub, hFcard, hC_card]
            rw [hsc, Nat.cast_sub (by omega : occurs F X ≤ 2 * t)]
            push_cast; ring
  have hdc : ∑ x ∈ X, (pointOccurs F x : ℝ) = ∑ A ∈ F, ((A ∩ X).card : ℝ) := by
    exact_mod_cast hdc_nat
  linarith

/-- Consequence of `trace_marginal_bound`: if `occurs F X ≤ β * t` with `β < 1` and
every proper closed subset of `X` has size at most `K` (`0 ≤ K`), then
`(1 - β) * |X| ≤ (2 - β) * K`. -/
theorem size_le_of_occurs_le_trace
    {F : Finset (Finset α)} {U X : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t) (ht : 0 < t)
    (hX : X ∈ F) {K β : ℝ} (hβ1 : β < 1)
    (hK : ∀ Y ∈ F, Y ⊂ X → (Y.card : ℝ) ≤ K)
    (hg : (occurs F X : ℝ) ≤ β * (t : ℝ)) :
    (1 - β) * (X.card : ℝ) ≤ (2 - β) * K := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  by_cases hXK : (X.card : ℝ) ≤ K
  · have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hXK, hX0, hβ1]
  · push Not at hXK
    have htr := trace_marginal_bound hnorm hFcard hX hK
    have hrearr : ((X.card : ℝ) - K) * ((t : ℝ) - (occurs F X : ℝ)) ≤ (t : ℝ) * K := by linarith
    have hlow : ((X.card : ℝ) - K) * ((1 - β) * (t : ℝ)) ≤
        ((X.card : ℝ) - K) * ((t : ℝ) - (occurs F X : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hcomb : ((1 - β) * (X.card : ℝ) - (2 - β) * K) * (t : ℝ) ≤ 0 := by
      have : ((1 - β) * (X.card : ℝ) - (2 - β) * K) * (t : ℝ) =
          ((X.card : ℝ) - K) * ((1 - β) * (t : ℝ)) - (t : ℝ) * K := by ring
      linarith
    nlinarith only [hcomb, ht_pos]

/-- Strict form for rank-3 plane caps: if `occurs F P < γ * t` and `K < |P|`, then
`(1 - γ) * |P| < (2 - γ) * K`. -/
theorem size_lt_of_occurs_lt_trace
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t) (ht : 0 < t)
    (hP : P ∈ F) {K γ : ℝ} (hKP : K < (P.card : ℝ))
    (hK : ∀ Y ∈ F, Y ⊂ P → (Y.card : ℝ) ≤ K)
    (hg : (occurs F P : ℝ) < γ * (t : ℝ)) :
    (1 - γ) * (P.card : ℝ) < (2 - γ) * K := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have htr := trace_marginal_bound hnorm hFcard hP hK
  have hrearr : ((P.card : ℝ) - K) * ((t : ℝ) - (occurs F P : ℝ)) ≤ (t : ℝ) * K := by linarith
  have hlow : ((P.card : ℝ) - K) * ((1 - γ) * (t : ℝ)) <
      ((P.card : ℝ) - K) * ((t : ℝ) - (occurs F P : ℝ)) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hcomb : ((1 - γ) * (P.card : ℝ) - (2 - γ) * K) * (t : ℝ) < 0 := by
    have : ((1 - γ) * (P.card : ℝ) - (2 - γ) * K) * (t : ℝ) =
        ((P.card : ℝ) - K) * ((1 - γ) * (t : ℝ)) - (t : ℝ) * K := by ring
    linarith
  nlinarith only [hcomb, ht_pos]

/-! ## Ordered distinct triples and expectation lower bound -/

/-- The finset of ordered triples `(A, B, C)` of pairwise distinct members of `S`. -/
def distinctTriples {β : Type*} [DecidableEq β] (S : Finset β) : Finset ((β × β) × β) :=
  ((S ×ˢ S) ×ˢ S).filter (fun T => T.1.1 ≠ T.1.2 ∧ T.1.1 ≠ T.2 ∧ T.1.2 ≠ T.2)

theorem mem_distinctTriples {β : Type*} [DecidableEq β] {S : Finset β} {T : (β × β) × β} :
    T ∈ distinctTriples S ↔
      T.1.1 ∈ S ∧ T.1.2 ∈ S ∧ T.2 ∈ S ∧ T.1.1 ≠ T.1.2 ∧ T.1.1 ≠ T.2 ∧ T.1.2 ≠ T.2 := by
  simp only [distinctTriples, mem_filter, mem_product]
  tauto

theorem card_distinctTriples {β : Type*} [DecidableEq β] (S : Finset β) :
    (distinctTriples S).card = S.card * (S.card - 1) * (S.card - 2) := by
  have hbij : (distinctTriples S).card =
      ∑ a ∈ S, ∑ b ∈ S.erase a, ((S.erase a).erase b).card := by
    have h1 : (distinctTriples S).card =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) := by
      unfold distinctTriples
      rw [card_filter, sum_product, sum_congr rfl (fun _ _ => rfl)]
      rw [sum_product]
    rw [h1]
    refine sum_congr rfl fun a ha => ?_
    have hb_eq : ∑ b ∈ S, ∑ c ∈ S, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) =
        ∑ b ∈ S.erase a, ∑ c ∈ S, (if a ≠ c ∧ b ≠ c then 1 else 0) := by
      rw [← add_sum_erase S _ ha]
      have h0 : ∑ c ∈ S, (if a ≠ a ∧ a ≠ c ∧ a ≠ c then 1 else 0) = 0 := by simp
      rw [h0, zero_add]
      refine sum_congr rfl fun b hb => sum_congr rfl fun c _ => ?_
      have hab : a ≠ b := Ne.symm (mem_erase.1 hb).1
      simp [hab]
    rw [hb_eq]
    refine sum_congr rfl fun b hb => ?_
    have hc_eq : ∑ c ∈ S, (if a ≠ c ∧ b ≠ c then 1 else 0) = ((S.erase a).erase b).card := by
      rw [← card_filter]
      congr 1
      ext c
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hcS, hac, hbc⟩; exact ⟨Ne.symm hbc, Ne.symm hac, hcS⟩
      · rintro ⟨hcb, hca, hcS⟩; exact ⟨hcS, Ne.symm hca, Ne.symm hcb⟩
    exact hc_eq
  rw [hbij]
  calc ∑ a ∈ S, ∑ b ∈ S.erase a, ((S.erase a).erase b).card
      = ∑ a ∈ S, ∑ _ ∈ S.erase a, (S.card - 2) := by
          refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
          rw [card_erase_of_mem hb, card_erase_of_mem ha]
          omega
    _ = ∑ a ∈ S, (S.card - 1) * (S.card - 2) := by
          refine sum_congr rfl fun a ha => ?_
          rw [sum_const, smul_eq_mul, card_erase_of_mem ha]
    _ = S.card * (S.card - 1) * (S.card - 2) := by
          rw [sum_const, smul_eq_mul, mul_assoc]

/-- Ordered distinct pairs `(a, b)` in `S`. -/
def distinctPairs {β : Type*} [DecidableEq β] (S : Finset β) : Finset (β × β) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2)

theorem card_distinctPairs {β : Type*} [DecidableEq β] (S : Finset β) :
    (distinctPairs S).card = S.card * (S.card - 1) := by
  have hbij : (distinctPairs S).card = ∑ a ∈ S, (S.erase a).card := by
    unfold distinctPairs
    rw [card_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter]
    congr 1
    ext b
    simp only [mem_filter, mem_erase, ne_comm]
    tauto
  rw [hbij]
  calc ∑ a ∈ S, (S.erase a).card
      = ∑ _ ∈ S, (S.card - 1) := sum_congr rfl fun a ha => card_erase_of_mem ha
    _ = S.card * (S.card - 1) := by rw [sum_const, smul_eq_mul]

/-- Lower bound on the sum of triple intersection sizes over all ordered distinct
triples of `F` when every element of `U` lies in at least `t` members of `F`. -/
theorem ordered_triple_inter_sum_ge
    {F : Finset (Finset α)} {U : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ U) {t : ℕ} (hfreq : ∀ x ∈ U, t ≤ pointOccurs F x) :
    U.card * (t * (t - 1) * (t - 2)) ≤
      ∑ T ∈ distinctTriples F, (T.1.1 ∩ T.1.2 ∩ T.2).card := by
  have hdc : ∑ T ∈ distinctTriples F, (T.1.1 ∩ T.1.2 ∩ T.2).card =
      ∑ x ∈ U, (distinctTriples (F.filter (x ∈ ·))).card := by
    calc ∑ T ∈ distinctTriples F, (T.1.1 ∩ T.1.2 ∩ T.2).card
        = ∑ T ∈ distinctTriples F, ∑ x ∈ U, (if x ∈ T.1.1 ∩ T.1.2 ∩ T.2 then 1 else 0) := by
            refine sum_congr rfl fun T hT => ?_
            have hTsub : T.1.1 ∩ T.1.2 ∩ T.2 ⊆ U :=
              (inter_subset_left.trans inter_subset_left).trans (hsub T.1.1 (mem_distinctTriples.1 hT).1)
            rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 hTsub]
      _ = ∑ x ∈ U, ∑ T ∈ distinctTriples F, (if x ∈ T.1.1 ∩ T.1.2 ∩ T.2 then 1 else 0) := sum_comm
      _ = ∑ x ∈ U, (distinctTriples (F.filter (x ∈ ·))).card := by
            refine sum_congr rfl fun x _ => ?_
            rw [← card_filter]
            congr 1
            ext T
            simp only [mem_filter, mem_distinctTriples, mem_inter]
            tauto
  rw [hdc]
  calc U.card * (t * (t - 1) * (t - 2))
      = ∑ _ ∈ U, (t * (t - 1) * (t - 2)) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ U, (distinctTriples (F.filter (x ∈ ·))).card := by
          refine sum_le_sum fun x hx => ?_
          rw [card_distinctTriples]
          have hfx : t ≤ (F.filter (x ∈ ·)).card := hfreq x hx
          exact Nat.mul_le_mul (Nat.mul_le_mul hfx (Nat.sub_le_sub_right hfx 1))
            (Nat.sub_le_sub_right hfx 2)

/-! ## Abstract linear-overlap star-system bounds -/

/-- Pair-mass bound: a family of stars `S i ⊆ F` with pairwise intersections of size at most `1`
has `∑ i ∈ I, |S i| * (|S i| - 1) ≤ |F| * (|F| - 1)`. -/
theorem star_pair_sum_le {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    {F : Finset β} {I : Finset ι} {S : ι → Finset β}
    (hsub : ∀ i ∈ I, S i ⊆ F)
    (hlin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ 1) :
    ∑ i ∈ I, (S i).card * ((S i).card - 1) ≤ F.card * (F.card - 1) := by
  have hdisj : Set.PairwiseDisjoint (I : Set ι) (fun i => distinctPairs (S i)) := by
    intro i hi j hj hne
    change Disjoint (distinctPairs (S i)) (distinctPairs (S j))
    rw [disjoint_left]
    intro p hp1 hp2
    have h1 := mem_filter.1 hp1
    have h2 := mem_filter.1 hp2
    have ha1 := (mem_product.1 h1.1).1
    have hb1 := (mem_product.1 h1.1).2
    have ha2 := (mem_product.1 h2.1).1
    have hb2 := (mem_product.1 h2.1).2
    have hsubp : ({p.1, p.2} : Finset β) ⊆ S i ∩ S j :=
      insert_subset_iff.2 ⟨mem_inter.2 ⟨ha1, ha2⟩, singleton_subset_iff.2 (mem_inter.2 ⟨hb1, hb2⟩)⟩
    have hc := card_le_card hsubp
    rw [card_pair h1.2] at hc
    have := hlin i hi j hj hne
    omega
  have hbi : I.biUnion (fun i => distinctPairs (S i)) ⊆ distinctPairs F := by
    intro p hp
    rcases mem_biUnion.1 hp with ⟨i, hi, hpS⟩
    have h1 := mem_filter.1 hpS
    exact mem_filter.2 ⟨mem_product.2 ⟨hsub i hi (mem_product.1 h1.1).1,
      hsub i hi (mem_product.1 h1.1).2⟩, h1.2⟩
  calc ∑ i ∈ I, (S i).card * ((S i).card - 1)
      = ∑ i ∈ I, (distinctPairs (S i)).card :=
          sum_congr rfl fun i _ => (card_distinctPairs (S i)).symm
    _ = (I.biUnion (fun i => distinctPairs (S i))).card := (card_biUnion hdisj).symm
    _ ≤ (distinctPairs F).card := card_le_card hbi
    _ = F.card * (F.card - 1) := card_distinctPairs F

/-- Bonferroni union bound for linear-overlap stars:
`2 * ∑ i ∈ J, |S i| ≤ 2 * |F| + |J| * (|J| - 1)`. -/
theorem star_bonferroni_sum_le {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    {F : Finset β} {I J : Finset ι} {S : ι → Finset β}
    (hJI : J ⊆ I) (hsub : ∀ i ∈ I, S i ⊆ F)
    (hlin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ 1) :
    2 * ∑ i ∈ J, (S i).card ≤ 2 * F.card + J.card * (J.card - 1) := by
  have hstrong : ∀ K : Finset ι, K ⊆ I →
      2 * ∑ i ∈ K, (S i).card ≤ 2 * (K.biUnion S).card + K.card * (K.card - 1) := by
    intro K
    induction K using Finset.induction_on with
    | empty => intro _; simp
    | @insert a K ha ih =>
      intro hKI
      have hK_sub : K ⊆ I := (subset_insert a K).trans hKI
      have haI : a ∈ I := hKI (mem_insert_self a K)
      have hih := ih hK_sub
      have hunion : (insert a K).biUnion S = S a ∪ K.biUnion S := by simp
      have hinc := card_union_add_card_inter (S a) (K.biUnion S)
      have hinter_eq : S a ∩ K.biUnion S = K.biUnion (fun j => S a ∩ S j) := by
        ext x; simp only [mem_inter, mem_biUnion]
        constructor
        · rintro ⟨hxa, j, hj, hxj⟩; exact ⟨j, hj, hxa, hxj⟩
        · rintro ⟨j, hj, hxa, hxj⟩; exact ⟨hxa, j, hj, hxj⟩
      have hinter_le : (S a ∩ K.biUnion S).card ≤ K.card := by
        rw [hinter_eq]
        calc (K.biUnion (fun j => S a ∩ S j)).card
            ≤ ∑ j ∈ K, (S a ∩ S j).card := card_biUnion_le
          _ ≤ ∑ _ ∈ K, 1 := sum_le_sum fun j hj =>
                hlin a haI j (hK_sub hj) (fun hEq => ha (hEq ▸ hj))
          _ = K.card := by simp
      have hsum_ins : ∑ i ∈ insert a K, (S i).card = (S a).card + ∑ i ∈ K, (S i).card :=
        sum_insert ha
      have hcard_ins : (insert a K).card = K.card + 1 := card_insert_of_notMem ha
      have harith : K.card * (K.card - 1) + 2 * K.card = (K.card + 1) * K.card := by
        cases hKc : K.card with
        | zero => simp
        | succ m =>
          have : (m + 1) * m + 2 * (m + 1) = (m + 1 + 1) * (m + 1) := by ring
          simpa using this
      rw [hunion, hsum_ins, hcard_ins, Nat.add_sub_cancel]
      omega
  have hle := hstrong J hJI
  have hbi_le : (J.biUnion S).card ≤ F.card :=
    card_le_card (biUnion_subset.2 fun i hi => hsub i (hJI hi))
  omega

/-- Cauchy–Schwarz incidence bound for linear-overlap stars:
`(∑ i ∈ J, |S i|)^2 ≤ |F| * ((∑ i ∈ J, |S i|) + |J| * (|J| - 1))`. -/
theorem star_cauchy_schwarz_sum {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    {F : Finset β} {I J : Finset ι} {S : ι → Finset β}
    (hJI : J ⊆ I) (hsub : ∀ i ∈ I, S i ⊆ F)
    (hlin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ 1) :
    (∑ i ∈ J, ((S i).card : ℝ)) ^ 2 ≤
      (F.card : ℝ) * ((∑ i ∈ J, ((S i).card : ℝ)) + (J.card : ℝ) * ((J.card : ℝ) - 1)) := by
  let deg : β → ℝ := fun x => ((J.filter (fun i => x ∈ S i)).card : ℝ)
  have hsum_deg : ∑ x ∈ F, deg x = ∑ i ∈ J, ((S i).card : ℝ) := by
    have hnat : ∑ x ∈ F, (J.filter (fun i => x ∈ S i)).card = ∑ i ∈ J, (S i).card := by
      calc ∑ x ∈ F, (J.filter (fun i => x ∈ S i)).card
          = ∑ x ∈ F, ∑ i ∈ J, (if x ∈ S i then 1 else 0) :=
              sum_congr rfl fun x _ => by simp only [card_filter]
        _ = ∑ i ∈ J, ∑ x ∈ F, (if x ∈ S i then 1 else 0) := sum_comm
        _ = ∑ i ∈ J, (S i).card :=
              sum_congr rfl fun i hi => by
                rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hsub i (hJI hi))]
    dsimp only [deg]
    exact_mod_cast hnat
  have hcs := sq_sum_le_card_mul_sum_sq F deg
  rw [hsum_deg] at hcs
  have hsq_le : ∑ x ∈ F, (deg x) ^ 2 ≤
      (∑ i ∈ J, ((S i).card : ℝ)) + (J.card : ℝ) * ((J.card : ℝ) - 1) := by
    have hsq_nat : ∑ x ∈ F, (J.filter (fun i => x ∈ S i)).card ^ 2 =
        ∑ i ∈ J, ∑ j ∈ J, (S i ∩ S j).card := by
      calc ∑ x ∈ F, (J.filter (fun i => x ∈ S i)).card ^ 2
          = ∑ x ∈ F, ∑ i ∈ J, ∑ j ∈ J, (if x ∈ S i ∧ x ∈ S j then 1 else 0) := by
              refine sum_congr rfl fun x _ => ?_
              rw [sq, card_filter, sum_mul]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_
              by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [hi, hj]
        _ = ∑ i ∈ J, ∑ x ∈ F, ∑ j ∈ J, (if x ∈ S i ∧ x ∈ S j then 1 else 0) := sum_comm
        _ = ∑ i ∈ J, ∑ j ∈ J, ∑ x ∈ F, (if x ∈ S i ∧ x ∈ S j then 1 else 0) :=
              sum_congr rfl fun i _ => sum_comm
        _ = ∑ i ∈ J, ∑ j ∈ J, (S i ∩ S j).card := by
              refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
              rw [← card_filter]
              have hinter_sub : S i ∩ S j ⊆ F := inter_subset_left.trans (hsub i (hJI hi))
              have hfeq : F.filter (fun x => x ∈ S i ∧ x ∈ S j) = S i ∩ S j := by
                ext x; simp only [mem_filter, mem_inter]
                exact ⟨fun h => h.2, fun h => ⟨hinter_sub (mem_inter.2 h), h⟩⟩
              rw [hfeq]
    have hbound_nat : ∑ i ∈ J, ∑ j ∈ J, (S i ∩ S j).card ≤
        (∑ i ∈ J, (S i).card) + J.card * (J.card - 1) := by
      have hsplit_diag : ∑ i ∈ J, ∑ j ∈ J, (S i ∩ S j).card =
          (∑ i ∈ J, (S i).card) + ∑ i ∈ J, ∑ j ∈ J.erase i, (S i ∩ S j).card := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [← add_sum_erase J _ hi, inter_self]
      rw [hsplit_diag]
      refine Nat.add_le_add_left ?_ _
      calc ∑ i ∈ J, ∑ j ∈ J.erase i, (S i ∩ S j).card
          ≤ ∑ i ∈ J, ∑ _ ∈ J.erase i, 1 :=
              sum_le_sum fun i hi => sum_le_sum fun j hj =>
                hlin i (hJI hi) j (hJI (mem_of_mem_erase hj)) (Ne.symm (mem_erase.1 hj).1)
        _ = ∑ i ∈ J, (J.card - 1) :=
              sum_congr rfl fun i hi => by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hi]
        _ = J.card * (J.card - 1) := by rw [sum_const, smul_eq_mul]
    have hcast_eq : ∑ x ∈ F, (deg x) ^ 2 = ((∑ x ∈ F, (J.filter (fun i => x ∈ S i)).card ^ 2 : ℕ) : ℝ) := by
      simp [deg]
    rw [hcast_eq, hsq_nat]
    have hnat_r : ((∑ i ∈ J, ∑ j ∈ J, (S i ∩ S j).card : ℕ) : ℝ) ≤
        ((∑ i ∈ J, (S i).card : ℕ) : ℝ) + ((J.card * (J.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hbound_nat
    have hJmul : ((J.card * (J.card - 1) : ℕ) : ℝ) = (J.card : ℝ) * ((J.card : ℝ) - 1) := by
      cases hJc : J.card with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel]
        push_cast; ring
    rw [hJmul] at hnat_r
    simpa [Nat.cast_sum] using hnat_r
  exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _))

/-- Termwise triple-ratio inequality: for `g ≤ M` and `3 ≤ M`,
`g(g - 1)(g - 2) / (M(M - 1)(M - 2)) ≤ (g / M)^3`. -/
private theorem triple_ratio_le_cube {g M : ℕ} (hgM : g ≤ M) (hM3 : 3 ≤ M) :
    ((g * (g - 1) * (g - 2) : ℕ) : ℝ) / ((M * (M - 1) * (M - 2) : ℕ) : ℝ) ≤
      ((g : ℝ) / (M : ℝ)) ^ 3 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hden_pos : (0 : ℝ) < ((M * (M - 1) * (M - 2) : ℕ) : ℝ) := by
    have : 0 < M * (M - 1) * (M - 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  by_cases hg3 : g < 3
  · have h0 : g * (g - 1) * (g - 2) = 0 := by
      interval_cases g <;> simp
    rw [h0, Nat.cast_zero, zero_div]
    positivity
  · push Not at hg3
    have hg1 : M * (g - 1) ≤ g * (M - 1) := by
      have : M * g = g * M := Nat.mul_comm M g
      zify [show 1 ≤ g by omega, show 1 ≤ M by omega]
      nlinarith
    have hg2 : M * (g - 2) ≤ g * (M - 2) := by
      zify [show 2 ≤ g by omega, show 2 ≤ M by omega]
      nlinarith
    have hprod_nat : (g * (g - 1) * (g - 2)) * M ^ 3 ≤ g ^ 3 * (M * (M - 1) * (M - 2)) := by
      have h1 : (g - 1) * (g - 2) * M ^ 2 ≤ g ^ 2 * ((M - 1) * (M - 2)) := by
        calc (g - 1) * (g - 2) * M ^ 2
            = (M * (g - 1)) * (M * (g - 2)) := by ring
          _ ≤ (g * (M - 1)) * (g * (M - 2)) := Nat.mul_le_mul hg1 hg2
          _ = g ^ 2 * ((M - 1) * (M - 2)) := by ring
      have h2 := Nat.mul_le_mul_left (g * M) h1
      calc (g * (g - 1) * (g - 2)) * M ^ 3
          = (g * M) * ((g - 1) * (g - 2) * M ^ 2) := by ring
        _ ≤ (g * M) * (g ^ 2 * ((M - 1) * (M - 2))) := h2
        _ = g ^ 3 * (M * (M - 1) * (M - 2)) := by ring
    have hprod_r : ((g * (g - 1) * (g - 2) : ℕ) : ℝ) * (M : ℝ) ^ 3 ≤
        (g : ℝ) ^ 3 * ((M * (M - 1) * (M - 2) : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    rw [div_pow, div_le_div_iff₀ hden_pos (by positivity)]
    exact hprod_r

/-- Heavy/light star-triple probability bound: split `I` at threshold `τ * M` (`0 < τ ≤ 1`).
If the heavy stars `H = {i ∈ I | τ * M ≤ |S i|}` have total incidence `∑ i ∈ H, |S i| ≤ C * M`
and every star has `|S i| ≤ δ * M`, then the triple probability satisfies
`p ≤ δ^2 * C + τ`. -/
theorem star_triple_prob_heavy_light {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    {F : Finset β} {I : Finset ι} {S : ι → Finset β}
    (hM3 : 3 ≤ F.card)
    (hsub : ∀ i ∈ I, S i ⊆ F)
    (hlin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ 1)
    {δ τ C : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hcap : ∀ i ∈ I, ((S i).card : ℝ) ≤ δ * (F.card : ℝ))
    (hheavy : ∑ i ∈ I.filter (fun i => τ * (F.card : ℝ) ≤ ((S i).card : ℝ)), ((S i).card : ℝ) ≤
      C * (F.card : ℝ)) :
    ((∑ i ∈ I, (S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ) /
      ((F.card * (F.card - 1) * (F.card - 2) : ℕ) : ℝ) ≤ δ ^ 2 * C + τ := by
  classical
  let M := F.card
  let D : ℝ := ((M * (M - 1) * (M - 2) : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hD_pos : 0 < D := by
    have : 0 < M * (M - 1) * (M - 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    dsimp only [D]
    exact_mod_cast this
  let H := I.filter (fun i => τ * (M : ℝ) ≤ ((S i).card : ℝ))
  let L := I.filter (fun i => ¬ τ * (M : ℝ) ≤ ((S i).card : ℝ))
  have hsplit : ∑ i ∈ I, ((S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) =
      (∑ i ∈ H, (S i).card * ((S i).card - 1) * ((S i).card - 2)) +
      (∑ i ∈ L, (S i).card * ((S i).card - 1) * ((S i).card - 2)) :=
    (sum_filter_add_sum_filter_not I (fun i => τ * (M : ℝ) ≤ ((S i).card : ℝ)) _).symm
  rw [hsplit, Nat.cast_add, add_div]
  -- Heavy part ≤ δ^2 * C.
  have hH_le : ((∑ i ∈ H, (S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ) / D ≤
      δ ^ 2 * C := by
    rw [Nat.cast_sum, sum_div]
    calc ∑ i ∈ H, (((S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ) / D
        ≤ ∑ i ∈ H, δ ^ 2 * (((S i).card : ℝ) / (M : ℝ)) := by
            refine sum_le_sum fun i hi => ?_
            have hiI := (mem_filter.1 hi).1
            have hgM : (S i).card ≤ M := card_le_card (hsub i hiI)
            have hcube := triple_ratio_le_cube hgM hM3
            have hgi_le : ((S i).card : ℝ) / (M : ℝ) ≤ δ :=
              (div_le_iff₀ hM_pos).2 (hcap i hiI)
            have hgi_nn : 0 ≤ ((S i).card : ℝ) / (M : ℝ) := by positivity
            have hsq_le : (((S i).card : ℝ) / (M : ℝ)) ^ 2 ≤ δ ^ 2 := by
              nlinarith only [hgi_le, hgi_nn]
            have h3_le : (((S i).card : ℝ) / (M : ℝ)) ^ 3 ≤ δ ^ 2 * (((S i).card : ℝ) / (M : ℝ)) := by
              have : (((S i).card : ℝ) / (M : ℝ)) ^ 3 =
                  (((S i).card : ℝ) / (M : ℝ)) ^ 2 * (((S i).card : ℝ) / (M : ℝ)) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hsq_le hgi_nn
            exact hcube.trans h3_le
      _ = δ ^ 2 * ((∑ i ∈ H, ((S i).card : ℝ)) / (M : ℝ)) := by
            rw [← mul_sum, sum_div]
      _ ≤ δ ^ 2 * C := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
            exact (div_le_iff₀ hM_pos).2 hheavy
  -- Light part ≤ τ.
  have hL_le : ((∑ i ∈ L, (S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ) / D ≤ τ := by
    rw [div_le_iff₀ hD_pos, Nat.cast_sum]
    have hD_eq : D = ((M * (M - 1) : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ) := by
      dsimp only [D]; push_cast; ring
    have hterm : ∀ i ∈ L,
        (((S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ) ≤
          τ * ((M - 2 : ℕ) : ℝ) * (((S i).card * ((S i).card - 1) : ℕ) : ℝ) := by
      intro i hi
      have hlt : ((S i).card : ℝ) < τ * (M : ℝ) := not_le.1 (mem_filter.1 hi).2
      by_cases hg3 : (S i).card < 3
      · have h0 : (S i).card * ((S i).card - 1) * ((S i).card - 2) = 0 := by
          interval_cases (S i).card <;> simp
        rw [h0, Nat.cast_zero]; positivity
      · push Not at hg3
        have hg2_r : (((S i).card - 2 : ℕ) : ℝ) ≤ τ * ((M - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; linarith
        have hcast : (((S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ) =
            (((S i).card - 2 : ℕ) : ℝ) * (((S i).card * ((S i).card - 1) : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        exact mul_le_mul_of_nonneg_right hg2_r (Nat.cast_nonneg _)
    have hpair_L : ∑ i ∈ L, (S i).card * ((S i).card - 1) ≤ M * (M - 1) := by
      have h1 : ∑ i ∈ L, (S i).card * ((S i).card - 1) ≤
          ∑ i ∈ I, (S i).card * ((S i).card - 1) :=
        sum_le_sum_of_subset (filter_subset _ _)
      exact h1.trans (star_pair_sum_le hsub hlin)
    have hpair_Lr : ∑ i ∈ L, (((S i).card * ((S i).card - 1) : ℕ) : ℝ) ≤ ((M * (M - 1) : ℕ) : ℝ) := by
      exact_mod_cast hpair_L
    calc ∑ i ∈ L, (((S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ)
        ≤ ∑ i ∈ L, τ * ((M - 2 : ℕ) : ℝ) * (((S i).card * ((S i).card - 1) : ℕ) : ℝ) :=
            sum_le_sum hterm
      _ = τ * ((M - 2 : ℕ) : ℝ) * ∑ i ∈ L, (((S i).card * ((S i).card - 1) : ℕ) : ℝ) := by
            rw [← mul_sum]
      _ ≤ τ * ((M - 2 : ℕ) : ℝ) * ((M * (M - 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hpair_Lr (by positivity)
      _ = τ * D := by rw [hD_eq]; ring
  linarith

/-- Weighted Cauchy–Schwarz star-triple bound (`frankl-23000-cutoff.md`):
for linear-overlap stars `S i ⊆ F` (`|F| = M ≥ 3`) with `|S i| ≤ δ * M` (`0 ≤ δ ≤ 1`),
the triple probability `p = (∑ i ∈ I, g_i(g_i-1)(g_i-2)) / (M(M-1)(M-2))` satisfies
`p^2 ≤ δ^2 * p + M / (M - 2)^2`. -/
theorem weighted_star_triple_bound {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    {F : Finset β} {I : Finset ι} {S : ι → Finset β}
    (hM3 : 3 ≤ F.card)
    (hsub : ∀ i ∈ I, S i ⊆ F)
    (hlin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ 1)
    {δ : ℝ} (hδ1 : δ ≤ 1)
    (hcap : ∀ i ∈ I, ((S i).card : ℝ) ≤ δ * (F.card : ℝ)) :
    let M : ℝ := (F.card : ℝ)
    let p : ℝ := ((∑ i ∈ I, (S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ) /
      ((F.card * (F.card - 1) * (F.card - 2) : ℕ) : ℝ)
    p * p ≤ δ ^ 2 * p + M / (M - 2) ^ 2 := by
  dsimp only
  let I3 := I.filter (fun i => 3 ≤ (S i).card)
  have hT_eq : ∑ i ∈ I, (S i).card * ((S i).card - 1) * ((S i).card - 2) =
      ∑ i ∈ I3, (S i).card * ((S i).card - 1) * ((S i).card - 2) := by
    symm
    refine sum_subset (filter_subset _ _) fun i hiI hi3 => ?_
    have hlt : (S i).card < 3 := by
      by_contra hge; exact hi3 (mem_filter.2 ⟨hiI, by omega⟩)
    interval_cases (S i).card <;> simp
  rw [hT_eq]
  by_cases hI3ne : I3.Nonempty
  · obtain ⟨i0, hi0⟩ := hI3ne
    have hδM3 : (3 : ℝ) ≤ δ * (F.card : ℝ) := by
      have h1 : (3 : ℝ) ≤ ((S i0).card : ℝ) := by exact_mod_cast (mem_filter.1 hi0).2
      exact h1.trans (hcap i0 (mem_filter.1 hi0).1)
    let w : ι → ℝ := fun i => (((S i).card - 1 : ℕ) : ℝ) * (((S i).card - 2 : ℕ) : ℝ)
    let f : β → ℝ := fun x => ∑ i ∈ I3, if x ∈ S i then w i else 0
    let T : ℝ := ((∑ i ∈ I3, (S i).card * ((S i).card - 1) * ((S i).card - 2) : ℕ) : ℝ)
    have hsum_f : ∑ x ∈ F, f x = T := by
      calc ∑ x ∈ F, f x
          = ∑ i ∈ I3, ∑ x ∈ F, (if x ∈ S i then w i else 0) := sum_comm
        _ = ∑ i ∈ I3, ((S i).card : ℝ) * w i := by
              refine sum_congr rfl fun i hi => ?_
              rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter,
                inter_eq_right.2 (hsub i (mem_filter.1 hi).1)]
        _ = T := by
              dsimp only [T, w]
              rw [Nat.cast_sum]
              refine sum_congr rfl fun i _ => ?_
              push_cast; ring
    have hcs := sq_sum_le_card_mul_sum_sq F f
    rw [hsum_f] at hcs
    have hsq_expand : ∑ x ∈ F, (f x) ^ 2 =
        ∑ i ∈ I3, ∑ j ∈ I3, ((S i ∩ S j).card : ℝ) * (w i * w j) := by
      calc ∑ x ∈ F, (f x) ^ 2
          = ∑ x ∈ F, ∑ i ∈ I3, ∑ j ∈ I3, (if x ∈ S i ∧ x ∈ S j then w i * w j else 0) := by
              refine sum_congr rfl fun x _ => ?_
              dsimp only [f]
              rw [sq, sum_mul]
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_
              by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [hi, hj]
        _ = ∑ i ∈ I3, ∑ x ∈ F, ∑ j ∈ I3, (if x ∈ S i ∧ x ∈ S j then w i * w j else 0) := sum_comm
        _ = ∑ i ∈ I3, ∑ j ∈ I3, ∑ x ∈ F, (if x ∈ S i ∧ x ∈ S j then w i * w j else 0) :=
              sum_congr rfl fun i _ => sum_comm
        _ = ∑ i ∈ I3, ∑ j ∈ I3, ((S i ∩ S j).card : ℝ) * (w i * w j) := by
              refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
              rw [← sum_filter, sum_const, nsmul_eq_mul]
              have hinter_sub : S i ∩ S j ⊆ F :=
                inter_subset_left.trans (hsub i (mem_filter.1 hi).1)
              have hfeq : F.filter (fun x => x ∈ S i ∧ x ∈ S j) = S i ∩ S j := by
                ext x; simp only [mem_filter, mem_inter]
                exact ⟨fun h => h.2, fun h => ⟨hinter_sub (mem_inter.2 h), h⟩⟩
              rw [hfeq]
    have hw_nn : ∀ i ∈ I3, 0 ≤ w i := fun i _ => by dsimp only [w]; positivity
    have hsq_bound : ∑ x ∈ F, (f x) ^ 2 ≤
        (∑ i ∈ I3, ((S i).card : ℝ) * (w i) ^ 2) + (∑ i ∈ I3, w i) ^ 2 := by
      rw [hsq_expand]
      have hsplit_diag : ∑ i ∈ I3, ∑ j ∈ I3, ((S i ∩ S j).card : ℝ) * (w i * w j) =
          (∑ i ∈ I3, ((S i).card : ℝ) * (w i) ^ 2) +
          ∑ i ∈ I3, ∑ j ∈ I3.erase i, ((S i ∩ S j).card : ℝ) * (w i * w j) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [← add_sum_erase I3 _ hi, inter_self, sq]
      rw [hsplit_diag]
      refine add_le_add le_rfl ?_
      have hoff : ∑ i ∈ I3, ∑ j ∈ I3.erase i, ((S i ∩ S j).card : ℝ) * (w i * w j) ≤
          ∑ i ∈ I3, ∑ j ∈ I3, w i * w j := by
        refine sum_le_sum fun i hi => ?_
        calc ∑ j ∈ I3.erase i, ((S i ∩ S j).card : ℝ) * (w i * w j)
            ≤ ∑ j ∈ I3.erase i, w i * w j := by
                refine sum_le_sum fun j hj => ?_
                have h1 : ((S i ∩ S j).card : ℝ) ≤ 1 := by
                  exact_mod_cast hlin i (mem_filter.1 hi).1 j
                    (mem_filter.1 (mem_of_mem_erase hj)).1 (Ne.symm (mem_erase.1 hj).1)
                have hww : 0 ≤ w i * w j := mul_nonneg (hw_nn i hi) (hw_nn j (mem_of_mem_erase hj))
                nlinarith only [h1, hww]
          _ ≤ ∑ j ∈ I3, w i * w j :=
                sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
                  fun j hj _ => mul_nonneg (hw_nn i hi) (hw_nn j hj)
      have hprod_sq : ∑ i ∈ I3, ∑ j ∈ I3, w i * w j = (∑ i ∈ I3, w i) ^ 2 := by
        rw [sq, sum_mul]
        exact sum_congr rfl fun i _ => (mul_sum ..).symm
      exact hprod_sq ▸ hoff
    -- Bound each `w i ≤ (δ M - 1)(δ M - 2)` and `∑ w i ≤ M (M - 1)`.
    have hw_le : ∀ i ∈ I3, w i ≤ (δ * (F.card : ℝ) - 1) * (δ * (F.card : ℝ) - 2) := by
      intro i hi
      have hg3 : 3 ≤ (S i).card := (mem_filter.1 hi).2
      have hgi : ((S i).card : ℝ) ≤ δ * (F.card : ℝ) := hcap i (mem_filter.1 hi).1
      have h1 : (((S i).card - 1 : ℕ) : ℝ) ≤ δ * (F.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have h2 : (((S i).card - 2 : ℕ) : ℝ) ≤ δ * (F.card : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
    have hdiag_le : ∑ i ∈ I3, ((S i).card : ℝ) * (w i) ^ 2 ≤
        (δ * (F.card : ℝ) - 1) * (δ * (F.card : ℝ) - 2) * T := by
      have hT_form : T = ∑ i ∈ I3, ((S i).card : ℝ) * w i := by
        dsimp only [T, w]; rw [Nat.cast_sum]
        refine sum_congr rfl fun i _ => ?_; push_cast; ring
      rw [hT_form, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hgi_nn : 0 ≤ ((S i).card : ℝ) * w i := mul_nonneg (Nat.cast_nonneg _) (hw_nn i hi)
      have := mul_le_mul_of_nonneg_left (hw_le i hi) hgi_nn
      linarith [show ((S i).card : ℝ) * (w i) ^ 2 = ((S i).card : ℝ) * w i * w i by ring,
        show (δ * (F.card : ℝ) - 1) * (δ * (F.card : ℝ) - 2) * (((S i).card : ℝ) * w i) =
          ((S i).card : ℝ) * w i * ((δ * (F.card : ℝ) - 1) * (δ * (F.card : ℝ) - 2)) by ring]
    have hsum_w_le : ∑ i ∈ I3, w i ≤ (F.card : ℝ) * ((F.card : ℝ) - 1) := by
      have h1 : ∑ i ∈ I3, w i ≤ ((∑ i ∈ I, (S i).card * ((S i).card - 1) : ℕ) : ℝ) := by
        calc ∑ i ∈ I3, w i
            ≤ ∑ i ∈ I3, (((S i).card * ((S i).card - 1) : ℕ) : ℝ) := by
                refine sum_le_sum fun i hi => ?_
                have hg3 : 3 ≤ (S i).card := (mem_filter.1 hi).2
                have hle_nat : ((S i).card - 1) * ((S i).card - 2) ≤ (S i).card * ((S i).card - 1) := by
                  rw [Nat.mul_comm]
                  exact Nat.mul_le_mul_right _ (by omega)
                dsimp only [w]; exact_mod_cast hle_nat
          _ ≤ ∑ i ∈ I, (((S i).card * ((S i).card - 1) : ℕ) : ℝ) :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
          _ = ((∑ i ∈ I, (S i).card * ((S i).card - 1) : ℕ) : ℝ) := (Nat.cast_sum ..).symm
      have h2 : ((∑ i ∈ I, (S i).card * ((S i).card - 1) : ℕ) : ℝ) ≤
          ((F.card * (F.card - 1) : ℕ) : ℝ) := by exact_mod_cast star_pair_sum_le hsub hlin
      have h3 : ((F.card * (F.card - 1) : ℕ) : ℝ) = (F.card : ℝ) * ((F.card : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      exact h1.trans (h3 ▸ h2)
    have hsum_w_nn : 0 ≤ ∑ i ∈ I3, w i := sum_nonneg hw_nn
    have hsum_w_sq : (∑ i ∈ I3, w i) ^ 2 ≤ ((F.card : ℝ) * ((F.card : ℝ) - 1)) ^ 2 := by
      have hM1_nn : 0 ≤ (F.card : ℝ) * ((F.card : ℝ) - 1) := by
        have : (3 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hM3
        nlinarith
      nlinarith only [hsum_w_le, hsum_w_nn, hM1_nn]
    have hT_sq : T ^ 2 ≤ (F.card : ℝ) *
        ((δ * (F.card : ℝ) - 1) * (δ * (F.card : ℝ) - 2) * T +
          ((F.card : ℝ) * ((F.card : ℝ) - 1)) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hsq_bound.trans (add_le_add hdiag_le hsum_w_sq))
        (Nat.cast_nonneg _))
    -- Divide by `D^2` and use `(δ M - 1)(δ M - 2) ≤ δ^2 (M - 1)(M - 2)`.
    let M : ℝ := (F.card : ℝ)
    have hM3_r : (3 : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hM3
    let D : ℝ := ((F.card * (F.card - 1) * (F.card - 2) : ℕ) : ℝ)
    have hD_eq : D = M * (M - 1) * (M - 2) := by
      dsimp only [D, M]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have hD_pos : 0 < D := by rw [hD_eq]; nlinarith
    have hδ_poly : (δ * M - 1) * (δ * M - 2) ≤ δ ^ 2 * ((M - 1) * (M - 2)) := by
      have hdiff : δ ^ 2 * ((M - 1) * (M - 2)) - (δ * M - 1) * (δ * M - 2) =
          (1 - δ) * (3 * (δ * M) - 2 - 2 * δ) := by ring
      have h1 : 0 ≤ 1 - δ := by linarith
      have h2 : 0 ≤ 3 * (δ * M) - 2 - 2 * δ := by linarith
      nlinarith only [hdiff, h1, h2]
    have hT_nn : 0 ≤ T := Nat.cast_nonneg _
    have hT_sq2 : T ^ 2 ≤ M * (δ ^ 2 * ((M - 1) * (M - 2)) * T + (M * (M - 1)) ^ 2) := by
      have h1 : (δ * M - 1) * (δ * M - 2) * T ≤ δ ^ 2 * ((M - 1) * (M - 2)) * T :=
        mul_le_mul_of_nonneg_right hδ_poly hT_nn
      exact hT_sq.trans (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by linarith))
    have hdiv := div_le_div_of_nonneg_right hT_sq2 (sq_nonneg D)
    have hlhs : T / D * (T / D) = T ^ 2 / D ^ 2 := by ring
    have hM_ne : M ≠ 0 := by linarith
    have hM1_ne : M - 1 ≠ 0 := by linarith
    have hM2_ne : M - 2 ≠ 0 := by linarith
    have hrhs : M * (δ ^ 2 * ((M - 1) * (M - 2)) * T + (M * (M - 1)) ^ 2) / D ^ 2 =
        δ ^ 2 * (T / D) + M / (M - 2) ^ 2 := by
      rw [hD_eq]
      field_simp
    change T / D * (T / D) ≤ δ ^ 2 * (T / D) + M / (M - 2) ^ 2
    rw [hlhs, ← hrhs]
    exact hdiv
  · have hI3e : I3 = ∅ := not_nonempty_iff_eq_empty.1 hI3ne
    simp only [hI3e, sum_empty, Nat.cast_zero, zero_div, mul_zero, zero_add]
    have hM3_r : (3 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hM3
    positivity

/-! ## Rank-four star geometry and triple-intersection decomposition -/

/-- For a rank-4 member `R ∈ F` in a normalized rank-at-most-5 family, `occurs F R ≤ |U| - |R| + 1`. -/
theorem rank_four_occurs_le
    {F : Finset (Finset α)} {U R : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hR : R ∈ F) (hrR : r R = 4) :
    occurs F R ≤ U.card - R.card + 1 := by
  have hle := card_fiber_le_of_rank_four F (F.filter (R ⊆ ·)) hnorm.closed r
    hnorm.mono hnorm.top hR (by omega)
    (fun A hA => ⟨(mem_filter.1 hA).1, (mem_filter.1 hA).2,
      fun x hx => mem_sdiff.2 ⟨hnorm.subset A (mem_filter.1 hA).1 (mem_sdiff.1 hx).1,
        (mem_sdiff.1 hx).2⟩⟩)
  rw [card_sdiff_of_subset (hnorm.subset R hR)] at hle
  exact hle

/-- The intersection of any two distinct members of `F` has rank at most `4`. -/
theorem pair_inter_rank_le_four
    {F : Finset (Finset α)} {U A B : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) :
    r (A ∩ B) ≤ 4 := by
  have hi := hnorm.closed hA hB
  have htop := hnorm.top (A ∩ B) hi
  by_contra hgt
  have hr5 : r (A ∩ B) = 5 := by omega
  have hEqA : A ∩ B = A := by
    by_contra hneA
    have hlt := hnorm.mono hi hA (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hneA⟩)
    have := hnorm.top A hA
    omega
  have hEqB : A ∩ B = B := by
    by_contra hneB
    have hlt := hnorm.mono hi hB (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, hneB⟩)
    have := hnorm.top B hB
    omega
  exact hne (hEqA.symm.trans hEqB)

/-- The intersection of three pairwise distinct members of `F` has rank at most `4`. -/
theorem triple_inter_rank_le_four
    {F : Finset (Finset α)} {U A B C : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (hneAB : A ≠ B) :
    r (A ∩ B ∩ C) ≤ 4 := by
  have hAB := hnorm.closed hA hB
  have hABC := hnorm.closed hAB hC
  have hrAB := pair_inter_rank_le_four hnorm hA hB hneAB
  by_cases hEq : A ∩ B ∩ C = A ∩ B
  · rwa [hEq]
  · have hlt := hnorm.mono hABC hAB (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hEq⟩)
    omega

/-- Distinct rank-4 stars `F.filter (R ⊆ ·)` intersect in at most one member of `F`. -/
theorem rank_four_stars_inter_le_one
    {F : Finset (Finset α)} {U R₁ R₂ : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hR₁ : R₁ ∈ F) (hR₂ : R₂ ∈ F)
    (hr₁ : r R₁ = 4) (hr₂ : r R₂ = 4) (hne : R₁ ≠ R₂) :
    (F.filter (R₁ ⊆ ·) ∩ F.filter (R₂ ⊆ ·)).card ≤ 1 := by
  refine card_le_one.2 fun A hA B hB => ?_
  by_contra hAB
  have hA1 := mem_filter.1 (mem_inter.1 hA).1
  have hA2 := mem_filter.1 (mem_inter.1 hA).2
  have hB1 := mem_filter.1 (mem_inter.1 hB).1
  have hB2 := mem_filter.1 (mem_inter.1 hB).2
  have hi := hnorm.closed hA1.1 hB1.1
  have hri := pair_inter_rank_le_four hnorm hA1.1 hB1.1 hAB
  have hR₁_sub : R₁ ⊆ A ∩ B := subset_inter hA1.2 hB1.2
  have hR₂_sub : R₂ ⊆ A ∩ B := subset_inter hA2.2 hB2.2
  have hEq1 : R₁ = A ∩ B := by
    by_contra hne1
    have := hnorm.mono hR₁ hi (Finset.ssubset_iff_subset_ne.2 ⟨hR₁_sub, hne1⟩)
    omega
  have hEq2 : R₂ = A ∩ B := by
    by_contra hne2
    have := hnorm.mono hR₂ hi (Finset.ssubset_iff_subset_ne.2 ⟨hR₂_sub, hne2⟩)
    omega
  exact hne (hEq1.trans hEq2.symm)

/-- Master ambient contradiction engine: if every member of rank `≤ 3` has size `≤ α n`,
every member of rank `4` has size `≤ β n` (`α ≤ β`), and the triple probability `p` of
rank-4 stars exceeding `α n` satisfies `α + (β - α) * p < (t - 2) / (4 * (2t - 1))`, then
no such normalized family exists. -/
private theorem ambient_triple_contradiction
    {F : Finset (Finset α)} {U : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t) (ht3 : 3 ≤ t)
    (hUpos : 0 < U.card)
    {c₁ c₂ pBound : ℝ} (hc12 : c₁ ≤ c₂)
    (hlow : ∀ Y ∈ F, r Y ≤ 3 → (Y.card : ℝ) ≤ c₁ * (U.card : ℝ))
    (hr4 : ∀ R ∈ F, r R = 4 → (R.card : ℝ) ≤ c₂ * (U.card : ℝ))
    (hp : let Stars := F.filter (fun R => r R = 4 ∧ c₁ * (U.card : ℝ) < (R.card : ℝ))
      ((∑ R ∈ Stars, occurs F R * (occurs F R - 1) * (occurs F R - 2) : ℕ) : ℝ) /
        ((F.card * (F.card - 1) * (F.card - 2) : ℕ) : ℝ) ≤ pBound)
    (hcontra : c₁ + (c₂ - c₁) * pBound < ((t : ℝ) - 2) / (4 * (2 * (t : ℝ) - 1))) :
    False := by
  classical
  let Stars := F.filter (fun R => r R = 4 ∧ c₁ * (U.card : ℝ) < (R.card : ℝ))
  let Big := (distinctTriples F).filter (fun T => T.1.1 ∩ T.1.2 ∩ T.2 ∈ Stars)
  let Small := (distinctTriples F).filter (fun T => T.1.1 ∩ T.1.2 ∩ T.2 ∉ Stars)
  -- Exact identification of `Big` as the disjoint union of `distinctTriples (star R)`.
  have hBig_eq : Big = Stars.biUnion (fun R => distinctTriples (F.filter (R ⊆ ·))) := by
    ext T
    simp only [Big, mem_filter, mem_biUnion, mem_distinctTriples]
    constructor
    · rintro ⟨⟨hA, hB, hC, hAB, hAC, hBC⟩, hS⟩
      exact ⟨T.1.1 ∩ T.1.2 ∩ T.2, hS,
        ⟨hA, inter_subset_left.trans inter_subset_left⟩,
        ⟨hB, inter_subset_left.trans inter_subset_right⟩,
        ⟨hC, inter_subset_right⟩, hAB, hAC, hBC⟩
    · rintro ⟨R, hRS, ⟨hA, hRA⟩, ⟨hB, hRB⟩, ⟨hC, hRC⟩, hAB, hAC, hBC⟩
      have hRF : R ∈ F := (mem_filter.1 hRS).1
      have hrR : r R = 4 := (mem_filter.1 hRS).2.1
      have hABC_F : T.1.1 ∩ T.1.2 ∩ T.2 ∈ F := hnorm.closed (hnorm.closed hA hB) hC
      have hrABC := triple_inter_rank_le_four hnorm hA hB hC hAB
      have hR_sub : R ⊆ T.1.1 ∩ T.1.2 ∩ T.2 := subset_inter (subset_inter hRA hRB) hRC
      have hEq : R = T.1.1 ∩ T.1.2 ∩ T.2 := by
        by_contra hne
        have := hnorm.mono hRF hABC_F (Finset.ssubset_iff_subset_ne.2 ⟨hR_sub, hne⟩)
        omega
      exact ⟨⟨hA, hB, hC, hAB, hAC, hBC⟩, hEq ▸ hRS⟩
  have hdisj : Set.PairwiseDisjoint (Stars : Set (Finset α))
      (fun R => distinctTriples (F.filter (R ⊆ ·))) := by
    intro R₁ hR₁ R₂ hR₂ hne
    change Disjoint (distinctTriples (F.filter (R₁ ⊆ ·))) (distinctTriples (F.filter (R₂ ⊆ ·)))
    rw [disjoint_left]
    intro T hT1 hT2
    have h1 := mem_distinctTriples.1 hT1
    have h2 := mem_distinctTriples.1 hT2
    have hsubp : ({T.1.1, T.1.2} : Finset (Finset α)) ⊆ F.filter (R₁ ⊆ ·) ∩ F.filter (R₂ ⊆ ·) :=
      insert_subset_iff.2 ⟨mem_inter.2 ⟨h1.1, h2.1⟩,
        singleton_subset_iff.2 (mem_inter.2 ⟨h1.2.1, h2.2.1⟩)⟩
    have hc := card_le_card hsubp
    rw [card_pair h1.2.2.2.1] at hc
    have hlin := rank_four_stars_inter_le_one hnorm (mem_filter.1 hR₁).1 (mem_filter.1 hR₂).1
      (mem_filter.1 hR₁).2.1 (mem_filter.1 hR₂).2.1 hne
    omega
  have hBig_card : Big.card = ∑ R ∈ Stars, occurs F R * (occurs F R - 1) * (occurs F R - 2) := by
    rw [hBig_eq, card_biUnion hdisj]
    exact sum_congr rfl fun R _ => card_distinctTriples (F.filter (R ⊆ ·))
  -- Lower bound on total triple intersection size.
  have hfreq : ∀ x ∈ U, t ≤ pointOccurs F x := fun x hx => by have := hnorm.half x hx; omega
  have hlow_nat := ordered_triple_inter_sum_ge hnorm.subset hfreq
  have hlow_r : (U.card : ℝ) * ((t * (t - 1) * (t - 2) : ℕ) : ℝ) ≤
      ∑ T ∈ distinctTriples F, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ) := by
    exact_mod_cast hlow_nat
  -- Upper bound on total triple intersection size by Big/Small split.
  have hsplit_sum : ∑ T ∈ distinctTriples F, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ) =
      (∑ T ∈ Big, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ)) +
      (∑ T ∈ Small, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ)) :=
    (sum_filter_add_sum_filter_not (distinctTriples F) (fun T => T.1.1 ∩ T.1.2 ∩ T.2 ∈ Stars) _).symm
  have hBig_sum : ∑ T ∈ Big, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ) ≤
      (Big.card : ℝ) * (c₂ * (U.card : ℝ)) := by
    calc ∑ T ∈ Big, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ)
        ≤ ∑ _ ∈ Big, (c₂ * (U.card : ℝ)) :=
            sum_le_sum fun T hT => by
              have hS := (mem_filter.1 hT).2
              exact hr4 _ (mem_filter.1 hS).1 (mem_filter.1 hS).2.1
      _ = (Big.card : ℝ) * (c₂ * (U.card : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hSmall_sum : ∑ T ∈ Small, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ) ≤
      (Small.card : ℝ) * (c₁ * (U.card : ℝ)) := by
    calc ∑ T ∈ Small, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ)
        ≤ ∑ _ ∈ Small, (c₁ * (U.card : ℝ)) := by
            refine sum_le_sum fun T hT => ?_
            have hDT := mem_distinctTriples.1 (mem_filter.1 hT).1
            have hnotS := (mem_filter.1 hT).2
            have hABC_F := hnorm.closed (hnorm.closed hDT.1 hDT.2.1) hDT.2.2.1
            have hrABC := triple_inter_rank_le_four hnorm hDT.1 hDT.2.1 hDT.2.2.1 hDT.2.2.2.1
            by_cases hr3 : r (T.1.1 ∩ T.1.2 ∩ T.2) ≤ 3
            · exact hlow _ hABC_F hr3
            · have hr4_eq : r (T.1.1 ∩ T.1.2 ∩ T.2) = 4 := by omega
              by_contra hgt
              exact hnotS (mem_filter.2 ⟨hABC_F, hr4_eq, not_le.1 hgt⟩)
      _ = (Small.card : ℝ) * (c₁ * (U.card : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hcard_part : Big.card + Small.card = (distinctTriples F).card :=
    card_filter_add_card_filter_not (s := distinctTriples F) (p := fun T => T.1.1 ∩ T.1.2 ∩ T.2 ∈ Stars)
  have hcard_part_r : (Big.card : ℝ) + (Small.card : ℝ) = ((distinctTriples F).card : ℝ) := by
    exact_mod_cast hcard_part
  have hupper : ∑ T ∈ distinctTriples F, ((T.1.1 ∩ T.1.2 ∩ T.2).card : ℝ) ≤
      (((distinctTriples F).card : ℝ) * c₁ + (Big.card : ℝ) * (c₂ - c₁)) * (U.card : ℝ) := by
    have hrearr : (Big.card : ℝ) * (c₂ * (U.card : ℝ)) + (Small.card : ℝ) * (c₁ * (U.card : ℝ)) =
        (((distinctTriples F).card : ℝ) * c₁ + (Big.card : ℝ) * (c₂ - c₁)) * (U.card : ℝ) := by
      have : (Small.card : ℝ) = ((distinctTriples F).card : ℝ) - (Big.card : ℝ) := by linarith
      rw [this]; ring
    linarith
  have hUpos_r : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hcancelU : ((t * (t - 1) * (t - 2) : ℕ) : ℝ) ≤
      ((distinctTriples F).card : ℝ) * c₁ + (Big.card : ℝ) * (c₂ - c₁) := by
    nlinarith only [hlow_r, hupper, hUpos_r]
  let D : ℝ := ((F.card * (F.card - 1) * (F.card - 2) : ℕ) : ℝ)
  have hDT_card : ((distinctTriples F).card : ℝ) = D := by
    dsimp only [D]; exact_mod_cast card_distinctTriples F
  have hD_pos : 0 < D := by
    have : 0 < F.card * (F.card - 1) * (F.card - 2) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    dsimp only [D]
    exact_mod_cast this
  have hdiv := div_le_div_of_nonneg_right (hDT_card ▸ hcancelU) (le_of_lt hD_pos)
  have hlhs_ratio : ((t * (t - 1) * (t - 2) : ℕ) : ℝ) / D =
      ((t : ℝ) - 2) / (4 * (2 * (t : ℝ) - 1)) := by
    have ht_r : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
    have hnum : ((t * (t - 1) * (t - 2) : ℕ) : ℝ) = (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have hden : D = 4 * (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) := by
      dsimp only [D]
      rw [hFcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hnum, hden]
    have ht_ne : (t : ℝ) ≠ 0 := by linarith
    have ht1_ne : (t : ℝ) - 1 ≠ 0 := by linarith
    have h2t1_ne : 2 * (t : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hrhs_le : (D * c₁ + (Big.card : ℝ) * (c₂ - c₁)) / D ≤ c₁ + (c₂ - c₁) * pBound := by
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have heq : (D * c₁ + (Big.card : ℝ) * (c₂ - c₁)) / D = c₁ + (c₂ - c₁) * ((Big.card : ℝ) / D) := by
      field_simp
    rw [heq]
    have hp' : (Big.card : ℝ) / D ≤ pBound := by
      rw [hBig_card]; exact hp
    nlinarith only [hp', hc12]
  linarith

/-! ## Helper: lower bound on `(t - 2) / (4 * (2t - 1))` -/

private theorem triple_expectation_gt {t : ℕ} (ht : 45999 ≤ t) :
    (12499 / 100000 : ℝ) < ((t : ℝ) - 2) / (4 * (2 * (t : ℝ) - 1)) := by
  have ht_r : (45999 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden : 0 < 4 * (2 * (t : ℝ) - 1) := by linarith
  rw [lt_div_iff₀ hden]
  linarith

/-! ## The three unconditional ambient large low-rank set theorems (`n ≥ 23,000`) -/

/-- Low regime (`n ≥ 23,000`, `t ≥ 2n - 1`): some member of rank at most `3` has
cardinality strictly greater than `0.113 n`. -/
theorem exists_large_low_rank_low
    {F : Finset (Finset α)} {U : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hn : 23000 ≤ U.card) (ht : 2 * U.card - 1 ≤ t) :
    ∃ X ∈ F, r X ≤ 3 ∧ (113 / 1000 : ℝ) * (U.card : ℝ) < (X.card : ℝ) := by
  classical
  by_contra hno
  push Not at hno
  have hn_r : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have ht_ge : 45999 ≤ t := by omega
  have ht_r : 2 * (U.card : ℝ) - 1 ≤ (t : ℝ) := by
    have : 2 * U.card ≤ t + 1 := by omega
    have hcast : (2 * U.card : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hM_ge : 91998 ≤ F.card := by omega
  have hM_r : (91998 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hM_ge
  have hM_eq_r : (F.card : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hFcard
  -- Every rank-4 set has size ≤ 0.29 n.
  have hr4 : ∀ R ∈ F, r R = 4 → (R.card : ℝ) ≤ (29 / 100 : ℝ) * (U.card : ℝ) := by
    intro R hRF hrR
    by_contra hgt
    push Not at hgt
    have hg_nat := rank_four_occurs_le hnorm hRF hrR
    have hRU : R.card ≤ U.card := card_le_card (hnorm.subset R hRF)
    have hg_r : (occurs F R : ℝ) ≤ (U.card : ℝ) - (R.card : ℝ) + 1 := by
      have : occurs F R + R.card ≤ U.card + 1 := by omega
      have hc : (occurs F R : ℝ) + (R.card : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hg_beta : (occurs F R : ℝ) ≤ (356 / 1000 : ℝ) * (t : ℝ) := by linarith
    have htr := size_le_of_occurs_le_trace hnorm hFcard (by omega) hRF
      (by norm_num : (356 / 1000 : ℝ) < 1)
      (fun Y hYF hYX => hno Y hYF (by have := hnorm.mono hYF hRF hYX; omega))
      hg_beta
    linarith
  -- Apply heavy/light star bound with τ = 1/100, δ = 222/1000, C = 1 + 5565/91998.
  let Stars := F.filter (fun R => r R = 4 ∧ (113 / 1000 : ℝ) * (U.card : ℝ) < (R.card : ℝ))
  have hsub : ∀ R ∈ Stars, F.filter (R ⊆ ·) ⊆ F := fun _ _ => filter_subset _ _
  have hlin : ∀ R₁ ∈ Stars, ∀ R₂ ∈ Stars, R₁ ≠ R₂ →
      (F.filter (R₁ ⊆ ·) ∩ F.filter (R₂ ⊆ ·)).card ≤ 1 := fun R₁ h₁ R₂ h₂ hne =>
    rank_four_stars_inter_le_one hnorm (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
      (mem_filter.1 h₁).2.1 (mem_filter.1 h₂).2.1 hne
  have hcap : ∀ R ∈ Stars, ((F.filter (R ⊆ ·)).card : ℝ) ≤ (222 / 1000 : ℝ) * (F.card : ℝ) := by
    intro R hR
    have hRF := (mem_filter.1 hR).1
    have hrR := (mem_filter.1 hR).2.1
    have hRgt := (mem_filter.1 hR).2.2
    have hg_nat := rank_four_occurs_le hnorm hRF hrR
    have hRU : R.card ≤ U.card := card_le_card (hnorm.subset R hRF)
    have hg_r : ((F.filter (R ⊆ ·)).card : ℝ) ≤ (U.card : ℝ) - (R.card : ℝ) + 1 := by
      have : occurs F R + R.card ≤ U.card + 1 := by omega
      have hc : (occurs F R : ℝ) + (R.card : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast this
      unfold occurs at hc; linarith
    linarith
  -- At most 106 heavy stars of size ≥ (1/100) * M, so Bonferroni gives sum ≤ (1 + 5565/91998) * M.
  let H := Stars.filter (fun R => (1 / 100 : ℝ) * (F.card : ℝ) ≤ ((F.filter (R ⊆ ·)).card : ℝ))
  have hH_le_106 : H.card ≤ 106 := by
    by_contra hgt
    obtain ⟨J, hJH, hJcard⟩ := exists_subset_card_eq (by omega : 107 ≤ H.card)
    have hbon := star_bonferroni_sum_le (hJH.trans (filter_subset _ _)) hsub hlin
    rw [hJcard] at hbon
    have hbon_r : 2 * ∑ R ∈ J, ((F.filter (R ⊆ ·)).card : ℝ) ≤ 2 * (F.card : ℝ) + 107 * 106 := by
      exact_mod_cast hbon
    have hsum_ge : 107 * ((1 / 100 : ℝ) * (F.card : ℝ)) ≤ ∑ R ∈ J, ((F.filter (R ⊆ ·)).card : ℝ) := by
      calc 107 * ((1 / 100 : ℝ) * (F.card : ℝ))
          = ∑ _ ∈ J, ((1 / 100 : ℝ) * (F.card : ℝ)) := by rw [sum_const, nsmul_eq_mul, hJcard]; norm_num
        _ ≤ ∑ R ∈ J, ((F.filter (R ⊆ ·)).card : ℝ) :=
              sum_le_sum fun R hRJ => (mem_filter.1 (hJH hRJ)).2
    linarith
  have hheavy : ∑ R ∈ H, ((F.filter (R ⊆ ·)).card : ℝ) ≤ (1 + 5565 / 91998 : ℝ) * (F.card : ℝ) := by
    have hbon := star_bonferroni_sum_le (filter_subset _ _ : H ⊆ Stars) hsub hlin
    have hH_prod : H.card * (H.card - 1) ≤ 106 * 105 :=
      Nat.mul_le_mul hH_le_106 (Nat.sub_le_sub_right hH_le_106 1)
    have hbon_nat : 2 * ∑ R ∈ H, (F.filter (R ⊆ ·)).card ≤ 2 * F.card + 106 * 105 :=
      hbon.trans (Nat.add_le_add_left hH_prod _)
    have hbon_r : 2 * ∑ R ∈ H, ((F.filter (R ⊆ ·)).card : ℝ) ≤ 2 * (F.card : ℝ) + 106 * 105 := by
      exact_mod_cast hbon_nat
    have hinv : (5565 : ℝ) ≤ (5565 / 91998 : ℝ) * (F.card : ℝ) := by linarith
    linarith
  have hp := star_triple_prob_heavy_light (by omega) hsub hlin
    (by norm_num) (by norm_num) hcap hheavy
  have hcontra : (113 / 1000 : ℝ) + ((29 / 100 : ℝ) - 113 / 1000) *
      ((222 / 1000 : ℝ) ^ 2 * (1 + 5565 / 91998) + 1 / 100) <
      ((t : ℝ) - 2) / (4 * (2 * (t : ℝ) - 1)) := by
    have hnum : (113 / 1000 : ℝ) + ((29 / 100 : ℝ) - 113 / 1000) *
        ((222 / 1000 : ℝ) ^ 2 * (1 + 5565 / 91998) + 1 / 100) < 12499 / 100000 := by norm_num
    exact hnum.trans (triple_expectation_gt ht_ge)
  exact ambient_triple_contradiction hnorm hFcard (by omega) (by omega) (by norm_num)
    hno hr4 hp hcontra

/-- Middle regime (`n ≥ 23,000`, `t ≥ 12n`): some member of rank at most `3` has
cardinality strictly greater than `0.1242 n`. -/
theorem exists_large_low_rank_middle
    {F : Finset (Finset α)} {U : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hn : 23000 ≤ U.card) (ht : 12 * U.card ≤ t) :
    ∃ X ∈ F, r X ≤ 3 ∧ (1242 / 10000 : ℝ) * (U.card : ℝ) < (X.card : ℝ) := by
  classical
  by_contra hno
  push Not at hno
  have hn_r : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have ht_ge : 276000 ≤ t := by omega
  have ht_r : 12 * (U.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hM_ge : 552000 ≤ F.card := by omega
  have hM_r : (552000 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hM_ge
  have hM_eq_r : (F.card : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hFcard
  -- Every rank-4 set has size ≤ 0.259 n.
  have hr4 : ∀ R ∈ F, r R = 4 → (R.card : ℝ) ≤ (259 / 1000 : ℝ) * (U.card : ℝ) := by
    intro R hRF hrR
    by_cases hsmall : (R.card : ℝ) ≤ (1242 / 10000 : ℝ) * (U.card : ℝ)
    · linarith
    · push Not at hsmall
      have hg_nat := rank_four_occurs_le hnorm hRF hrR
      have hRU : R.card ≤ U.card := card_le_card (hnorm.subset R hRF)
      have hg_r : (occurs F R : ℝ) ≤ (U.card : ℝ) - (R.card : ℝ) + 1 := by
        have : occurs F R + R.card ≤ U.card + 1 := by omega
        have hc : (occurs F R : ℝ) + (R.card : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hg_beta : (occurs F R : ℝ) ≤ (73 / 1000 : ℝ) * (t : ℝ) := by linarith
      have htr := size_le_of_occurs_le_trace hnorm hFcard (by omega) hRF
        (by norm_num : (73 / 1000 : ℝ) < 1)
        (fun Y hYF hYX => hno Y hYF (by have := hnorm.mono hYF hRF hYX; omega))
        hg_beta
      linarith
  let Stars := F.filter (fun R => r R = 4 ∧ (1242 / 10000 : ℝ) * (U.card : ℝ) < (R.card : ℝ))
  have hsub : ∀ R ∈ Stars, F.filter (R ⊆ ·) ⊆ F := fun _ _ => filter_subset _ _
  have hlin : ∀ R₁ ∈ Stars, ∀ R₂ ∈ Stars, R₁ ≠ R₂ →
      (F.filter (R₁ ⊆ ·) ∩ F.filter (R₂ ⊆ ·)).card ≤ 1 := fun R₁ h₁ R₂ h₂ hne =>
    rank_four_stars_inter_le_one hnorm (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
      (mem_filter.1 h₁).2.1 (mem_filter.1 h₂).2.1 hne
  have hcap : ∀ R ∈ Stars, ((F.filter (R ⊆ ·)).card : ℝ) ≤ (73 / 2000 : ℝ) * (F.card : ℝ) := by
    intro R hR
    have hRF := (mem_filter.1 hR).1
    have hrR := (mem_filter.1 hR).2.1
    have hRgt := (mem_filter.1 hR).2.2
    have hg_nat := rank_four_occurs_le hnorm hRF hrR
    have hRU : R.card ≤ U.card := card_le_card (hnorm.subset R hRF)
    have hg_r : ((F.filter (R ⊆ ·)).card : ℝ) ≤ (U.card : ℝ) - (R.card : ℝ) + 1 := by
      have : occurs F R + R.card ≤ U.card + 1 := by omega
      have hc : (occurs F R : ℝ) + (R.card : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast this
      unfold occurs at hc; linarith
    linarith
  -- At most 913 heavy stars of size ≥ (1/500) * M by Cauchy–Schwarz.
  let H := Stars.filter (fun R => (1 / 500 : ℝ) * (F.card : ℝ) ≤ ((F.filter (R ⊆ ·)).card : ℝ))
  have hH_le_913 : H.card ≤ 913 := by
    by_contra hgt
    obtain ⟨J, hJH, hJcard⟩ := exists_subset_card_eq (by omega : 914 ≤ H.card)
    have hcs := star_cauchy_schwarz_sum (hJH.trans (filter_subset _ _)) hsub hlin
    rw [hJcard] at hcs
    let s : ℝ := ∑ R ∈ J, ((F.filter (R ⊆ ·)).card : ℝ)
    have hs_ge : (914 / 500 : ℝ) * (F.card : ℝ) ≤ s := by
      calc (914 / 500 : ℝ) * (F.card : ℝ)
          = ∑ _ ∈ J, ((1 / 500 : ℝ) * (F.card : ℝ)) := by
              rw [sum_const, nsmul_eq_mul, hJcard]; push_cast; ring
        _ ≤ s := sum_le_sum fun R hRJ => (mem_filter.1 (hJH hRJ)).2
    have hs_quad : ((914 / 500 : ℝ) * (F.card : ℝ)) ^ 2 - (F.card : ℝ) * ((914 / 500 : ℝ) * (F.card : ℝ)) ≤
        s ^ 2 - (F.card : ℝ) * s := by
      have hdiff : (s ^ 2 - (F.card : ℝ) * s) -
          (((914 / 500 : ℝ) * (F.card : ℝ)) ^ 2 - (F.card : ℝ) * ((914 / 500 : ℝ) * (F.card : ℝ))) =
          (s - (914 / 500 : ℝ) * (F.card : ℝ)) * (s + (914 / 500 : ℝ) * (F.card : ℝ) - (F.card : ℝ)) := by ring
      have hpos2 : 0 ≤ s + (914 / 500 : ℝ) * (F.card : ℝ) - (F.card : ℝ) := by linarith
      nlinarith only [hdiff, hs_ge, hpos2]
    have hcs' : s ^ 2 - (F.card : ℝ) * s ≤ (F.card : ℝ) * (914 * 913) := by
      dsimp only [s]; norm_num at hcs; linarith
    have hcontra_M : (F.card : ℝ) * (((914 / 500 : ℝ) ^ 2 - 914 / 500) * (F.card : ℝ) - 914 * 913) ≤ 0 := by
      nlinarith only [hs_quad, hcs']
    have hpos_M : 0 < (F.card : ℝ) * (((914 / 500 : ℝ) ^ 2 - 914 / 500) * (F.card : ℝ) - 914 * 913) := by
      nlinarith only [hM_r]
    linarith
  -- Total heavy incidence ≤ (183 / 100) * M by Cauchy–Schwarz.
  have hheavy : ∑ R ∈ H, ((F.filter (R ⊆ ·)).card : ℝ) ≤ (183 / 100 : ℝ) * (F.card : ℝ) := by
    have hcs := star_cauchy_schwarz_sum (filter_subset _ _ : H ⊆ Stars) hsub hlin
    let s : ℝ := ∑ R ∈ H, ((F.filter (R ⊆ ·)).card : ℝ)
    have hH_r : (H.card : ℝ) ≤ 913 := by exact_mod_cast hH_le_913
    have hH_prod : (H.card : ℝ) * ((H.card : ℝ) - 1) ≤ 913 * 912 := by
      have h0 : 0 ≤ (H.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [hH_r, h0]
    have hcs' : s ^ 2 - (F.card : ℝ) * s ≤ (F.card : ℝ) * (913 * 912) := by
      have hM_nn : 0 ≤ (F.card : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left hH_prod hM_nn
      dsimp only [s]; linarith
    by_contra hgt
    push Not at hgt
    have hs_quad : ((183 / 100 : ℝ) * (F.card : ℝ)) ^ 2 - (F.card : ℝ) * ((183 / 100 : ℝ) * (F.card : ℝ)) <
        s ^ 2 - (F.card : ℝ) * s := by
      have hdiff : (s ^ 2 - (F.card : ℝ) * s) -
          (((183 / 100 : ℝ) * (F.card : ℝ)) ^ 2 - (F.card : ℝ) * ((183 / 100 : ℝ) * (F.card : ℝ))) =
          (s - (183 / 100 : ℝ) * (F.card : ℝ)) * (s + (183 / 100 : ℝ) * (F.card : ℝ) - (F.card : ℝ)) := by ring
      have hpos2 : 0 < s + (183 / 100 : ℝ) * (F.card : ℝ) - (F.card : ℝ) := by linarith
      nlinarith only [hdiff, hgt, hpos2]
    have hbig : (F.card : ℝ) * (913 * 912) <
        ((183 / 100 : ℝ) * (F.card : ℝ)) ^ 2 - (F.card : ℝ) * ((183 / 100 : ℝ) * (F.card : ℝ)) := by
      nlinarith only [hM_r]
    linarith
  have hp := star_triple_prob_heavy_light (by omega) hsub hlin
    (by norm_num) (by norm_num) hcap hheavy
  have hcontra : (1242 / 10000 : ℝ) + ((259 / 1000 : ℝ) - 1242 / 10000) *
      ((73 / 2000 : ℝ) ^ 2 * (183 / 100) + 1 / 500) <
      ((t : ℝ) - 2) / (4 * (2 * (t : ℝ) - 1)) := by
    have hnum : (1242 / 10000 : ℝ) + ((259 / 1000 : ℝ) - 1242 / 10000) *
        ((73 / 2000 : ℝ) ^ 2 * (183 / 100) + 1 / 500) < 12499 / 100000 := by norm_num
    exact hnum.trans (triple_expectation_gt (by omega))
  exact ambient_triple_contradiction hnorm hFcard (by omega) (by omega) (by norm_num)
    hno hr4 hp hcontra

/-- High regime (`n ≥ 23,000`, `10t ≥ 159n`, i.e., `t ≥ 15.9 n`): some member of rank at
most `3` has cardinality strictly greater than `0.12477 n`. Uses the weighted rank-4
star moment (`weighted_star_triple_bound`) and quadratic root elimination (`weighted_root_lt`). -/
theorem exists_large_low_rank_high
    {F : Finset (Finset α)} {U : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hn : 23000 ≤ U.card) (ht : 159 * U.card ≤ 10 * t) :
    ∃ X ∈ F, r X ≤ 3 ∧ (12477 / 100000 : ℝ) * (U.card : ℝ) < (X.card : ℝ) := by
  classical
  by_contra hno
  push Not at hno
  have hn_r : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have ht_ge : 365700 ≤ t := by omega
  have ht_r : (159 / 10 : ℝ) * (U.card : ℝ) ≤ (t : ℝ) := by
    have hc : (159 : ℝ) * (U.card : ℝ) ≤ 10 * (t : ℝ) := by exact_mod_cast ht
    linarith
  have hM_ge : 731400 ≤ F.card := by omega
  have hM_r : (731400 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hM_ge
  have hM_eq_r : (F.card : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hFcard
  -- Every rank-4 set has size ≤ 0.257 n.
  have hr4 : ∀ R ∈ F, r R = 4 → (R.card : ℝ) ≤ (257 / 1000 : ℝ) * (U.card : ℝ) := by
    intro R hRF hrR
    by_cases hsmall : (R.card : ℝ) ≤ (12477 / 100000 : ℝ) * (U.card : ℝ)
    · linarith
    · push Not at hsmall
      have hg_nat := rank_four_occurs_le hnorm hRF hrR
      have hRU : R.card ≤ U.card := card_le_card (hnorm.subset R hRF)
      have hg_r : (occurs F R : ℝ) ≤ (U.card : ℝ) - (R.card : ℝ) + 1 := by
        have : occurs F R + R.card ≤ U.card + 1 := by omega
        have hc : (occurs F R : ℝ) + (R.card : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hg_beta : (occurs F R : ℝ) ≤ (2 * (2753 / 100000 : ℝ)) * (t : ℝ) := by linarith
      have htr := size_le_of_occurs_le_trace hnorm hFcard (by omega) hRF
        (by norm_num : (2 * (2753 / 100000 : ℝ)) < 1)
        (fun Y hYF hYX => hno Y hYF (by have := hnorm.mono hYF hRF hYX; omega))
        hg_beta
      linarith
  let Stars := F.filter (fun R => r R = 4 ∧ (12477 / 100000 : ℝ) * (U.card : ℝ) < (R.card : ℝ))
  have hsub : ∀ R ∈ Stars, F.filter (R ⊆ ·) ⊆ F := fun _ _ => filter_subset _ _
  have hlin : ∀ R₁ ∈ Stars, ∀ R₂ ∈ Stars, R₁ ≠ R₂ →
      (F.filter (R₁ ⊆ ·) ∩ F.filter (R₂ ⊆ ·)).card ≤ 1 := fun R₁ h₁ R₂ h₂ hne =>
    rank_four_stars_inter_le_one hnorm (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
      (mem_filter.1 h₁).2.1 (mem_filter.1 h₂).2.1 hne
  have hcap : ∀ R ∈ Stars, ((F.filter (R ⊆ ·)).card : ℝ) ≤ (2753 / 100000 : ℝ) * (F.card : ℝ) := by
    intro R hR
    have hRF := (mem_filter.1 hR).1
    have hrR := (mem_filter.1 hR).2.1
    have hRgt := (mem_filter.1 hR).2.2
    have hg_nat := rank_four_occurs_le hnorm hRF hrR
    have hRU : R.card ≤ U.card := card_le_card (hnorm.subset R hRF)
    have hg_r : ((F.filter (R ⊆ ·)).card : ℝ) ≤ (U.card : ℝ) - (R.card : ℝ) + 1 := by
      have : occurs F R + R.card ≤ U.card + 1 := by omega
      have hc : (occurs F R : ℝ) + (R.card : ℝ) ≤ (U.card : ℝ) + 1 := by exact_mod_cast this
      unfold occurs at hc; linarith
    linarith
  have hwm := weighted_star_triple_bound (by omega) hsub hlin
    (by norm_num : (2753 / 100000 : ℝ) ≤ 1) hcap
  -- Monotonicity of `M / (M - 2)^2` for `M ≥ 731,400`.
  have hb_mono : (F.card : ℝ) / ((F.card : ℝ) - 2) ^ 2 ≤ (731400 : ℝ) / (731400 - 2) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by positivity)]
    have hdiff : (731400 : ℝ) * ((F.card : ℝ) - 2) ^ 2 - (F.card : ℝ) * (731400 - 2) ^ 2 =
        ((F.card : ℝ) - 731400) * ((F.card : ℝ) * 731400 - 4) := by ring
    have h1 : 0 ≤ (F.card : ℝ) - 731400 := by linarith
    have h2 : 0 ≤ (F.card : ℝ) * 731400 - 4 := by nlinarith only [hM_r]
    nlinarith only [hdiff, h1, h2]
  have hp_lt : ((∑ R ∈ Stars, occurs F R * (occurs F R - 1) * (occurs F R - 2) : ℕ) : ℝ) /
      ((F.card * (F.card - 1) * (F.card - 2) : ℕ) : ℝ) < 161 / 100000 := by
    refine weighted_root_lt hwm (by norm_num) ?_
    have hnum : (731400 : ℝ) / (731400 - 2) ^ 2 <
        (161 / 100000 : ℝ) * (161 / 100000) - (2753 / 100000) ^ 2 * (161 / 100000) := by norm_num
    exact hb_mono.trans_lt hnum
  have hcontra : (12477 / 100000 : ℝ) + ((257 / 1000 : ℝ) - 12477 / 100000) * (161 / 100000) <
      ((t : ℝ) - 2) / (4 * (2 * (t : ℝ) - 1)) := by
    have hnum : (12477 / 100000 : ℝ) + ((257 / 1000 : ℝ) - 12477 / 100000) * (161 / 100000) <
        12499 / 100000 := by norm_num
    exact hnum.trans (triple_expectation_gt (by omega))
  exact ambient_triple_contradiction hnorm hFcard (by omega) (by omega) (by norm_num)
    hno hr4 (le_of_lt hp_lt) hcontra

/-! ## Separating atoms and unconditional long rank-2 lines on `IsMinimum 6 F` -/

/-- In the complement family of any separating union-closed family, every member of
`chainRank = 1` is at most a singleton. -/
theorem rank_one_card_le_one_of_separating
    {F : Finset (Finset α)} (hF : FranklHeightSix.Counterexample 6 F)
    (hsep : FranklHeightSix.Separating F)
    {A : Finset α} (hA : A ∈ complementFamily F)
    (hr1 : chainRank (complementFamily F) A = 1) :
    A.card ≤ 1 := by
  have hnorm := normalized_complementFamily hF
  refine card_le_one.2 fun x hx y hy => ?_
  by_contra hxy
  have hxU : x ∈ FranklHeightSix.ground F := hnorm.subset A hA hx
  have hyU : y ∈ FranklHeightSix.ground F := hnorm.subset A hA hy
  obtain ⟨B, hBF, hBsep⟩ := hsep x hxU y hyU hxy
  let C : Finset α := FranklHeightSix.ground F \ B
  have hCG : C ∈ complementFamily F := mem_image.2 ⟨B, hBF, rfl⟩
  let D : Finset α := A ∩ C
  have hDG : D ∈ complementFamily F := hnorm.closed hA hCG
  have hD_sub_A : D ⊆ A := inter_subset_left
  have hD_ne_empty : D ≠ ∅ ∧ D ≠ A := by
    by_cases hxB : x ∈ B
    · have hyB : y ∉ B := fun hyB => hBsep (iff_of_true hxB hyB)
      have hyD : y ∈ D := mem_inter.2 ⟨hy, mem_sdiff.2 ⟨hyU, hyB⟩⟩
      have hxD : x ∉ D := fun hxD => (mem_sdiff.1 (mem_inter.1 hxD).2).2 hxB
      exact ⟨ne_empty_of_mem hyD, fun hEq => hxD (hEq ▸ hx)⟩
    · have hyB : y ∈ B := by by_contra hyB; exact hBsep (iff_of_false hxB hyB)
      have hxD : x ∈ D := mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hxU, hxB⟩⟩
      have hyD : y ∉ D := fun hyD => (mem_sdiff.1 (mem_inter.1 hyD).2).2 hyB
      exact ⟨ne_empty_of_mem hxD, fun hEq => hyD (hEq ▸ hy)⟩
  have hC2_sub : ({∅, D} : Finset (Finset α)) ⊆ complementFamily F :=
    insert_subset_iff.2 ⟨hnorm.zero, singleton_subset_iff.2 hDG⟩
  have hC2_ch : IsChain (· ⊆ ·) (({∅, D} : Finset (Finset α)) : Set (Finset α)) := by
    intro X hX Y hY _
    simp only [mem_coe, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact Or.inl Subset.rfl
    · exact Or.inl (empty_subset D)
    · exact Or.inr (empty_subset D)
    · exact Or.inl Subset.rfl
  have hC2_ss : ∀ X ∈ ({∅, D} : Finset (Finset α)), X ⊂ A := by
    intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact Finset.ssubset_iff_subset_ne.2 ⟨empty_subset A, fun h => hD_ne_empty.1 (subset_empty.1 (h ▸ hD_sub_A))⟩
    · exact Finset.ssubset_iff_subset_ne.2 ⟨hD_sub_A, hD_ne_empty.2⟩
  have hrank_ge := card_le_chainRank hC2_sub hC2_ch hC2_ss
  rw [card_pair (Ne.symm hD_ne_empty.1)] at hrank_ge
  omega

/-- General upgrade from a large low-rank set (`r X ≤ 3`, `|X| > α n`) plus a rank-3 plane
occupancy cap (`occurs F P < γ t`) to a long rank-2 line (`r L = 2`, `|L| > K n`). -/
private theorem long_line_of_large_low_rank
    {F : Finset (Finset α)} {U : Finset α}
    (hnorm : Normalized F U (chainRank F)) {t : ℕ} (hFcard : F.card = 2 * t) (ht : 0 < t)
    (hUpos : 0 < U.card)
    (hatoms : ∀ A ∈ F, chainRank F A = 1 → A.card ≤ 1)
    {c₁ γ K : ℝ} (hK1 : 1 ≤ K * (U.card : ℝ)) (hKlt : K < c₁) (hγ1 : γ < 1)
    (hγ_gap : (2 - γ) * K ≤ (1 - γ) * c₁)
    (hcap : ∀ P ∈ F, chainRank F P = 3 → (occurs F P : ℝ) < γ * (t : ℝ))
    (hlarge : ∃ X ∈ F, chainRank F X ≤ 3 ∧ c₁ * (U.card : ℝ) < (X.card : ℝ)) :
    ∃ L ∈ F, chainRank F L = 2 ∧ K * (U.card : ℝ) < (L.card : ℝ) := by
  obtain ⟨X, hXF, hrX, hXgt⟩ := hlarge
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hX_gt_K : K * (U.card : ℝ) < (X.card : ℝ) := lt_trans (by nlinarith) hXgt
  have hX_gt_1 : (1 : ℝ) < (X.card : ℝ) := lt_of_le_of_lt hK1 hX_gt_K
  have hr0 : chainRank F X ≠ 0 := by
    intro h0
    have hXne : X ≠ ∅ := fun h => by rw [h, card_empty, Nat.cast_zero] at hX_gt_1; linarith
    have hlt := hnorm.mono hnorm.zero hXF (Finset.ssubset_iff_subset_ne.2 ⟨empty_subset X, hXne.symm⟩)
    omega
  have hr1 : chainRank F X ≠ 1 := by
    intro h1
    have := hatoms X hXF h1
    have hc : (X.card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  have hr23 : chainRank F X = 2 ∨ chainRank F X = 3 := by omega
  rcases hr23 with hr2 | hr3
  · exact ⟨X, hXF, hr2, hX_gt_K⟩
  · by_contra hno
    push Not at hno
    have hsub_le : ∀ Y ∈ F, Y ⊂ X → (Y.card : ℝ) ≤ K * (U.card : ℝ) := by
      intro Y hYF hYX
      have hrY : chainRank F Y < 3 := hr3 ▸ hnorm.mono hYF hXF hYX
      have hcases : chainRank F Y = 0 ∨ chainRank F Y = 1 ∨ chainRank F Y = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · by_cases hYe : Y = ∅
        · rw [hYe, card_empty, Nat.cast_zero]; linarith
        · have := hnorm.mono hnorm.zero hYF (Finset.ssubset_iff_subset_ne.2 ⟨empty_subset Y, Ne.symm hYe⟩)
          omega
      · have : (Y.card : ℝ) ≤ 1 := by exact_mod_cast hatoms Y hYF h1
        linarith
      · exact hno Y hYF h2
    have hlt := size_lt_of_occurs_lt_trace hnorm hFcard ht hXF hX_gt_K hsub_le (hcap X hXF hr3)
    have h1γ : 0 ≤ 1 - γ := by linarith
    nlinarith only [hlt, hXgt, hγ_gap, h1γ, hU_pos]

/-- Unconditional low-regime long rank-2 line for every `FranklHeightSix.IsMinimum 6 F`
with `n ≥ 23,000`: some rank-2 line of `complementFamily F` has `> 0.02607 n` points. -/
theorem isMinimum_exists_long_line_low
    {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card) :
    ∃ L ∈ complementFamily F,
      chainRank (complementFamily F) L = 2 ∧
      (2607 / 100000 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) < (L.card : ℝ) := by
  obtain ⟨hnorm, hGcard, ht_ge, _, _⟩ := isMinimum_complement_params hF
  have hlarge := exists_large_low_rank_low hnorm hGcard hn (by omega)
  have hatoms : ∀ A ∈ complementFamily F, chainRank (complementFamily F) A = 1 → A.card ≤ 1 :=
    fun _ hA hr1 => rank_one_card_le_one_of_separating hF.counterexample hF.separating hA hr1
  have hn_r : (23000 : ℝ) ≤ ((FranklHeightSix.ground F).card : ℝ) := by exact_mod_cast hn
  exact long_line_of_large_low_rank hnorm hGcard (by omega) (by omega) hatoms
    (by linarith) (by norm_num) (by norm_num : (70 / 100 : ℝ) < 1) (by norm_num)
    (fun P hP hrP => isMinimum_rank_three_occupancy_cap_70 hF (by omega) hP hrP)
    hlarge

/-- Unconditional middle-regime long rank-2 line for every `FranklHeightSix.IsMinimum 6 F`
with `n ≥ 23,000` and `t ≥ 12n`: some rank-2 line of `complementFamily F` has `> 0.02925 n` points. -/
theorem isMinimum_exists_long_line_middle
    {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht : 12 * (FranklHeightSix.ground F).card ≤ F.card / 2) :
    ∃ L ∈ complementFamily F,
      chainRank (complementFamily F) L = 2 ∧
      (2925 / 100000 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) < (L.card : ℝ) := by
  obtain ⟨hnorm, hGcard, _, _, _⟩ := isMinimum_complement_params hF
  have hlarge := exists_large_low_rank_middle hnorm hGcard hn ht
  have hatoms : ∀ A ∈ complementFamily F, chainRank (complementFamily F) A = 1 → A.card ≤ 1 :=
    fun _ hA hr1 => rank_one_card_le_one_of_separating hF.counterexample hF.separating hA hr1
  have hn_r : (23000 : ℝ) ≤ ((FranklHeightSix.ground F).card : ℝ) := by exact_mod_cast hn
  exact long_line_of_large_low_rank hnorm hGcard (by omega) (by omega) hatoms
    (by linarith) (by norm_num) (by norm_num : (691 / 1000 : ℝ) < 1) (by norm_num)
    (fun P hP hrP => isMinimum_rank_three_occupancy_cap_691 hF (by omega) hP hrP)
    hlarge

/-- Unconditional high-regime long rank-2 line for every `FranklHeightSix.IsMinimum 6 F`
with `n ≥ 23,000` and `10t ≥ 159n`: some rank-2 line of `complementFamily F` has `> 0.02952 n` points. -/
theorem isMinimum_exists_long_line_high
    {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht : 159 * (FranklHeightSix.ground F).card ≤ 10 * (F.card / 2)) :
    ∃ L ∈ complementFamily F,
      chainRank (complementFamily F) L = 2 ∧
      (2952 / 100000 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) < (L.card : ℝ) := by
  obtain ⟨hnorm, hGcard, _, _, _⟩ := isMinimum_complement_params hF
  have hlarge := exists_large_low_rank_high hnorm hGcard hn ht
  have hatoms : ∀ A ∈ complementFamily F, chainRank (complementFamily F) A = 1 → A.card ≤ 1 :=
    fun _ hA hr1 => rank_one_card_le_one_of_separating hF.counterexample hF.separating hA hr1
  have hn_r : (23000 : ℝ) ≤ ((FranklHeightSix.ground F).card : ℝ) := by exact_mod_cast hn
  exact long_line_of_large_low_rank hnorm hGcard (by omega) (by omega) hatoms
    (by linarith) (by norm_num) (by norm_num : (69 / 100 : ℝ) < 1) (by norm_num)
    (fun P hP hrP => isMinimum_rank_three_occupancy_cap_69 hF (by omega) hP hrP)
    hlarge

end AmbientThirdIntersection

end FranklHeightSixRestrictions
