import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathProofs.FranklHeightSixRestrictions.HighMassLines

/-!
# High-mass bridge (Part 2a): one-line uniform cap, one-line `.865n` cap, and noncoplanar pair exclusion

For any `FranklHeightSix.IsMinimum 6 F` with `n = |ground F| ≥ 23,000` and `t = |F| / 2 > 19 n`:

1. `singletons_cross_pair_lower`: if `S ⊆ U` has all singletons `{z} ∈ G` (`z ∈ S`), then for any
   `x, y ∈ U` with `x ≠ y`, `(S \ {x, y}).card + 1 ≤ occurs G {x, y}`.
2. `one_line_uniform_cap`: any rank-2 line `H ∈ G` of size `k ≥ 2,000` with closed singletons and
   exterior `d = n - k ≥ 1` satisfies `100 * t ≤ 401 * (1 + (d - 1) + C(d - 1, 2) + n)`.
3. `one_line_cap_865`: no rank-2 line `H ∈ G` can satisfy `|H| ≥ 0.865 n` at `n ≥ 23,000, t > 19 n`.
4. `two_noncoplanar_excluded`: no two noncoplanar rank-2 lines `H₁, H₂ ∈ G` of size `≥ 71` can
   leave `|U \ (H₁ ∪ H₂)| ≤ 2434` exterior points at `n ≥ 23,000, t > 19 n`.
-/

namespace FranklHeightSixRestrictions

open Finset
open scoped BigOperators

namespace HighMassLowCover

/-- Cross-pair lower bound from a set `S ⊆ U` of closed singletons: `∅` and the singletons `{z}`
for `z ∈ S \ {x, y}` all avoid `{x, y}`, so half-frequency gives `|S \ {x, y}| + 1 ≤ occurs G {x, y}`. -/
theorem singletons_cross_pair_lower {α : Type*} [DecidableEq α]
    {G : Finset (Finset α)} {U S : Finset α} {x y : α}
    (hnorm : Normalized G U (chainRank G))
    (hsingle : ∀ z ∈ S, ({z} : Finset α) ∈ G)
    (hxU : x ∈ U) (hyU : y ∈ U) :
    ((S.erase x).erase y).card + 1 ≤ occurs G {x, y} := by
  let T := (S.erase x).erase y
  let Avoid := G.filter (fun A => x ∉ A ∧ y ∉ A)
  have hsub : insert (∅ : Finset α) (T.image (fun z => ({z} : Finset α))) ⊆ Avoid := by
    intro A hA
    rcases mem_insert.1 hA with rfl | hA
    · exact mem_filter.2 ⟨hnorm.zero, by simp⟩
    · rcases mem_image.1 hA with ⟨z, hzT, rfl⟩
      have hzy : z ≠ y := (mem_erase.1 hzT).1
      have hzx : z ≠ x := (mem_erase.1 (mem_erase.1 hzT).2).1
      have hzS : z ∈ S := (mem_erase.1 (mem_erase.1 hzT).2).2
      exact mem_filter.2 ⟨hsingle z hzS, by simp [hzx.symm], by simp [hzy.symm]⟩
  have h0not : (∅ : Finset α) ∉ T.image (fun z => ({z} : Finset α)) := by
    intro h0
    rcases mem_image.1 h0 with ⟨z, _, hEq⟩
    exact singleton_ne_empty z hEq
  have hinj : Set.InjOn (fun z : α => ({z} : Finset α)) (T : Set α) := fun _ _ _ _ hEq =>
    singleton_injective hEq
  have hAvoid_ge : T.card + 1 ≤ Avoid.card := by
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem h0not, card_image_of_injOn hinj] at h1
    exact h1
  have hbal := pair_marginal_balance G x y
  have hfx := hnorm.half x hxU
  have hfy := hnorm.half y hyU
  have hocc : occurs G {x, y} = (G.filter (fun A => x ∈ A ∧ y ∈ A)).card := by
    unfold occurs; congr 1; ext A; simp only [mem_filter, insert_subset_iff, singleton_subset_iff]
  change pointOccurs G x + pointOccurs G y + Avoid.card = G.card + _ at hbal
  rw [hocc]
  dsimp only [T] at hAvoid_ge
  omega

/-- Number of closed subsets of rank `≤ 2` inside a set `Q` (when every rank-1 member of `G` has
cardinality `≤ 1`): at most `1 + |Q| + C(|Q|, 2)`. -/
theorem card_rank_le_two_subsets_le_B {α : Type*} [DecidableEq α]
    {G : Finset (Finset α)} {U Q : Finset α}
    (hnorm : Normalized G U (chainRank G))
    (hr1 : ∀ A ∈ G, chainRank G A = 1 → A.card ≤ 1) :
    (G.filter (fun Y => Y ⊆ Q ∧ chainRank G Y ≤ 2)).card ≤ 1 + Q.card + Q.card.choose 2 := by
  let S0 := G.filter (fun Y => Y ⊆ Q ∧ chainRank G Y = 0)
  let S1 := G.filter (fun Y => Y ⊆ Q ∧ chainRank G Y = 1)
  let S2 := G.filter (fun Y => Y ⊆ Q ∧ chainRank G Y = 2)
  have hcov : G.filter (fun Y => Y ⊆ Q ∧ chainRank G Y ≤ 2) ⊆ S0 ∪ S1 ∪ S2 := by
    intro Y hY
    obtain ⟨hYG, hYQ, hr⟩ := mem_filter.1 hY
    rcases (show chainRank G Y = 0 ∨ chainRank G Y = 1 ∨ chainRank G Y = 2 by omega) with h0 | h1 | h2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hYG, hYQ, h0⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hYG, hYQ, h1⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hYG, hYQ, h2⟩)
  have hS0 : S0.card ≤ 1 := by
    refine card_le_one.2 fun A hA B hB => ?_
    have hA0 : A = ∅ := by
      by_contra hne
      have := hnorm.mono hnorm.zero (mem_filter.1 hA).1 (empty_ssubset.2 (nonempty_iff_ne_empty.2 hne))
      rw [chainRank_empty] at this; have := (mem_filter.1 hA).2.2; omega
    have hB0 : B = ∅ := by
      by_contra hne
      have := hnorm.mono hnorm.zero (mem_filter.1 hB).1 (empty_ssubset.2 (nonempty_iff_ne_empty.2 hne))
      rw [chainRank_empty] at this; have := (mem_filter.1 hB).2.2; omega
    rw [hA0, hB0]
  have hS1 : S1.card ≤ Q.card := by
    have hsub : S1 ⊆ Q.powersetCard 1 := by
      intro A hA
      obtain ⟨hAG, hAQ, hrA⟩ := mem_filter.1 hA
      have hle := hr1 A hAG hrA
      have hge : 1 ≤ A.card := hrA ▸ chainRank_le_card
      exact mem_powersetCard.2 ⟨hAQ, by omega⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, Nat.choose_one_right])
  have hS2 : S2.card ≤ Q.card.choose 2 := by
    -- Every `L ∈ S2` has `L.card ≥ 2`, and distinct `L₁ ≠ L₂ ∈ S2` share `≤ 1` point, so pick one 2-subset per `L`.
    have hex2 : ∀ L ∈ S2, (L.powersetCard 2).Nonempty := by
      intro L hL
      have hge2 : 2 ≤ L.card := (mem_filter.1 hL).2.2 ▸ chainRank_le_card
      obtain ⟨P, hPL, hP2⟩ := exists_subset_card_eq hge2
      exact ⟨P, mem_powersetCard.2 ⟨hPL, hP2⟩⟩
    classical
    let pick (L : Finset α) : Finset α := if hL : L ∈ S2 then (hex2 L hL).choose else ∅
    have hmaps : Set.MapsTo pick (S2 : Set (Finset α)) (Q.powersetCard 2 : Set (Finset α)) := by
      intro L hL
      have hL' : L ∈ S2 := mem_coe.1 hL
      simp only [pick, hL', ↓reduceDIte]
      have hP := mem_powersetCard.1 (hex2 L hL').choose_spec
      exact mem_coe.2 (mem_powersetCard.2 ⟨hP.1.trans (mem_filter.1 hL').2.1, hP.2⟩)
    have hinj : Set.InjOn pick (S2 : Set (Finset α)) := by
      intro L₁ hL₁ L₂ hL₂ hEq
      have h1 : L₁ ∈ S2 := mem_coe.1 hL₁
      have h2 : L₂ ∈ S2 := mem_coe.1 hL₂
      by_contra hne
      simp only [pick, h1, h2, ↓reduceDIte] at hEq
      have hP1 := mem_powersetCard.1 (hex2 L₁ h1).choose_spec
      have hP2 := mem_powersetCard.1 (hex2 L₂ h2).choose_spec
      have hsubI : (hex2 L₁ h1).choose ⊆ L₁ ∩ L₂ := subset_inter hP1.1 (hEq ▸ hP2.1)
      have hcardI : 2 ≤ (L₁ ∩ L₂).card := hP1.2 ▸ card_le_card hsubI
      have hIG : L₁ ∩ L₂ ∈ G := hnorm.closed (mem_filter.1 h1).1 (mem_filter.1 h2).1
      have hssub : L₁ ∩ L₂ ⊂ L₁ := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun hE => by
        have h12 : L₁ ⊆ L₂ := hE ▸ inter_subset_right
        have := hnorm.mono (mem_filter.1 h1).1 (mem_filter.1 h2).1
          (Finset.ssubset_iff_subset_ne.2 ⟨h12, hne⟩)
        have := (mem_filter.1 h1).2.2; have := (mem_filter.1 h2).2.2; omega⟩
      have hrI : chainRank G (L₁ ∩ L₂) < 2 := by
        have := hnorm.mono hIG (mem_filter.1 h1).1 hssub
        have := (mem_filter.1 h1).2.2; omega
      rcases (show chainRank G (L₁ ∩ L₂) = 0 ∨ chainRank G (L₁ ∩ L₂) = 1 by omega) with h0 | h1'
      · have hneI : (L₁ ∩ L₂).Nonempty := card_pos.1 (by omega)
        have := hnorm.mono hnorm.zero hIG (empty_ssubset.2 hneI)
        rw [chainRank_empty] at this; omega
      · have := hr1 (L₁ ∩ L₂) hIG h1'; omega
    have hle := card_le_card_of_injOn pick hmaps hinj
    rwa [card_powersetCard] at hle
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  have h2 := card_union_le S0 S1
  omega

/-- Elementary binomial inequality `B(d + 1) ≤ 4 * B(d - 1)` for every `d ≥ 1`. -/
theorem B_succ_le_four_mul_B_pred {d : ℕ} (hd : 1 ≤ d) :
    1 + (d + 1) + (d + 1).choose 2 ≤ 4 * (1 + (d - 1) + (d - 1).choose 2) := by
  have h1 := two_mul_choose_two (d + 1)
  have h2 := two_mul_choose_two (d - 1)
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hd3
  · decide
  · decide
  · have hs1 : d + 1 - 1 = d := by omega
    have hs2 : d - 1 - 1 = d - 2 := by omega
    rw [hs1] at h1; rw [hs2] at h2
    have hd2 : 2 ≤ d := by omega
    zify [hd, hd2] at h1 h2 ⊢
    nlinarith

/-- **One-line uniform cap (`frankl-height-six-exterior-five-block.md`):**
If `H ∈ G` is a rank-2 line of size `k ≥ 2,000` with closed singletons and `d = |U \ H| ≥ 1`,
then `100 * t ≤ 401 * (1 + (d - 1) + (d - 1).choose 2 + |U|)`. -/
theorem one_line_uniform_cap {α : Type*} [DecidableEq α]
    {G : Finset (Finset α)} {U H : Finset α} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hr1 : ∀ A ∈ G, chainRank G A = 1 → A.card ≤ 1)
    (hH : H ∈ G) (hrH : chainRank G H = 2) (hk : 2000 ≤ H.card)
    (hsingle : ∀ x ∈ H, {x} ∈ G) :
    let d := (U \ H).card
    100 * t ≤ 401 * (1 + (d - 1) + (d - 1).choose 2 + U.card) := by
  dsimp only
  set E := U \ H with hE_def
  set d := E.card with hd_def
  let Bd := 1 + (d - 1) + (d - 1).choose 2
  have hd_pos : 1 ≤ d := by
    have hHU : H ⊆ U := hnorm.subset H hH
    have hne : H ≠ U := fun e => hnorm.noTop (e ▸ hH)
    have hssub : H ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hHU, hne⟩
    have hcs : d = U.card - H.card := card_sdiff_of_subset hHU
    have hlt := card_lt_card hssub
    omega
  by_contra hgt
  push Not at hgt
  let A := G.filter (H ⊆ ·)
  let R := G.filter (fun X => ¬ H ⊆ X)
  have hAR : A.card + R.card = 2 * t := by
    have hp := filter_partition G (H ⊆ ·)
    rw [hGcard] at hp; exact hp
  -- From `rank_two_occurs_lower_nat`: `(k - 1) * R.card ≤ k * t` and `1999 * A.card ≥ 1998 * t`.
  have hline := rank_two_occurs_lower_nat hnorm hH hrH hsingle ht_freq
  rw [hGcard] at hline
  have hR_up : 1999 * R.card ≤ 2000 * t := by
    have h1 : (H.card - 1) * R.card ≤ H.card * t := by
      have hA_le : A.card ≤ 2 * t := hGcard ▸ card_filter_le _ _
      have hH1 : 1 ≤ H.card := by omega
      change H.card * t ≤ H.card * A.card + (2 * t - A.card) at hline
      zify [hH1, hA_le] at hline hAR ⊢; nlinarith
    have h2 : H.card * t = (H.card - 1) * t + t := by
      have : H.card = (H.card - 1) + 1 := by omega
      nth_rw 1 [this]; ring
    have h3 : (H.card - 1) * R.card ≤ (H.card - 1) * t + t := by omega
    have h4 : (H.card - 1) * (R.card - t) ≤ t := by
      by_cases hle : R.card ≤ t
      · simp [Nat.sub_eq_zero_of_le hle]
      · have : (H.card - 1) * (R.card - t) + (H.card - 1) * t = (H.card - 1) * R.card := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
    have h5 : 1999 * (R.card - t) ≤ t := (Nat.mul_le_mul_right _ (by omega : 1999 ≤ H.card - 1)).trans h4
    omega
  -- Every `y ∈ E` occurs in `≤ Bd` members of `A`.
  have hy_A_le : ∀ y ∈ E, (A.filter (y ∈ ·)).card ≤ Bd := by
    intro y hyE
    have hyH : y ∉ H := (mem_sdiff.1 hyE).2
    by_cases hex : ∃ X ∈ G, insert y H ⊆ X
    · obtain ⟨C, hCG, hyHC, hleast⟩ := least_of_closed G hnorm.closed (insert y H) hex
      have hHC : H ⊆ C := (subset_insert y H).trans hyHC
      have hssub : H ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨hHC, fun e => hyH (e ▸ hyHC (mem_insert_self y H))⟩
      have hrC : 3 ≤ chainRank G C := by have := hnorm.mono hH hCG hssub; omega
      have hcap := card_fiber_le_B_of_rank_three hnorm.closed hnorm.subset hnorm.mono hnorm.top hCG hrC
      have hsubUC : U \ C ⊆ E.erase y := by
        intro z hz
        obtain ⟨hzU, hzC⟩ := mem_sdiff.1 hz
        exact mem_erase.2 ⟨fun e => hzC (e ▸ hyHC (mem_insert_self y H)),
          mem_sdiff.2 ⟨hzU, fun hzH => hzC (hHC hzH)⟩⟩
      have hUC_le : (U \ C).card ≤ d - 1 := by
        have := card_le_card hsubUC
        rwa [card_erase_of_mem hyE] at this
      have hB_mono : 1 + (U \ C).card + (U \ C).card.choose 2 ≤ Bd :=
        Nat.add_le_add (Nat.add_le_add_left hUC_le 1) (Nat.choose_le_choose 2 hUC_le)
      have hsubF : A.filter (y ∈ ·) ⊆ G.filter (C ⊆ ·) := fun X hX => by
        obtain ⟨hXA, hyX⟩ := mem_filter.1 hX
        obtain ⟨hXG, hHX⟩ := mem_filter.1 hXA
        exact mem_filter.2 ⟨hXG, hleast X hXG (insert_subset_iff.2 ⟨hyX, hHX⟩)⟩
      exact (card_le_card hsubF).trans (hcap.trans hB_mono)
    · push Not at hex
      have : (A.filter (y ∈ ·)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro X hXA hyX
        exact hex X (mem_filter.1 hXA).1 (insert_subset_iff.2 ⟨hyX, (mem_filter.1 hXA).2⟩)
      omega
  -- Hence every `y ∈ E` misses `≤ R.card - t + Bd` members of `R`.
  have hmiss_y : ∀ y ∈ E, (R.filter (y ∉ ·)).card + t ≤ R.card + Bd := by
    intro y hyE
    have htot := ht_freq y (mem_sdiff.1 hyE).1
    have hpart_y : (A.filter (y ∈ ·)).card + (R.filter (y ∈ ·)).card = pointOccurs G y := by
      have hdisj : Disjoint (A.filter (y ∈ ·)) (R.filter (y ∈ ·)) := by
        rw [disjoint_left]; intro X h1 h2
        exact (mem_filter.1 (mem_filter.1 h2).1).2 (mem_filter.1 (mem_filter.1 h1).1).2
      have hunion : A.filter (y ∈ ·) ∪ R.filter (y ∈ ·) = G.filter (y ∈ ·) := by
        ext X; simp only [A, R, mem_union, mem_filter]; tauto
      rw [← card_union_of_disjoint hdisj, hunion]; rfl
    have hR_part := filter_partition R (y ∈ ·)
    have hAy := hy_A_le y hyE
    omega
  -- Every `S ⊆ E` with `1 ≤ |S| ≤ 4` has `U.card < (R.filter (S ⊆ ·)).card ≤ occurs G S`.
  have hoccR : ∀ S ⊆ E, 1 ≤ S.card → S.card ≤ 4 → U.card < (R.filter (S ⊆ ·)).card := by
    intro S hSE hS1 hS4
    have hmiss_sum : (R.filter (fun X => ¬ S ⊆ X)).card ≤ ∑ y ∈ S, (R.filter (y ∉ ·)).card := by
      have hsub : R.filter (fun X => ¬ S ⊆ X) ⊆ S.biUnion (fun y => R.filter (y ∉ ·)) := by
        intro X hX
        obtain ⟨hXR, hnot⟩ := mem_filter.1 hX
        obtain ⟨y, hyS, hyX⟩ := not_subset.1 hnot
        exact mem_biUnion.2 ⟨y, hyS, mem_filter.2 ⟨hXR, hyX⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have hR_split := filter_partition R (S ⊆ ·)
    have hsum_le : ∑ y ∈ S, (R.filter (y ∉ ·)).card + S.card * t ≤ S.card * (R.card + Bd) := by
      have h1 : ∑ y ∈ S, ((R.filter (y ∉ ·)).card + t) ≤ ∑ _y ∈ S, (R.card + Bd) :=
        sum_le_sum fun y hy => hmiss_y y (hSE hy)
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at h1
      exact h1
    have hgap_nn : t ≤ R.card + Bd := by
      obtain ⟨y₀, hy₀S⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hmiss_y y₀ (hSE hy₀S); omega
    have hmiss4 : (R.filter (fun X => ¬ S ⊆ X)).card + 4 * t ≤ 4 * R.card + 4 * Bd := by
      have h1 : S.card * (R.card + Bd - t) ≤ 4 * (R.card + Bd - t) := Nat.mul_le_mul_right _ hS4
      zify [hgap_nn] at hsum_le h1 ⊢; nlinarith
    omega
  have hoccG : ∀ S ⊆ E, 1 ≤ S.card → S.card ≤ 4 → U.card < occurs G S := fun S hSE h1 h4 =>
    (hoccR S hSE h1 h4).trans_le (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  obtain ⟨Q, hQG, hEQ, hrQ, S, hSE, hS3, hQleast⟩ := greedy_closure_rank_le_three hnorm hoccG
  -- `Q` is contained in some `X_R ∈ R`, so `(Q ∩ H).card ≤ 1` and `Q.card ≤ d + 1`.
  have hQ_notH : ¬ H ⊆ Q := by
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · have hSempty : S = ∅ := card_eq_zero.1 hS0
      have hQ0 : Q = ∅ := subset_empty.1 (hQleast ∅ hnorm.zero (by simp [hSempty]))
      intro hHQ; have := card_le_card hHQ; rw [hQ0, card_empty] at this; omega
    · have hposR : 0 < (R.filter (S ⊆ ·)).card := by have := hoccR S hSE hSpos (by omega); omega
      obtain ⟨XR, hXR⟩ := card_pos.1 hposR
      obtain ⟨hXRR, hSXR⟩ := mem_filter.1 hXR
      have hQXR : Q ⊆ XR := hQleast XR (mem_filter.1 hXRR).1 hSXR
      exact fun hHQ => (mem_filter.1 hXRR).2 (hHQ.trans hQXR)
  have hQH1 : (Q ∩ H).card ≤ 1 := by
    rw [inter_comm]
    exact rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH hrH (hnorm.closed hH hQG) hsingle hQ_notH
  have hQcard : Q.card ≤ d + 1 := by
    have hsubQ : Q ⊆ E ∪ (Q ∩ H) := by
      intro z hzQ
      by_cases hzH : z ∈ H
      · exact mem_union_right _ (mem_inter.2 ⟨hzQ, hzH⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨hnorm.subset Q hQG hzQ, hzH⟩)
    exact (card_le_card hsubQ).trans ((card_union_le _ _).trans (by omega))
  -- Map `X ∈ A` injectively to `X ∩ Q` (a proper closed subset of `Q`, hence rank `≤ 2`).
  have hmaps : Set.MapsTo (fun X => X ∩ Q) (A : Set (Finset α))
      (G.filter (fun Y => Y ⊆ Q ∧ chainRank G Y ≤ 2) : Set (Finset α)) := by
    intro X hX
    obtain ⟨hXG, hHX⟩ := mem_filter.1 (mem_coe.1 hX)
    have hIG : X ∩ Q ∈ G := hnorm.closed hXG hQG
    have hnotQ : ¬ Q ⊆ X := fun hQX => by
      have hUX : U ⊆ X := by
        intro z hzU
        by_cases hzH : z ∈ H
        · exact hHX hzH
        · exact hQX (hEQ (mem_sdiff.2 ⟨hzU, hzH⟩))
      exact hnorm.noTop (Subset.antisymm (hnorm.subset X hXG) hUX ▸ hXG)
    have hssub : X ∩ Q ⊂ Q := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun e => hnotQ (e ▸ inter_subset_left)⟩
    have hrlt := hnorm.mono hIG hQG hssub
    exact mem_coe.2 (mem_filter.2 ⟨hIG, inter_subset_right, by dsimp only; omega⟩)
  have hinj : Set.InjOn (fun X => X ∩ Q) (A : Set (Finset α)) := by
    intro X₁ hX₁ X₂ hX₂ hEq
    dsimp only at hEq
    have h1 := mem_filter.1 (mem_coe.1 hX₁)
    have h2 := mem_filter.1 (mem_coe.1 hX₂)
    have recon : ∀ X ∈ A, X = H ∪ (X ∩ Q) := by
      intro X hXA
      obtain ⟨hXG, hHX⟩ := mem_filter.1 hXA
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hzX
        by_cases hzH : z ∈ H
        · exact Or.inl hzH
        · exact Or.inr ⟨hzX, hEQ (mem_sdiff.2 ⟨hnorm.subset X hXG hzX, hzH⟩)⟩
      · rintro (hzH | ⟨hzX, _⟩)
        · exact hHX hzH
        · exact hzX
    rw [recon X₁ (mem_coe.1 hX₁), recon X₂ (mem_coe.1 hX₂), hEq]
  have hA_le : A.card ≤ 1 + Q.card + Q.card.choose 2 :=
    (card_le_card_of_injOn _ hmaps hinj).trans (card_rank_le_two_subsets_le_B hnorm hr1)
  have hA_le4 : A.card ≤ 4 * Bd := by
    have hB1 : 1 + Q.card + Q.card.choose 2 ≤ 1 + (d + 1) + (d + 1).choose 2 :=
      Nat.add_le_add (Nat.add_le_add_left hQcard 1) (Nat.choose_le_choose 2 hQcard)
    exact hA_le.trans (hB1.trans (B_succ_le_four_mul_B_pred hd_pos))
  omega

/-- Zero-high trace count for a fixed low block `J` (`frankl-height-six-exterior-five-block.md`):
given a rank-3 quotient `D` on `ℬ` with high blocks `High ⊆ ℬ`, a low block `J ∈ ℬ \ High`, and
a rank-≤3 closed `Q ∈ G` containing `(ℬ \ High).biUnion id` (with `|Q ∩ H| ≤ 1`), the number of
`A`-members containing `H ∪ J` and NO block in `High` is at most `(ℬ \ High).card + 1`. -/
theorem zero_high_trace_count_le {α : Type*} [DecidableEq α]
    {G : Finset (Finset α)} {U H Q J : Finset α}
    {ℬ : Finset (Finset α)} {D : Finset (Finset (Finset α))}
    (hnorm : Normalized G U (chainRank G))
    (hQ : Q ∈ G) (hrQ : chainRank G Q ≤ 3)
    (hℬ_props : ∀ β ∈ ℬ, β.Nonempty ∧ β ⊆ U \ H ∧ H ∪ β ∈ G.filter (fun X => X ∩ H = H) ∧
      chainRank G (H ∪ β) = 3)
    (hrecon : ∀ X ∈ G.filter (fun X => X ∩ H = H), ∃ Y ∈ D, X = H ∪ Y.biUnion id)
    (hD_sub : ∀ Y ∈ D, Y ⊆ ℬ)
    (High : Finset (Finset α))
    (hJQ : (ℬ \ High).biUnion id ⊆ Q)
    (hJlow : J ∈ ℬ \ High) :
    let A := G.filter (fun X => H ⊆ X)
    let ZeroHigh := A.filter (fun X => J ⊆ X ∧ ∀ β ∈ High, ¬ β ⊆ X)
    ZeroHigh.card ≤ (ℬ \ High).card + 1 := by
  classical
  dsimp only
  let A := G.filter (fun X => H ⊆ X)
  let Low := ℬ \ High
  let ZeroHigh := A.filter (fun X => J ⊆ X ∧ ∀ β ∈ High, ¬ β ⊆ X)
  have hAeq : G.filter (fun X => X ∩ H = H) = A := by
    ext X; simp only [A, mem_filter, inter_eq_right]
  -- Every `X ∈ ZeroHigh` satisfies `X = H ∪ (X ∩ Q)`!
  have hXH : ∀ X ∈ ZeroHigh, X = H ∪ (X ∩ Q) := by
    intro X hX
    obtain ⟨hXA, _, hnoHi⟩ := mem_filter.1 hX
    obtain ⟨Y, hYD, hXeq⟩ := hrecon X (hAeq ▸ hXA)
    have hYlow : Y ⊆ Low := by
      intro β hβY
      refine mem_sdiff.2 ⟨hD_sub Y hYD hβY, fun hβHi => hnoHi β hβHi ?_⟩
      rw [hXeq]; exact (subset_biUnion_of_mem id hβY).trans subset_union_right
    ext z; simp only [mem_union, mem_inter]
    constructor
    · intro hzX
      rw [hXeq] at hzX
      rcases mem_union.1 hzX with hzH | hzB
      · exact Or.inl hzH
      · rcases mem_biUnion.1 hzB with ⟨β, hβY, hzβ⟩
        exact Or.inr ⟨hXeq ▸ mem_union_right _ (mem_biUnion.2 ⟨β, hβY, hzβ⟩),
          hJQ (mem_biUnion.2 ⟨β, hYlow hβY, hzβ⟩)⟩
    · rintro (hzH | ⟨hzX, _⟩)
      · exact (mem_filter.1 hXA).2 hzH
      · exact hzX
  have hinjQ : Set.InjOn (fun X => X ∩ Q) (ZeroHigh : Set (Finset α)) := by
    intro X₁ hX₁ X₂ hX₂ hEq
    dsimp only at hEq
    rw [hXH X₁ (mem_coe.1 hX₁), hXH X₂ (mem_coe.1 hX₂), hEq]
  let Tr := ZeroHigh.image (fun X => X ∩ Q)
  have hTrcard : Tr.card = ZeroHigh.card := card_image_of_injOn hinjQ
  rw [← hTrcard]
  rcases ZeroHigh.eq_empty_or_nonempty with h0 | hne
  · simp [Tr, h0]
  -- Let `L` be the intersection of all traces in `Tr` (least trace in `G` inside `Q`, containing `J`).
  have hTr_ne : Tr.Nonempty := hne.image _
  have hTr_G : ∀ T ∈ Tr, T ∈ G ∧ J ⊆ T ∧ H ∩ Q ⊆ T ∧ T ⊆ Q := by
    intro T hT
    rcases mem_image.1 hT with ⟨X, hX, rfl⟩
    have hXA := (mem_filter.1 hX).1
    have hJX := (mem_filter.1 hX).2.1
    have hJQ' : J ⊆ Q := (subset_biUnion_of_mem id hJlow).trans hJQ
    exact ⟨hnorm.closed (mem_filter.1 hXA).1 hQ, subset_inter hJX hJQ',
      subset_inter (inter_subset_left.trans (mem_filter.1 hXA).2) inter_subset_right, inter_subset_right⟩
  have hL_ex : ∃ L ∈ G, J ⊆ L ∧ H ∩ Q ⊆ L ∧ L ⊆ Q ∧ ∀ T ∈ Tr, L ⊆ T := by
    have hinf : ∀ (S : Finset (Finset α)), S.Nonempty → (∀ T ∈ S, T ∈ G ∧ J ⊆ T ∧ H ∩ Q ⊆ T ∧ T ⊆ Q) →
        ∃ L ∈ G, J ⊆ L ∧ H ∩ Q ⊆ L ∧ L ⊆ Q ∧ ∀ T ∈ S, L ⊆ T := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact absurd h (by simp)
      | insert T₀ S' _ ih =>
        intro _ hS
        rcases S'.eq_empty_or_nonempty with rfl | hS'ne
        · have hT₀ := hS T₀ (mem_singleton_self T₀)
          exact ⟨T₀, hT₀.1, hT₀.2.1, hT₀.2.2.1, hT₀.2.2.2, fun T hT => by rw [mem_singleton.1 hT]⟩
        · obtain ⟨L', hL'G, hJL', hHQL', hL'Q, hL'sub⟩ := ih hS'ne (fun T hT => hS T (mem_insert_of_mem hT))
          have hT₀ := hS T₀ (mem_insert_self T₀ S')
          refine ⟨T₀ ∩ L', hnorm.closed hT₀.1 hL'G, subset_inter hT₀.2.1 hJL',
            subset_inter hT₀.2.2.1 hHQL', inter_subset_left.trans hT₀.2.2.2, fun T hT => ?_⟩
          rcases mem_insert.1 hT with rfl | hTS'
          · exact inter_subset_left
          · exact inter_subset_right.trans (hL'sub T hTS')
    exact hinf Tr hTr_ne hTr_G
  obtain ⟨L, hLG, hJL, hHQL, hLQ, hLsub⟩ := hL_ex
  have hLne : L.Nonempty := (hℬ_props J (mem_sdiff.1 hJlow).1).1.mono hJL
  have hrL1 : 1 ≤ chainRank G L := by
    have := hnorm.mono hnorm.zero hLG (empty_ssubset.2 hLne)
    rw [chainRank_empty] at this; omega
  let Mid := Tr.filter (fun T => T ≠ L ∧ T ≠ Q)
  have hTr_le : Tr.card ≤ Mid.card + 2 := by
    have hsub : Tr ⊆ Mid ∪ {L, Q} := by
      intro T hT
      by_cases h1 : T = L
      · exact mem_union_right _ (by simp [h1])
      · by_cases h2 : T = Q
        · exact mem_union_right _ (by simp [h2])
        · exact mem_union_left _ (mem_filter.2 ⟨hT, h1, h2⟩)
    have h2 : ({L, Q} : Finset (Finset α)).card ≤ 2 := card_le_two
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hMid_le : Mid.card ≤ Low.card - 1 := by
    have hex_blk : ∀ T ∈ Mid, ∃ β ∈ Low.erase J, β ⊆ T ∧ ¬ β ⊆ L := by
      intro T hTMid
      obtain ⟨hTTr, hTL, _⟩ := mem_filter.1 hTMid
      rcases mem_image.1 hTTr with ⟨X, hXZ, rfl⟩
      obtain ⟨hXA, _, hnoHi⟩ := mem_filter.1 hXZ
      obtain ⟨Y, hYD, hXeq⟩ := hrecon X (hAeq ▸ hXA)
      have hLT : L ⊆ X ∩ Q := hLsub (X ∩ Q) hTTr
      obtain ⟨z, hzT, hzL⟩ := ssubset_iff_of_subset hLT |>.1
        (Finset.ssubset_iff_subset_ne.2 ⟨hLT, Ne.symm hTL⟩)
      have hzX : z ∈ X := (mem_inter.1 hzT).1
      have hzQ : z ∈ Q := (mem_inter.1 hzT).2
      have hzH : z ∉ H := fun hzH => hzL (hHQL (mem_inter.2 ⟨hzH, hzQ⟩))
      rw [hXeq] at hzX
      rcases mem_union.1 hzX with hzH' | hzB
      · exact False.elim (hzH hzH')
      · rcases mem_biUnion.1 hzB with ⟨β, hβY, hzβ⟩
        have hβℬ : β ∈ ℬ := hD_sub Y hYD hβY
        have hβLow : β ∈ Low := mem_sdiff.2 ⟨hβℬ, fun hβHi => hnoHi β hβHi
          (by rw [hXeq]; exact (subset_biUnion_of_mem id hβY).trans subset_union_right)⟩
        have hβneJ : β ≠ J := fun e => hzL (hJL (e ▸ hzβ))
        refine ⟨β, mem_erase.2 ⟨hβneJ, hβLow⟩, ?_, fun hβL => hzL (hβL hzβ)⟩
        exact subset_inter (by rw [hXeq]; exact (subset_biUnion_of_mem id hβY).trans subset_union_right)
          ((subset_biUnion_of_mem id hβLow).trans hJQ)
    let pick (T : Finset α) : Finset α := if hT : T ∈ Mid then (hex_blk T hT).choose else ∅
    have hmaps : Set.MapsTo pick (Mid : Set (Finset α)) (Low.erase J : Set (Finset α)) := by
      intro T hT
      have hT' : T ∈ Mid := mem_coe.1 hT
      simp only [pick, hT', ↓reduceDIte]
      exact mem_coe.2 (hex_blk T hT').choose_spec.1
    have hinj : Set.InjOn pick (Mid : Set (Finset α)) := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have h1 : T₁ ∈ Mid := mem_coe.1 hT₁
      have h2 : T₂ ∈ Mid := mem_coe.1 hT₂
      by_contra hne
      simp only [pick, h1, h2, ↓reduceDIte] at hEq
      have s1 := (hex_blk T₁ h1).choose_spec
      have s2 := (hex_blk T₂ h2).choose_spec
      have hβ12 : (hex_blk T₁ h1).choose ⊆ T₁ ∩ T₂ := subset_inter s1.2.1 (hEq ▸ s2.2.1)
      have hT1G := hTr_G T₁ (mem_filter.1 h1).1
      have hT2G := hTr_G T₂ (mem_filter.1 h2).1
      have hrT1 : chainRank G T₁ = 2 := by
        have hlt1 := hnorm.mono hLG hT1G.1 (Finset.ssubset_iff_subset_ne.2 ⟨hLsub T₁ (mem_filter.1 h1).1, Ne.symm (mem_filter.1 h1).2.1⟩)
        have hlt2 := hnorm.mono hT1G.1 hQ (Finset.ssubset_iff_subset_ne.2 ⟨hT1G.2.2.2, (mem_filter.1 h1).2.2⟩)
        omega
      have hrT2 : chainRank G T₂ = 2 := by
        have hlt1 := hnorm.mono hLG hT2G.1 (Finset.ssubset_iff_subset_ne.2 ⟨hLsub T₂ (mem_filter.1 h2).1, Ne.symm (mem_filter.1 h2).2.1⟩)
        have hlt2 := hnorm.mono hT2G.1 hQ (Finset.ssubset_iff_subset_ne.2 ⟨hT2G.2.2.2, (mem_filter.1 h2).2.2⟩)
        omega
      have hIG : T₁ ∩ T₂ ∈ G := hnorm.closed hT1G.1 hT2G.1
      have hLI : L ⊆ T₁ ∩ T₂ := subset_inter (hLsub T₁ (mem_filter.1 h1).1) (hLsub T₂ (mem_filter.1 h2).1)
      have hssub : T₁ ∩ T₂ ⊂ T₁ := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun e => by
        have h12 : T₁ ⊆ T₂ := e ▸ inter_subset_right
        have := hnorm.mono hT1G.1 hT2G.1 (Finset.ssubset_iff_subset_ne.2 ⟨h12, hne⟩)
        omega⟩
      have hrI := hnorm.mono hIG hT1G.1 hssub
      have hLI_eq : L = T₁ ∩ T₂ := by
        by_contra hneL
        have := hnorm.mono hLG hIG (Finset.ssubset_iff_subset_ne.2 ⟨hLI, hneL⟩)
        omega
      exact s1.2.2 (hLI_eq ▸ hβ12)
    have hle := card_le_card_of_injOn pick hmaps hinj
    rw [card_erase_of_mem hJlow] at hle
    exact hle
  have hLow_pos : 1 ≤ Low.card := card_pos.2 ⟨J, hJlow⟩
  change Tr.card ≤ Low.card + 1
  omega

/-- **One-line `.865n` cap (`frankl-23000-high-mass.md` & `frankl-24000-high-mass.md`):**
At `n ≥ 23,000` and `t > 19 n`, no rank-2 line `H ∈ complementFamily F` can have `|H| ≥ 0.865 n`. -/
theorem one_line_cap_865 {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht19 : 19 * (FranklHeightSix.ground F).card < F.card / 2)
    {H : Finset ℕ} (hH : H ∈ complementFamily F)
    (hrH : chainRank (complementFamily F) H = 2)
    (hH865 : 865 * (FranklHeightSix.ground F).card ≤ 1000 * H.card) :
    False := by
  classical
  obtain ⟨hnorm, hGcard, _, _, ht_freq⟩ := isMinimum_complement_params hF
  have hr1 : ∀ A ∈ complementFamily F, chainRank (complementFamily F) A = 1 → A.card ≤ 1 :=
    fun _ hA hr => AmbientThirdIntersection.rank_one_card_le_one_of_separating hF.counterexample hF.separating hA hr
  have hk2000 : 2000 ≤ H.card := by omega
  have hk19895 : 19895 ≤ H.card := by omega
  have hsing := isMinimum_long_line_singletons hF hH hrH (by omega)
  have hHU : H ⊆ FranklHeightSix.ground F := hnorm.subset H hH
  let E := FranklHeightSix.ground F \ H
  have hd_eq : E.card = (FranklHeightSix.ground F).card - H.card := card_sdiff_of_subset hHU
  have hHle : H.card ≤ (FranklHeightSix.ground F).card := card_le_card hHU
  have hd135 : 1000 * E.card ≤ 135 * (FranklHeightSix.ground F).card := by omega
  have hunif := one_line_uniform_cap hnorm hGcard ht_freq hr1 hH hrH hk2000 hsing
  change 100 * (F.card / 2) ≤ 401 * (1 + (E.card - 1) + (E.card - 1).choose 2 + (FranklHeightSix.ground F).card) at hunif
  let A := (complementFamily F).filter (H ⊆ ·)
  let R := (complementFamily F).filter (fun X => ¬ H ⊆ X)
  have hAR : A.card + R.card = 2 * (F.card / 2) := by
    have hp := filter_partition (complementFamily F) (H ⊆ ·)
    rw [hGcard] at hp; exact hp
  have hR_up : 19894 * R.card ≤ 19895 * (F.card / 2) := by
    have hline := rank_two_occurs_lower_nat hnorm hH hrH hsing ht_freq
    rw [hGcard] at hline
    have hA_le : A.card ≤ 2 * (F.card / 2) := hGcard ▸ card_filter_le _ _
    have hH1 : 1 ≤ H.card := by omega
    have h1 : (H.card - 1) * R.card ≤ H.card * (F.card / 2) := by
      change H.card * (F.card / 2) ≤ H.card * A.card + (2 * (F.card / 2) - A.card) at hline
      zify [hH1, hA_le] at hline hAR ⊢; nlinarith
    have h2 : H.card * (F.card / 2) = (H.card - 1) * (F.card / 2) + (F.card / 2) := by
      have : H.card = (H.card - 1) + 1 := by omega
      nth_rw 1 [this]; ring
    have h4 : (H.card - 1) * (R.card - F.card / 2) ≤ F.card / 2 := by
      by_cases hle : R.card ≤ F.card / 2
      · simp [Nat.sub_eq_zero_of_le hle]
      · have : (H.card - 1) * (R.card - F.card / 2) + (H.card - 1) * (F.card / 2) = (H.card - 1) * R.card := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
    have h5 : 19894 * (R.card - F.card / 2) ≤ F.card / 2 :=
      (Nat.mul_le_mul_right _ (by omega : 19894 ≤ H.card - 1)).trans h4
    omega
  -- Exterior frequency lower bound: `H.card * H.card ≤ H.card * |(A.filter (y ∈ ·))| + R.card`,
  -- giving `s := (822 * n) / 1000 + 1`!
  let s : ℕ := (822 * (FranklHeightSix.ground F).card) / 1000 + 1
  have hfreq_s : ∀ y ∈ E, s ≤ ((complementFamily F).filter (fun X => X ∩ H = H ∧ y ∈ X)).card := by
    intro y hyE
    have hyU : y ∈ FranklHeightSix.ground F := (mem_sdiff.1 hyE).1
    have hyH : y ∉ H := (mem_sdiff.1 hyE).2
    have hsum1 : H.card * H.card ≤ ∑ x ∈ H, occurs (complementFamily F) {x, y} := by
      calc H.card * H.card = ∑ _x ∈ H, H.card := by simp
        _ ≤ ∑ x ∈ H, occurs (complementFamily F) {x, y} := by
            refine sum_le_sum fun x hxH => ?_
            have hcp := singletons_cross_pair_lower hnorm hsing (hHU hxH) hyU
            have her1 : ((H.erase x).erase y).card = H.card - 1 := by
              rw [erase_eq_of_notMem (fun h => hyH (mem_of_mem_erase h)), card_erase_of_mem hxH]
            rw [her1] at hcp; omega
    have hsum2 : ∑ x ∈ H, occurs (complementFamily F) {x, y} ≤
        H.card * (A.filter (y ∈ ·)).card + R.card := by
      have hrew : ∑ x ∈ H, occurs (complementFamily F) {x, y} =
          ∑ X ∈ complementFamily F, if y ∈ X then (H ∩ X).card else 0 := by
        calc ∑ x ∈ H, occurs (complementFamily F) {x, y}
            = ∑ x ∈ H, ∑ X ∈ complementFamily F, (if x ∈ X ∧ y ∈ X then 1 else 0) := by
                refine sum_congr rfl fun x _ => ?_
                unfold occurs; rw [card_filter]
                refine sum_congr rfl fun X _ => by simp [insert_subset_iff]
          _ = ∑ X ∈ complementFamily F, ∑ x ∈ H, (if x ∈ X ∧ y ∈ X then 1 else 0) := sum_comm
          _ = ∑ X ∈ complementFamily F, if y ∈ X then (H ∩ X).card else 0 := by
                refine sum_congr rfl fun X _ => ?_
                by_cases hyX : y ∈ X
                · simp [hyX]
                · simp [hyX]
      rw [hrew]
      calc ∑ X ∈ complementFamily F, (if y ∈ X then (H ∩ X).card else 0)
          ≤ ∑ X ∈ complementFamily F, ((if H ⊆ X ∧ y ∈ X then H.card else 0) + (if ¬ H ⊆ X then 1 else 0)) := by
            refine sum_le_sum fun X hXG => ?_
            by_cases hHX : H ⊆ X <;> by_cases hyX : y ∈ X
            · simp [hHX, hyX, inter_eq_left.2 hHX]
            · simp [hHX, hyX]
            · simp only [hHX, hyX, false_and, ↓reduceIte, not_false_eq_true, zero_add]
              exact rank_two_proper_trace (chainRank (complementFamily F)) hnorm.mono hnorm.zero hH hrH
                (hnorm.closed hH hXG) hsing hHX
            · simp [hHX, hyX]
        _ = H.card * (A.filter (y ∈ ·)).card + R.card := by
            rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul,
              sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one, Nat.mul_comm]
            congr 1
            exact congrArg (H.card * ·) (congrArg card (by ext X; simp only [A, mem_filter, and_assoc]))
    have hfilt_eq : (complementFamily F).filter (fun X => X ∩ H = H ∧ y ∈ X) = A.filter (y ∈ ·) := by
      ext X; simp only [A, mem_filter, inter_eq_right, and_assoc]
    rw [hfilt_eq]
    -- Show `H.card * s + R.card ≤ H.card * H.card` using `hunif` and `hR_up`!
    have hB_le : 2 * (1 + (E.card - 1) + (E.card - 1).choose 2) ≤ E.card * E.card + 2 := by
      have h2 := two_mul_choose_two (E.card - 1)
      rcases (show E.card = 0 ∨ E.card = 1 ∨ 2 ≤ E.card by omega) with h0 | h1 | h2e
      · simp [h0]
      · simp [h1]
      · have hs : E.card - 1 - 1 = E.card - 2 := by omega
        rw [hs] at h2
        have he1 : 1 ≤ E.card := by omega
        zify [he1, h2e] at h2 ⊢; nlinarith
    have hR_bound : 2 * 100 * 19894 * R.card ≤ 19895 * 401 * (E.card * E.card + 2 + 2 * (FranklHeightSix.ground F).card) := by
      dsimp only [E] at hB_le ⊢
      nlinarith only [hunif, hR_up, hB_le]
    -- Cast to `ℝ` to compare `H.card * s + R.card ≤ H.card * H.card`.
    suffices hle_r : (H.card : ℝ) * (s : ℝ) + (R.card : ℝ) ≤ (H.card : ℝ) * (H.card : ℝ) by
      have hnat : H.card * s + R.card ≤ H.card * H.card := by exact_mod_cast hle_r
      have hmul : H.card * s ≤ H.card * (A.filter (y ∈ ·)).card := by omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    let nR : ℝ := ((FranklHeightSix.ground F).card : ℝ)
    let kR : ℝ := (H.card : ℝ)
    let dR : ℝ := (E.card : ℝ)
    have hn23 : (23000 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
    have hk865 : (865 / 1000 : ℝ) * nR ≤ kR := by
      have : (865 : ℝ) * nR ≤ 1000 * kR := by dsimp only [nR, kR]; exact_mod_cast hH865
      linarith
    have hd135r : dR ≤ (135 / 1000 : ℝ) * nR := by
      have : 1000 * dR ≤ 135 * nR := by dsimp only [dR, nR]; exact_mod_cast hd135
      linarith
    have hs_le : (s : ℝ) ≤ (822 / 1000 : ℝ) * nR + 1 := by
      have hdiv : (822 * (FranklHeightSix.ground F).card / 1000 : ℕ) * 1000 ≤
          822 * (FranklHeightSix.ground F).card := Nat.div_mul_le_self _ _
      have hr : ((822 * (FranklHeightSix.ground F).card / 1000 : ℕ) : ℝ) ≤ (822 / 1000 : ℝ) * nR := by
        have h1 : (((822 * (FranklHeightSix.ground F).card / 1000 : ℕ) * 1000 : ℕ) : ℝ) ≤
            ((822 * (FranklHeightSix.ground F).card : ℕ) : ℝ) := by exact_mod_cast hdiv
        push_cast at h1
        dsimp only [nR]; linarith
      have hsc : (s : ℝ) = ((822 * (FranklHeightSix.ground F).card / 1000 : ℕ) : ℝ) + 1 := by
        simp [s]
      linarith
    have hR_r : (R.card : ℝ) ≤ (4011 / 2000 : ℝ) * (dR ^ 2 + 2 + 2 * nR) := by
      have h1 : (3978800 : ℝ) * (R.card : ℝ) ≤ 7977895 * (dR ^ 2 + 2 + 2 * nR) := by
        have hcast : ((2 * 100 * 19894 * R.card : ℕ) : ℝ) ≤
            ((19895 * 401 * (E.card * E.card + 2 + 2 * (FranklHeightSix.ground F).card) : ℕ) : ℝ) := by
          exact_mod_cast hR_bound
        push_cast at hcast
        dsimp only [dR, nR]
        nlinarith only [hcast]
      nlinarith only [h1, sq_nonneg dR]
    have hd2_le : dR ^ 2 ≤ (135 / 1000 : ℝ) ^ 2 * nR ^ 2 := by
      have hnn : 0 ≤ dR := by positivity
      nlinarith only [hd135r, hnn]
    have hk_gap : (43 / 1000 : ℝ) * nR - 1 ≤ kR - (s : ℝ) := by linarith
    have hprod_lo : (865 / 1000 : ℝ) * nR * ((43 / 1000 : ℝ) * nR - 1) ≤ kR * (kR - (s : ℝ)) := by
      have h1 : 0 ≤ (43 / 1000 : ℝ) * nR - 1 := by linarith
      nlinarith only [hk865, hk_gap, h1, hn23]
    nlinarith only [hR_r, hd2_le, hprod_lo, hn23]
  -- Apply `quotient_of_fixed_trace` with `P = H`!
  have hsE : E.card < s := by omega
  obtain ⟨ℬ, D, hℬ_props, hℬ_disj, hℬ_biUnion, hℬ_card, hD_quot, hDcard, hDfreq, hDrecon, _⟩ :=
    quotient_of_fixed_trace hnorm hH Subset.rfl hrH hsE hfreq_s
  have hAeq : (complementFamily F).filter (fun X => X ∩ H = H) = A := by
    ext X; simp only [A, mem_filter, inter_eq_right]
  rw [hAeq] at hDcard
  have hEne : E.Nonempty := by
    have : H ≠ FranklHeightSix.ground F := fun e => hnorm.noTop (e ▸ hH)
    exact sdiff_nonempty.2 (fun hsub => this (Subset.antisymm hHU hsub))
  have hℬne : ℬ.Nonempty := by
    by_contra h0
    have hEq0 : ℬ = ∅ := not_nonempty_iff_eq_empty.1 h0
    rw [hEq0, biUnion_empty] at hℬ_biUnion
    exact hEne.ne_empty hℬ_biUnion.symm
  -- `b ≥ 16` from `2 s ≤ b^2`.
  have h2s_b2 := hD_quot.two_mul_s_le_sq_card (by omega) hℬne
  have hb16 : 16 ≤ ℬ.card := by
    by_contra hlt
    have : ℬ.card * ℬ.card ≤ 15 * 15 := Nat.mul_le_mul (by omega) (by omega)
    omega
  -- `15 * A.card ≤ 16 * t + 120 * ℬ.card` via Bonferroni on 16 blocks!
  have hA_bonf : 15 * A.card ≤ 16 * (F.card / 2) + 120 * ℬ.card := by
    obtain ⟨S16, hS16sub, hS16card⟩ := exists_subset_card_eq hb16
    have hm : ∀ β ∈ S16, A.card - F.card / 2 ≤ pointOccurs D β := by
      intro β hβ
      obtain ⟨y, hyβ⟩ := (hℬ_props β (hS16sub hβ)).1
      have hyU : y ∈ FranklHeightSix.ground F := (mem_sdiff.1 ((hℬ_props β (hS16sub hβ)).2.1 hyβ)).1
      rw [hDfreq β (hS16sub hβ) y hyβ, hAeq]
      have htot := ht_freq y hyU
      have hpart_y : (A.filter (y ∈ ·)).card + (R.filter (y ∈ ·)).card = pointOccurs (complementFamily F) y := by
        have hdisj : Disjoint (A.filter (y ∈ ·)) (R.filter (y ∈ ·)) := by
          rw [disjoint_left]; intro X h1 h2
          exact (mem_filter.1 (mem_filter.1 h2).1).2 (mem_filter.1 (mem_filter.1 h1).1).2
        have hunion : A.filter (y ∈ ·) ∪ R.filter (y ∈ ·) = (complementFamily F).filter (y ∈ ·) := by
          ext X; simp only [A, R, mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hdisj, hunion]; rfl
      have hRy : (R.filter (y ∈ ·)).card ≤ R.card := card_filter_le _ _
      omega
    have hbf := hD_quot.bonferroni_blocks hS16sub hm
    rw [hS16card, hDcard] at hbf
    have hc16 : (16 : ℕ).choose 2 = 120 := by decide
    rw [hc16] at hbf
    by_cases hAle : F.card / 2 ≤ A.card
    · omega
    · omega
  -- At most 5 high blocks (`High := ℬ.filter (fun β => 2 * t ≤ 9 * pointOccurs D β)`).
  have hℬE : ℬ.card ≤ E.card := hℬ_card
  let High := ℬ.filter (fun β => 2 * (F.card / 2) ≤ 9 * pointOccurs D β)
  have hHigh_le5 : High.card ≤ 5 := by
    by_contra hgt5
    obtain ⟨S6, hS6sub, hS6card⟩ := exists_subset_card_eq (by omega : 6 ≤ High.card)
    have h6sub : S6 ⊆ ℬ := hS6sub.trans (filter_subset _ _)
    let m6 : ℕ := (2 * (F.card / 2) + 8) / 9
    have hm6 : ∀ β ∈ S6, m6 ≤ pointOccurs D β := fun β hβ => by
      have := (mem_filter.1 (hS6sub hβ)).2; omega
    have hbf6 := hD_quot.bonferroni_blocks h6sub hm6
    rw [hS6card, hDcard] at hbf6
    have hc6 : (6 : ℕ).choose 2 = 15 := by decide
    rw [hc6] at hbf6
    -- `6 * (2 t / 9) ≤ A.card + 15 b` gives `4 t ≤ 3 A.card + 45 b + 2`, contradicting `15 A.card ≤ 16 t + 120 b` and `t > 19 n`!
    dsimp only [m6] at hbf6
    omega
  -- Low exterior points `E_low := (ℬ \ High).biUnion id`: every `y ∈ E_low` occurs in `< 2t/9` members of `A`.
  let Low := ℬ \ High
  let E_low := Low.biUnion id
  have hE_low_R : ∀ y ∈ E_low, 9 * (R.filter (y ∉ ·)).card + 7 * (F.card / 2) ≤ 9 * R.card := by
    intro y hyL
    rcases mem_biUnion.1 hyL with ⟨β, hβLow, hyβ⟩
    have hβℬ := (mem_sdiff.1 hβLow).1
    have hnotHi := (mem_sdiff.1 hβLow).2
    have hlt29 : 9 * pointOccurs D β < 2 * (F.card / 2) := by
      by_contra hge; exact hnotHi (mem_filter.2 ⟨hβℬ, by omega⟩)
    rw [hDfreq β hβℬ y hyβ, hAeq] at hlt29
    have hyU : y ∈ FranklHeightSix.ground F := (mem_sdiff.1 ((hℬ_props β hβℬ).2.1 hyβ)).1
    have htot := ht_freq y hyU
    have hpart_y : (A.filter (y ∈ ·)).card + (R.filter (y ∈ ·)).card = pointOccurs (complementFamily F) y := by
      have hdisj : Disjoint (A.filter (y ∈ ·)) (R.filter (y ∈ ·)) := by
        rw [disjoint_left]; intro X h1 h2
        exact (mem_filter.1 (mem_filter.1 h2).1).2 (mem_filter.1 (mem_filter.1 h1).1).2
      have hunion : A.filter (y ∈ ·) ∪ R.filter (y ∈ ·) = (complementFamily F).filter (y ∈ ·) := by
        ext X; simp only [A, R, mem_union, mem_filter]; tauto
      rw [← card_union_of_disjoint hdisj, hunion]; rfl
    have hR_part := filter_partition R (y ∈ ·)
    omega
  -- Any `S ⊆ E_low` with `1 ≤ |S| ≤ 4` has `n < (R.filter (S ⊆ ·)).card ≤ occurs G S`.
  have hocc_low : ∀ S ⊆ E_low, 1 ≤ S.card → S.card ≤ 4 →
      (FranklHeightSix.ground F).card < occurs (complementFamily F) S := by
    intro S hSE hS1 hS4
    have hmiss_sum : (R.filter (fun X => ¬ S ⊆ X)).card ≤ ∑ y ∈ S, (R.filter (y ∉ ·)).card := by
      have hsub : R.filter (fun X => ¬ S ⊆ X) ⊆ S.biUnion (fun y => R.filter (y ∉ ·)) := by
        intro X hX
        obtain ⟨hXR, hnot⟩ := mem_filter.1 hX
        obtain ⟨y, hyS, hyX⟩ := not_subset.1 hnot
        exact mem_biUnion.2 ⟨y, hyS, mem_filter.2 ⟨hXR, hyX⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have hR_split := filter_partition R (S ⊆ ·)
    have hsum9 : 9 * ∑ y ∈ S, (R.filter (y ∉ ·)).card + S.card * (7 * (F.card / 2)) ≤ S.card * (9 * R.card) := by
      rw [mul_sum]
      have h1 := sum_le_sum fun y hy => hE_low_R y (hSE hy)
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at h1
      exact h1
    have h9Rge : 7 * (F.card / 2) ≤ 9 * R.card := by
      obtain ⟨y₀, hy₀S⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hE_low_R y₀ (hSE hy₀S); omega
    have hmiss4 : 9 * (R.filter (fun X => ¬ S ⊆ X)).card + 4 * (7 * (F.card / 2)) ≤ 4 * (9 * R.card) := by
      have h1 : S.card * (9 * R.card - 7 * (F.card / 2)) ≤ 4 * (9 * R.card - 7 * (F.card / 2)) :=
        Nat.mul_le_mul_right _ hS4
      have h2 : 9 * (R.filter (fun X => ¬ S ⊆ X)).card ≤ 9 * ∑ y ∈ S, (R.filter (y ∉ ·)).card :=
        Nat.mul_le_mul_left 9 hmiss_sum
      zify [h9Rge] at hsum9 h1 h2 ⊢
      nlinarith only [hsum9, h1, h2]
    have hR_le : (R.filter (S ⊆ ·)).card ≤ occurs (complementFamily F) S :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    omega
  obtain ⟨Q, hQG, hElowQ, hrQ, _, _, _, _⟩ := greedy_closure_rank_le_three hnorm hocc_low
  -- Pick a low block `J ∈ Low` (exists since `b ≥ 16 > 5 ≥ High.card`) and bound `pointOccurs D J ≤ 6 b + 1`!
  have hLow_ne : Low.Nonempty := by
    have h1 : Low.card + High.card = ℬ.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    exact card_pos.1 (by omega)
  obtain ⟨J, hJLow⟩ := hLow_ne
  have hJℬ := (mem_sdiff.1 hJLow).1
  obtain ⟨y₀, hy₀J⟩ := (hℬ_props J hJℬ).1
  have hJfreq : s ≤ (A.filter (J ⊆ ·)).card := by
    have h1 := hD_quot.freq J hJℬ
    rw [hDfreq J hJℬ y₀ hy₀J, hAeq] at h1
    have hsub : A.filter (y₀ ∈ ·) ⊆ A.filter (J ⊆ ·) := fun X hX => by
      obtain ⟨hXA, hy₀X⟩ := mem_filter.1 hX
      obtain ⟨Y, hYD, hXeq⟩ := hDrecon X (hAeq ▸ hXA)
      refine mem_filter.2 ⟨hXA, ?_⟩
      have hy₀H : y₀ ∉ H := (mem_sdiff.1 ((hℬ_props J hJℬ).2.1 hy₀J)).2
      rw [hXeq] at hy₀X ⊢
      rcases mem_union.1 hy₀X with h | h
      · exact False.elim (hy₀H h)
      · rcases mem_biUnion.1 h with ⟨β, hβY, hy₀β⟩
        have hEq : β = J := by
          by_contra hne
          exact disjoint_left.1 (hℬ_disj (mem_coe.2 (hD_quot.subset Y hYD hβY)) (mem_coe.2 hJℬ) hne) hy₀β hy₀J
        rw [← hEq]
        exact (subset_biUnion_of_mem id hβY).trans subset_union_right
    exact h1.trans (card_le_card hsub)
  -- Split `A.filter (J ⊆ ·)` into ZeroHigh (`≤ Low.card + 1`) and PosHigh (`≤ High.card * ℬ.card`).
  let ZeroHigh := A.filter (fun X => J ⊆ X ∧ ∀ β ∈ High, ¬ β ⊆ X)
  let PosHigh := A.filter (fun X => J ⊆ X ∧ ∃ β ∈ High, β ⊆ X)
  have hsplit : A.filter (J ⊆ ·) ⊆ ZeroHigh ∪ PosHigh := by
    intro X hX
    obtain ⟨hXA, hJX⟩ := mem_filter.1 hX
    by_cases hex : ∃ β ∈ High, β ⊆ X
    · exact mem_union_right _ (mem_filter.2 ⟨hXA, hJX, hex⟩)
    · push Not at hex; exact mem_union_left _ (mem_filter.2 ⟨hXA, hJX, hex⟩)
  have hZH := zero_high_trace_count_le hnorm hQG hrQ hℬ_props hDrecon hD_quot.subset
    High hElowQ hJLow
  have hPH : PosHigh.card ≤ High.card * ℬ.card := by
    have hsub : PosHigh ⊆ High.biUnion (fun β => A.filter (fun X => J ⊆ X ∧ β ⊆ X)) := by
      intro X hX
      obtain ⟨hXA, hJX, β, hβHi, hβX⟩ := mem_filter.1 hX
      exact mem_biUnion.2 ⟨β, hβHi, mem_filter.2 ⟨hXA, hJX, hβX⟩⟩
    calc PosHigh.card
        ≤ ∑ β ∈ High, (A.filter (fun X => J ⊆ X ∧ β ⊆ X)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _β ∈ High, ℬ.card := by
          refine sum_le_sum fun β hβHi => ?_
          have hβℬ : β ∈ ℬ := (mem_filter.1 hβHi).1
          have hJneβ : J ≠ β := fun e => (mem_sdiff.1 hJLow).2 (e ▸ hβHi)
          -- Map `X ∈ A.filter (J ⊆ · ∧ β ⊆ ·)` injectively into `D.filter ({J, β} ⊆ ·)`.
          have hpair := hD_quot.pair_occurs_le hJℬ hβℬ hJneβ
          have hleD : (A.filter (fun X => J ⊆ X ∧ β ⊆ X)).card ≤ occurs D {J, β} := by
            let proj (X : Finset ℕ) : Finset (Finset ℕ) := ℬ.filter (· ⊆ X)
            have hmaps : Set.MapsTo proj (A.filter (fun X => J ⊆ X ∧ β ⊆ X) : Set _)
                (D.filter (({J, β} : Finset (Finset ℕ)) ⊆ ·) : Set _) := by
              intro X hX
              obtain ⟨hXA, hJX, hβX⟩ := mem_filter.1 (mem_coe.1 hX)
              obtain ⟨Y, hYD, hXeq⟩ := hDrecon X (hAeq ▸ hXA)
              have hprojEq : proj X = Y := by
                ext γ; simp only [proj, mem_filter]
                constructor
                · rintro ⟨hγℬ, hγX⟩
                  obtain ⟨w, hwγ⟩ := (hℬ_props γ hγℬ).1
                  have hwH : w ∉ H := (mem_sdiff.1 ((hℬ_props γ hγℬ).2.1 hwγ)).2
                  have hwX := hγX hwγ; rw [hXeq] at hwX
                  rcases mem_union.1 hwX with h | h
                  · exact False.elim (hwH h)
                  · rcases mem_biUnion.1 h with ⟨δ, hδY, hwδ⟩
                    have hEq : γ = δ := by
                      by_contra hne
                      exact disjoint_left.1 (hℬ_disj (mem_coe.2 hγℬ) (mem_coe.2 (hD_quot.subset Y hYD hδY)) hne) hwγ hwδ
                    exact hEq ▸ hδY
                · intro hγY
                  exact ⟨hD_quot.subset Y hYD hγY, by rw [hXeq]; exact (subset_biUnion_of_mem id hγY).trans subset_union_right⟩
              rw [mem_coe, mem_filter]
              refine ⟨hprojEq ▸ hYD, insert_subset_iff.2 ⟨mem_filter.2 ⟨hJℬ, hJX⟩,
                singleton_subset_iff.2 (mem_filter.2 ⟨hβℬ, hβX⟩)⟩⟩
            have hinj : Set.InjOn proj (A.filter (fun X => J ⊆ X ∧ β ⊆ X) : Set _) := by
              intro X₁ hX₁ X₂ hX₂ hEq
              obtain ⟨Y₁, hY₁D, hX₁eq⟩ := hDrecon X₁ (hAeq ▸ (mem_filter.1 (mem_coe.1 hX₁)).1)
              obtain ⟨Y₂, hY₂D, hX₂eq⟩ := hDrecon X₂ (hAeq ▸ (mem_filter.1 (mem_coe.1 hX₂)).1)
              have hp1 : proj X₁ = Y₁ := by
                ext γ; simp only [proj, mem_filter]
                constructor
                · rintro ⟨hγℬ, hγX⟩
                  obtain ⟨w, hwγ⟩ := (hℬ_props γ hγℬ).1
                  have hwH : w ∉ H := (mem_sdiff.1 ((hℬ_props γ hγℬ).2.1 hwγ)).2
                  have hwX := hγX hwγ; rw [hX₁eq] at hwX
                  rcases mem_union.1 hwX with h | h
                  · exact False.elim (hwH h)
                  · rcases mem_biUnion.1 h with ⟨δ, hδY, hwδ⟩
                    have : γ = δ := by
                      by_contra hne
                      exact disjoint_left.1 (hℬ_disj (mem_coe.2 hγℬ) (mem_coe.2 (hD_quot.subset Y₁ hY₁D hδY)) hne) hwγ hwδ
                    exact this ▸ hδY
                · intro hγY; exact ⟨hD_quot.subset Y₁ hY₁D hγY, by rw [hX₁eq]; exact (subset_biUnion_of_mem id hγY).trans subset_union_right⟩
              have hp2 : proj X₂ = Y₂ := by
                ext γ; simp only [proj, mem_filter]
                constructor
                · rintro ⟨hγℬ, hγX⟩
                  obtain ⟨w, hwγ⟩ := (hℬ_props γ hγℬ).1
                  have hwH : w ∉ H := (mem_sdiff.1 ((hℬ_props γ hγℬ).2.1 hwγ)).2
                  have hwX := hγX hwγ; rw [hX₂eq] at hwX
                  rcases mem_union.1 hwX with h | h
                  · exact False.elim (hwH h)
                  · rcases mem_biUnion.1 h with ⟨δ, hδY, hwδ⟩
                    have : γ = δ := by
                      by_contra hne
                      exact disjoint_left.1 (hℬ_disj (mem_coe.2 hγℬ) (mem_coe.2 (hD_quot.subset Y₂ hY₂D hδY)) hne) hwγ hwδ
                    exact this ▸ hδY
                · intro hγY; exact ⟨hD_quot.subset Y₂ hY₂D hγY, by rw [hX₂eq]; exact (subset_biUnion_of_mem id hγY).trans subset_union_right⟩
              rw [hX₁eq, hX₂eq, ← hp1, ← hp2, hEq]
            exact card_le_card_of_injOn proj hmaps hinj
          exact hleD.trans hpair
      _ = High.card * ℬ.card := by simp
  have htot_J : s ≤ Low.card + 1 + High.card * ℬ.card := by
    have h1 := (card_le_card hsplit).trans (card_union_le ZeroHigh PosHigh)
    change ZeroHigh.card ≤ Low.card + 1 at hZH
    omega
  have hLow_le : Low.card ≤ ℬ.card := card_le_card sdiff_subset
  have htot6 : s ≤ 6 * E.card + 1 := by
    have h1 : High.card * ℬ.card ≤ 5 * ℬ.card := Nat.mul_le_mul_right _ hHigh_le5
    omega
  dsimp only [s] at htot6
  omega

private theorem two_noncoplanar_oriented {G : Finset (Finset ℕ)} {U L₁ L₂ : Finset ℕ} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hr1 : ∀ A ∈ G, chainRank G A = 1 → A.card ≤ 1)
    (hn : 23000 ≤ U.card)
    (hL₁ : L₁ ∈ G) (hrL₁ : chainRank G L₁ = 2) (hsL₁ : ∀ x ∈ L₁, {x} ∈ G)
    (hkL1 : 291 * U.card < 10000 * L₁.card)
    (hL₂ : L₂ ∈ G) (hrL₂ : chainRank G L₂ = 2) (hsL₂ : ∀ x ∈ L₂, {x} ∈ G)
    (hkL2 : 291 * U.card < 10000 * L₂.card)
    (hmaxL : 44705 * U.card < 100000 * max L₁.card L₂.card)
    (hdisjL : Disjoint L₁ L₂)
    (hd_frac : 10000 * (U \ (L₁ ∪ L₂)).card < 1059 * U.card)
    (hu_lo : 8941 * U.card < 10000 * (L₁ ∪ L₂).card)
    (hJ_le : occurs G (L₁ ∪ L₂) ≤ (U \ (L₁ ∪ L₂)).card + 1)
    (hR_lt23 : (G.filter (fun X => ¬ L₁ ⊆ X ∧ ¬ L₂ ⊆ X)).card < 23 * U.card)
    (hncL : ∀ P ∈ G, chainRank G P = 3 → ¬ (L₁ ⊆ P ∧ L₂ ⊆ P))
    (hI2_half : L₂.card ≤ 2 * (L₂.filter (fun y =>
      ∃ X ∈ G.filter (fun X => L₁ ⊆ X ∧ ¬ L₂ ⊆ X), y ∈ X)).card) :
    False := by
  classical
  have hL₁U : L₁ ⊆ U := hnorm.subset L₁ hL₁
  have hL₂U : L₂ ⊆ U := hnorm.subset L₂ hL₂
  set R := G.filter (fun X => ¬ L₁ ⊆ X ∧ ¬ L₂ ⊆ X) with hR_def
  set d := (U \ (L₁ ∪ L₂)).card with hd_def
  let A1_only := G.filter (fun X => L₁ ⊆ X ∧ ¬ L₂ ⊆ X)
  let A2_only := G.filter (fun X => L₂ ⊆ X ∧ ¬ L₁ ⊆ X)
  let I2 := L₂.filter (fun y => ∃ X ∈ A1_only, y ∈ X)
  let I1 := L₁.filter (fun x => ∃ X ∈ A2_only, x ∈ X)
  have hsingle_u : ∀ z ∈ L₁ ∪ L₂, ({z} : Finset ℕ) ∈ G := fun z hz => by
    rcases mem_union.1 hz with h | h; exact hsL₁ z h; exact hsL₂ z h
  -- Injection `I1 ×ˢ I2 → R`: pick one witness `X_x ∈ A2_only` (`x ∈ X_x`) and `Y_y ∈ A1_only` (`y ∈ Y_y`).
  have hIprod : I1.card * I2.card ≤ R.card := by
    let wx (x : ℕ) : Finset ℕ := if hx : x ∈ I1 then (mem_filter.1 hx).2.choose else ∅
    let wy (y : ℕ) : Finset ℕ := if hy : y ∈ I2 then (mem_filter.1 hy).2.choose else ∅
    let f (p : ℕ × ℕ) : Finset ℕ := wx p.1 ∩ wy p.2
    let dom := I1 ×ˢ I2
    have hmaps : Set.MapsTo f (dom : Set (ℕ × ℕ)) (R : Set (Finset ℕ)) := by
      intro p hp
      obtain ⟨hxI1, hyI2⟩ := mem_product.1 (mem_coe.1 hp)
      have hwx := (mem_filter.1 hxI1).2.choose_spec
      have hwy := (mem_filter.1 hyI2).2.choose_spec
      have hXG : wx p.1 ∈ G := by simp only [wx, hxI1, ↓reduceDIte]; exact (mem_filter.1 hwx.1).1
      have hYG : wy p.2 ∈ G := by simp only [wy, hyI2, ↓reduceDIte]; exact (mem_filter.1 hwy.1).1
      have hnotL1 : ¬ L₁ ⊆ f p := fun hsub => by
        have h1 : L₁ ⊆ wx p.1 := hsub.trans inter_subset_left
        simp only [wx, hxI1, ↓reduceDIte] at h1
        exact (mem_filter.1 hwx.1).2.2 h1
      have hnotL2 : ¬ L₂ ⊆ f p := fun hsub => by
        have h2 : L₂ ⊆ wy p.2 := hsub.trans inter_subset_right
        simp only [wy, hyI2, ↓reduceDIte] at h2
        exact (mem_filter.1 hwy.1).2.2 h2
      exact mem_coe.2 (mem_filter.2 ⟨hnorm.closed hXG hYG, hnotL1, hnotL2⟩)
    have hinj : Set.InjOn f (dom : Set (ℕ × ℕ)) := by
      intro p hp q hq hEq
      obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_coe.1 hp)
      obtain ⟨hq1, hq2⟩ := mem_product.1 (mem_coe.1 hq)
      have htrace1 : ∀ x (hx : x ∈ I1) y (hy : y ∈ I2), f (x, y) ∩ L₁ = {x} := by
        intro x hx y hy
        have hwx := (mem_filter.1 hx).2.choose_spec
        have hwy := (mem_filter.1 hy).2.choose_spec
        have hXG : wx x ∈ G := by simp only [wx, hx, ↓reduceDIte]; exact (mem_filter.1 hwx.1).1
        have hnotL1 : ¬ L₁ ⊆ wx x := by simp only [wx, hx, ↓reduceDIte]; exact (mem_filter.1 hwx.1).2.2
        have hL1wy : L₁ ⊆ wy y := by simp only [wy, hy, ↓reduceDIte]; exact (mem_filter.1 hwy.1).2.1
        have hxwx : x ∈ wx x := by simp only [wx, hx, ↓reduceDIte]; exact hwx.2
        have hxL1 : x ∈ L₁ := (mem_filter.1 hx).1
        have hle1 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₁ hrL₁
          (hnorm.closed hL₁ hXG) hsL₁ hnotL1
        have hxin : x ∈ f (x, y) ∩ L₁ := mem_inter.2 ⟨mem_inter.2 ⟨hxwx, hL1wy hxL1⟩, hxL1⟩
        ext z; simp only [mem_singleton]
        refine ⟨fun hz => card_le_one.1 hle1 z (mem_inter.2 ⟨(mem_inter.1 hz).2, (mem_inter.1 (mem_inter.1 hz).1).1⟩)
          x (mem_inter.2 ⟨hxL1, hxwx⟩), fun e => e ▸ hxin⟩
      have htrace2 : ∀ x (hx : x ∈ I1) y (hy : y ∈ I2), f (x, y) ∩ L₂ = {y} := by
        intro x hx y hy
        have hwx := (mem_filter.1 hx).2.choose_spec
        have hwy := (mem_filter.1 hy).2.choose_spec
        have hYG : wy y ∈ G := by simp only [wy, hy, ↓reduceDIte]; exact (mem_filter.1 hwy.1).1
        have hnotL2 : ¬ L₂ ⊆ wy y := by simp only [wy, hy, ↓reduceDIte]; exact (mem_filter.1 hwy.1).2.2
        have hL2wx : L₂ ⊆ wx x := by simp only [wx, hx, ↓reduceDIte]; exact (mem_filter.1 hwx.1).2.1
        have hywy : y ∈ wy y := by simp only [wy, hy, ↓reduceDIte]; exact hwy.2
        have hyL2 : y ∈ L₂ := (mem_filter.1 hy).1
        have hle1 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂
          (hnorm.closed hL₂ hYG) hsL₂ hnotL2
        have hyin : y ∈ f (x, y) ∩ L₂ := mem_inter.2 ⟨mem_inter.2 ⟨hL2wx hyL2, hywy⟩, hyL2⟩
        ext z; simp only [mem_singleton]
        refine ⟨fun hz => card_le_one.1 hle1 z (mem_inter.2 ⟨(mem_inter.1 hz).2, (mem_inter.1 (mem_inter.1 hz).1).2⟩)
          y (mem_inter.2 ⟨hyL2, hywy⟩), fun e => e ▸ hyin⟩
      have e1 : ({p.1} : Finset ℕ) = {q.1} := by
        rw [← htrace1 p.1 hp1 p.2 hp2, ← htrace1 q.1 hq1 q.2 hq2, hEq]
      have e2 : ({p.2} : Finset ℕ) = {q.2} := by
        rw [← htrace2 p.1 hp1 p.2 hp2, ← htrace2 q.1 hq1 q.2 hq2, hEq]
      exact Prod.ext (singleton_injective e1) (singleton_injective e2)
    have hcard := card_le_card_of_injOn f hmaps hinj
    rwa [card_product] at hcard
  -- Reverse support fraction: `1000 * I1.card < 155 * L₁.card`, so `845 * L₁.card < 1000 * (L₁ \ I1).card`!
  have hL1I1 : 845 * L₁.card < 1000 * (L₁ \ I1).card := by
    have hI1_le : I1.card * L₂.card ≤ 2 * R.card := by
      calc I1.card * L₂.card ≤ I1.card * (2 * I2.card) := Nat.mul_le_mul_left _ hI2_half
        _ = 2 * (I1.card * I2.card) := by ring
        _ ≤ 2 * R.card := Nat.mul_le_mul_left 2 hIprod
    have hprodL : 291 * 44705 * (U.card * U.card) < 10000 * 100000 * (L₁.card * L₂.card) := by
      rcases le_total L₁.card L₂.card with hle | hle
      · rw [max_eq_right hle] at hmaxL
        have h1 : 291 * U.card * (44705 * U.card) < 10000 * L₁.card * (100000 * L₂.card) :=
          Nat.mul_lt_mul'' hkL1 hmaxL
        nlinarith only [h1]
      · rw [max_eq_left hle] at hmaxL
        have h1 : 44705 * U.card * (291 * U.card) < 100000 * L₁.card * (10000 * L₂.card) :=
          Nat.mul_lt_mul'' hmaxL hkL2
        nlinarith only [h1]
    have hI1_lt : 1000 * I1.card < 155 * L₁.card := by
      have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
      have h1 : (I1.card : ℝ) * (L₂.card : ℝ) < 46 * (U.card : ℝ) := by
        have : I1.card * L₂.card < 46 * U.card := by omega
        exact_mod_cast this
      have h2 : (291 / 10000 : ℝ) * (44705 / 100000 : ℝ) * (U.card : ℝ) ^ 2 < (L₁.card : ℝ) * (L₂.card : ℝ) := by
        have hcast : ((291 * 44705 * (U.card * U.card) : ℕ) : ℝ) <
            ((10000 * 100000 * (L₁.card * L₂.card) : ℕ) : ℝ) := by exact_mod_cast hprodL
        push_cast at hcast
        nlinarith only [hcast]
      have hL2pos : (0 : ℝ) < (L₂.card : ℝ) := by exact_mod_cast (by omega : 0 < L₂.card)
      have h3 : (1000 : ℝ) * (I1.card : ℝ) * (L₂.card : ℝ) < 155 * (L₁.card : ℝ) * (L₂.card : ℝ) := by
        nlinarith only [h1, h2, hn23]
      have h4 : (1000 : ℝ) * (I1.card : ℝ) < 155 * (L₁.card : ℝ) := lt_of_mul_lt_mul_right h3 (le_of_lt hL2pos)
      exact_mod_cast h4
    have hsub : (L₁ \ I1).card + I1.card = L₁.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  -- Every `y ∈ L₂` has `f(y) := (A1_only.filter (y ∈ ·)).card > 0.71 n`!
  have hfy_lo : ∀ y ∈ L₂, 71 * U.card < 100 * (A1_only.filter (y ∈ ·)).card := by
    intro y hyL2
    let S1 := L₁ \ I1
    have hsum_lo : S1.card * ((L₁ ∪ L₂).card - 1) ≤ ∑ x ∈ S1, occurs G {x, y} := by
      calc S1.card * ((L₁ ∪ L₂).card - 1) = ∑ _x ∈ S1, ((L₁ ∪ L₂).card - 1) := by simp
        _ ≤ ∑ x ∈ S1, occurs G {x, y} := by
            refine sum_le_sum fun x hxS1 => ?_
            have hxL1 : x ∈ L₁ := (mem_sdiff.1 hxS1).1
            have hcp := singletons_cross_pair_lower hnorm hsingle_u (hL₁U hxL1) (hL₂U hyL2)
            have hxy : x ≠ y := fun e => disjoint_left.1 hdisjL hxL1 (e ▸ hyL2)
            have hx_in : x ∈ L₁ ∪ L₂ := mem_union_left _ hxL1
            have hy_in : y ∈ (L₁ ∪ L₂).erase x := mem_erase.2 ⟨hxy.symm, mem_union_right _ hyL2⟩
            rw [card_erase_of_mem hy_in, card_erase_of_mem hx_in] at hcp
            omega
    have hsum_up : ∑ x ∈ S1, occurs G {x, y} ≤
        S1.card * (A1_only.filter (y ∈ ·)).card + S1.card * occurs G (L₁ ∪ L₂) + R.card := by
      have hrew : ∑ x ∈ S1, occurs G {x, y} = ∑ X ∈ G, if y ∈ X then (S1 ∩ X).card else 0 := by
        calc ∑ x ∈ S1, occurs G {x, y}
            = ∑ x ∈ S1, ∑ X ∈ G, (if x ∈ X ∧ y ∈ X then 1 else 0) := by
                refine sum_congr rfl fun x _ => ?_
                unfold occurs; rw [card_filter]
                refine sum_congr rfl fun X _ => by simp [insert_subset_iff]
          _ = ∑ X ∈ G, ∑ x ∈ S1, (if x ∈ X ∧ y ∈ X then 1 else 0) := sum_comm
          _ = ∑ X ∈ G, if y ∈ X then (S1 ∩ X).card else 0 := by
                refine sum_congr rfl fun X _ => ?_
                by_cases hyX : y ∈ X
                · simp [hyX]
                · simp [hyX]
      rw [hrew]
      have hpt : ∀ X ∈ G, (if y ∈ X then (S1 ∩ X).card else 0) ≤
          (if X ∈ A1_only ∧ y ∈ X then S1.card else 0) +
          (if L₁ ∪ L₂ ⊆ X then S1.card else 0) +
          (if ¬ L₁ ⊆ X ∧ ¬ L₂ ⊆ X then 1 else 0) := by
        intro X hXG
        by_cases hyX : y ∈ X
        · rw [ite_eq_left hyX]
          by_cases h1X : L₁ ⊆ X
          · by_cases h2X : L₂ ⊆ X
            · have hU12 : L₁ ∪ L₂ ⊆ X := union_subset h1X h2X
              rw [ite_eq_left hU12]
              have := card_le_card (inter_subset_left (s₁ := S1) (s₂ := X))
              omega
            · have hA1 : X ∈ A1_only := mem_filter.2 ⟨hXG, h1X, h2X⟩
              rw [ite_eq_left ⟨hA1, hyX⟩]
              have := card_le_card (inter_subset_left (s₁ := S1) (s₂ := X))
              omega
          · by_cases h2X : L₂ ⊆ X
            · have h0 : S1 ∩ X = ∅ := by
                ext x; simp only [S1, mem_inter, mem_sdiff, notMem_empty, iff_false]
                rintro ⟨⟨hxL1, hxnotI1⟩, hxX⟩
                exact hxnotI1 (mem_filter.2 ⟨hxL1, X, mem_filter.2 ⟨hXG, h2X, h1X⟩, hxX⟩)
              simp [h0]
            · have hnotA1 : X ∉ A1_only := fun hA => h1X (mem_filter.1 hA).2.1
              have hnotU : ¬ L₁ ∪ L₂ ⊆ X := fun hU => h1X (subset_union_left.trans hU)
              simp only [hnotA1, hnotU, h1X, h2X, false_and, not_false_eq_true, and_self, ↓reduceIte, zero_add]
              have ht1 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₁ hrL₁
                (hnorm.closed hL₁ hXG) hsL₁ h1X
              have hle : (S1 ∩ X).card ≤ (L₁ ∩ X).card := card_le_card (inter_subset_inter sdiff_subset Subset.rfl)
              omega
        · simp [hyX]
      calc ∑ X ∈ G, (if y ∈ X then (S1 ∩ X).card else 0)
          ≤ ∑ X ∈ G, ((if X ∈ A1_only ∧ y ∈ X then S1.card else 0) +
              (if L₁ ∪ L₂ ⊆ X then S1.card else 0) + (if ¬ L₁ ⊆ X ∧ ¬ L₂ ⊆ X then 1 else 0)) :=
            sum_le_sum hpt
        _ = (G.filter (fun X => X ∈ A1_only ∧ y ∈ X)).card * S1.card +
              occurs G (L₁ ∪ L₂) * S1.card + R.card := by
            simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul,
              mul_one, occurs, R]
        _ = S1.card * (A1_only.filter (y ∈ ·)).card + S1.card * occurs G (L₁ ∪ L₂) + R.card := by
            rw [Nat.mul_comm _ S1.card, Nat.mul_comm (occurs G _) S1.card]
            congr 1; congr 1
            exact congrArg (S1.card * ·) (congrArg card (by ext X; simp only [A1_only, mem_filter]; tauto))
    have hS1_lo : 2458 * U.card < 100000 * S1.card := by
      have h1 : 845 * (291 * U.card) < 845 * (10000 * L₁.card) := Nat.mul_lt_mul_of_pos_left hkL1 (by omega)
      nlinarith only [h1, hL1I1]
    have htot_ineq : S1.card * ((L₁ ∪ L₂).card - 1) ≤
        S1.card * (A1_only.filter (y ∈ ·)).card + S1.card * (d + 1) + 23 * U.card := by
      have h1 : S1.card * occurs G (L₁ ∪ L₂) ≤ S1.card * (d + 1) := Nat.mul_le_mul_left _ hJ_le
      omega
    have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
    have hS1r : (2458 / 100000 : ℝ) * (U.card : ℝ) < (S1.card : ℝ) := by
      have : 2458 * (U.card : ℝ) < 100000 * (S1.card : ℝ) := by exact_mod_cast hS1_lo
      linarith
    have hur : (8941 / 10000 : ℝ) * (U.card : ℝ) < ((L₁ ∪ L₂).card : ℝ) := by
      have : 8941 * (U.card : ℝ) < 10000 * ((L₁ ∪ L₂).card : ℝ) := by exact_mod_cast hu_lo
      linarith
    have hdr : (d : ℝ) < (1059 / 10000 : ℝ) * (U.card : ℝ) := by
      have : 10000 * (d : ℝ) < 1059 * (U.card : ℝ) := by exact_mod_cast hd_frac
      linarith
    have hmul_r : (S1.card : ℝ) * (((L₁ ∪ L₂).card : ℝ) - 1) ≤
        (S1.card : ℝ) * ((A1_only.filter (y ∈ ·)).card : ℝ) + (S1.card : ℝ) * ((d : ℝ) + 1) + 23 * (U.card : ℝ) := by
      have hcast : (((L₁ ∪ L₂).card - 1 : ℕ) : ℝ) = ((L₁ ∪ L₂).card : ℝ) - 1 := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ (L₁ ∪ L₂).card) :
          (((L₁ ∪ L₂).card - 1 : ℕ) : ℝ) = ((L₁ ∪ L₂).card : ℝ) - (1 : ℕ))
      have hr : (S1.card : ℝ) * (((L₁ ∪ L₂).card - 1 : ℕ) : ℝ) ≤
          (S1.card : ℝ) * ((A1_only.filter (y ∈ ·)).card : ℝ) + (S1.card : ℝ) * ((d : ℝ) + 1) + 23 * (U.card : ℝ) := by
        exact_mod_cast htot_ineq
      rwa [hcast] at hr
    have hf_r : (71 / 100 : ℝ) * (U.card : ℝ) < ((A1_only.filter (y ∈ ·)).card : ℝ) := by
      nlinarith only [hmul_r, hS1r, hur, hdr, hn23]
    have hf_r100 : 71 * (U.card : ℝ) < 100 * ((A1_only.filter (y ∈ ·)).card : ℝ) := by linarith
    exact_mod_cast hf_r100
  -- Distinct `y ∈ L₂` have disjoint `A1_only.filter (y ∈ ·)`, forcing `t > 230 * U.card`!
  have ht_230 : 230 * U.card < t := by
    have hdisj_y : (L₂ : Set ℕ).PairwiseDisjoint (fun y => A1_only.filter (y ∈ ·)) := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Function.onFun, disjoint_left]
      intro X hX1 hX2
      have hXA1 := (mem_filter.1 hX1).1
      have hXG := (mem_filter.1 hXA1).1
      have hnot2 := (mem_filter.1 hXA1).2.2
      have ht2 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂
        (hnorm.closed hL₂ hXG) hsL₂ hnot2
      exact hne (card_le_one.1 ht2 y₁ (mem_inter.2 ⟨mem_coe.1 hy₁, (mem_filter.1 hX1).2⟩)
        y₂ (mem_inter.2 ⟨mem_coe.1 hy₂, (mem_filter.1 hX2).2⟩))
    have hsubA : L₂.biUnion (fun y => A1_only.filter (y ∈ ·)) ⊆ G :=
      biUnion_subset.2 fun _ _ => (filter_subset _ _).trans (filter_subset _ _)
    have hsum_le : ∑ y ∈ L₂, (A1_only.filter (y ∈ ·)).card ≤ 2 * t := by
      rw [← card_biUnion hdisj_y, ← hGcard]; exact card_le_card hsubA
    have hsum_lo : L₂.card * (71 * U.card) ≤ 100 * ∑ y ∈ L₂, (A1_only.filter (y ∈ ·)).card := by
      rw [mul_sum]
      calc L₂.card * (71 * U.card) = ∑ _y ∈ L₂, (71 * U.card) := by simp
        _ ≤ ∑ y ∈ L₂, 100 * (A1_only.filter (y ∈ ·)).card := sum_le_sum fun y hy => le_of_lt (hfy_lo y hy)
    have hL2_ge : 669 ≤ L₂.card := by omega
    have hmul : 669 * (71 * U.card) ≤ L₂.card * (71 * U.card) := Nat.mul_le_mul_right _ hL2_ge
    omega
  -- Every `y ∈ L₂` yields a rank-3 plane `P_y = cl(insert y L₁)` in `A1_only`!
  let A1 := G.filter (L₁ ⊆ ·)
  let R1 := G.filter (fun X => ¬ L₁ ⊆ X)
  have hAR1 : A1.card + R1.card = 2 * t := by
    have hp := filter_partition G (L₁ ⊆ ·); rwa [hGcard] at hp
  have hPy_ex : ∀ y ∈ L₂, ∃ P ∈ G, chainRank G P = 3 ∧ L₁ ⊆ P ∧ y ∈ P ∧ ¬ L₂ ⊆ P := by
    intro y hyL2
    have hpos : 0 < (A1_only.filter (y ∈ ·)).card := by have := hfy_lo y hyL2; omega
    obtain ⟨X₀, hX₀⟩ := card_pos.1 hpos
    have hX₀A := (mem_filter.1 hX₀).1
    obtain ⟨P, hPG, hsubP, hleast⟩ := least_of_closed G hnorm.closed (insert y L₁)
      ⟨X₀, (mem_filter.1 hX₀A).1, insert_subset_iff.2 ⟨(mem_filter.1 hX₀).2, (mem_filter.1 hX₀A).2.1⟩⟩
    have hL1P : L₁ ⊆ P := (subset_insert y L₁).trans hsubP
    have hyP : y ∈ P := hsubP (mem_insert_self y L₁)
    have hyL1 : y ∉ L₁ := fun hy1 => disjoint_left.1 hdisjL hy1 hyL2
    have hssub : L₁ ⊂ P := Finset.ssubset_iff_subset_ne.2 ⟨hL1P, fun e => hyL1 (e ▸ hyP)⟩
    have hr3 : 3 ≤ chainRank G P := by have := hnorm.mono hL₁ hPG hssub; omega
    have hnotL2 : ¬ L₂ ⊆ P := fun hL2P => (mem_filter.1 hX₀A).2.2
      (hL2P.trans (hleast X₀ (mem_filter.1 hX₀A).1 (insert_subset_iff.2 ⟨(mem_filter.1 hX₀).2, (mem_filter.1 hX₀A).2.1⟩)))
    have hrle3 : chainRank G P ≤ 3 := by
      by_contra hr4
      push Not at hr4
      have hsubF : A1_only.filter (y ∈ ·) ⊆ A1_only.filter (P ⊆ ·) := fun X hX =>
        mem_filter.2 ⟨(mem_filter.1 hX).1, hleast X (mem_filter.1 (mem_filter.1 hX).1).1
          (insert_subset_iff.2 ⟨(mem_filter.1 hX).2, (mem_filter.1 (mem_filter.1 hX).1).2.1⟩)⟩
      have hcap := card_fiber_le_of_rank_four G (A1_only.filter (P ⊆ ·)) hnorm.closed
        (chainRank G) hnorm.mono hnorm.top hPG (by omega) (E := U \ (L₁ ∪ L₂))
        (fun X hX => by
          have hXA := (mem_filter.1 hX).1
          have hXG := (mem_filter.1 hXA).1
          have hPX := (mem_filter.1 hX).2
          refine ⟨hXG, hPX, fun z hz => ?_⟩
          obtain ⟨hzX, hzP⟩ := mem_sdiff.1 hz
          refine mem_sdiff.2 ⟨hnorm.subset X hXG hzX, fun hzU12 => ?_⟩
          rcases mem_union.1 hzU12 with hz1 | hz2
          · exact hzP (hL1P hz1)
          · have ht2 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂
              (hnorm.closed hL₂ hXG) hsL₂ (mem_filter.1 hXA).2.2
            have hzy := card_le_one.1 ht2 z (mem_inter.2 ⟨hz2, hzX⟩) y (mem_inter.2 ⟨hyL2, hPX hyP⟩)
            exact hzP (hzy ▸ hyP))
      have hle1 := (card_le_card hsubF).trans hcap
      have hf := hfy_lo y hyL2
      omega
    exact ⟨P, hPG, by omega, hL1P, hyP, hnotL2⟩
  -- All rank-3 planes `Planes` containing `L₁`: any two distinct meet in `L₁` and have `≤ U.card` joint containers!
  let Planes := G.filter (fun P => chainRank G P = 3 ∧ L₁ ⊆ P)
  have hPlanes_pair : ∀ P₁ ∈ Planes, ∀ P₂ ∈ Planes, P₁ ≠ P₂ → occurs G (P₁ ∪ P₂) ≤ U.card := by
    intro P₁ hP₁ P₂ hP₂ hne
    by_cases hex : ∃ X ∈ G, P₁ ∪ P₂ ⊆ X
    · obtain ⟨C, hCG, hsubC, hleast⟩ := least_of_closed G hnorm.closed (P₁ ∪ P₂) hex
      have hssub : P₁ ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left.trans hsubC, fun e => by
        have := hnorm.mono (mem_filter.1 hP₂).1 (mem_filter.1 hP₁).1
          (Finset.ssubset_iff_subset_ne.2 ⟨e ▸ (subset_union_right.trans hsubC), hne.symm⟩)
        have := (mem_filter.1 hP₁).2.1; have := (mem_filter.1 hP₂).2.1; omega⟩
      have hr4 : 4 ≤ chainRank G C := by
        have := hnorm.mono (mem_filter.1 hP₁).1 hCG hssub
        have := (mem_filter.1 hP₁).2.1; omega
      have hcap := card_fiber_le_of_rank_four G (G.filter (C ⊆ ·)) hnorm.closed
        (chainRank G) hnorm.mono hnorm.top hCG hr4 (E := U \ C)
        (fun X hX => ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2,
          sdiff_subset_sdiff (hnorm.subset X (mem_filter.1 hX).1) Subset.rfl⟩)
      have hCpos : 1 ≤ C.card := (by omega : 1 ≤ chainRank G C).trans chainRank_le_card
      have hCU : C.card ≤ U.card := card_le_card (hnorm.subset C hCG)
      have hUC : (U \ C).card = U.card - C.card := card_sdiff_of_subset (hnorm.subset C hCG)
      have hoccEq : occurs G (P₁ ∪ P₂) = occurs G C := by
        unfold occurs; congr 1; ext X; simp only [mem_filter]
        exact ⟨fun ⟨hX, h1⟩ => ⟨hX, hleast X hX h1⟩, fun ⟨hX, h1⟩ => ⟨hX, hsubC.trans h1⟩⟩
      change occurs G C ≤ (U \ C).card + 1 at hcap
      omega
    · push Not at hex
      have : occurs G (P₁ ∪ P₂) = 0 := by
        unfold occurs; rw [card_eq_zero, filter_eq_empty_iff]; exact fun X hX => hex X hX
      omega
  have hPlanes_bonf : ∀ (S : Finset (Finset ℕ)) (m : ℕ), S ⊆ Planes → (∀ P ∈ S, m ≤ occurs G P) →
      S.card * m ≤ A1.card + S.card.choose 2 * U.card := by
    intro S m hSP hm
    have hsum1 : S.card * m ≤ ∑ P ∈ S, occurs G P :=
      (by simp : S.card * m = ∑ _P ∈ S, m).trans_le (sum_le_sum hm)
    have hrew : ∑ P ∈ S, occurs G P = ∑ X ∈ A1, (S.filter (· ⊆ X)).card := by
      calc ∑ P ∈ S, occurs G P
          = ∑ P ∈ S, (A1.filter (P ⊆ ·)).card := by
              refine sum_congr rfl fun P hP => ?_
              unfold occurs; congr 1; ext X; simp only [A1, mem_filter]
              have hL1P := (mem_filter.1 (hSP hP)).2.2
              exact ⟨fun ⟨hX, hPX⟩ => ⟨⟨hX, hL1P.trans hPX⟩, hPX⟩, fun ⟨⟨hX, _⟩, hPX⟩ => ⟨hX, hPX⟩⟩
        _ = ∑ X ∈ A1, (S.filter (· ⊆ X)).card := by simp only [card_filter]; exact sum_comm
    have hpt : ∀ X ∈ A1, (S.filter (· ⊆ X)).card ≤ 1 + (S.filter (· ⊆ X)).card.choose 2 := by
      intro X _
      rcases hcard : (S.filter (· ⊆ X)).card with _ | _ | k
      · simp
      · simp
      · have h2 := two_mul_choose_two (k + 1 + 1)
        have hsub : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hsub] at h2
        have hmul : 2 * (k + 1) ≤ (k + 1 + 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
    have hpairs : ∑ X ∈ A1, (S.filter (· ⊆ X)).card.choose 2 ≤ S.card.choose 2 * U.card := by
      calc ∑ X ∈ A1, (S.filter (· ⊆ X)).card.choose 2
          = ∑ X ∈ A1, ((S.filter (· ⊆ X)).powersetCard 2).card :=
              sum_congr rfl fun X _ => (card_powersetCard 2 _).symm
        _ = ∑ X ∈ A1, (S.powersetCard 2 |>.filter (fun Q => ∀ P ∈ Q, P ⊆ X)).card := by
              refine sum_congr rfl fun X _ => congrArg card ?_
              ext Q; simp only [mem_powersetCard, mem_filter]
              constructor
              · rintro ⟨hQsub, hQ2⟩
                exact ⟨⟨fun P hP => (mem_filter.1 (hQsub hP)).1, hQ2⟩, fun P hP => (mem_filter.1 (hQsub hP)).2⟩
              · rintro ⟨⟨hQS, hQ2⟩, hall⟩
                exact ⟨fun P hP => mem_filter.2 ⟨hQS hP, hall P hP⟩, hQ2⟩
        _ = ∑ Q ∈ S.powersetCard 2, (A1.filter (fun X => ∀ P ∈ Q, P ⊆ X)).card := by
              simp only [card_filter]; exact sum_comm
        _ ≤ ∑ _Q ∈ S.powersetCard 2, U.card := by
              refine sum_le_sum fun Q hQ => ?_
              obtain ⟨hQS, hQ2⟩ := mem_powersetCard.1 hQ
              obtain ⟨P₁, P₂, hne, rfl⟩ := card_eq_two.1 hQ2
              have hle : (A1.filter (fun X => ∀ P ∈ ({P₁, P₂} : Finset (Finset ℕ)), P ⊆ X)).card ≤
                  occurs G (P₁ ∪ P₂) := by
                unfold occurs; refine card_le_card fun X hX => ?_
                obtain ⟨hXA, hall⟩ := mem_filter.1 hX
                exact mem_filter.2 ⟨(mem_filter.1 hXA).1,
                  union_subset (hall P₁ (mem_insert_self P₁ _)) (hall P₂ (by simp))⟩
              exact hle.trans (hPlanes_pair P₁ (hSP (hQS (mem_insert_self P₁ _)))
                P₂ (hSP (hQS (by simp))) hne)
        _ = S.card.choose 2 * U.card := by rw [sum_const, smul_eq_mul, card_powersetCard]
    calc S.card * m ≤ ∑ X ∈ A1, (S.filter (· ⊆ X)).card := hrew ▸ hsum1
      _ ≤ ∑ X ∈ A1, (1 + (S.filter (· ⊆ X)).card.choose 2) := sum_le_sum hpt
      _ = A1.card + ∑ X ∈ A1, (S.filter (· ⊆ X)).card.choose 2 := by rw [sum_add_distrib]; simp
      _ ≤ A1.card + S.card.choose 2 * U.card := Nat.add_le_add_left hpairs _
  have hP_ge : ∀ P ∈ Planes, A1.card - t ≤ occurs G P := by
    intro P hP
    have hPG := (mem_filter.1 hP).1
    have hrP := (mem_filter.1 hP).2.1
    have hL1P := (mem_filter.1 hP).2.2
    have hssub : L₁ ⊂ P := Finset.ssubset_iff_subset_ne.2 ⟨hL1P, fun e => by rw [← e, hrL₁] at hrP; omega⟩
    obtain ⟨z, hzP, hzL1⟩ := ssubset_iff_of_subset hL1P |>.1 hssub
    have htot := ht_freq z (hnorm.subset P hPG hzP)
    have hsub_z : A1.filter (z ∈ ·) ⊆ G.filter (P ⊆ ·) := fun X hX => by
      obtain ⟨hXA, hzX⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨(mem_filter.1 hXA).1,
        adjoining_private_point G hnorm.closed (chainRank G) hnorm.mono hL₁ hPG (mem_filter.1 hXA).1
          hL1P (mem_filter.1 hXA).2 hzP hzX hzL1 (by omega)⟩
    have hpart_z : (A1.filter (z ∈ ·)).card + (R1.filter (z ∈ ·)).card = pointOccurs G z := by
      have hdisj : Disjoint (A1.filter (z ∈ ·)) (R1.filter (z ∈ ·)) := by
        rw [disjoint_left]; intro X h1 h2
        exact (mem_filter.1 (mem_filter.1 h2).1).2 (mem_filter.1 (mem_filter.1 h1).1).2
      have hunion : A1.filter (z ∈ ·) ∪ R1.filter (z ∈ ·) = G.filter (z ∈ ·) := by
        ext X; simp only [A1, R1, mem_union, mem_filter]; tauto
      rw [← card_union_of_disjoint hdisj, hunion]; rfl
    have hR1z : (R1.filter (z ∈ ·)).card ≤ R1.card := card_filter_le _ _
    have hle1 : (A1.filter (z ∈ ·)).card ≤ occurs G P := card_le_card hsub_z
    omega
  have hPlanes16 : 16 ≤ Planes.card := by
    let mkP (y : ℕ) : Finset ℕ := if hy : y ∈ L₂ then (hPy_ex y hy).choose else ∅
    have hmaps : Set.MapsTo mkP (L₂ : Set ℕ) (Planes : Set (Finset ℕ)) := by
      intro y hy
      have hy' : y ∈ L₂ := mem_coe.1 hy
      simp only [mkP, hy', ↓reduceDIte]
      have hs := (hPy_ex y hy').choose_spec
      exact mem_coe.2 (mem_filter.2 ⟨hs.1, hs.2.1, hs.2.2.1⟩)
    have hinj : Set.InjOn mkP (L₂ : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      have h1 : y₁ ∈ L₂ := mem_coe.1 hy₁
      have h2 : y₂ ∈ L₂ := mem_coe.1 hy₂
      simp only [mkP, h1, h2, ↓reduceDIte] at hEq
      have s1 := (hPy_ex y₁ h1).choose_spec
      have s2 := (hPy_ex y₂ h2).choose_spec
      have ht2 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂
        (hnorm.closed hL₂ s1.1) hsL₂ s1.2.2.2.2
      exact card_le_one.1 ht2 y₁ (mem_inter.2 ⟨h1, s1.2.2.2.1⟩) y₂ (mem_inter.2 ⟨h2, hEq ▸ s2.2.2.2.1⟩)
    have hle := card_le_card_of_injOn mkP hmaps hinj
    omega
  have hA1_bonf : 15 * A1.card ≤ 16 * t + 120 * U.card := by
    obtain ⟨S16, hS16sub, hS16card⟩ := exists_subset_card_eq hPlanes16
    have hbf := hPlanes_bonf S16 (A1.card - t) hS16sub (fun P hP => hP_ge P (hS16sub hP))
    rw [hS16card] at hbf
    have hc16 : (16 : ℕ).choose 2 = 120 := by decide
    rw [hc16] at hbf
    by_cases hAle : t ≤ A1.card
    · omega
    · omega
  let High := Planes.filter (fun P => 2 * t ≤ 9 * occurs G P)
  have hHigh_le5 : High.card ≤ 5 := by
    by_contra hgt5
    obtain ⟨S6, hS6sub, hS6card⟩ := exists_subset_card_eq (by omega : 6 ≤ High.card)
    let m6 := (2 * t + 8) / 9
    have hbf6 := hPlanes_bonf S6 m6 (hS6sub.trans (filter_subset _ _))
      (fun P hP => by have := (mem_filter.1 (hS6sub hP)).2; omega)
    rw [hS6card] at hbf6
    have hc6 : (6 : ℕ).choose 2 = 15 := by decide
    rw [hc6] at hbf6
    dsimp only [m6] at hbf6
    omega
  let E_low := (U \ L₁) \ High.biUnion (fun P => P \ L₁)
  have hR1_up : 668 * R1.card ≤ 669 * t := by
    have hline := rank_two_occurs_lower_nat hnorm hL₁ hrL₁ hsL₁ ht_freq
    rw [hGcard] at hline
    have hA_le : A1.card ≤ 2 * t := hGcard ▸ card_filter_le _ _
    have hL1_ge : 669 ≤ L₁.card := by omega
    have h1 : (L₁.card - 1) * R1.card ≤ L₁.card * t := by
      change L₁.card * t ≤ L₁.card * A1.card + (2 * t - A1.card) at hline
      have hL1p : 1 ≤ L₁.card := by omega
      zify [hL1p, hA_le] at hline hAR1 ⊢
      nlinarith only [hline, hAR1]
    have h2 : L₁.card * t = (L₁.card - 1) * t + t := by
      have : L₁.card = (L₁.card - 1) + 1 := by omega
      nth_rw 1 [this]; ring
    have h4 : (L₁.card - 1) * (R1.card - t) ≤ t := by
      by_cases hle : R1.card ≤ t
      · simp [Nat.sub_eq_zero_of_le hle]
      · have : (L₁.card - 1) * (R1.card - t) + (L₁.card - 1) * t = (L₁.card - 1) * R1.card := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
    have h5 : 668 * (R1.card - t) ≤ t := (Nat.mul_le_mul_right _ (by omega : 668 ≤ L₁.card - 1)).trans h4
    omega
  have hElow_R1 : ∀ z ∈ E_low, 9 * (R1.filter (z ∉ ·)).card + 7 * t ≤ 9 * R1.card := by
    intro z hzLow
    have hzU : z ∈ U := (mem_sdiff.1 (mem_sdiff.1 hzLow).1).1
    have hzL1 : z ∉ L₁ := (mem_sdiff.1 (mem_sdiff.1 hzLow).1).2
    have hnotHi : z ∉ High.biUnion (fun P => P \ L₁) := (mem_sdiff.1 hzLow).2
    have hAz_lt : 9 * (A1.filter (z ∈ ·)).card < 2 * t := by
      by_cases hex : ∃ X ∈ G, insert z L₁ ⊆ X
      · obtain ⟨C, hCG, hsubC, hleast⟩ := least_of_closed G hnorm.closed (insert z L₁) hex
        have hL1C : L₁ ⊆ C := (subset_insert z L₁).trans hsubC
        have hzC : z ∈ C := hsubC (mem_insert_self z L₁)
        have hssub : L₁ ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨hL1C, fun e => hzL1 (e ▸ hzC)⟩
        have hr3 : 3 ≤ chainRank G C := by have := hnorm.mono hL₁ hCG hssub; omega
        have hsubF : A1.filter (z ∈ ·) ⊆ G.filter (C ⊆ ·) := fun X hX =>
          mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hX).1).1,
            hleast X (mem_filter.1 (mem_filter.1 hX).1).1
              (insert_subset_iff.2 ⟨(mem_filter.1 hX).2, (mem_filter.1 (mem_filter.1 hX).1).2⟩)⟩
        have hleC : (A1.filter (z ∈ ·)).card ≤ occurs G C := card_le_card hsubF
        by_cases hrEq3 : chainRank G C = 3
        · have hCP : C ∈ Planes := mem_filter.2 ⟨hCG, hrEq3, hL1C⟩
          have hCnotHi : C ∉ High := fun hCHi => hnotHi (mem_biUnion.2 ⟨C, hCHi, mem_sdiff.2 ⟨hzC, hzL1⟩⟩)
          have : 9 * occurs G C < 2 * t := by
            by_contra hge; exact hCnotHi (mem_filter.2 ⟨hCP, by omega⟩)
          omega
        · have hcap := card_fiber_le_of_rank_four G (G.filter (C ⊆ ·)) hnorm.closed
            (chainRank G) hnorm.mono hnorm.top hCG (by omega) (E := U \ C)
            (fun X hX => ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2,
              sdiff_subset_sdiff (hnorm.subset X (mem_filter.1 hX).1) Subset.rfl⟩)
          have hCpos : 1 ≤ C.card := card_pos.2 ⟨z, hzC⟩
          have hCU : C.card ≤ U.card := card_le_card (hnorm.subset C hCG)
          have hUC : (U \ C).card = U.card - C.card := card_sdiff_of_subset (hnorm.subset C hCG)
          change occurs G C ≤ (U \ C).card + 1 at hcap
          omega
      · push Not at hex
        have : (A1.filter (z ∈ ·)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro X hXA hzX
          exact hex X (mem_filter.1 hXA).1 (insert_subset_iff.2 ⟨hzX, (mem_filter.1 hXA).2⟩)
        omega
    have htot := ht_freq z hzU
    have hpart_z : (A1.filter (z ∈ ·)).card + (R1.filter (z ∈ ·)).card = pointOccurs G z := by
      have hdisj : Disjoint (A1.filter (z ∈ ·)) (R1.filter (z ∈ ·)) := by
        rw [disjoint_left]; intro X h1 h2
        exact (mem_filter.1 (mem_filter.1 h2).1).2 (mem_filter.1 (mem_filter.1 h1).1).2
      have hunion : A1.filter (z ∈ ·) ∪ R1.filter (z ∈ ·) = G.filter (z ∈ ·) := by
        ext X; simp only [A1, R1, mem_union, mem_filter]; tauto
      rw [← card_union_of_disjoint hdisj, hunion]; rfl
    have hR1_part := filter_partition R1 (z ∈ ·)
    omega
  have hocc_lowR1 : ∀ S ⊆ E_low, 1 ≤ S.card → S.card ≤ 4 → U.card < (R1.filter (S ⊆ ·)).card := by
    intro S hSE hS1 hS4
    have hmiss_sum : (R1.filter (fun X => ¬ S ⊆ X)).card ≤ ∑ z ∈ S, (R1.filter (z ∉ ·)).card := by
      have hsub : R1.filter (fun X => ¬ S ⊆ X) ⊆ S.biUnion (fun z => R1.filter (z ∉ ·)) := by
        intro X hX
        obtain ⟨hXR, hnot⟩ := mem_filter.1 hX
        obtain ⟨z, hzS, hzX⟩ := not_subset.1 hnot
        exact mem_biUnion.2 ⟨z, hzS, mem_filter.2 ⟨hXR, hzX⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have hR1_split := filter_partition R1 (S ⊆ ·)
    have hsum9 : 9 * ∑ z ∈ S, (R1.filter (z ∉ ·)).card + S.card * (7 * t) ≤ S.card * (9 * R1.card) := by
      rw [mul_sum]
      have h1 := sum_le_sum fun z hz => hElow_R1 z (hSE hz)
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at h1
      exact h1
    have h9Rge : 7 * t ≤ 9 * R1.card := by
      obtain ⟨z₀, hz₀S⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hElow_R1 z₀ (hSE hz₀S); omega
    have hmiss4 : 9 * (R1.filter (fun X => ¬ S ⊆ X)).card + 4 * (7 * t) ≤ 4 * (9 * R1.card) := by
      have h1 : S.card * (9 * R1.card - 7 * t) ≤ 4 * (9 * R1.card - 7 * t) := Nat.mul_le_mul_right _ hS4
      have h2 : 9 * (R1.filter (fun X => ¬ S ⊆ X)).card ≤ 9 * ∑ z ∈ S, (R1.filter (z ∉ ·)).card :=
        Nat.mul_le_mul_left 9 hmiss_sum
      zify [h9Rge] at hsum9 h1 h2 ⊢
      nlinarith only [hsum9, h1, h2]
    omega
  obtain ⟨Q, hQG, hElowQ, hrQ, SQ, hSQE, hSQ3, hQleast⟩ := greedy_closure_rank_le_three hnorm
    (fun S hS h1 h4 => (hocc_lowR1 S hS h1 h4).trans_le (card_le_card (filter_subset_filter _ (filter_subset _ _))))
  have hQ_notL1 : ¬ L₁ ⊆ Q := by
    rcases Nat.eq_zero_or_pos SQ.card with h0 | hpos
    · have hQ0 : Q = ∅ := subset_empty.1 (hQleast ∅ hnorm.zero (by simp [card_eq_zero.1 h0]))
      intro hsub; have := card_le_card hsub; rw [hQ0, card_empty] at this; omega
    · have hposR : 0 < (R1.filter (SQ ⊆ ·)).card := by have := hocc_lowR1 SQ hSQE hpos (by omega); omega
      obtain ⟨XR, hXR⟩ := card_pos.1 hposR
      have hQXR := hQleast XR (mem_filter.1 (mem_filter.1 hXR).1).1 (mem_filter.1 hXR).2
      exact fun hsub => (mem_filter.1 (mem_filter.1 hXR).1).2 (hsub.trans hQXR)
  have hQL1_le1 : (Q ∩ L₁).card ≤ 1 := by
    rw [inter_comm]
    exact rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₁ hrL₁ (hnorm.closed hL₁ hQG) hsL₁ hQ_notL1
  have hL2_hi_le5 : (L₂ ∩ High.biUnion (fun P => P \ L₁)).card ≤ 5 := by
    have hsub : L₂ ∩ High.biUnion (fun P => P \ L₁) ⊆ High.biUnion (fun P => L₂ ∩ P) := by
      intro z hz
      obtain ⟨hzL2, hzB⟩ := mem_inter.1 hz
      rcases mem_biUnion.1 hzB with ⟨P, hPHi, hzP⟩
      exact mem_biUnion.2 ⟨P, hPHi, mem_inter.2 ⟨hzL2, (mem_sdiff.1 hzP).1⟩⟩
    calc (L₂ ∩ High.biUnion (fun P => P \ L₁)).card
        ≤ ∑ P ∈ High, (L₂ ∩ P).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _P ∈ High, 1 := by
          refine sum_le_sum fun P hPHi => ?_
          have hPP := (mem_filter.1 hPHi).1
          have hnotL2 : ¬ L₂ ⊆ P := fun hL2P => hncL P (mem_filter.1 hPP).1 (mem_filter.1 hPP).2.1
            ⟨(mem_filter.1 hPP).2.2, hL2P⟩
          exact rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂
            (hnorm.closed hL₂ (mem_filter.1 hPP).1) hsL₂ hnotL2
      _ = High.card := by simp
      _ ≤ 5 := hHigh_le5
  have hL2_low_ge : 2 ≤ (L₂ ∩ E_low).card := by
    have hsub : L₂ \ (L₂ ∩ High.biUnion (fun P => P \ L₁)) ⊆ L₂ ∩ E_low := by
      intro z hz
      obtain ⟨hzL2, hnot⟩ := mem_sdiff.1 hz
      refine mem_inter.2 ⟨hzL2, mem_sdiff.2 ⟨mem_sdiff.2 ⟨hL₂U hzL2, fun hzL1 => disjoint_left.1 hdisjL hzL1 hzL2⟩, ?_⟩⟩
      exact fun hzB => hnot (mem_inter.2 ⟨hzL2, hzB⟩)
    have hs := card_sdiff_add_card_inter L₂ (L₂ ∩ High.biUnion (fun P => P \ L₁))
    have hi : L₂ ∩ (L₂ ∩ High.biUnion (fun P => P \ L₁)) = L₂ ∩ High.biUnion (fun P => P \ L₁) :=
      inter_eq_right.2 inter_subset_left
    rw [hi] at hs
    have hle := card_le_card hsub
    omega
  have hL2Q : L₂ ⊆ Q := by
    by_contra hnot
    have ht := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂ (hnorm.closed hL₂ hQG) hsL₂ hnot
    have hle : (L₂ ∩ E_low).card ≤ (L₂ ∩ Q).card := card_le_card (inter_subset_inter Subset.rfl hElowQ)
    omega
  obtain ⟨y₀, hy₀in⟩ := card_pos.1 (by omega : 0 < (L₂ ∩ E_low).card)
  have hy₀L2 : y₀ ∈ L₂ := (mem_inter.1 hy₀in).1
  have hy₀Elow : y₀ ∈ E_low := (mem_inter.1 hy₀in).2
  let ZH := A1_only.filter (fun X => y₀ ∈ X ∧ ∀ P ∈ High, ¬ P ⊆ X)
  let PH := A1_only.filter (fun X => y₀ ∈ X ∧ ∃ P ∈ High, P ⊆ X)
  have hcov_y0 : A1_only.filter (y₀ ∈ ·) ⊆ ZH ∪ PH := by
    intro X hX
    obtain ⟨hXA, hy₀X⟩ := mem_filter.1 hX
    by_cases hex : ∃ P ∈ High, P ⊆ X
    · exact mem_union_right _ (mem_filter.2 ⟨hXA, hy₀X, hex⟩)
    · push Not at hex; exact mem_union_left _ (mem_filter.2 ⟨hXA, hy₀X, hex⟩)
  have hPH_le : PH.card ≤ 5 * (d + 1) := by
    have hsub : PH ⊆ High.biUnion (fun P => A1_only.filter (fun X => y₀ ∈ X ∧ P ⊆ X)) := by
      intro X hX
      obtain ⟨hXA, hy₀X, P, hPHi, hPX⟩ := mem_filter.1 hX
      exact mem_biUnion.2 ⟨P, hPHi, mem_filter.2 ⟨hXA, hy₀X, hPX⟩⟩
    calc PH.card
        ≤ ∑ P ∈ High, (A1_only.filter (fun X => y₀ ∈ X ∧ P ⊆ X)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _P ∈ High, (d + 1) := by
          refine sum_le_sum fun P hPHi => ?_
          have hPP := (mem_filter.1 hPHi).1
          have hPG := (mem_filter.1 hPP).1
          have hrP := (mem_filter.1 hPP).2.1
          have hL1P := (mem_filter.1 hPP).2.2
          have hy₀P : y₀ ∉ P := fun hy₀P =>
            (mem_sdiff.1 hy₀Elow).2 (mem_biUnion.2 ⟨P, hPHi, mem_sdiff.2 ⟨hy₀P, fun h => disjoint_left.1 hdisjL h hy₀L2⟩⟩)
          by_cases hex : ∃ X ∈ A1_only, y₀ ∈ X ∧ P ⊆ X
          · obtain ⟨X₀, hX₀A, hy₀X₀, hPX₀⟩ := hex
            obtain ⟨C, hCG, hsubC, hleast⟩ := least_of_closed G hnorm.closed (insert y₀ P)
              ⟨X₀, (mem_filter.1 hX₀A).1, insert_subset_iff.2 ⟨hy₀X₀, hPX₀⟩⟩
            have hPC : P ⊆ C := (subset_insert y₀ P).trans hsubC
            have hy₀C : y₀ ∈ C := hsubC (mem_insert_self y₀ P)
            have hr4 : 4 ≤ chainRank G C := by
              have := hnorm.mono hPG hCG (Finset.ssubset_iff_subset_ne.2 ⟨hPC, fun e => hy₀P (e ▸ hy₀C)⟩)
              omega
            exact card_fiber_le_of_rank_four G (A1_only.filter (fun X => y₀ ∈ X ∧ P ⊆ X)) hnorm.closed
              (chainRank G) hnorm.mono hnorm.top hCG hr4 (E := U \ (L₁ ∪ L₂))
              (fun X hX => by
                obtain ⟨hXA, hy₀X, hPX⟩ := mem_filter.1 hX
                have hXG := (mem_filter.1 hXA).1
                have hCX := hleast X hXG (insert_subset_iff.2 ⟨hy₀X, hPX⟩)
                refine ⟨hXG, hCX, fun z hz => ?_⟩
                obtain ⟨hzX, hzC⟩ := mem_sdiff.1 hz
                refine mem_sdiff.2 ⟨hnorm.subset X hXG hzX, fun hzU12 => ?_⟩
                rcases mem_union.1 hzU12 with hz1 | hz2
                · exact hzC (hPC (hL1P hz1))
                · have ht2 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂
                    (hnorm.closed hL₂ hXG) hsL₂ (mem_filter.1 hXA).2.2
                  have hzy := card_le_one.1 ht2 z (mem_inter.2 ⟨hz2, hzX⟩) y₀ (mem_inter.2 ⟨hy₀L2, hy₀X⟩)
                  exact hzC (hzy ▸ hy₀C))
          · push Not at hex
            have : (A1_only.filter (fun X => y₀ ∈ X ∧ P ⊆ X)).card = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro X hXA ⟨hy₀X, hPX⟩; exact hex X hXA hy₀X hPX
            omega
      _ = High.card * (d + 1) := by simp
      _ ≤ 5 * (d + 1) := Nat.mul_le_mul_right _ hHigh_le5
  have hZH_le : ZH.card ≤ d + 2 := by
    have hrecon : ∀ X ∈ ZH, X = L₁ ∪ (X ∩ Q) := by
      intro X hX
      obtain ⟨hXA, _, hnoHi⟩ := mem_filter.1 hX
      have hXG := (mem_filter.1 hXA).1
      have hL1X := (mem_filter.1 hXA).2.1
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hzX
        by_cases hzL1 : z ∈ L₁
        · exact Or.inl hzL1
        · right
          refine ⟨hzX, hElowQ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hnorm.subset X hXG hzX, hzL1⟩, fun hzB => ?_⟩)⟩
          rcases mem_biUnion.1 hzB with ⟨P, hPHi, hzP⟩
          have hPP := (mem_filter.1 hPHi).1
          have hPX := adjoining_private_point G hnorm.closed (chainRank G) hnorm.mono hL₁ (mem_filter.1 hPP).1 hXG
            (mem_filter.1 hPP).2.2 hL1X (mem_sdiff.1 hzP).1 hzX hzL1 (by have := (mem_filter.1 hPP).2.1; omega)
          exact hnoHi P hPHi hPX
      · rintro (hz1 | ⟨hzX, _⟩)
        · exact hL1X hz1
        · exact hzX
    have hinjQ : Set.InjOn (fun X => X ∩ Q) (ZH : Set (Finset ℕ)) := by
      intro X₁ hX₁ X₂ hX₂ hEq; dsimp only at hEq
      rw [hrecon X₁ (mem_coe.1 hX₁), hrecon X₂ (mem_coe.1 hX₂), hEq]
    let Tr := ZH.image (fun X => X ∩ Q)
    have hTrcard : Tr.card = ZH.card := card_image_of_injOn hinjQ
    rw [← hTrcard]
    let Tr2 := Tr.erase {y₀}
    have hTr_le : Tr.card ≤ Tr2.card + 1 := by
      dsimp only [Tr2]
      by_cases hmem : ({y₀} : Finset ℕ) ∈ Tr
      · have := card_erase_add_one hmem; omega
      · rw [erase_eq_of_notMem hmem]; omega
    have hTr2_props : ∀ T ∈ Tr2, T ∈ G ∧ chainRank G T = 2 ∧ y₀ ∈ T ∧ T ⊆ Q ∧ T ∩ L₂ = {y₀} := by
      intro T hT2
      have hTne : T ≠ {y₀} := (mem_erase.1 hT2).1
      rcases mem_image.1 (mem_of_mem_erase hT2) with ⟨X, hXZ, rfl⟩
      obtain ⟨hXA, hy₀X, _⟩ := mem_filter.1 hXZ
      have hXG := (mem_filter.1 hXA).1
      have hTG : X ∩ Q ∈ G := hnorm.closed hXG hQG
      have hy₀T : y₀ ∈ X ∩ Q := mem_inter.2 ⟨hy₀X, hL2Q hy₀L2⟩
      have hnotQ : ¬ Q ⊆ X := fun hQX => (mem_filter.1 hXA).2.2 (hL2Q.trans hQX)
      have hssub : X ∩ Q ⊂ Q := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun e => hnotQ (e ▸ inter_subset_left)⟩
      have hrlt : chainRank G (X ∩ Q) ≤ 2 := by have := hnorm.mono hTG hQG hssub; omega
      have hrpos : 1 ≤ chainRank G (X ∩ Q) := by
        have := hnorm.mono hnorm.zero hTG (empty_ssubset.2 ⟨y₀, hy₀T⟩)
        rw [chainRank_empty] at this; omega
      have hr2' : chainRank G (X ∩ Q) = 2 := by
        by_contra hne2
        have hr1' : chainRank G (X ∩ Q) = 1 := by omega
        have hc1 := hr1 (X ∩ Q) hTG hr1'
        exact hTne ((eq_of_subset_of_card_le (singleton_subset_iff.2 hy₀T) (by simp [hc1])).symm)
      have hTL2 : (X ∩ Q) ∩ L₂ = {y₀} := by
        have ht2 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hL₂ hrL₂
          (hnorm.closed hL₂ hXG) hsL₂ (mem_filter.1 hXA).2.2
        ext z; simp only [mem_inter, mem_singleton]
        refine ⟨fun ⟨⟨hzX, _⟩, hzL2⟩ => card_le_one.1 ht2 z (mem_inter.2 ⟨hzL2, hzX⟩) y₀ (mem_inter.2 ⟨hy₀L2, hy₀X⟩),
          fun e => ⟨⟨e ▸ hy₀X, e ▸ hL2Q hy₀L2⟩, e ▸ hy₀L2⟩⟩
      exact ⟨hTG, hr2', hy₀T, inter_subset_right, hTL2⟩
    have hex_w : ∀ T ∈ Tr2, ∃ w ∈ Q \ L₂, w ∈ T ∧ w ≠ y₀ := by
      intro T hT2
      obtain ⟨hTG, hr2', hy₀T, hTQ, hTL2⟩ := hTr2_props T hT2
      have hc2 : 2 ≤ T.card := hr2' ▸ chainRank_le_card
      obtain ⟨w, hw⟩ := card_pos.1 (by rw [card_erase_of_mem hy₀T]; omega : 0 < (T.erase y₀).card)
      have hwne : w ≠ y₀ := (mem_erase.1 hw).1
      have hwT : w ∈ T := mem_of_mem_erase hw
      have hwL2 : w ∉ L₂ := fun hwL2 => hwne (mem_singleton.1 (hTL2 ▸ mem_inter.2 ⟨hwT, hwL2⟩))
      exact ⟨w, mem_sdiff.2 ⟨hTQ hwT, hwL2⟩, hwT, hwne⟩
    let pickW (T : Finset ℕ) : ℕ := if hT : T ∈ Tr2 then (hex_w T hT).choose else 0
    let QL2 := Q \ L₂
    have hmapsW : Set.MapsTo pickW (Tr2 : Set (Finset ℕ)) (QL2 : Set ℕ) := by
      intro T hT
      have hT' : T ∈ Tr2 := mem_coe.1 hT
      simp only [pickW, hT', ↓reduceDIte]
      exact mem_coe.2 (hex_w T hT').choose_spec.1
    have hinjW : Set.InjOn pickW (Tr2 : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have h1 : T₁ ∈ Tr2 := mem_coe.1 hT₁
      have h2 : T₂ ∈ Tr2 := mem_coe.1 hT₂
      by_contra hne
      simp only [pickW, h1, h2, ↓reduceDIte] at hEq
      have p1 := hTr2_props T₁ h1
      have p2 := hTr2_props T₂ h2
      have s1 := (hex_w T₁ h1).choose_spec
      have s2 := (hex_w T₂ h2).choose_spec
      have hIG : T₁ ∩ T₂ ∈ G := hnorm.closed p1.1 p2.1
      have h2pts : 2 ≤ (T₁ ∩ T₂).card := by
        have hsub : ({y₀, (hex_w T₁ h1).choose} : Finset ℕ) ⊆ T₁ ∩ T₂ :=
          insert_subset_iff.2 ⟨mem_inter.2 ⟨p1.2.2.1, p2.2.2.1⟩,
            singleton_subset_iff.2 (mem_inter.2 ⟨s1.2.1, hEq ▸ s2.2.1⟩)⟩
        have := card_le_card hsub
        rwa [card_pair s1.2.2.symm] at this
      have hssub : T₁ ∩ T₂ ⊂ T₁ := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun e => by
        have := hnorm.mono p1.1 p2.1 (Finset.ssubset_iff_subset_ne.2 ⟨e ▸ inter_subset_right, hne⟩)
        omega⟩
      have hrI : chainRank G (T₁ ∩ T₂) < 2 := by have := hnorm.mono hIG p1.1 hssub; omega
      rcases (show chainRank G (T₁ ∩ T₂) = 0 ∨ chainRank G (T₁ ∩ T₂) = 1 by omega) with h0 | h1'
      · have := hnorm.mono hnorm.zero hIG (empty_ssubset.2 (card_pos.1 (by omega)))
        rw [chainRank_empty] at this; omega
      · have := hr1 (T₁ ∩ T₂) hIG h1'; omega
    have hQL2_le : (Q \ L₂).card ≤ d + 1 := by
      have hsub : Q \ L₂ ⊆ (U \ (L₁ ∪ L₂)) ∪ (Q ∩ L₁) := by
        intro z hz
        obtain ⟨hzQ, hzL2⟩ := mem_sdiff.1 hz
        by_cases hzL1 : z ∈ L₁
        · exact mem_union_right _ (mem_inter.2 ⟨hzQ, hzL1⟩)
        · exact mem_union_left _ (mem_sdiff.2 ⟨hnorm.subset Q hQG hzQ, by rw [mem_union]; tauto⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    have hTr2_le := (card_le_card_of_injOn pickW hmapsW hinjW).trans hQL2_le
    omega
  have hfy0 := hfy_lo y₀ hy₀L2
  have hle_tot := (card_le_card hcov_y0).trans (card_union_le ZH PH)
  omega

private theorem two_noncoplanar_excluded_norm {G : Finset (Finset ℕ)} {U H₁ H₂ : Finset ℕ} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hr1 : ∀ A ∈ G, chainRank G A = 1 → A.card ≤ 1)
    (hn : 23000 ≤ U.card)
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2) (hk₁ : 71 ≤ H₁.card) (hs₁ : ∀ x ∈ H₁, {x} ∈ G)
    (hlt1 : 1000 * H₁.card < 865 * U.card)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (hk₂ : 71 ≤ H₂.card) (hs₂ : ∀ x ∈ H₂, {x} ∈ G)
    (hlt2 : 1000 * H₂.card < 865 * U.card)
    (hne12 : H₁ ≠ H₂)
    (hnoncop : ∀ P ∈ G, chainRank G P = 3 → ¬ (H₁ ⊆ P ∧ H₂ ⊆ P))
    (hd : (U \ (H₁ ∪ H₂)).card ≤ 2434) :
    False := by
  classical
  have hH₁U : H₁ ⊆ U := hnorm.subset H₁ hH₁
  have hH₂U : H₂ ⊆ U := hnorm.subset H₂ hH₂
  set d := (U \ (H₁ ∪ H₂)).card with hd_def
  have hu_eq : d + (H₁ ∪ H₂).card = U.card := card_sdiff_add_card_eq_card (union_subset hH₁U hH₂U)
  have hd_frac : 10000 * d < 1059 * U.card := by omega
  have hu_lo : 8941 * U.card < 10000 * (H₁ ∪ H₂).card := by omega
  have hinter1 : (H₁ ∩ H₂).card ≤ 1 := by
    have hnot : ¬ H₁ ⊆ H₂ := fun hs => by
      have := hnorm.mono hH₁ hH₂ (Finset.ssubset_iff_subset_ne.2 ⟨hs, hne12⟩); omega
    exact rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH₁ hr₁ (hnorm.closed hH₁ hH₂) hs₁ hnot
  have hcard_u := card_union_add_card_inter H₁ H₂
  have hk1_lo : 291 * U.card < 10000 * H₁.card := by omega
  have hk2_lo : 291 * U.card < 10000 * H₂.card := by omega
  have hmax_lo : 44705 * U.card < 100000 * max H₁.card H₂.card := by
    rcases le_total H₁.card H₂.card with hle | hle
    · rw [max_eq_right hle]; omega
    · rw [max_eq_left hle]; omega
  -- Uniform cap on the larger line gives `1000 * t < 615 * U.card^2`.
  have ht_quad : 1000 * t < 615 * (U.card * U.card) := by
    have from_line : ∀ {H : Finset ℕ}, H ∈ G → chainRank G H = 2 → (∀ x ∈ H, {x} ∈ G) →
        44705 * U.card < 100000 * H.card → 1000 * t < 615 * (U.card * U.card) := by
      intro H hHG hrH hsing hbig
      have hunif := one_line_uniform_cap hnorm hGcard ht_freq hr1 hHG hrH (by omega) hsing
      dsimp only at hunif
      have hHU := hnorm.subset H hHG
      have hdeq : (U \ H).card = U.card - H.card := card_sdiff_of_subset hHU
      have hd_up : 100000 * (U \ H).card < 55295 * U.card := by omega
      have hB2 : 2 * (1 + ((U \ H).card - 1) + ((U \ H).card - 1).choose 2) ≤ (U \ H).card * (U \ H).card + 2 := by
        have h2 := two_mul_choose_two ((U \ H).card - 1)
        rcases (show (U \ H).card = 0 ∨ (U \ H).card = 1 ∨ 2 ≤ (U \ H).card by omega) with h0 | h1 | h2e
        · simp [h0]
        · simp [h1]
        · have hs : (U \ H).card - 1 - 1 = (U \ H).card - 2 := by omega
          rw [hs] at h2
          have h1e : 1 ≤ (U \ H).card := by omega
          zify [h1e, h2e] at h2 ⊢
          nlinarith only [h2]
      have h200 : 200 * t ≤ 401 * ((U \ H).card * (U \ H).card + 2 + 2 * U.card) := by
        nlinarith only [hunif, hB2]
      have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
      have hdr : ((U \ H).card : ℝ) < (55295 / 100000 : ℝ) * (U.card : ℝ) := by
        have : 100000 * ((U \ H).card : ℝ) < 55295 * (U.card : ℝ) := by exact_mod_cast hd_up
        linarith
      have h1 : (200 : ℝ) * (t : ℝ) ≤ 401 * (((U \ H).card : ℝ) ^ 2 + 2 + 2 * (U.card : ℝ)) := by
        have hr : ((200 * t : ℕ) : ℝ) ≤ ((401 * ((U \ H).card * (U \ H).card + 2 + 2 * U.card) : ℕ) : ℝ) := by
          exact_mod_cast h200
        push_cast at hr
        nlinarith only [hr]
      have hnn : (0 : ℝ) ≤ ((U \ H).card : ℝ) := by positivity
      have hsq : ((U \ H).card : ℝ) ^ 2 < (55295 / 100000 : ℝ) ^ 2 * (U.card : ℝ) ^ 2 := by
        nlinarith only [hdr, hnn, hn23]
      have htr_up : (1000 : ℝ) * (t : ℝ) < 615 * ((U.card : ℝ) * (U.card : ℝ)) := by
        nlinarith only [h1, hsq, hn23]
      exact_mod_cast htr_up
    rcases le_total H₁.card H₂.card with hle | hle
    · rw [max_eq_right hle] at hmax_lo; exact from_line hH₂ hr₂ hs₂ hmax_lo
    · rw [max_eq_left hle] at hmax_lo; exact from_line hH₁ hr₁ hs₁ hmax_lo
  -- Joint class `J := occurs G (H₁ ∪ H₂) ≤ d + 1`.
  have hJ_le : occurs G (H₁ ∪ H₂) ≤ d + 1 := by
    by_cases hex : ∃ X ∈ G, H₁ ∪ H₂ ⊆ X
    · obtain ⟨C, hCG, hsubC, hleast⟩ := least_of_closed G hnorm.closed (H₁ ∪ H₂) hex
      have h1C : H₁ ⊆ C := subset_union_left.trans hsubC
      have h2C : H₂ ⊆ C := subset_union_right.trans hsubC
      have hssub : H₁ ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨h1C, fun hEq => by
        have := hnorm.mono hH₂ hH₁ (Finset.ssubset_iff_subset_ne.2 ⟨hEq ▸ h2C, hne12.symm⟩); omega⟩
      have hr3 : 3 ≤ chainRank G C := by have := hnorm.mono hH₁ hCG hssub; omega
      have hr4 : 4 ≤ chainRank G C := by
        by_contra hlt; exact hnoncop C hCG (by omega) ⟨h1C, h2C⟩
      have hcap := card_fiber_le_of_rank_four G (G.filter (C ⊆ ·)) hnorm.closed
        (chainRank G) hnorm.mono hnorm.top hCG hr4 (E := U \ (H₁ ∪ H₂))
        (fun X hX => ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2,
          sdiff_subset_sdiff (hnorm.subset X (mem_filter.1 hX).1) hsubC⟩)
      have hoccEq : occurs G (H₁ ∪ H₂) = occurs G C := by
        unfold occurs; congr 1; ext X; simp only [mem_filter]
        exact ⟨fun ⟨hX, h1⟩ => ⟨hX, hleast X hX h1⟩, fun ⟨hX, h1⟩ => ⟨hX, hsubC.trans h1⟩⟩
      exact hoccEq ▸ hcap
    · push Not at hex
      have : occurs G (H₁ ∪ H₂) = 0 := by
        unfold occurs; rw [card_eq_zero, filter_eq_empty_iff]; exact fun X hX => hex X hX
      omega
  -- Neither-line class `R := G.filter (fun X => ¬ H₁ ⊆ X ∧ ¬ H₂ ⊆ X)` satisfies `R.card < 23 * U.card`.
  set R := G.filter (fun X => ¬ H₁ ⊆ X ∧ ¬ H₂ ⊆ X) with hR_def
  have hR_lt23 : R.card < 23 * U.card := by
    have hIE : R.card + occurs G H₁ + occurs G H₂ = 2 * t + occurs G (H₁ ∪ H₂) := by
      have hpt : ∀ X ∈ G, (if ¬ H₁ ⊆ X ∧ ¬ H₂ ⊆ X then 1 else 0) +
          (if H₁ ⊆ X then 1 else 0) + (if H₂ ⊆ X then 1 else 0) =
          1 + (if H₁ ∪ H₂ ⊆ X then 1 else 0) := by
        intro X _; simp only [union_subset_iff]
        by_cases c1 : H₁ ⊆ X <;> by_cases c2 : H₂ ⊆ X <;> simp [c1, c2]
      have hsum := sum_congr (s₁ := G) (s₂ := G) rfl hpt
      simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one] at hsum
      change R.card + occurs G H₁ + occurs G H₂ = G.card + occurs G (H₁ ∪ H₂) at hsum
      rwa [hGcard] at hsum
    have hdef : ∀ {H : Finset ℕ}, H ∈ G → chainRank G H = 2 → 3 ≤ H.card → (∀ x ∈ H, {x} ∈ G) →
        (t : ℝ) - (occurs G H : ℝ) ≤ (t : ℝ) / ((H.card - 1 : ℕ) : ℝ) := by
      intro H hHG hrH hk hsing
      have hnat := rank_two_occurs_lower_nat hnorm hHG hrH hsing ht_freq
      rw [hGcard] at hnat
      have hoccle : occurs G H ≤ 2 * t := hGcard ▸ card_filter_le _ _
      have h1 : H.card * t + occurs G H ≤ H.card * occurs G H + 2 * t := by omega
      have h1r : (H.card : ℝ) * (t : ℝ) + (occurs G H : ℝ) ≤ (H.card : ℝ) * (occurs G H : ℝ) + 2 * (t : ℝ) := by
        exact_mod_cast h1
      have hden : (0 : ℝ) < ((H.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H.card - 1)
      have hcast : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - 1 := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ H.card) : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - (1 : ℕ))
      rw [le_div_iff₀ hden, hcast]; nlinarith only [h1r]
    have d1 := hdef hH₁ hr₁ (by omega) hs₁
    have d2 := hdef hH₂ hr₂ (by omega) hs₂
    have hrecip : 1 / ((H₁.card - 1 : ℕ) : ℝ) + 1 / ((H₂.card - 1 : ℕ) : ℝ) ≤
        1 / ((2905 / 100000 : ℝ) * (U.card : ℝ)) + 1 / ((447 / 1000 : ℝ) * (U.card : ℝ)) := by
      have hlo_each : ∀ {H : Finset ℕ}, 291 * U.card < 10000 * H.card →
          (2905 / 100000 : ℝ) * (U.card : ℝ) < ((H.card - 1 : ℕ) : ℝ) := by
        intro H hbig
        have hcast : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - 1 := by
          simpa using (Nat.cast_sub (by omega : 1 ≤ H.card) : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - (1 : ℕ))
        have h1 : 291 * (U.card : ℝ) < 10000 * (H.card : ℝ) := by exact_mod_cast hbig
        have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
        linarith
      have hhi_max : ∀ {H : Finset ℕ}, 44705 * U.card < 100000 * H.card →
          (447 / 1000 : ℝ) * (U.card : ℝ) < ((H.card - 1 : ℕ) : ℝ) := by
        intro H hbig
        have hcast : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - 1 := by
          simpa using (Nat.cast_sub (by omega : 1 ≤ H.card) : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - (1 : ℕ))
        have h1 : 44705 * (U.card : ℝ) < 100000 * (H.card : ℝ) := by exact_mod_cast hbig
        have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
        linarith
      have hn_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
      rcases le_total H₁.card H₂.card with hle | hle
      · rw [max_eq_right hle] at hmax_lo
        have i1 := one_div_le_one_div_of_le (by positivity) (le_of_lt (hlo_each hk1_lo))
        have i2 := one_div_le_one_div_of_le (by positivity) (le_of_lt (hhi_max hmax_lo))
        linarith
      · rw [max_eq_left hle] at hmax_lo
        have i1 := one_div_le_one_div_of_le (by positivity) (le_of_lt (hhi_max hmax_lo))
        have i2 := one_div_le_one_div_of_le (by positivity) (le_of_lt (hlo_each hk2_lo))
        linarith
    have hR_r : (R.card : ℝ) < 23 * (U.card : ℝ) := by
      have hIE_r : (R.card : ℝ) = (occurs G (H₁ ∪ H₂) : ℝ) +
          ((t : ℝ) - (occurs G H₁ : ℝ)) + ((t : ℝ) - (occurs G H₂ : ℝ)) := by
        have : (R.card : ℝ) + (occurs G H₁ : ℝ) + (occurs G H₂ : ℝ) =
            2 * (t : ℝ) + (occurs G (H₁ ∪ H₂) : ℝ) := by exact_mod_cast hIE
        linarith
      have hJr : (occurs G (H₁ ∪ H₂) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hJ_le
      have hdr : (d : ℝ) ≤ (1059 / 10000 : ℝ) * (U.card : ℝ) := by
        have : 10000 * (d : ℝ) < 1059 * (U.card : ℝ) := by exact_mod_cast hd_frac
        linarith
      have ht_r : (t : ℝ) < (615 / 1000 : ℝ) * (U.card : ℝ) ^ 2 := by
        have hcast : ((1000 * t : ℕ) : ℝ) < ((615 * (U.card * U.card) : ℕ) : ℝ) := by exact_mod_cast ht_quad
        push_cast at hcast; nlinarith only [hcast]
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
      have hn23 : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
      have hsum_d : (t : ℝ) / ((H₁.card - 1 : ℕ) : ℝ) + (t : ℝ) / ((H₂.card - 1 : ℕ) : ℝ) ≤
          (t : ℝ) * (1 / ((2905 / 100000 : ℝ) * (U.card : ℝ)) + 1 / ((447 / 1000 : ℝ) * (U.card : ℝ))) := by
        have hrew : (t : ℝ) / ((H₁.card - 1 : ℕ) : ℝ) + (t : ℝ) / ((H₂.card - 1 : ℕ) : ℝ) =
            (t : ℝ) * (1 / ((H₁.card - 1 : ℕ) : ℝ) + 1 / ((H₂.card - 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hrecip ht_nn
      have hcoef : (615 / 1000 : ℝ) * (U.card : ℝ) ^ 2 *
          (1 / ((2905 / 100000 : ℝ) * (U.card : ℝ)) + 1 / ((447 / 1000 : ℝ) * (U.card : ℝ))) =
          (615 / 1000 : ℝ) * (100000 / 2905 + 1000 / 447) * (U.card : ℝ) := by field_simp
      have hpos_r : (0 : ℝ) < 1 / ((2905 / 100000 : ℝ) * (U.card : ℝ)) + 1 / ((447 / 1000 : ℝ) * (U.card : ℝ)) := by
        positivity
      have hprod_lt : (t : ℝ) * (1 / ((2905 / 100000 : ℝ) * (U.card : ℝ)) + 1 / ((447 / 1000 : ℝ) * (U.card : ℝ))) <
          (615 / 1000 : ℝ) * (100000 / 2905 + 1000 / 447) * (U.card : ℝ) := by
        rw [← hcoef]
        exact mul_lt_mul_of_pos_right ht_r hpos_r
      linarith
    exact_mod_cast hR_r
  -- Exclusive sides `E₁ = H₁ \ H₂`, `E₂ = H₂ \ H₁`.
  let E₁ := H₁ \ H₂
  let E₂ := H₂ \ H₁
  have hsingle_u : ∀ z ∈ H₁ ∪ H₂, ({z} : Finset ℕ) ∈ G := fun z hz => by
    rcases mem_union.1 hz with h | h; exact hs₁ z h; exact hs₂ z h
  have hcross_lo : ∀ x ∈ E₁, ∀ y ∈ E₂, (H₁ ∪ H₂).card - 1 ≤ occurs G {x, y} := by
    intro x hx y hy
    have hcp := singletons_cross_pair_lower hnorm hsingle_u (hH₁U (mem_sdiff.1 hx).1) (hH₂U (mem_sdiff.1 hy).1)
    have hxy : x ≠ y := fun e => (mem_sdiff.1 hx).2 (e ▸ (mem_sdiff.1 hy).1)
    have hx_in : x ∈ H₁ ∪ H₂ := mem_union_left _ (mem_sdiff.1 hx).1
    have hy_in : y ∈ (H₁ ∪ H₂).erase x := mem_erase.2 ⟨hxy.symm, mem_union_right _ (mem_sdiff.1 hy).1⟩
    rw [card_erase_of_mem hy_in, card_erase_of_mem hx_in] at hcp
    omega
  have hR_pair_disj : ∀ (S₁ S₂ : Finset ℕ), S₁ ⊆ E₁ → S₂ ⊆ E₂ →
      ∑ p ∈ S₁ ×ˢ S₂, (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card ≤ R.card := by
    intro S₁ S₂ hS₁ hS₂
    have hrew : ∑ p ∈ S₁ ×ˢ S₂, (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card =
        ∑ X ∈ R, ((S₁ ×ˢ S₂).filter (fun p => p.1 ∈ X ∧ p.2 ∈ X)).card := by
      simp only [card_filter]; exact sum_comm
    rw [hrew]
    calc ∑ X ∈ R, ((S₁ ×ˢ S₂).filter (fun p => p.1 ∈ X ∧ p.2 ∈ X)).card
        ≤ ∑ _X ∈ R, 1 := by
          refine sum_le_sum fun X hXR => card_le_one.2 fun p hp q hq => ?_
          obtain ⟨hpP, hp1, hp2⟩ := mem_filter.1 hp
          obtain ⟨hqP, hq1, hq2⟩ := mem_filter.1 hq
          have hXG := (mem_filter.1 hXR).1
          have ht1 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH₁ hr₁
            (hnorm.closed hH₁ hXG) hs₁ (mem_filter.1 hXR).2.1
          have ht2 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH₂ hr₂
            (hnorm.closed hH₂ hXG) hs₂ (mem_filter.1 hXR).2.2
          have e1 : p.1 = q.1 := card_le_one.1 ht1 p.1
            (mem_inter.2 ⟨(mem_sdiff.1 (hS₁ (mem_product.1 hpP).1)).1, hp1⟩) q.1
            (mem_inter.2 ⟨(mem_sdiff.1 (hS₁ (mem_product.1 hqP).1)).1, hq1⟩)
          have e2 : p.2 = q.2 := card_le_one.1 ht2 p.2
            (mem_inter.2 ⟨(mem_sdiff.1 (hS₂ (mem_product.1 hpP).2)).1, hp2⟩) q.2
            (mem_inter.2 ⟨(mem_sdiff.1 (hS₂ (mem_product.1 hqP).2)).1, hq2⟩)
          exact Prod.ext e1 e2
      _ = R.card := by simp
  -- **Subcase A:** `H₁ ∩ H₂ ≠ ∅`!
  by_cases hdisj12 : Disjoint H₁ H₂
  swap
  · obtain ⟨w, hwI⟩ := nonempty_iff_ne_empty.2 (fun h => hdisj12 (disjoint_iff_inter_eq_empty.2 h))
    have hw1 : w ∈ H₁ := (mem_inter.1 hwI).1
    have hw2 : w ∈ H₂ := (mem_inter.1 hwI).2
    have hR_ge : ∀ p ∈ E₁ ×ˢ E₂, U.card / 2 ≤ (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card := by
      intro p hp
      obtain ⟨hxE₁, hyE₂⟩ := mem_product.1 hp
      have htot := hcross_lo p.1 hxE₁ p.2 hyE₂
      have hsub : G.filter ({p.1, p.2} ⊆ ·) ⊆ R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X) ∪ G.filter (H₁ ∪ H₂ ⊆ ·) := by
        intro X hX
        obtain ⟨hXG, h12X⟩ := mem_filter.1 hX
        have hp1X : p.1 ∈ X := h12X (mem_insert_self p.1 _)
        have hp2X : p.2 ∈ X := h12X (by simp)
        by_cases h1X : H₁ ⊆ X
        · have h2X : H₂ ⊆ X := by
            by_contra hnot2
            have ht2 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH₂ hr₂ (hnorm.closed hH₂ hXG) hs₂ hnot2
            have hEq := card_le_one.1 ht2 w (mem_inter.2 ⟨hw2, h1X hw1⟩) p.2 (mem_inter.2 ⟨(mem_sdiff.1 hyE₂).1, hp2X⟩)
            exact (mem_sdiff.1 hyE₂).2 (hEq ▸ hw1)
          exact mem_union_right _ (mem_filter.2 ⟨hXG, union_subset h1X h2X⟩)
        · by_cases h2X : H₂ ⊆ X
          · have h1X' : H₁ ⊆ X := by
              by_contra hnot1
              have ht1 := rank_two_proper_trace (chainRank G) hnorm.mono hnorm.zero hH₁ hr₁ (hnorm.closed hH₁ hXG) hs₁ hnot1
              have hEq := card_le_one.1 ht1 w (mem_inter.2 ⟨hw1, h2X hw2⟩) p.1 (mem_inter.2 ⟨(mem_sdiff.1 hxE₁).1, hp1X⟩)
              exact (mem_sdiff.1 hxE₁).2 (hEq ▸ hw2)
            exact mem_union_right _ (mem_filter.2 ⟨hXG, union_subset h1X' h2X⟩)
          · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨hXG, h1X, h2X⟩, hp1X, hp2X⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      change occurs G {p.1, p.2} ≤ (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card + occurs G (H₁ ∪ H₂) at hle
      omega
    have hsum_lo : E₁.card * E₂.card * (U.card / 2) ≤ R.card := by
      calc E₁.card * E₂.card * (U.card / 2)
          = ∑ _p ∈ E₁ ×ˢ E₂, (U.card / 2) := by rw [sum_const, smul_eq_mul, card_product]
        _ ≤ ∑ p ∈ E₁ ×ˢ E₂, (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card := sum_le_sum hR_ge
        _ ≤ R.card := hR_pair_disj E₁ E₂ Subset.rfl Subset.rfl
    have hE1_ge : 600 ≤ E₁.card := by
      have := card_sdiff_add_card_inter H₁ H₂; dsimp only [E₁]; omega
    have hE2_ge : 600 ≤ E₂.card := by
      have := card_sdiff_add_card_inter H₂ H₁; rw [inter_comm] at this; dsimp only [E₂]; omega
    have : 600 * 600 * (U.card / 2) ≤ E₁.card * E₂.card * (U.card / 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hE1_ge hE2_ge)
    omega
  -- **Subcase B:** `H₁` and `H₂` are disjoint!
  have hE1_eq : E₁ = H₁ := sdiff_eq_self_of_disjoint hdisj12
  have hE2_eq : E₂ = H₂ := sdiff_eq_self_of_disjoint hdisj12.symm
  let A1_only := G.filter (fun X => H₁ ⊆ X ∧ ¬ H₂ ⊆ X)
  let A2_only := G.filter (fun X => H₂ ⊆ X ∧ ¬ H₁ ⊆ X)
  let I2 := H₂.filter (fun y => ∃ X ∈ A1_only, y ∈ X)
  let I1 := H₁.filter (fun x => ∃ X ∈ A2_only, x ∈ X)
  have hunsup_prod : (H₁ \ I1).card * (H₂ \ I2).card * (U.card / 2) ≤ R.card := by
    have hR_ge : ∀ p ∈ (H₁ \ I1) ×ˢ (H₂ \ I2), U.card / 2 ≤ (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card := by
      intro p hp
      obtain ⟨hxU1, hyU2⟩ := mem_product.1 hp
      have hx1 : p.1 ∈ H₁ := (mem_sdiff.1 hxU1).1
      have hy2 : p.2 ∈ H₂ := (mem_sdiff.1 hyU2).1
      have htot := hcross_lo p.1 (hE1_eq ▸ hx1) p.2 (hE2_eq ▸ hy2)
      have hsub : G.filter ({p.1, p.2} ⊆ ·) ⊆ R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X) ∪ G.filter (H₁ ∪ H₂ ⊆ ·) := by
        intro X hX
        obtain ⟨hXG, h12X⟩ := mem_filter.1 hX
        have hp1X : p.1 ∈ X := h12X (mem_insert_self p.1 _)
        have hp2X : p.2 ∈ X := h12X (by simp)
        by_cases h1X : H₁ ⊆ X
        · by_cases h2X : H₂ ⊆ X
          · exact mem_union_right _ (mem_filter.2 ⟨hXG, union_subset h1X h2X⟩)
          · exact False.elim ((mem_sdiff.1 hyU2).2 (mem_filter.2 ⟨hy2, X, mem_filter.2 ⟨hXG, h1X, h2X⟩, hp2X⟩))
        · by_cases h2X : H₂ ⊆ X
          · exact False.elim ((mem_sdiff.1 hxU1).2 (mem_filter.2 ⟨hx1, X, mem_filter.2 ⟨hXG, h2X, h1X⟩, hp1X⟩))
          · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨hXG, h1X, h2X⟩, hp1X, hp2X⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      change occurs G {p.1, p.2} ≤ (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card + occurs G (H₁ ∪ H₂) at hle
      omega
    calc (H₁ \ I1).card * (H₂ \ I2).card * (U.card / 2)
        = ∑ _p ∈ (H₁ \ I1) ×ˢ (H₂ \ I2), (U.card / 2) := by rw [sum_const, smul_eq_mul, card_product]
      _ ≤ ∑ p ∈ (H₁ \ I1) ×ˢ (H₂ \ I2), (R.filter (fun X => p.1 ∈ X ∧ p.2 ∈ X)).card := sum_le_sum hR_ge
      _ ≤ R.card := hR_pair_disj (H₁ \ I1) (H₂ \ I2) (hE1_eq ▸ sdiff_subset) (hE2_eq ▸ sdiff_subset)
  have hprod45 : (H₁ \ I1).card * (H₂ \ I2).card ≤ 46 := by
    by_contra hgt46
    have : 47 * (U.card / 2) ≤ (H₁ \ I1).card * (H₂ \ I2).card * (U.card / 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hor : H₂.card ≤ 2 * I2.card ∨ H₁.card ≤ 2 * I1.card := by
    have h1 : (H₁ \ I1).card + I1.card = H₁.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have h2 : (H₂ \ I2).card + I2.card = H₂.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    by_contra hno
    push Not at hno
    have ha : 10 ≤ (H₁ \ I1).card := by omega
    have hb : 10 ≤ (H₂ \ I2).card := by omega
    have := Nat.mul_le_mul ha hb
    omega
  rcases hor with hI2 | hI1
  · exact two_noncoplanar_oriented hnorm hGcard ht_freq hr1 hn hH₁ hr₁ hs₁ hk1_lo hH₂ hr₂ hs₂ hk2_lo
      hmax_lo hdisj12 hd_frac hu_lo hJ_le hR_lt23 hnoncop hI2
  · have hR_comm : (G.filter (fun X => ¬ H₂ ⊆ X ∧ ¬ H₁ ⊆ X)).card < 23 * U.card := by
      have hEq : G.filter (fun X => ¬ H₂ ⊆ X ∧ ¬ H₁ ⊆ X) = R := by
        ext X; simp only [R, mem_filter]; tauto
      rw [hEq]; exact hR_lt23
    exact two_noncoplanar_oriented hnorm hGcard ht_freq hr1 hn hH₂ hr₂ hs₂ hk2_lo hH₁ hr₁ hs₁ hk1_lo
      (by rw [max_comm]; exact hmax_lo) hdisj12.symm
      (by rw [union_comm]; exact hd_frac) (by rw [union_comm]; exact hu_lo)
      (by rw [union_comm]; exact hJ_le) hR_comm
      (fun P hPG hrP ⟨a, b⟩ => hnoncop P hPG hrP ⟨b, a⟩) hI1

/-- **Two noncoplanar lines exclusion (`frankl-23000-high-mass.md` & `frankl-height-six-two-line-close.md`):**
At `n ≥ 23,000` and `t > 19 n`, no two distinct noncoplanar rank-2 lines `H₁, H₂ ∈ complementFamily F`
of size `≥ 71` can leave `|U \ (H₁ ∪ H₂)| ≤ 2434`. -/
theorem two_noncoplanar_excluded {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht19 : 19 * (FranklHeightSix.ground F).card < F.card / 2)
    {H₁ H₂ : Finset ℕ}
    (hH₁ : H₁ ∈ complementFamily F) (hr₁ : chainRank (complementFamily F) H₁ = 2) (hk₁ : 71 ≤ H₁.card)
    (hH₂ : H₂ ∈ complementFamily F) (hr₂ : chainRank (complementFamily F) H₂ = 2) (hk₂ : 71 ≤ H₂.card)
    (hne12 : H₁ ≠ H₂)
    (hnoncop : ∀ P ∈ complementFamily F, chainRank (complementFamily F) P = 3 → ¬ (H₁ ⊆ P ∧ H₂ ⊆ P))
    (hd : (FranklHeightSix.ground F \ (H₁ ∪ H₂)).card ≤ 2434) :
    False := by
  obtain ⟨hnorm, hGcard, _, _, ht_freq⟩ := isMinimum_complement_params hF
  have hr1 : ∀ A ∈ complementFamily F, chainRank (complementFamily F) A = 1 → A.card ≤ 1 :=
    fun _ hA hr => AmbientThirdIntersection.rank_one_card_le_one_of_separating hF.counterexample hF.separating hA hr
  have hs₁ := isMinimum_long_line_singletons hF hH₁ hr₁ (by omega)
  have hs₂ := isMinimum_long_line_singletons hF hH₂ hr₂ (by omega)
  have hlt1 : 1000 * H₁.card < 865 * (FranklHeightSix.ground F).card := by
    by_contra hge; exact one_line_cap_865 hF hn ht19 hH₁ hr₁ (by omega)
  have hlt2 : 1000 * H₂.card < 865 * (FranklHeightSix.ground F).card := by
    by_contra hge; exact one_line_cap_865 hF hn ht19 hH₂ hr₂ (by omega)
  exact two_noncoplanar_excluded_norm hnorm hGcard ht_freq hr1 hn
    hH₁ hr₁ hk₁ hs₁ hlt1 hH₂ hr₂ hk₂ hs₂ hlt2 hne12 hnoncop hd

end HighMassLowCover

end FranklHeightSixRestrictions
