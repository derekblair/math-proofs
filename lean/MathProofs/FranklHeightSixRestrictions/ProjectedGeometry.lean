import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathProofs.FranklHeightSixRestrictions.MinimumPointSystem

/-!
# Projected rank-3 block geometry for the `n < 23,000` cutoff

Formalizes the complete projected-block reduction (`frankl-23000-cutoff.md` &
`frankl-26000-cutoff.md` Section 3):

1. `projected_quotient_of_long_line`: point-closure transfer from an ambient rank-2 line `H` of
   size `> K n` (with `t ≤ T n`, `n ≥ N`) to a `RankThreeQuotient D ℬ s` satisfying `b ≤ (1 - K) n`,
   `s ≥ S n`, and the `j`-block overlap bound `h ≤ j T n / (j - 1) + j b / 2` for `2 ≤ j ≤ b`.
2. `line_card_le_cap` & `line_card_le_scaled`: absolute line length cap `ℓ ≤ cap` and
   `n`-monotone scaled line cap `ℓ ≤ (J / N) n`.
3. `star_collection_bonferroni`, `heavy_lines_card_lt`, `long_lines_card_lt`: Bonferroni star
   intersection bounds for heavy (`≥ 300`) and long (`≥ 40`) projected lines.
4. `quartic_cell_contradiction`: removes heavy stars, retains residual block frequency `≥ s - q`,
   handles impossible residual skips (`hp < S - q / N`), and compares quartic Jensen
   `N z^4 / hp^3` against noncollinear + short + medium/long quadruple packing `1 + small + long`.
5. `cubic_cell_contradiction`: mid-cubic range (`0.02 n ≤ b < 0.12 n`) comparing `N z^3 / H^2`
   against `max 1 (cap - 1)`.
6. `tiny_cubic_contradiction`: tiny-cubic range (`b < 0.02 n`) comparing `H^3` against
   `N S^3 (S - 1/50) (1 - 1/v) (1 - 2/v)`.
-/

namespace FranklHeightSixRestrictions

open Finset
open scoped BigOperators

namespace ProjectedGeometry

/-! ## 1. Point-closure transfer from a long ambient rank-2 line to `RankThreeQuotient` -/

/-- Point-closure transfer: an ambient rank-2 line `H ∈ complementFamily F` with `K * n < |H|`
(at `N ≤ n`, `t ≤ T * n`, `1 < K * N`, `S = 1 - (1 + T * (1 + 1 / (K * N - 1))) / (K * N)`,
`1 - K < S`) produces a nonempty `RankThreeQuotient D ℬ s` on exterior blocks with `b ≤ (1 - K) n`,
`s ≥ S n`, and the `j`-block overlap cap `|D| ≤ j T n / (j - 1) + j b / 2` for every `2 ≤ j ≤ b`. -/
theorem projected_quotient_of_long_line {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    {N : ℕ} (hN_pos : 0 < N) (hn : N ≤ (FranklHeightSix.ground F).card)
    {T K S : ℝ} (hT_pos : 0 < T) (hK_pos : 0 < K) (hKN_gt1 : 1 < K * (N : ℝ))
    (hS_def : S = 1 - (1 + T * (1 + 1 / (K * (N : ℝ) - 1))) / (K * (N : ℝ)))
    (hS_gt_B : 1 - K < S)
    (ht_up : ((F.card / 2 : ℕ) : ℝ) ≤ T * ((FranklHeightSix.ground F).card : ℝ))
    {H : Finset ℕ} (hH : H ∈ complementFamily F)
    (hrH : chainRank (complementFamily F) H = 2)
    (hH_gt : K * ((FranklHeightSix.ground F).card : ℝ) < (H.card : ℝ))
    (hH3 : 3 ≤ H.card) :
    ∃ (ℬ : Finset (Finset ℕ)) (D : Finset (Finset (Finset ℕ))) (s : ℕ),
      RankThreeQuotient D ℬ s ∧
      ℬ.Nonempty ∧
      (ℬ.card : ℝ) ≤ (1 - K) * ((FranklHeightSix.ground F).card : ℝ) ∧
      S * ((FranklHeightSix.ground F).card : ℝ) ≤ (s : ℝ) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ ℬ.card →
        (D.card : ℝ) ≤
          (j : ℝ) * T * ((FranklHeightSix.ground F).card : ℝ) / ((j : ℝ) - 1) +
          (j : ℝ) * (ℬ.card : ℝ) / 2) := by
  classical
  obtain ⟨hnorm, hGcard, _, _, ht_freq⟩ := isMinimum_complement_params hF
  have sys := isMinimum_pointSystem hF
  have hsing := isMinimum_long_line_singletons hF hH hrH hH3
  set G := complementFamily F
  set U := FranklHeightSix.ground F
  set t := F.card / 2
  have hHU : H ⊆ U := hnorm.subset H hH
  have hN_le_n : (N : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hn_pos_r : (0 : ℝ) < (U.card : ℝ) := by linarith
  have hH_gt_KN : K * (N : ℝ) < (H.card : ℝ) := by nlinarith only [hH_gt, hN_le_n, hK_pos]
  have hH_gt1 : (1 : ℝ) < (H.card : ℝ) := by linarith
  -- Bound `R := G.filter (¬ H ⊆ ·)` via `rank_two_occurs_lower_nat`.
  set R := G.filter (fun A => ¬ H ⊆ A)
  set A_star := G.filter (H ⊆ ·)
  have hAR : A_star.card + R.card = 2 * t := by
    have hp := filter_partition G (H ⊆ ·); rwa [hGcard] at hp
  have hR_real : (R.card : ℝ) ≤ (1 + 1 / (K * (N : ℝ) - 1)) * T * (U.card : ℝ) := by
    have hline := rank_two_occurs_lower_nat hnorm hH hrH hsing ht_freq
    rw [hGcard] at hline
    have hA_le : A_star.card ≤ 2 * t := hGcard ▸ card_filter_le _ _
    have hH1 : 1 ≤ H.card := by omega
    have hnat : (H.card - 1) * R.card ≤ H.card * t := by
      change H.card * t ≤ H.card * A_star.card + (2 * t - A_star.card) at hline
      zify [hH1, hA_le] at hline hAR ⊢
      nlinarith only [hline, hAR]
    have hcast : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - 1 := by
      simpa using (Nat.cast_sub hH1 : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - (1 : ℕ))
    have h1 : ((H.card : ℝ) - 1) * (R.card : ℝ) ≤ (H.card : ℝ) * (t : ℝ) := by
      have : (((H.card - 1) * R.card : ℕ) : ℝ) ≤ ((H.card * t : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this; rwa [hcast] at this
    have hdiv : (R.card : ℝ) ≤ (1 + 1 / ((H.card : ℝ) - 1)) * (t : ℝ) := by
      have hpos : (0 : ℝ) < (H.card : ℝ) - 1 := by linarith
      have hrew : ((H.card : ℝ) - 1) * (1 + 1 / ((H.card : ℝ) - 1)) = (H.card : ℝ) := by field_simp; ring
      nlinarith only [h1, hrew, hpos]
    have hinv : 1 / ((H.card : ℝ) - 1) ≤ 1 / (K * (N : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
    have hpos_fac : (0 : ℝ) ≤ 1 + 1 / (K * (N : ℝ) - 1) := by positivity
    nlinarith only [hdiv, hinv, ht_nn, ht_up, hpos_fac]
  -- Point-closure transfer gives `S * n ≤ occurs G (insert y H)` for every `y ∈ U \ H`.
  have hfreq_real : ∀ y ∈ U \ H, S * (U.card : ℝ) ≤ ((G.filter (fun X => X ∩ H = H ∧ y ∈ X)).card : ℝ) := by
    intro y hyE
    obtain ⟨hyU, hyH⟩ := mem_sdiff.1 hyE
    have hseed := rank_two_seed_lower sys hnorm.zero hH hHU
      (fun x hx => hnorm.half x hx) hsing (chainRank G) hnorm.mono hrH hnorm.closed hyU hyH
    have heq_f : G.filter (fun X => X ∩ H = H ∧ y ∈ X) = G.filter (insert y H ⊆ ·) := by
      ext X; simp only [mem_filter, inter_eq_right, insert_subset_iff]; tauto
    rw [heq_f]
    have hseed_r : (H.card : ℝ) * (U.card : ℝ) ≤
        (U.card : ℝ) + (H.card : ℝ) * (occurs G (insert y H) : ℝ) + (R.card : ℝ) := by
      exact_mod_cast hseed
    set Fnum : ℝ := 1 + T * (1 + 1 / (K * (N : ℝ) - 1))
    have hFnum_pos : 0 < Fnum := by
      have : 0 < 1 / (K * (N : ℝ) - 1) := by positivity
      nlinarith only [hT_pos, this]
    have hUR : (U.card : ℝ) + (R.card : ℝ) ≤ Fnum * (U.card : ℝ) := by
      dsimp only [Fnum]; linarith
    have hH_pos : (0 : ℝ) < (H.card : ℝ) := by linarith
    have hprod : Fnum * (U.card : ℝ) ≤ (H.card : ℝ) * (Fnum / (K * (N : ℝ)) * (U.card : ℝ)) := by
      have h1 : (K * (N : ℝ)) * (Fnum / (K * (N : ℝ))) = Fnum := mul_div_cancel₀ _ (by linarith)
      have hpos2 : (0 : ℝ) < Fnum / (K * (N : ℝ)) := by positivity
      have h2 : (K * (N : ℝ)) * (Fnum / (K * (N : ℝ))) < (H.card : ℝ) * (Fnum / (K * (N : ℝ))) :=
        mul_lt_mul_of_pos_right hH_gt_KN hpos2
      have h3 : Fnum * (U.card : ℝ) < (H.card : ℝ) * (Fnum / (K * (N : ℝ))) * (U.card : ℝ) := by
        nlinarith only [h1, h2, hn_pos_r]
      linarith
    have hgoal : (H.card : ℝ) * (S * (U.card : ℝ)) ≤ (H.card : ℝ) * (occurs G (insert y H) : ℝ) := by
      have hSrew : S * (U.card : ℝ) = (U.card : ℝ) - Fnum / (K * (N : ℝ)) * (U.card : ℝ) := by
        rw [hS_def]; dsimp only [Fnum]; ring
      rw [hSrew]; nlinarith only [hseed_r, hUR, hprod]
    exact le_of_mul_le_mul_left hgoal hH_pos
  -- Take `s` to be the exact minimum frequency over `y ∈ U \ H`.
  have hEne : (U \ H).Nonempty := by
    have hne : H ≠ U := fun e => hnorm.noTop (e ▸ hH)
    exact sdiff_nonempty.2 (fun hsub => hne (Subset.antisymm hHU hsub))
  let freqs := (U \ H).image (fun y => (G.filter (fun X => X ∩ H = H ∧ y ∈ X)).card)
  have hfreqs_ne : freqs.Nonempty := hEne.image _
  set s : ℕ := freqs.min' hfreqs_ne
  have hs_le : ∀ y ∈ U \ H, s ≤ (G.filter (fun X => X ∩ H = H ∧ y ∈ X)).card := fun y hy =>
    min'_le freqs _ (mem_image_of_mem _ hy)
  have hs_real : S * (U.card : ℝ) ≤ (s : ℝ) := by
    have hmem := min'_mem freqs hfreqs_ne
    rcases mem_image.1 hmem with ⟨y₀, hy₀, hEq⟩
    dsimp only [s]; rw [← hEq]; exact hfreq_real y₀ hy₀
  have hE_lt_B : ((U \ H).card : ℝ) < (1 - K) * (U.card : ℝ) := by
    have hcs : (U \ H).card + H.card = U.card := card_sdiff_add_card_eq_card hHU
    have hcsr : ((U \ H).card : ℝ) + (H.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcs
    linarith
  have hsE : (U \ H).card < s := by
    have : ((U \ H).card : ℝ) < (s : ℝ) := by nlinarith only [hE_lt_B, hS_gt_B, hs_real, hn_pos_r]
    exact_mod_cast this
  -- Apply `quotient_of_fixed_trace` with `P = H`.
  obtain ⟨ℬ, D, hℬ_props, _, hℬ_biU, hℬ_card, hD_quot, hDcard, hDfreq, _, _⟩ :=
    quotient_of_fixed_trace hnorm hH Subset.rfl hrH hsE hs_le
  have hAeq : G.filter (fun X => X ∩ H = H) = A_star := by
    ext X; simp only [A_star, mem_filter, inter_eq_right]
  rw [hAeq] at hDcard
  have hℬne : ℬ.Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty.1 h0, biUnion_empty] at hℬ_biU
    exact hEne.ne_empty hℬ_biU.symm
  have hb_le : (ℬ.card : ℝ) ≤ (1 - K) * (U.card : ℝ) := by
    have : (ℬ.card : ℝ) ≤ ((U \ H).card : ℝ) := by exact_mod_cast hℬ_card
    linarith
  -- Prove the `j`-block overlap bound via `hD_quot.bonferroni_blocks`.
  have hoverlap : ∀ j : ℕ, 2 ≤ j → j ≤ ℬ.card →
      (D.card : ℝ) ≤ (j : ℝ) * T * (U.card : ℝ) / ((j : ℝ) - 1) + (j : ℝ) * (ℬ.card : ℝ) / 2 := by
    intro j hj2 hjb
    obtain ⟨Sj, hSjℬ, hSjcard⟩ := exists_subset_card_eq hjb
    have hmj : ∀ β ∈ Sj, D.card - t ≤ pointOccurs D β := by
      intro β hβ
      have hβℬ := hSjℬ hβ
      obtain ⟨y, hyβ⟩ := (hℬ_props β hβℬ).1
      have hyE : y ∈ U \ H := (hℬ_props β hβℬ).2.1 hyβ
      rw [hDfreq β hβℬ y hyβ, hAeq]
      have htot := ht_freq y (mem_sdiff.1 hyE).1
      have hpart_y : (A_star.filter (y ∈ ·)).card + (R.filter (y ∈ ·)).card = pointOccurs G y := by
        have hdisj : Disjoint (A_star.filter (y ∈ ·)) (R.filter (y ∈ ·)) := by
          rw [disjoint_left]; intro X h1 h2
          exact (mem_filter.1 (mem_filter.1 h2).1).2 (mem_filter.1 (mem_filter.1 h1).1).2
        have hunion : A_star.filter (y ∈ ·) ∪ R.filter (y ∈ ·) = G.filter (y ∈ ·) := by
          ext X; simp only [A_star, R, mem_union, mem_filter]; tauto
        rw [← card_union_of_disjoint hdisj, hunion]; rfl
      have hRy : (R.filter (y ∈ ·)).card ≤ R.card := card_filter_le _ _
      omega
    have hbf := hD_quot.bonferroni_blocks hSjℬ hmj
    rw [hSjcard] at hbf
    have hj_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      linarith
    have hch2 : 2 * (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
      have hnat := two_mul_choose_two j
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ j) : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - (1 : ℕ))
      have hr : (2 * (j.choose 2 : ℕ) : ℝ) = ((j * (j - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr; rw [hcast] at hr; exact hr
    have hmain : ((j : ℝ) - 1) * (D.card : ℝ) ≤
        (j : ℝ) * (t : ℝ) + (j.choose 2 : ℝ) * (ℬ.card : ℝ) := by
      by_cases hDt : t ≤ D.card
      · have hcast : ((D.card - t : ℕ) : ℝ) = (D.card : ℝ) - (t : ℝ) := Nat.cast_sub hDt
        have hr : (j : ℝ) * ((D.card - t : ℕ) : ℝ) ≤ (D.card : ℝ) + (j.choose 2 : ℝ) * (ℬ.card : ℝ) := by
          exact_mod_cast hbf
        rw [hcast] at hr; linarith
      · have hlt : (D.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : D.card ≤ t)
        have hch_nn : (0 : ℝ) ≤ (j.choose 2 : ℝ) * (ℬ.card : ℝ) := by positivity
        nlinarith only [hlt, hch_nn, hj_pos]
    have hmain2 : ((j : ℝ) - 1) * (D.card : ℝ) ≤
        ((j : ℝ) - 1) * ((j : ℝ) * T * (U.card : ℝ) / ((j : ℝ) - 1) + (j : ℝ) * (ℬ.card : ℝ) / 2) := by
      have hrew : ((j : ℝ) - 1) * ((j : ℝ) * T * (U.card : ℝ) / ((j : ℝ) - 1) + (j : ℝ) * (ℬ.card : ℝ) / 2) =
          (j : ℝ) * T * (U.card : ℝ) + (j : ℝ) * ((j : ℝ) - 1) / 2 * (ℬ.card : ℝ) := by
        field_simp
      rw [hrew]
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by positivity
      have hjt : (j : ℝ) * (t : ℝ) ≤ (j : ℝ) * T * (U.card : ℝ) := by nlinarith only [ht_up, hj_nn]
      have hcb : (j.choose 2 : ℝ) * (ℬ.card : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 * (ℬ.card : ℝ) := by
        nlinarith only [hch2]
      linarith
    exact le_of_mul_le_mul_left hmain2 hj_pos
  exact ⟨ℬ, D, s, hD_quot, hℬne, hb_le, hs_real, hoverlap⟩

/-! ## 2. Line-length caps and star Bonferroni bounds on `RankThreeQuotient` -/

section QuotientAnalysis

variable {β : Type*} [DecidableEq β]
variable {D : Finset (Finset β)} {ℬ : Finset β} {s : ℕ}

/-- Absolute line-length cap in a cell `[l, u]`: if `l * n ≤ b ≤ u * n`, `S * n ≤ s`,
`h ≤ H_val * n`, `u < S`, and `H_val - l < (cap + 1) * (S - u)`, then every rank-2 line `L ∈ D`
has `L.card ≤ cap`. -/
theorem line_card_le_cap (q : RankThreeQuotient D ℬ s) {n : ℕ} (hn_pos : 0 < n)
    {l u S H_val : ℝ} (hlu : u < S)
    (hb_lo : l * (n : ℝ) ≤ (ℬ.card : ℝ)) (hb_up : (ℬ.card : ℝ) ≤ u * (n : ℝ))
    (hs_lo : S * (n : ℝ) ≤ (s : ℝ)) (hh_up : (D.card : ℝ) ≤ H_val * (n : ℝ))
    {cap : ℕ} (hcap : H_val - l < ((cap : ℝ) + 1) * (S - u))
    {L : Finset β} (hL : L ∈ D) (hrL : chainRank D L = 2) :
    L.card ≤ cap := by
  have hquad := q.line_length_quad_bound hL hrL
  have hnat : L.card * s + ℬ.card ≤ L.card * ℬ.card + D.card := by omega
  have hr : (L.card : ℝ) * ((s : ℝ) - (ℬ.card : ℝ)) ≤ (D.card : ℝ) - (ℬ.card : ℝ) := by
    have : (L.card : ℝ) * (s : ℝ) + (ℬ.card : ℝ) ≤ (L.card : ℝ) * (ℬ.card : ℝ) + (D.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := by positivity
  have h1 : (L.card : ℝ) * ((S - u) * (n : ℝ)) ≤ (H_val - l) * (n : ℝ) := by
    nlinarith only [hr, hb_lo, hb_up, hs_lo, hh_up, hL_nn]
  have h2 : (L.card : ℝ) * (S - u) ≤ H_val - l := by
    have : ((L.card : ℝ) * (S - u)) * (n : ℝ) ≤ (H_val - l) * (n : ℝ) := by linarith
    exact le_of_mul_le_mul_right this hn_r
  have hlt : (L.card : ℝ) < (cap : ℝ) + 1 := by nlinarith only [h2, hcap, hlu]
  have hnat_lt : L.card < cap + 1 := by exact_mod_cast hlt
  omega

/-- Scaled `n`-monotone line-length cap: if `N ≤ n`, `1 ≤ J`, and
`H_val - l ≤ J * (S - u) + (J - 1)^2 / N`, then every rank-2 line `L ∈ D` satisfies
`(L.card : ℝ) ≤ (J : ℝ) / (N : ℝ) * (n : ℝ)`. -/
theorem line_card_le_scaled (q : RankThreeQuotient D ℬ s) {N n : ℕ}
    (hN_pos : 0 < N) (hNn : N ≤ n)
    {l u S H_val : ℝ} (hlu : u < S)
    (hb_lo : l * (n : ℝ) ≤ (ℬ.card : ℝ)) (hb_up : (ℬ.card : ℝ) ≤ u * (n : ℝ))
    (hs_lo : S * (n : ℝ) ≤ (s : ℝ)) (hh_up : (D.card : ℝ) ≤ H_val * (n : ℝ))
    {J : ℕ} (hJ1 : 1 ≤ J)
    (hJ : H_val - l ≤ (J : ℝ) * (S - u) + ((J : ℝ) - 1) ^ 2 / (N : ℝ))
    {L : Finset β} (hL : L ∈ D) (hrL : chainRank D L = 2) :
    (L.card : ℝ) ≤ (J : ℝ) / (N : ℝ) * (n : ℝ) := by
  by_contra hgt
  push Not at hgt
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn_r : (0 : ℝ) < (n : ℝ) := by linarith
  have hJ_r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hL2 : 2 ≤ L.card := hrL ▸ chainRank_le_card
  have hquad := q.line_length_quad_bound hL hrL
  have hcast1 : ((L.card - 1 : ℕ) : ℝ) = (L.card : ℝ) - 1 := by
    simpa using (Nat.cast_sub (by omega : 1 ≤ L.card) : ((L.card - 1 : ℕ) : ℝ) = (L.card : ℝ) - (1 : ℕ))
  have hquad_r : (L.card : ℝ) * ((s : ℝ) - (ℬ.card : ℝ)) + ((L.card : ℝ) - 1) ^ 2 ≤
      (D.card : ℝ) - (ℬ.card : ℝ) := by
    have : (L.card : ℝ) * (s : ℝ) + ((L.card - 1 : ℕ) : ℝ) ^ 2 + (ℬ.card : ℝ) ≤
        (L.card : ℝ) * (ℬ.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hquad
    rw [hcast1] at this; linarith
  set δ : ℝ := S - u
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set Lr : ℝ := (L.card : ℝ) / (n : ℝ)
  set L0 : ℝ := (J : ℝ) / (N : ℝ)
  have hLgt : L0 < Lr := by
    dsimp only [Lr, L0]; rw [lt_div_iff₀ hn_r]; exact hgt
  have hL0_ge : 1 / (N : ℝ) ≤ L0 := by
    dsimp only [L0]; exact div_le_div_of_nonneg_right hJ_r (le_of_lt hN_r)
  have hLr_n : Lr * (n : ℝ) = (L.card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_r)
  have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := by positivity
  -- Substitute `s - b ≥ δ * n` and `h - b ≤ (H_val - l) * n` into `hquad_r`.
  have hfn_le : (n : ℝ) * Lr * δ + (n : ℝ) * Lr ^ 2 - 2 * Lr + 1 / (n : ℝ) ≤ H_val - l := by
    have h1 : (L.card : ℝ) * (δ * (n : ℝ)) + ((L.card : ℝ) - 1) ^ 2 ≤ (H_val - l) * (n : ℝ) := by
      have hsb : δ * (n : ℝ) ≤ (s : ℝ) - (ℬ.card : ℝ) := by dsimp only [δ]; linarith
      nlinarith only [hquad_r, hsb, hb_lo, hh_up, hL_nn]
    have hrew : ((n : ℝ) * Lr * δ + (n : ℝ) * Lr ^ 2 - 2 * Lr + 1 / (n : ℝ)) * (n : ℝ) =
        (L.card : ℝ) * (δ * (n : ℝ)) + ((L.card : ℝ) - 1) ^ 2 := by
      rw [← hLr_n]; field_simp; ring
    have h2 : ((n : ℝ) * Lr * δ + (n : ℝ) * Lr ^ 2 - 2 * Lr + 1 / (n : ℝ)) * (n : ℝ) ≤
        (H_val - l) * (n : ℝ) := by linarith
    exact le_of_mul_le_mul_right h2 hn_r
  -- Strict step in `L`: `f(n, Lr) > f(n, L0)`.
  have hstep1 : (n : ℝ) * L0 * δ + (n : ℝ) * L0 ^ 2 - 2 * L0 + 1 / (n : ℝ) <
      (n : ℝ) * Lr * δ + (n : ℝ) * Lr ^ 2 - 2 * Lr + 1 / (n : ℝ) := by
    have hdiff : ((n : ℝ) * Lr * δ + (n : ℝ) * Lr ^ 2 - 2 * Lr + 1 / (n : ℝ)) -
        ((n : ℝ) * L0 * δ + (n : ℝ) * L0 ^ 2 - 2 * L0 + 1 / (n : ℝ)) =
        (Lr - L0) * ((n : ℝ) * δ + (n : ℝ) * (Lr + L0) - 2) := by ring
    have hnL0 : (1 : ℝ) ≤ (n : ℝ) * L0 := by
      have h1 : (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp
      have h2 : (N : ℝ) * (1 / (N : ℝ)) ≤ (n : ℝ) * L0 :=
        mul_le_mul hNn_r hL0_ge (by positivity) (by positivity)
      linarith
    have hnLr : (1 : ℝ) < (n : ℝ) * Lr := by nlinarith only [hLgt, hnL0, hn_r]
    have hfac : 0 < (n : ℝ) * δ + (n : ℝ) * (Lr + L0) - 2 := by nlinarith only [hnL0, hnLr, hδ_pos, hn_r]
    nlinarith only [hdiff, hLgt, hfac]
  -- Monotone step in `n`: `f(N, L0) ≤ f(n, L0)`.
  have hstep2 : (N : ℝ) * L0 * δ + (N : ℝ) * L0 ^ 2 - 2 * L0 + 1 / (N : ℝ) ≤
      (n : ℝ) * L0 * δ + (n : ℝ) * L0 ^ 2 - 2 * L0 + 1 / (n : ℝ) := by
    have hdiff : ((n : ℝ) * L0 * δ + (n : ℝ) * L0 ^ 2 - 2 * L0 + 1 / (n : ℝ)) -
        ((N : ℝ) * L0 * δ + (N : ℝ) * L0 ^ 2 - 2 * L0 + 1 / (N : ℝ)) =
        ((n : ℝ) - (N : ℝ)) * (L0 * δ + L0 ^ 2 - 1 / ((n : ℝ) * (N : ℝ))) := by
      field_simp; ring
    have hinv_le : 1 / ((n : ℝ) * (N : ℝ)) ≤ 1 / ((N : ℝ) * (N : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hNn_r, hN_r])
    have hL0_sq : 1 / ((N : ℝ) * (N : ℝ)) ≤ L0 ^ 2 := by
      have h1 : (1 / (N : ℝ)) ^ 2 ≤ L0 ^ 2 := pow_le_pow_left₀ (by positivity) hL0_ge 2
      have h2 : (1 / (N : ℝ)) ^ 2 = 1 / ((N : ℝ) * (N : ℝ)) := by field_simp
      linarith
    have hL0_pos : 0 < L0 := by positivity
    have hfac : 0 ≤ L0 * δ + L0 ^ 2 - 1 / ((n : ℝ) * (N : ℝ)) := by nlinarith only [hL0_sq, hinv_le, hL0_pos, hδ_pos]
    nlinarith only [hdiff, hNn_r, hfac]
  -- Evaluate `f(N, L0) = J * δ + (J - 1)^2 / N`.
  have heval : (N : ℝ) * L0 * δ + (N : ℝ) * L0 ^ 2 - 2 * L0 + 1 / (N : ℝ) =
      (J : ℝ) * δ + ((J : ℝ) - 1) ^ 2 / (N : ℝ) := by
    dsimp only [L0]; field_simp; ring
  linarith

/-- Degree-2 Bonferroni over the stars of any subcollection `𝒮` of rank-2 lines restricted to any
subfamily `D_sub ⊆ D`: `∑ L ∈ 𝒮, |(D_sub.filter (L ⊆ ·))| ≤ |(𝒮.biUnion (fun L => D_sub.filter (L ⊆ ·)))| + C(|𝒮|, 2)`. -/
theorem star_collection_bonferroni (q : RankThreeQuotient D ℬ s)
    {D_sub : Finset (Finset β)} (hsub : D_sub ⊆ D)
    {𝒮 : Finset (Finset β)} (h𝒮 : ∀ L ∈ 𝒮, L ∈ D ∧ chainRank D L = 2) :
    ∑ L ∈ 𝒮, (D_sub.filter (L ⊆ ·)).card ≤
      (𝒮.biUnion (fun L => D_sub.filter (L ⊆ ·))).card + 𝒮.card.choose 2 := by
  let U_st := 𝒮.biUnion (fun L => D_sub.filter (L ⊆ ·))
  have hrew : ∑ L ∈ 𝒮, (D_sub.filter (L ⊆ ·)).card = ∑ X ∈ U_st, (𝒮.filter (· ⊆ X)).card := by
    have h1 : ∀ L ∈ 𝒮, D_sub.filter (L ⊆ ·) = U_st.filter (L ⊆ ·) := by
      intro L hL; ext X; simp only [U_st, mem_filter, mem_biUnion]
      exact ⟨fun ⟨hX, hLX⟩ => ⟨⟨L, hL, hX, hLX⟩, hLX⟩,
        fun ⟨⟨_, _, hX, _⟩, hLX⟩ => ⟨hX, hLX⟩⟩
    calc ∑ L ∈ 𝒮, (D_sub.filter (L ⊆ ·)).card
        = ∑ L ∈ 𝒮, (U_st.filter (L ⊆ ·)).card := sum_congr rfl fun L hL => congrArg card (h1 L hL)
      _ = ∑ X ∈ U_st, (𝒮.filter (· ⊆ X)).card := by simp only [card_filter]; exact sum_comm
  rw [hrew]
  have hpt : ∀ X ∈ U_st, (𝒮.filter (· ⊆ X)).card ≤ 1 + (𝒮.filter (· ⊆ X)).card.choose 2 := by
    intro X _
    rcases hcard : (𝒮.filter (· ⊆ X)).card with _ | _ | k
    · simp
    · simp
    · have h2 := two_mul_choose_two (k + 1 + 1)
      have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub1] at h2
      have hmul : 2 * (k + 1) ≤ (k + 1 + 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  have hpairs : ∑ X ∈ U_st, (𝒮.filter (· ⊆ X)).card.choose 2 ≤ 𝒮.card.choose 2 := by
    calc ∑ X ∈ U_st, (𝒮.filter (· ⊆ X)).card.choose 2
        = ∑ X ∈ U_st, ((𝒮.filter (· ⊆ X)).powersetCard 2).card :=
            sum_congr rfl fun X _ => (card_powersetCard 2 _).symm
      _ = ∑ X ∈ U_st, (𝒮.powersetCard 2 |>.filter (fun P => ∀ L ∈ P, L ⊆ X)).card := by
            refine sum_congr rfl fun X _ => congrArg card ?_
            ext P; simp only [mem_powersetCard, mem_filter]
            exact ⟨fun ⟨hP, h2⟩ => ⟨⟨fun L hL => (mem_filter.1 (hP hL)).1, h2⟩, fun L hL => (mem_filter.1 (hP hL)).2⟩,
              fun ⟨⟨hP, h2⟩, hall⟩ => ⟨fun L hL => mem_filter.2 ⟨hP hL, hall L hL⟩, h2⟩⟩
      _ = ∑ P ∈ 𝒮.powersetCard 2, (U_st.filter (fun X => ∀ L ∈ P, L ⊆ X)).card := by
            simp only [card_filter]; exact sum_comm
      _ ≤ ∑ _P ∈ 𝒮.powersetCard 2, 1 := by
            refine sum_le_sum fun P hP => ?_
            obtain ⟨hP𝒮, hP2⟩ := mem_powersetCard.1 hP
            obtain ⟨L₁, L₂, hne, rfl⟩ := card_eq_two.1 hP2
            have h1 := h𝒮 L₁ (hP𝒮 (mem_insert_self L₁ _))
            have h2 := h𝒮 L₂ (hP𝒮 (by simp))
            have hsubI : U_st.filter (fun X => ∀ L ∈ ({L₁, L₂} : Finset (Finset β)), L ⊆ X) ⊆
                (D.filter (L₁ ⊆ ·)) ∩ (D.filter (L₂ ⊆ ·)) := by
              intro X hX
              obtain ⟨hXU, hall⟩ := mem_filter.1 hX
              rcases mem_biUnion.1 hXU with ⟨_, _, hXD'⟩
              have hXD : X ∈ D := hsub (mem_filter.1 hXD').1
              exact mem_inter.2 ⟨mem_filter.2 ⟨hXD, hall L₁ (mem_insert_self L₁ _)⟩,
                mem_filter.2 ⟨hXD, hall L₂ (by simp)⟩⟩
            exact (card_le_card hsubI).trans (q.distinct_line_stars_inter_card_le_one h1.1 h1.2 h2.1 h2.2 hne)
      _ = 𝒮.card.choose 2 := by rw [sum_const, smul_eq_mul, mul_one, card_powersetCard]
  calc ∑ X ∈ U_st, (𝒮.filter (· ⊆ X)).card
      ≤ ∑ X ∈ U_st, (1 + (𝒮.filter (· ⊆ X)).card.choose 2) := sum_le_sum hpt
    _ = U_st.card + ∑ X ∈ U_st, (𝒮.filter (· ⊆ X)).card.choose 2 := by rw [sum_add_distrib]; simp
    _ ≤ U_st.card + 𝒮.card.choose 2 := Nat.add_le_add_left hpairs _

/-- Lower bound on the star size `occurs D L` of a rank-2 line `L` of length `≥ thr`:
`(S - (H_val - S) / (thr - 1)) * n ≤ occurs D L`. -/
theorem line_occurs_lower_real (q : RankThreeQuotient D ℬ s) {n : ℕ}
    {S H_val : ℝ} (hSH : S ≤ H_val)
    (hs_lo : S * (n : ℝ) ≤ (s : ℝ)) (hh_up : (D.card : ℝ) ≤ H_val * (n : ℝ))
    {thr : ℕ} (hthr2 : 2 ≤ thr)
    {L : Finset β} (hL : L ∈ D) (hrL : chainRank D L = 2) (hLthr : thr ≤ L.card) :
    (S - (H_val - S) / ((thr : ℝ) - 1)) * (n : ℝ) ≤ (occurs D L : ℝ) := by
  have hlo := q.line_occurs_lower hL hrL
  have hoccle : occurs D L ≤ D.card := card_filter_le _ _
  have hnat : L.card * s + occurs D L ≤ L.card * occurs D L + D.card := by omega
  have hr : ((L.card : ℝ) - 1) * (s : ℝ) - ((D.card : ℝ) - (s : ℝ)) ≤ ((L.card : ℝ) - 1) * (occurs D L : ℝ) := by
    have : (L.card : ℝ) * (s : ℝ) + (occurs D L : ℝ) ≤ (L.card : ℝ) * (occurs D L : ℝ) + (D.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hthr_pos : (0 : ℝ) < (thr : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (thr : ℝ) := by exact_mod_cast hthr2
    linarith
  have hL_ge : (thr : ℝ) - 1 ≤ (L.card : ℝ) - 1 := by
    have : (thr : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hLthr
    linarith
  have hL_pos : (0 : ℝ) < (L.card : ℝ) - 1 := by linarith
  have hdiv : (s : ℝ) - ((D.card : ℝ) - (s : ℝ)) / ((L.card : ℝ) - 1) ≤ (occurs D L : ℝ) := by
    have hrew : ((L.card : ℝ) - 1) * ((s : ℝ) - ((D.card : ℝ) - (s : ℝ)) / ((L.card : ℝ) - 1)) =
        ((L.card : ℝ) - 1) * (s : ℝ) - ((D.card : ℝ) - (s : ℝ)) := by field_simp
    have h1 : ((L.card : ℝ) - 1) * ((s : ℝ) - ((D.card : ℝ) - (s : ℝ)) / ((L.card : ℝ) - 1)) ≤
        ((L.card : ℝ) - 1) * (occurs D L : ℝ) := by linarith
    exact le_of_mul_le_mul_left h1 hL_pos
  have hds_le : (D.card : ℝ) - (s : ℝ) ≤ (H_val - S) * (n : ℝ) := by linarith
  have hHS_nn : (0 : ℝ) ≤ (H_val - S) * (n : ℝ) := by nlinarith only [hSH, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have hinv : 1 / ((L.card : ℝ) - 1) ≤ 1 / ((thr : ℝ) - 1) := one_div_le_one_div_of_le hthr_pos hL_ge
  have hfrac : ((D.card : ℝ) - (s : ℝ)) / ((L.card : ℝ) - 1) ≤ (H_val - S) * (n : ℝ) / ((thr : ℝ) - 1) := by
    calc ((D.card : ℝ) - (s : ℝ)) / ((L.card : ℝ) - 1)
        ≤ ((H_val - S) * (n : ℝ)) / ((L.card : ℝ) - 1) := div_le_div_of_nonneg_right hds_le (le_of_lt hL_pos)
      _ = ((H_val - S) * (n : ℝ)) * (1 / ((L.card : ℝ) - 1)) := by ring
      _ ≤ ((H_val - S) * (n : ℝ)) * (1 / ((thr : ℝ) - 1)) := mul_le_mul_of_nonneg_left hinv hHS_nn
      _ = (H_val - S) * (n : ℝ) / ((thr : ℝ) - 1) := by ring
  have hrew2 : (S - (H_val - S) / ((thr : ℝ) - 1)) * (n : ℝ) =
      S * (n : ℝ) - (H_val - S) * (n : ℝ) / ((thr : ℝ) - 1) := by ring
  linarith

/-- Global threshold line count cap: if `q_forbid * (S - (H_val - S) / (thr - 1)) - C(q_forbid, 2) / N > H_val`,
then strictly fewer than `q_forbid` rank-2 lines of `D` have size `≥ thr`. -/
theorem lines_card_lt_of_bonferroni (q : RankThreeQuotient D ℬ s) {N n : ℕ}
    (hN_pos : 0 < N) (hNn : N ≤ n)
    {S H_val : ℝ} (hSH : S ≤ H_val)
    (hs_lo : S * (n : ℝ) ≤ (s : ℝ)) (hh_up : (D.card : ℝ) ≤ H_val * (n : ℝ))
    {thr q_forbid : ℕ} (hthr2 : 2 ≤ thr)
    (hforbid : H_val < (q_forbid : ℝ) * (S - (H_val - S) / ((thr : ℝ) - 1)) - (q_forbid.choose 2 : ℝ) / (N : ℝ)) :
    (D.filter (fun L => chainRank D L = 2 ∧ thr ≤ L.card)).card < q_forbid := by
  by_contra hge
  push Not at hge
  set ℒ := D.filter (fun L => chainRank D L = 2 ∧ thr ≤ L.card)
  obtain ⟨𝒮, h𝒮ℒ, h𝒮card⟩ := exists_subset_card_eq hge
  have hbonf := star_collection_bonferroni q Subset.rfl (𝒮 := 𝒮)
    (fun L hL => ⟨(mem_filter.1 (h𝒮ℒ hL)).1, (mem_filter.1 (h𝒮ℒ hL)).2.1⟩)
  have hU_le : (𝒮.biUnion (fun L => D.filter (L ⊆ ·))).card ≤ D.card :=
    card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
  have hsum_le : ∑ L ∈ 𝒮, occurs D L ≤ D.card + q_forbid.choose 2 := by
    rw [h𝒮card] at hbonf; exact hbonf.trans (Nat.add_le_add_right hU_le _)
  have hsum_lo : (q_forbid : ℝ) * ((S - (H_val - S) / ((thr : ℝ) - 1)) * (n : ℝ)) ≤
      ∑ L ∈ 𝒮, (occurs D L : ℝ) := by
    calc (q_forbid : ℝ) * ((S - (H_val - S) / ((thr : ℝ) - 1)) * (n : ℝ))
        = ∑ _L ∈ 𝒮, ((S - (H_val - S) / ((thr : ℝ) - 1)) * (n : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, h𝒮card]
      _ ≤ ∑ L ∈ 𝒮, (occurs D L : ℝ) := sum_le_sum fun L hL => by
            have hLm := mem_filter.1 (h𝒮ℒ hL)
            exact line_occurs_lower_real q hSH hs_lo hh_up hthr2 hLm.1 hLm.2.1 hLm.2.2
  have hsum_le_r : ∑ L ∈ 𝒮, (occurs D L : ℝ) ≤ (D.card : ℝ) + (q_forbid.choose 2 : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsum_le
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn_r : (0 : ℝ) < (n : ℝ) := by linarith
  have hch_le : (q_forbid.choose 2 : ℝ) ≤ (q_forbid.choose 2 : ℝ) / (N : ℝ) * (n : ℝ) := by
    have h1 : (q_forbid.choose 2 : ℝ) * (N : ℝ) ≤ (q_forbid.choose 2 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hNn_r (by positivity)
    have hrew : (q_forbid.choose 2 : ℝ) / (N : ℝ) * (n : ℝ) * (N : ℝ) = (q_forbid.choose 2 : ℝ) * (n : ℝ) := by
      field_simp
    nlinarith only [h1, hrew, hN_r]
  have hcomb : (q_forbid : ℝ) * (S - (H_val - S) / ((thr : ℝ) - 1)) * (n : ℝ) ≤
      (H_val + (q_forbid.choose 2 : ℝ) / (N : ℝ)) * (n : ℝ) := by linarith
  have hdiv := le_of_mul_le_mul_right hcomb hn_r
  linarith

/-! ## 3. Quartic cell contradiction (`b ≥ 0.12 n`) -/

/-- Any noncollinear 4-subset `Q ⊆ ℬ` occurs in at most `1` member of `D`. -/
private theorem noncollinear_quad_occurs_le_one (q : RankThreeQuotient D ℬ s) {Q : Finset β}
    (hQ4 : 4 ≤ Q.card)
    (hnoncol : ∀ L ∈ D, chainRank D L = 2 → ¬ Q ⊆ L) :
    occurs D Q ≤ 1 := by
  rw [occurs, card_le_one]
  intro X hX Y hY
  have hXD := (mem_filter.1 hX).1
  have hQX := (mem_filter.1 hX).2
  have hYD := (mem_filter.1 hY).1
  have hQY := (mem_filter.1 hY).2
  have hXYD : X ∩ Y ∈ D := q.closed hXD hYD
  have hQXY : Q ⊆ X ∩ Y := subset_inter hQX hQY
  have hrXY : 3 ≤ chainRank D (X ∩ Y) := by
    by_contra hlt; push Not at hlt
    have hcard4 : 4 ≤ (X ∩ Y).card := hQ4.trans (card_le_card hQXY)
    rcases (show chainRank D (X ∩ Y) = 0 ∨ chainRank D (X ∩ Y) = 1 ∨ chainRank D (X ∩ Y) = 2 by omega)
      with h0 | h1 | h2
    · have := q.mono q.zero hXYD (empty_ssubset.2 (card_pos.1 (by omega)))
      rw [chainRank_empty] at this; omega
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < (X ∩ Y).card)
      have hxD := q.singletons x (q.subset _ hXYD hx)
      have h0x := q.mono q.zero hxD (by simp)
      have hxXY : ({x} : Finset β) ⊂ X ∩ Y :=
        Finset.ssubset_iff_subset_ne.2 ⟨singleton_subset_iff.2 hx, fun e => hxy.symm (mem_singleton.1 (e ▸ hy))⟩
      have := q.mono hxD hXYD hxXY
      rw [chainRank_empty] at h0x; omega
    · exact hnoncol (X ∩ Y) hXYD h2 hQXY
  have hEqX : X ∩ Y = X := by
    by_contra hneX
    have := q.mono hXYD hXD (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hneX⟩)
    have := q.top X hXD; omega
  have hEqY : X ∩ Y = Y := by
    by_contra hneY
    have := q.mono hXYD hYD (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, hneY⟩)
    have := q.top Y hYD; omega
  exact hEqX.symm.trans hEqY

/-- Residual quadruple-incidence upper bound on `D'` restricted to `B₀`:
if `D' ⊆ D` contains no member of any line `L` of size `≥ 300`, every line in `D` has length `≤ cap`,
and `Med = {L ∈ D : rank 2 ∧ 40 ≤ |L| ∧ |L| ≤ 299}` satisfies `Med.card ≤ ql - 1`, then
`24 * ∑ X ∈ D', C(|X ∩ B₀|, 4) ≤ |B₀|^4 + (a - 2) * (a - 3) * b * |B₀|^2 + (if cap < 40 then 0 else (min cap 299)^4 * (|D'| + C(ql - 1, 2)))`
where `a := min 39 cap`. -/
private theorem quartic_quadruple_sum_le (q : RankThreeQuotient D ℬ s)
    {D' : Finset (Finset β)} (hD'sub : D' ⊆ D)
    {B₀ : Finset β} (hB₀sub : B₀ ⊆ ℬ)
    {cap ql : ℕ}
    (hcap : ∀ L ∈ D, chainRank D L = 2 → L.card ≤ cap)
    (hnoHeavy : ∀ L ∈ D, chainRank D L = 2 → 300 ≤ L.card → ∀ X ∈ D', ¬ L ⊆ X)
    (hlong_lt : (D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card)).card < ql) :
    let a := min 39 cap
    24 * ∑ X ∈ D', (X ∩ B₀).card.choose 4 ≤
      B₀.card ^ 4 + (a - 2) * (a - 3) * ℬ.card * B₀.card ^ 2 +
        (if cap < 40 then 0 else (min cap 299) ^ 4 * (D'.card + (ql - 1).choose 2)) := by
  dsimp only
  let a := min 39 cap
  let Short := D.filter (fun L => chainRank D L = 2 ∧ L.card ≤ a)
  let Med := D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card ∧ L.card ≤ 299)
  have hrew : ∑ X ∈ D', (X ∩ B₀).card.choose 4 = ∑ Q ∈ B₀.powersetCard 4, (D'.filter (Q ⊆ ·)).card := by
    calc ∑ X ∈ D', (X ∩ B₀).card.choose 4
        = ∑ X ∈ D', ((X ∩ B₀).powersetCard 4).card := sum_congr rfl fun _ _ => (card_powersetCard 4 _).symm
      _ = ∑ X ∈ D', (B₀.powersetCard 4 |>.filter (· ⊆ X)).card := by
            refine sum_congr rfl fun X _ => congrArg card ?_
            ext Q; simp only [mem_powersetCard, mem_filter, subset_inter_iff]; tauto
      _ = ∑ Q ∈ B₀.powersetCard 4, (D'.filter (Q ⊆ ·)).card := by simp only [card_filter]; exact sum_comm
  rw [hrew]
  -- Pointwise bound on `(D'.filter (Q ⊆ ·)).card` for each 4-subset `Q ⊆ B₀`.
  have hpt : ∀ Q ∈ B₀.powersetCard 4, (D'.filter (Q ⊆ ·)).card ≤
      1 + (∑ L ∈ Short, if Q ⊆ L then ℬ.card else 0) +
          (∑ L ∈ Med, if Q ⊆ L then (D'.filter (L ⊆ ·)).card else 0) := by
    intro Q hQ
    obtain ⟨_, hQ4⟩ := mem_powersetCard.1 hQ
    by_cases hcol : ∃ L ∈ D, chainRank D L = 2 ∧ Q ⊆ L
    · obtain ⟨L, hLD, hrL, hQL⟩ := hcol
      have hLcap := hcap L hLD hrL
      have hsubL : D'.filter (Q ⊆ ·) ⊆ D'.filter (L ⊆ ·) := by
        intro X hX
        obtain ⟨hXD', hQX⟩ := mem_filter.1 hX
        refine mem_filter.2 ⟨hXD', ?_⟩
        by_contra hnot
        have h1 := q.line_proper_trace_card_le_one hLD hrL (hD'sub hXD') hnot
        have h4 : 4 ≤ (L ∩ X).card := hQ4 ▸ card_le_card (subset_inter hQL hQX)
        omega
      by_cases hheavy : 300 ≤ L.card
      · have h0 : (D'.filter (L ⊆ ·)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; exact fun X hX => hnoHeavy L hLD hrL hheavy X hX
        have hle := card_le_card hsubL; omega
      · by_cases hmed : 40 ≤ L.card
        · have hLM : L ∈ Med := mem_filter.2 ⟨hLD, hrL, hmed, by omega⟩
          have h1 : (D'.filter (L ⊆ ·)).card ≤ ∑ L' ∈ Med, if Q ⊆ L' then (D'.filter (L' ⊆ ·)).card else 0 := by
            have hsingle := single_le_sum (f := fun L' => if Q ⊆ L' then (D'.filter (L' ⊆ ·)).card else 0)
              (fun _ _ => Nat.zero_le _) hLM
            simpa [hQL] using hsingle
          have hle := card_le_card hsubL; omega
        · have hLS : L ∈ Short := mem_filter.2 ⟨hLD, hrL, by dsimp only [a]; omega⟩
          have hocc : (D'.filter (L ⊆ ·)).card ≤ ℬ.card := by
            have hle1 : (D'.filter (L ⊆ ·)).card ≤ occurs D L := card_le_card (filter_subset_filter _ hD'sub)
            have hcapL := q.card_le_of_rank_two hLD (by omega)
            have hL2 : 2 ≤ L.card := hrL ▸ chainRank_le_card
            have hLℬ : L.card ≤ ℬ.card := card_le_card (q.subset L hLD)
            omega
          have h1 : ℬ.card ≤ ∑ L' ∈ Short, if Q ⊆ L' then ℬ.card else 0 := by
            have hsingle := single_le_sum (f := fun L' => if Q ⊆ L' then ℬ.card else 0)
              (fun _ _ => Nat.zero_le _) hLS
            simpa [hQL] using hsingle
          have hle := card_le_card hsubL; omega
    · push Not at hcol
      have hle1 : (D'.filter (Q ⊆ ·)).card ≤ occurs D Q := card_le_card (filter_subset_filter _ hD'sub)
      have hnc := noncollinear_quad_occurs_le_one q (by omega) hcol
      omega
  have hsum_split : ∑ Q ∈ B₀.powersetCard 4, (D'.filter (Q ⊆ ·)).card ≤
      B₀.card.choose 4 +
      (∑ L ∈ Short, (L ∩ B₀).card.choose 4) * ℬ.card +
      ∑ L ∈ Med, (L ∩ B₀).card.choose 4 * (D'.filter (L ⊆ ·)).card := by
    have h1 := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_powersetCard] at h1
    have hS_rew : ∑ Q ∈ B₀.powersetCard 4, ∑ L ∈ Short, (if Q ⊆ L then ℬ.card else 0) =
        (∑ L ∈ Short, (L ∩ B₀).card.choose 4) * ℬ.card := by
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun L _ => ?_
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
      refine congrArg (· * ℬ.card) ?_
      rw [← card_powersetCard 4 (L ∩ B₀)]
      refine congrArg card (by ext Q; simp only [mem_filter, mem_powersetCard, subset_inter_iff]; tauto)
    have hM_rew : ∑ Q ∈ B₀.powersetCard 4, ∑ L ∈ Med, (if Q ⊆ L then (D'.filter (L ⊆ ·)).card else 0) =
        ∑ L ∈ Med, (L ∩ B₀).card.choose 4 * (D'.filter (L ⊆ ·)).card := by
      rw [sum_comm]
      refine sum_congr rfl fun L _ => ?_
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
      refine congrArg (· * (D'.filter (L ⊆ ·)).card) ?_
      rw [← card_powersetCard 4 (L ∩ B₀)]
      refine congrArg card (by ext Q; simp only [mem_filter, mem_powersetCard, subset_inter_iff]; tauto)
    rw [hS_rew, hM_rew] at h1; exact h1
  -- Term 1: `24 * C(|B₀|, 4) ≤ |B₀|^4`.
  have ht1 : 24 * B₀.card.choose 4 ≤ B₀.card ^ 4 := by
    rw [twentyfour_mul_choose_four]
    have h1 : B₀.card - 1 ≤ B₀.card := Nat.sub_le _ _
    have h2 : B₀.card - 2 ≤ B₀.card := Nat.sub_le _ _
    have h3 : B₀.card - 3 ≤ B₀.card := Nat.sub_le _ _
    calc B₀.card * (B₀.card - 1) * (B₀.card - 2) * (B₀.card - 3)
        ≤ B₀.card * B₀.card * B₀.card * B₀.card :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3
      _ = B₀.card ^ 4 := by ring
  -- Term 2: `24 * (∑ L ∈ Short, C(|L ∩ B₀|, 4)) * b ≤ (a - 2) * (a - 3) * b * |B₀|^2`.
  have ht2 : 24 * ((∑ L ∈ Short, (L ∩ B₀).card.choose 4) * ℬ.card) ≤
      (a - 2) * (a - 3) * ℬ.card * B₀.card ^ 2 := by
    have hper : ∀ L ∈ Short, 24 * (L ∩ B₀).card.choose 4 ≤ 2 * (a - 2) * (a - 3) * (L ∩ B₀).card.choose 2 := by
      intro L hL
      have hLa : (L ∩ B₀).card ≤ a := (card_le_card inter_subset_left).trans (mem_filter.1 hL).2.2
      rw [twentyfour_mul_choose_four]
      have h2 := two_mul_choose_two (L ∩ B₀).card
      have hsub2 : (L ∩ B₀).card - 2 ≤ a - 2 := Nat.sub_le_sub_right hLa 2
      have hsub3 : (L ∩ B₀).card - 3 ≤ a - 3 := Nat.sub_le_sub_right hLa 3
      calc (L ∩ B₀).card * ((L ∩ B₀).card - 1) * ((L ∩ B₀).card - 2) * ((L ∩ B₀).card - 3)
          = (2 * (L ∩ B₀).card.choose 2) * (((L ∩ B₀).card - 2) * ((L ∩ B₀).card - 3)) := by rw [← h2]; ring
        _ ≤ (2 * (L ∩ B₀).card.choose 2) * ((a - 2) * (a - 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hsub2 hsub3)
        _ = 2 * (a - 2) * (a - 3) * (L ∩ B₀).card.choose 2 := by ring
    have hsumS : 24 * ∑ L ∈ Short, (L ∩ B₀).card.choose 4 ≤ (a - 2) * (a - 3) * B₀.card ^ 2 := by
      rw [mul_sum]
      calc ∑ L ∈ Short, 24 * (L ∩ B₀).card.choose 4
          ≤ ∑ L ∈ Short, 2 * (a - 2) * (a - 3) * (L ∩ B₀).card.choose 2 := sum_le_sum hper
        _ = 2 * (a - 2) * (a - 3) * ∑ L ∈ Short, (L ∩ B₀).card.choose 2 := by rw [← mul_sum]
        _ ≤ 2 * (a - 2) * (a - 3) * B₀.card.choose 2 :=
            Nat.mul_le_mul_left _ (q.pair_packing_lines (fun L hL => ⟨(mem_filter.1 hL).1, (mem_filter.1 hL).2.1⟩))
        _ = (a - 2) * (a - 3) * (2 * B₀.card.choose 2) := by ring
        _ ≤ (a - 2) * (a - 3) * B₀.card ^ 2 := by
            refine Nat.mul_le_mul_left _ ?_
            rw [two_mul_choose_two]
            calc B₀.card * (B₀.card - 1) ≤ B₀.card * B₀.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              _ = B₀.card ^ 2 := by ring
    calc 24 * ((∑ L ∈ Short, (L ∩ B₀).card.choose 4) * ℬ.card)
        = (24 * ∑ L ∈ Short, (L ∩ B₀).card.choose 4) * ℬ.card := by ring
      _ ≤ ((a - 2) * (a - 3) * B₀.card ^ 2) * ℬ.card := Nat.mul_le_mul_right _ hsumS
      _ = (a - 2) * (a - 3) * ℬ.card * B₀.card ^ 2 := by ring
  -- Term 3: medium/long lines (`0` if `cap < 40`, else `(min cap 299)^4 * (|D'| + C(ql - 1, 2))`).
  have ht3 : 24 * ∑ L ∈ Med, (L ∩ B₀).card.choose 4 * (D'.filter (L ⊆ ·)).card ≤
      (if cap < 40 then 0 else (min cap 299) ^ 4 * (D'.card + (ql - 1).choose 2)) := by
    by_cases hlt40 : cap < 40
    · rw [ite_eq_left hlt40]
      have hMed0 : Med = ∅ := by
        rw [filter_eq_empty_iff]; intro L hLD ⟨hrL, h40, _⟩
        have := hcap L hLD hrL; omega
      simp [hMed0]
    · rw [ite_eq_right hlt40]
      have hMed_le : Med.card ≤ ql - 1 := by
        have hsubM : Med ⊆ D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card) :=
          fun L hL => mem_filter.2 ⟨(mem_filter.1 hL).1, (mem_filter.1 hL).2.1, (mem_filter.1 hL).2.2.1⟩
        have := card_le_card hsubM; omega
      have hbonfM := star_collection_bonferroni q hD'sub (𝒮 := Med)
        (fun L hL => ⟨(mem_filter.1 hL).1, (mem_filter.1 hL).2.1⟩)
      have hUM : (Med.biUnion (fun L => D'.filter (L ⊆ ·))).card ≤ D'.card :=
        card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
      have hchM : Med.card.choose 2 ≤ (ql - 1).choose 2 := Nat.choose_le_choose 2 hMed_le
      have hstar_sum : ∑ L ∈ Med, (D'.filter (L ⊆ ·)).card ≤ D'.card + (ql - 1).choose 2 :=
        hbonfM.trans (Nat.add_le_add hUM hchM)
      rw [mul_sum]
      calc ∑ L ∈ Med, 24 * ((L ∩ B₀).card.choose 4 * (D'.filter (L ⊆ ·)).card)
          ≤ ∑ L ∈ Med, (min cap 299) ^ 4 * (D'.filter (L ⊆ ·)).card := by
            refine sum_le_sum fun L hL => ?_
            have hLm := mem_filter.1 hL
            have hLmin : (L ∩ B₀).card ≤ min cap 299 :=
              (card_le_card inter_subset_left).trans (le_min (hcap L hLm.1 hLm.2.1) hLm.2.2.2)
            have h24 : 24 * (L ∩ B₀).card.choose 4 ≤ (min cap 299) ^ 4 := by
              rw [twentyfour_mul_choose_four]
              have h0 := hLmin
              have h1 : (L ∩ B₀).card - 1 ≤ min cap 299 := (Nat.sub_le _ _).trans hLmin
              have h2 : (L ∩ B₀).card - 2 ≤ min cap 299 := (Nat.sub_le _ _).trans hLmin
              have h3 : (L ∩ B₀).card - 3 ≤ min cap 299 := (Nat.sub_le _ _).trans hLmin
              calc (L ∩ B₀).card * ((L ∩ B₀).card - 1) * ((L ∩ B₀).card - 2) * ((L ∩ B₀).card - 3)
                  ≤ min cap 299 * min cap 299 * min cap 299 * min cap 299 :=
                    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
                _ = (min cap 299) ^ 4 := by ring
            calc 24 * ((L ∩ B₀).card.choose 4 * (D'.filter (L ⊆ ·)).card)
                = (24 * (L ∩ B₀).card.choose 4) * (D'.filter (L ⊆ ·)).card := by ring
              _ ≤ (min cap 299) ^ 4 * (D'.filter (L ⊆ ·)).card := Nat.mul_le_mul_right _ h24
        _ = (min cap 299) ^ 4 * ∑ L ∈ Med, (D'.filter (L ⊆ ·)).card := by rw [← mul_sum]
        _ ≤ (min cap 299) ^ 4 * (D'.card + (ql - 1).choose 2) := Nat.mul_le_mul_left _ hstar_sum
  have _ := hB₀sub
  have h24 := Nat.mul_le_mul_left 24 hsum_split
  rw [Nat.mul_add, Nat.mul_add] at h24
  exact h24.trans (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3)

/-- Pure scalar algebra for the quartic Jensen vs quadruple-packing contradiction:
isolates the rational/real field manipulations from the Finset context. -/
private theorem quartic_jensen_compare
    {N_r n_r B₀_r D'_r b_r s_r q_r S y hp u c_short c_long ch_ql sum4 : ℝ}
    (hN_pos : 0 < N_r) (hNn : N_r ≤ n_r)
    (hy_pos : 0 < y) (hhp_pos : 0 < hp) (hD'_pos : 0 < D'_r) (hB₀_pos : 0 < B₀_r)
    (hc_short : 0 ≤ c_short) (hc_long : 0 ≤ c_long) (hch_ql : 0 ≤ ch_ql)
    (hb_nn : 0 ≤ b_r) (hb_up : b_r ≤ u * n_r)
    (hB₀_lo : y * n_r ≤ B₀_r) (hD'_up : D'_r ≤ hp * n_r)
    (hs_lo : S * n_r ≤ s_r) (hq_sc : q_r ≤ q_r / N_r * n_r)
    (hz_pos : 0 < S - q_r / N_r - 3 * hp / (y * N_r))
    (hmargin : 1 + c_short * u / (y * y * N_r) + (hp + ch_ql / N_r) * c_long / (y ^ 4 * N_r ^ 3) <
      N_r * (S - q_r / N_r - 3 * hp / (y * N_r)) ^ 4 / hp ^ 3)
    (hjensen : ∀ μ : ℝ, 3 ≤ μ → μ = B₀_r * (s_r - q_r) / D'_r → D'_r * (μ - 3) ^ 4 ≤ sum4)
    (hpack : sum4 ≤ B₀_r ^ 4 + c_short * b_r * B₀_r ^ 2 + c_long * (D'_r + ch_ql)) :
    False := by
  have hn_pos : 0 < n_r := lt_of_lt_of_le hN_pos hNn
  set z : ℝ := S - q_r / N_r - 3 * hp / (y * N_r)
  set μ : ℝ := B₀_r * (s_r - q_r) / D'_r
  have hμ_ge : B₀_r / D'_r * (z * n_r) ≤ μ - 3 := by
    have h1 : D'_r / B₀_r ≤ hp / y := by
      rw [div_le_div_iff₀ hB₀_pos hy_pos]; nlinarith only [hD'_up, hB₀_lo, hy_pos, hhp_pos, hn_pos]
    have h1' : 3 * D'_r / B₀_r ≤ 3 * hp / y := by rw [mul_div_assoc, mul_div_assoc]; linarith only [h1]
    have h2 : 3 * D'_r / B₀_r ≤ 3 * hp / (y * N_r) * n_r := by
      have h3 : 3 * hp / y ≤ 3 * hp / (y * N_r) * n_r := by
        have hrew : 3 * hp / (y * N_r) * n_r = (3 * hp / y) * (n_r / N_r) := by field_simp
        rw [hrew]
        have hge1 : 1 ≤ n_r / N_r := (one_le_div hN_pos).2 hNn
        nlinarith only [hge1, (by positivity : 0 ≤ 3 * hp / y)]
      linarith only [h1', h3]
    have h3 : z * n_r ≤ (s_r - q_r) - 3 * D'_r / B₀_r := by
      have hrew : z * n_r = S * n_r - q_r / N_r * n_r - 3 * hp / (y * N_r) * n_r := by dsimp only [z]; ring
      linarith only [hrew, hs_lo, hq_sc, h2]
    have hrew_μ : μ - 3 = B₀_r / D'_r * ((s_r - q_r) - 3 * D'_r / B₀_r) := by dsimp only [μ]; field_simp
    rw [hrew_μ]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hμ3 : 3 ≤ μ := by
    have : 0 < B₀_r / D'_r * (z * n_r) := by positivity
    linarith only [hμ_ge, this]
  have hjen := hjensen μ hμ3 rfl
  have hlow : B₀_r ^ 4 * (N_r * z ^ 4 / hp ^ 3) ≤ sum4 := by
    have hp4 : (B₀_r / D'_r * (z * n_r)) ^ 4 ≤ (μ - 3) ^ 4 := pow_le_pow_left₀ (by positivity) hμ_ge 4
    have h1 : D'_r * (B₀_r / D'_r * (z * n_r)) ^ 4 ≤ D'_r * (μ - 3) ^ 4 :=
      mul_le_mul_of_nonneg_left hp4 (by positivity)
    have hrew1 : D'_r * (B₀_r / D'_r * (z * n_r)) ^ 4 = B₀_r ^ 4 * (n_r ^ 4 * z ^ 4 / D'_r ^ 3) := by field_simp
    have hD3 : D'_r ^ 3 ≤ (hp * n_r) ^ 3 := pow_le_pow_left₀ (by positivity) hD'_up 3
    have h2 : N_r * z ^ 4 / hp ^ 3 ≤ n_r ^ 4 * z ^ 4 / D'_r ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hN3 : N_r * D'_r ^ 3 ≤ n_r * (hp * n_r) ^ 3 :=
        mul_le_mul hNn hD3 (by positivity) (by positivity)
      have hz4 : 0 ≤ z ^ 4 := by positivity
      have : N_r * z ^ 4 * D'_r ^ 3 ≤ n_r * z ^ 4 * (hp * n_r) ^ 3 := by nlinarith only [hN3, hz4]
      linarith only [this]
    have h3 : B₀_r ^ 4 * (N_r * z ^ 4 / hp ^ 3) ≤ B₀_r ^ 4 * (n_r ^ 4 * z ^ 4 / D'_r ^ 3) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h3, hrew1, h1, hjen]
  have hsmall : c_short * b_r * B₀_r ^ 2 ≤ B₀_r ^ 4 * (c_short * u / (y * y * N_r)) := by
    have hB2 : (y * n_r) ^ 2 ≤ B₀_r ^ 2 := pow_le_pow_left₀ (by positivity) hB₀_lo 2
    have hu_nn : 0 ≤ u := by nlinarith only [hb_up, hb_nn, hn_pos]
    have h1 : b_r / B₀_r ^ 2 ≤ u / (y * y * N_r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : b_r * (y * y * N_r) ≤ u * n_r * (y * y * n_r) :=
        mul_le_mul hb_up (by nlinarith only [hNn, sq_nonneg y]) (by positivity) (by positivity)
      have h3 : u * n_r * (y * y * n_r) = u * (y * n_r) ^ 2 := by ring
      nlinarith only [h2, h3, hB2, hu_nn]
    have h4 : b_r * B₀_r ^ 2 ≤ u / (y * y * N_r) * B₀_r ^ 4 := by
      have hrew2 : b_r * B₀_r ^ 2 = (b_r / B₀_r ^ 2) * B₀_r ^ 4 := by field_simp
      rw [hrew2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hrew : B₀_r ^ 4 * (c_short * u / (y * y * N_r)) = c_short * (u / (y * y * N_r) * B₀_r ^ 4) := by ring
    rw [hrew]; nlinarith only [h4, hc_short]
  have hlong : c_long * (D'_r + ch_ql) ≤ B₀_r ^ 4 * ((hp + ch_ql / N_r) * c_long / (y ^ 4 * N_r ^ 3)) := by
    have hql_le : ch_ql ≤ ch_ql / N_r * n_r := by
      have h1 : ch_ql * N_r ≤ ch_ql * n_r := mul_le_mul_of_nonneg_left hNn hch_ql
      have hrew : ch_ql / N_r * n_r * N_r = ch_ql * n_r := by field_simp
      nlinarith only [h1, hrew, hN_pos]
    have hsumD : D'_r + ch_ql ≤ (hp + ch_ql / N_r) * n_r := by linarith only [hD'_up, hql_le]
    have hB4 : (y * n_r) ^ 4 ≤ B₀_r ^ 4 := pow_le_pow_left₀ (by positivity) hB₀_lo 4
    have hN3n : N_r ^ 3 * n_r ≤ n_r ^ 4 := by
      have h3 : N_r ^ 3 ≤ n_r ^ 3 := pow_le_pow_left₀ (by positivity) hNn 3
      nlinarith only [h3, hn_pos]
    have hratio : n_r ≤ B₀_r ^ 4 / (y ^ 4 * N_r ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : y ^ 4 * (N_r ^ 3 * n_r) ≤ y ^ 4 * n_r ^ 4 := mul_le_mul_of_nonneg_left hN3n (by positivity)
      have h2 : y ^ 4 * n_r ^ 4 = (y * n_r) ^ 4 := by ring
      linarith only [h1, h2, hB4]
    have h3 : D'_r + ch_ql ≤ (hp + ch_ql / N_r) * (B₀_r ^ 4 / (y ^ 4 * N_r ^ 3)) :=
      hsumD.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
    have h4 := mul_le_mul_of_nonneg_left h3 hc_long
    have hrew : c_long * ((hp + ch_ql / N_r) * (B₀_r ^ 4 / (y ^ 4 * N_r ^ 3))) =
        B₀_r ^ 4 * ((hp + ch_ql / N_r) * c_long / (y ^ 4 * N_r ^ 3)) := by ring
    linarith only [h4, hrew]
  have hup : sum4 ≤ B₀_r ^ 4 * (1 + c_short * u / (y * y * N_r) + (hp + ch_ql / N_r) * c_long / (y ^ 4 * N_r ^ 3)) := by
    linarith only [hpack, hsmall, hlong]
  have hfinal := le_of_mul_le_mul_left (hlow.trans hup) (by positivity : 0 < B₀_r ^ 4)
  linarith only [hfinal, hmargin]

/-- **Quartic cell contradiction:** eliminates a block-density cell `l * n ≤ b ≤ u * n` once
every admissible heavy-line count `q` (either `q = 0` when `cap < 300`, or `0 ≤ q < qh`) has
positive residual block density `y = l - q * J / N > 0` and either fails the residual minimum
frequency (`hp < S - q / N`) or violates the normalized quartic Jensen vs quadruple-packing
inequality `1 + small + long < N * z^4 / hp^3`. -/
theorem quartic_cell_contradiction (q : RankThreeQuotient D ℬ s) {N n : ℕ}
    (hN_pos : 0 < N) (hNn : N ≤ n)
    {l u S H_val : ℝ} (hlu : u < S) (hSH : S ≤ H_val)
    (hb_lo : l * (n : ℝ) ≤ (ℬ.card : ℝ)) (hb_up : (ℬ.card : ℝ) ≤ u * (n : ℝ))
    (hs_lo : S * (n : ℝ) ≤ (s : ℝ)) (hh_up : (D.card : ℝ) ≤ H_val * (n : ℝ))
    {cap J qh ql : ℕ} (hJ1 : 1 ≤ J)
    (hcap_cond : H_val - l < ((cap : ℝ) + 1) * (S - u))
    (hJ_cond : H_val - l ≤ (J : ℝ) * (S - u) + ((J : ℝ) - 1) ^ 2 / (N : ℝ))
    (hheavy_lt : (D.filter (fun L => chainRank D L = 2 ∧ 300 ≤ L.card)).card < qh)
    (hlong_lt : (D.filter (fun L => chainRank D L = 2 ∧ 40 ≤ L.card)).card < ql)
    (hcell_ok : ∀ q_cnt : ℕ, q_cnt < (if cap < 300 then 1 else qh) →
      let y : ℝ := l - (q_cnt : ℝ) * (J : ℝ) / (N : ℝ)
      let hp : ℝ := H_val - (q_cnt : ℝ) * (S - (H_val - S) / 299) + (q_cnt.choose 2 : ℝ) / (N : ℝ)
      0 < y ∧
        (hp < S - (q_cnt : ℝ) / (N : ℝ) ∨
          (let z : ℝ := S - (q_cnt : ℝ) / (N : ℝ) - 3 * hp / (y * (N : ℝ))
           let a : ℕ := min 39 cap
           let small : ℝ := (((a - 2) * (a - 3) : ℕ) : ℝ) * u / (y * y * (N : ℝ))
           let long : ℝ := if cap < 40 then 0 else
             (hp + ((ql - 1).choose 2 : ℝ) / (N : ℝ)) * ((min cap 299 : ℕ) : ℝ) ^ 4 / (y ^ 4 * (N : ℝ) ^ 3)
           0 < z ∧ 1 + small + long < (N : ℝ) * z ^ 4 / hp ^ 3))) :
    False := by
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hNn
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hline_cap : ∀ L ∈ D, chainRank D L = 2 → L.card ≤ cap := fun L hL hrL =>
    line_card_le_cap q hn_pos hlu hb_lo hb_up hs_lo hh_up hcap_cond hL hrL
  have hline_sc : ∀ L ∈ D, chainRank D L = 2 → (L.card : ℝ) ≤ (J : ℝ) / (N : ℝ) * (n : ℝ) := fun L hL hrL =>
    line_card_le_scaled q hN_pos hNn hlu hb_lo hb_up hs_lo hh_up hJ1 hJ_cond hL hrL
  set Heavy := D.filter (fun L => chainRank D L = 2 ∧ 300 ≤ L.card)
  set q_cnt := Heavy.card
  have hq_bound : q_cnt < (if cap < 300 then 1 else qh) := by
    by_cases hlt300 : cap < 300
    · rw [ite_eq_left hlt300]
      have h0 : Heavy = ∅ := by
        rw [filter_eq_empty_iff]; intro L hLD ⟨hrL, h300⟩
        have := hline_cap L hLD hrL; omega
      simp [q_cnt, h0]
    · rw [ite_eq_right hlt300]; exact hheavy_lt
  obtain ⟨hy_pos, hbranch⟩ := hcell_ok q_cnt hq_bound
  dsimp only at hy_pos hbranch
  set y : ℝ := l - (q_cnt : ℝ) * (J : ℝ) / (N : ℝ)
  set hp : ℝ := H_val - (q_cnt : ℝ) * (S - (H_val - S) / 299) + (q_cnt.choose 2 : ℝ) / (N : ℝ)
  -- Remove heavy lines from `ℬ` and heavy stars from `D`.
  set B₀ := ℬ \ Heavy.biUnion id
  set U_heavy := Heavy.biUnion (fun L => D.filter (L ⊆ ·))
  set D' := D \ U_heavy
  have hB₀_lo : y * (n : ℝ) ≤ (B₀.card : ℝ) := by
    have hsub : Heavy.biUnion id ⊆ ℬ := biUnion_subset.2 fun L hL => q.subset L (mem_filter.1 hL).1
    have hcs : B₀.card + (Heavy.biUnion id).card = ℬ.card := card_sdiff_add_card_eq_card hsub
    have hbi_le : ((Heavy.biUnion id).card : ℝ) ≤ (q_cnt : ℝ) * ((J : ℝ) / (N : ℝ) * (n : ℝ)) := by
      have h1 : ((Heavy.biUnion id).card : ℝ) ≤ ∑ L ∈ Heavy, (L.card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast card_biUnion_le
      calc ((Heavy.biUnion id).card : ℝ)
          ≤ ∑ L ∈ Heavy, (L.card : ℝ) := h1
        _ ≤ ∑ _L ∈ Heavy, ((J : ℝ) / (N : ℝ) * (n : ℝ)) := sum_le_sum fun L hL =>
              hline_sc L (mem_filter.1 hL).1 (mem_filter.1 hL).2.1
        _ = (q_cnt : ℝ) * ((J : ℝ) / (N : ℝ) * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    have hcsr : (B₀.card : ℝ) + ((Heavy.biUnion id).card : ℝ) = (ℬ.card : ℝ) := by exact_mod_cast hcs
    have hrew : y * (n : ℝ) = l * (n : ℝ) - (q_cnt : ℝ) * ((J : ℝ) / (N : ℝ) * (n : ℝ)) := by
      dsimp only [y]; ring
    linarith
  have hB₀_pos_r : (0 : ℝ) < (B₀.card : ℝ) := by nlinarith only [hy_pos, hn_r, hB₀_lo]
  have hB₀_ne : B₀.Nonempty := card_pos.1 (by exact_mod_cast hB₀_pos_r)
  -- Residual family upper bound: `(D'.card : ℝ) ≤ hp * n`.
  have hD'_up : (D'.card : ℝ) ≤ hp * (n : ℝ) := by
    have hUsub : U_heavy ⊆ D := biUnion_subset.2 fun _ _ => filter_subset _ _
    have hcs : D'.card + U_heavy.card = D.card := card_sdiff_add_card_eq_card hUsub
    have hbonf := star_collection_bonferroni q Subset.rfl (𝒮 := Heavy)
      (fun L hL => ⟨(mem_filter.1 hL).1, (mem_filter.1 hL).2.1⟩)
    have hsum_lo : (q_cnt : ℝ) * ((S - (H_val - S) / 299) * (n : ℝ)) ≤ ∑ L ∈ Heavy, (occurs D L : ℝ) := by
      calc (q_cnt : ℝ) * ((S - (H_val - S) / 299) * (n : ℝ))
          = ∑ _L ∈ Heavy, ((S - (H_val - S) / 299) * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ L ∈ Heavy, (occurs D L : ℝ) := sum_le_sum fun L hL => by
              have hLm := mem_filter.1 hL
              have hlo := line_occurs_lower_real q hSH hs_lo hh_up (thr := 300) (by decide) hLm.1 hLm.2.1 hLm.2.2
              norm_num at hlo; exact hlo
    have hbonf_r : ∑ L ∈ Heavy, (occurs D L : ℝ) ≤ (U_heavy.card : ℝ) + (q_cnt.choose 2 : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hbonf
    have hcsr : (D'.card : ℝ) + (U_heavy.card : ℝ) = (D.card : ℝ) := by exact_mod_cast hcs
    have hch_le : (q_cnt.choose 2 : ℝ) ≤ (q_cnt.choose 2 : ℝ) / (N : ℝ) * (n : ℝ) := by
      have h1 : (q_cnt.choose 2 : ℝ) * (N : ℝ) ≤ (q_cnt.choose 2 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hNn_r (by positivity)
      have hrew : (q_cnt.choose 2 : ℝ) / (N : ℝ) * (n : ℝ) * (N : ℝ) = (q_cnt.choose 2 : ℝ) * (n : ℝ) := by
        field_simp
      nlinarith only [h1, hrew, hN_r]
    have hrew : hp * (n : ℝ) = H_val * (n : ℝ) - (q_cnt : ℝ) * ((S - (H_val - S) / 299) * (n : ℝ)) +
        (q_cnt.choose 2 : ℝ) / (N : ℝ) * (n : ℝ) := by dsimp only [hp]; ring
    linarith
  -- Every residual block `x ∈ B₀` retains frequency `≥ s - q_cnt` in `D'`.
  have hfreq_res : ∀ x ∈ B₀, s ≤ (D'.filter (x ∈ ·)).card + q_cnt := by
    intro x hxB₀
    have hxℬ : x ∈ ℬ := (mem_sdiff.1 hxB₀).1
    have hxnotH : ∀ L ∈ Heavy, x ∉ L := fun L hL hxL =>
      (mem_sdiff.1 hxB₀).2 (mem_biUnion.2 ⟨L, hL, hxL⟩)
    have hfx := q.freq x hxℬ
    have hsub_u : D.filter (x ∈ ·) ⊆ D'.filter (x ∈ ·) ∪ Heavy.biUnion (fun L => (D.filter (L ⊆ ·)).filter (x ∈ ·)) := by
      intro X hX
      obtain ⟨hXD, hxX⟩ := mem_filter.1 hX
      by_cases hXU : X ∈ U_heavy
      · rcases mem_biUnion.1 hXU with ⟨L, hL, hXL⟩
        exact mem_union_right _ (mem_biUnion.2 ⟨L, hL, mem_filter.2 ⟨hXL, hxX⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hXD, hXU⟩, hxX⟩)
    have hhit_le1 : ∀ L ∈ Heavy, ((D.filter (L ⊆ ·)).filter (x ∈ ·)).card ≤ 1 := by
      intro L hL
      have hLm := mem_filter.1 hL
      rw [card_le_one]
      intro X hX Y hY
      have hXD := (mem_filter.1 (mem_filter.1 hX).1).1
      have hLX := (mem_filter.1 (mem_filter.1 hX).1).2
      have hxX := (mem_filter.1 hX).2
      have hYD := (mem_filter.1 (mem_filter.1 hY).1).1
      have hLY := (mem_filter.1 (mem_filter.1 hY).1).2
      have hxY := (mem_filter.1 hY).2
      have hXYD : X ∩ Y ∈ D := q.closed hXD hYD
      have hLXY : L ⊂ X ∩ Y := Finset.ssubset_iff_subset_ne.2 ⟨subset_inter hLX hLY, fun e =>
        hxnotH L hL (e ▸ mem_inter.2 ⟨hxX, hxY⟩)⟩
      have hr3 : 3 ≤ chainRank D (X ∩ Y) := by have := q.mono hLm.1 hXYD hLXY; omega
      have eX : X ∩ Y = X := by
        by_contra hne; have := q.mono hXYD hXD (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hne⟩)
        have := q.top X hXD; omega
      have eY : X ∩ Y = Y := by
        by_contra hne; have := q.mono hXYD hYD (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, hne⟩)
        have := q.top Y hYD; omega
      exact eX.symm.trans eY
    have hbi_le : (Heavy.biUnion (fun L => (D.filter (L ⊆ ·)).filter (x ∈ ·))).card ≤ q_cnt :=
      card_biUnion_le.trans ((sum_le_sum hhit_le1).trans (by simp [q_cnt]))
    have htot := (card_le_card hsub_u).trans (card_union_le _ _)
    change s ≤ (D.filter (x ∈ ·)).card at hfx
    omega
  -- Check `hp_ge`: from any `x ∈ B₀`, `(S - q_cnt / N) * n ≤ D'.card ≤ hp * n`.
  have hq_scaled : (q_cnt : ℝ) ≤ (q_cnt : ℝ) / (N : ℝ) * (n : ℝ) := by
    have h1 : (q_cnt : ℝ) * (N : ℝ) ≤ (q_cnt : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hNn_r (by positivity)
    have hrew : (q_cnt : ℝ) / (N : ℝ) * (n : ℝ) * (N : ℝ) = (q_cnt : ℝ) * (n : ℝ) := by field_simp
    nlinarith only [h1, hrew, hN_r]
  have hD'_ge : (S - (q_cnt : ℝ) / (N : ℝ)) * (n : ℝ) ≤ (D'.card : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hB₀_ne
    have hf := hfreq_res x₀ hx₀
    have hle : (D'.filter (x₀ ∈ ·)).card ≤ D'.card := card_filter_le _ _
    have h1 : (s : ℝ) ≤ (D'.card : ℝ) + (q_cnt : ℝ) := by exact_mod_cast (hf.trans (Nat.add_le_add_right hle _))
    nlinarith only [h1, hs_lo, hq_scaled]
  rcases hbranch with hskip | ⟨hz_pos, hmargin⟩
  · -- Impossible residual case: `hp < S - q / N`.
    nlinarith only [hskip, hD'_ge, hD'_up, hn_r]
  · -- Positive quartic Jensen vs quadruple-packing comparison!
    set z : ℝ := S - (q_cnt : ℝ) / (N : ℝ) - 3 * hp / (y * (N : ℝ))
    set a : ℕ := min 39 cap
    set small : ℝ := (((a - 2) * (a - 3) : ℕ) : ℝ) * u / (y * y * (N : ℝ))
    set long : ℝ := if cap < 40 then 0 else
      (hp + ((ql - 1).choose 2 : ℝ) / (N : ℝ)) * ((min cap 299 : ℕ) : ℝ) ^ 4 / (y ^ 4 * (N : ℝ) ^ 3)
    have hhp_pos : 0 < hp := by
      have hz_lt : (3 * hp) / (y * (N : ℝ)) < S - (q_cnt : ℝ) / (N : ℝ) := by dsimp only [z] at hz_pos; linarith
      have hSq : (0 : ℝ) < S - (q_cnt : ℝ) / (N : ℝ) := by
        by_contra hle; push Not at hle
        have hD'nn : (0 : ℝ) ≤ (D'.card : ℝ) := by positivity
        have h1 : (3 * hp) / (y * (N : ℝ)) < 0 := by linarith
        have hhp_neg : hp < 0 := by
          have : 0 < y * (N : ℝ) := by positivity
          nlinarith only [h1, this, mul_div_cancel₀ (3 * hp) (ne_of_gt this)]
        nlinarith only [hhp_neg, hD'_up, hD'nn, hn_r]
      nlinarith only [hSq, hD'_ge, hD'_up, hn_r]
    have hD'_pos : (0 : ℝ) < (D'.card : ℝ) := by
      have : 0 < S - (q_cnt : ℝ) / (N : ℝ) := by
        have : 0 < 3 * hp / (y * (N : ℝ)) := by positivity
        dsimp only [z] at hz_pos; linarith
      nlinarith only [this, hD'_ge, hn_r]
    have hsum_res_nat : (B₀.card : ℝ) * ((s : ℝ) - (q_cnt : ℝ)) ≤ ∑ X ∈ D', ((X ∩ B₀).card : ℝ) := by
      have hnat : B₀.card * s ≤ ∑ X ∈ D', (X ∩ B₀).card + B₀.card * q_cnt := by
        have hdc : ∑ X ∈ D', (X ∩ B₀).card = ∑ x ∈ B₀, (D'.filter (x ∈ ·)).card := by
          have := point_double_count D' B₀
          simpa only [inter_comm, pointOccurs] using this.symm
        rw [hdc]
        calc B₀.card * s = ∑ _x ∈ B₀, s := by simp
          _ ≤ ∑ x ∈ B₀, ((D'.filter (x ∈ ·)).card + q_cnt) := sum_le_sum hfreq_res
          _ = ∑ x ∈ B₀, (D'.filter (x ∈ ·)).card + B₀.card * q_cnt := by rw [sum_add_distrib]; simp
      have h1 : (B₀.card : ℝ) * (s : ℝ) ≤ (∑ X ∈ D', ((X ∩ B₀).card : ℝ)) + (B₀.card : ℝ) * (q_cnt : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hnat
      linarith only [h1]
    have hpack_nat := quartic_quadruple_sum_le q (D' := D') (B₀ := B₀) sdiff_subset sdiff_subset hline_cap
      (fun L hLD hrL h300 X hXD' hLX =>
        (mem_sdiff.1 hXD').2 (mem_biUnion.2 ⟨L, mem_filter.2 ⟨hLD, hrL, h300⟩,
          mem_filter.2 ⟨(mem_sdiff.1 hXD').1, hLX⟩⟩))
      hlong_lt
    set c_long : ℝ := if cap < 40 then 0 else ((min cap 299 : ℕ) : ℝ) ^ 4
    have hlong_eq : long = (hp + ((ql - 1).choose 2 : ℝ) / (N : ℝ)) * c_long / (y ^ 4 * (N : ℝ) ^ 3) := by
      by_cases hlt40 : cap < 40 <;> simp [long, c_long, hlt40]
    rw [hlong_eq] at hmargin
    have hpack_r : ∑ X ∈ D', (24 * ((X ∩ B₀).card.choose 4 : ℝ)) ≤
        (B₀.card : ℝ) ^ 4 + (((a - 2) * (a - 3) : ℕ) : ℝ) * (ℬ.card : ℝ) * (B₀.card : ℝ) ^ 2 +
          c_long * ((D'.card : ℝ) + ((ql - 1).choose 2 : ℝ)) := by
      have hsum_cast : ∑ X ∈ D', (24 * ((X ∩ B₀).card.choose 4 : ℝ)) =
          ((24 * ∑ X ∈ D', (X ∩ B₀).card.choose 4 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sum, mul_sum]; push_cast; rfl
      rw [hsum_cast]
      by_cases hlt40 : cap < 40
      · simp only [hlt40, ↓reduceIte, add_zero, c_long, zero_mul] at hpack_nat ⊢
        have hr : ((24 * ∑ X ∈ D', (X ∩ B₀).card.choose 4 : ℕ) : ℝ) ≤
            ((B₀.card ^ 4 + ((a - 2) * (a - 3)) * ℬ.card * B₀.card ^ 2 : ℕ) : ℝ) := by exact_mod_cast hpack_nat
        conv at hr => rhs; rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
        exact hr
      · simp only [hlt40, ↓reduceIte, c_long] at hpack_nat ⊢
        have hr : ((24 * ∑ X ∈ D', (X ∩ B₀).card.choose 4 : ℕ) : ℝ) ≤
            ((B₀.card ^ 4 + ((a - 2) * (a - 3)) * ℬ.card * B₀.card ^ 2 +
              (min cap 299) ^ 4 * (D'.card + (ql - 1).choose 2) : ℕ) : ℝ) := by exact_mod_cast hpack_nat
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hr
    have hc_long_nn : 0 ≤ c_long := by
      by_cases h : cap < 40
      · simp [c_long, h]
      · simp only [c_long, h, ↓reduceIte]; exact pow_nonneg (Nat.cast_nonneg _) 4
    exact quartic_jensen_compare hN_r hNn_r hy_pos hhp_pos hD'_pos hB₀_pos_r
      (Nat.cast_nonneg _) hc_long_nn (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hb_up hB₀_lo hD'_up hs_lo hq_scaled hz_pos hmargin
      (fun μ hμ3 hμeq => sum_pow_four_sub_three_ge D' (fun X => (X ∩ B₀).card) hμ3
        (by rw [hμeq, mul_div_cancel₀ _ (ne_of_gt hD'_pos)]; exact hsum_res_nat))
      hpack_r

/-! ## 4. Cubic cell contradiction (`0.02 n ≤ b < 0.12 n`) and tiny cubic (`b < 0.02 n`) -/

/-- Mid-cubic range contradiction (`l * n ≤ b ≤ u * n`): if every rank-2 line has size `≤ cap`,
`z = S - 2 * H_val / (l * N) > 0`, and `max 1 (cap - 1) < N * z^3 / H_val^2`, then `False`. -/
theorem cubic_cell_contradiction (q : RankThreeQuotient D ℬ s) {N n : ℕ}
    (hN_pos : 0 < N) (hNn : N ≤ n)
    {l u S H_val : ℝ} (hl_pos : 0 < l) (hlu : u < S) (hH_pos : 0 < H_val)
    (hb_lo : l * (n : ℝ) ≤ (ℬ.card : ℝ)) (hb_up : (ℬ.card : ℝ) ≤ u * (n : ℝ))
    (hs_lo : S * (n : ℝ) ≤ (s : ℝ)) (hh_up : (D.card : ℝ) ≤ H_val * (n : ℝ))
    {cap : ℕ}
    (hcap_cond : H_val - l < ((cap : ℝ) + 1) * (S - u))
    (hz_pos : 0 < S - 2 * H_val / (l * (N : ℝ)))
    (hmargin : ((max 1 (cap - 1) : ℕ) : ℝ) <
      (N : ℝ) * (S - 2 * H_val / (l * (N : ℝ))) ^ 3 / H_val ^ 2) :
    False := by
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hNn
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hb_pos : (0 : ℝ) < (ℬ.card : ℝ) := by nlinarith only [hl_pos, hn_r, hb_lo]
  have hℬne : ℬ.Nonempty := card_pos.1 (by exact_mod_cast hb_pos)
  have hh_pos : (0 : ℝ) < (D.card : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hℬne
    have hf := (q.freq x₀ hx₀).trans (card_filter_le _ _)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have hu_nn : 0 ≤ u := by nlinarith only [hb_up, hb_pos, hn_r]
      nlinarith only [hlu, hu_nn, hs_lo, hn_r]
    have : (s : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hf
    linarith
  have hline_cap : ∀ L ∈ D, chainRank D L = 2 → L.card ≤ cap := fun L hL hrL =>
    line_card_le_cap q hn_pos hlu hb_lo hb_up hs_lo hh_up hcap_cond hL hrL
  set z : ℝ := S - 2 * H_val / (l * (N : ℝ))
  set μ : ℝ := (ℬ.card : ℝ) * (s : ℝ) / (D.card : ℝ)
  have hsum_card : (D.card : ℝ) * μ ≤ ∑ X ∈ D, (X.card : ℝ) := by
    have hnat : ℬ.card * s ≤ ∑ X ∈ D, X.card := by
      calc ℬ.card * s = ∑ _x ∈ ℬ, s := by simp
        _ ≤ ∑ x ∈ ℬ, pointOccurs D x := sum_le_sum q.freq
        _ = ∑ X ∈ D, (ℬ ∩ X).card := point_double_count D ℬ
        _ = ∑ X ∈ D, X.card := sum_congr rfl fun X hX => by rw [inter_eq_right.2 (q.subset X hX)]
    have hr : (ℬ.card : ℝ) * (s : ℝ) ≤ ∑ X ∈ D, (X.card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    have hEq : (D.card : ℝ) * μ = (ℬ.card : ℝ) * (s : ℝ) := mul_div_cancel₀ _ (ne_of_gt hh_pos)
    linarith
  have hμ_ge : (ℬ.card : ℝ) / (D.card : ℝ) * (z * (n : ℝ)) ≤ μ - 2 := by
    have h1 : (D.card : ℝ) / (ℬ.card : ℝ) ≤ H_val / l := by
      rw [div_le_div_iff₀ hb_pos hl_pos]; nlinarith only [hh_up, hb_lo, hl_pos, hH_pos, hn_r]
    have h1' : 2 * (D.card : ℝ) / (ℬ.card : ℝ) ≤ 2 * H_val / l := by
      rw [mul_div_assoc, mul_div_assoc]; linarith only [h1]
    have h2 : 2 * (D.card : ℝ) / (ℬ.card : ℝ) ≤ 2 * H_val / (l * (N : ℝ)) * (n : ℝ) := by
      have h3 : 2 * H_val / l ≤ 2 * H_val / (l * (N : ℝ)) * (n : ℝ) := by
        have hrew : 2 * H_val / (l * (N : ℝ)) * (n : ℝ) = (2 * H_val / l) * ((n : ℝ) / (N : ℝ)) := by
          rw [div_mul_eq_div_div, div_mul_eq_mul_div, mul_div_assoc]
        rw [hrew]
        have hnn : 0 ≤ 2 * H_val / l := by positivity
        have hge1 : 1 ≤ (n : ℝ) / (N : ℝ) := (one_le_div hN_r).2 hNn_r
        nlinarith only [hnn, hge1]
      linarith only [h1', h3]
    have h3 : z * (n : ℝ) ≤ (s : ℝ) - 2 * (D.card : ℝ) / (ℬ.card : ℝ) := by
      have hrew : z * (n : ℝ) = S * (n : ℝ) - 2 * H_val / (l * (N : ℝ)) * (n : ℝ) := by dsimp only [z]; ring
      linarith only [hrew, hs_lo, h2]
    have hrew_μ : μ - 2 = (ℬ.card : ℝ) / (D.card : ℝ) * ((s : ℝ) - 2 * (D.card : ℝ) / (ℬ.card : ℝ)) := by
      dsimp only [μ]; field_simp
    rw [hrew_μ]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hμ2 : 2 ≤ μ := by
    have : 0 < (ℬ.card : ℝ) / (D.card : ℝ) * (z * (n : ℝ)) := by positivity
    linarith only [hμ_ge, this]
  have hjensen := sum_pow_three_sub_two_ge D Finset.card hμ2 hsum_card
  have hup_nat := q.cubic_triple_sum_le hline_cap
  have hup_r : ∑ X ∈ D, (6 * (X.card.choose 3 : ℝ)) ≤ (ℬ.card : ℝ) ^ 3 * ((max 1 (cap - 1) : ℕ) : ℝ) := by
    have h1 : (6 * ∑ X ∈ D, X.card.choose 3 : ℕ) = ∑ X ∈ D, (6 * X.card.choose 3) := by rw [mul_sum]
    have h2 : ((∑ X ∈ D, (6 * X.card.choose 3) : ℕ) : ℝ) ≤ ((ℬ.card ^ 3 * max 1 (cap - 1) : ℕ) : ℝ) := by
      exact_mod_cast h1 ▸ hup_nat
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at h2
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2
  have hlow_b3 : (ℬ.card : ℝ) ^ 3 * ((N : ℝ) * z ^ 3 / H_val ^ 2) ≤
      (D.card : ℝ) * (μ - 2) ^ 3 := by
    have hp3 : ((ℬ.card : ℝ) / (D.card : ℝ) * (z * (n : ℝ))) ^ 3 ≤ (μ - 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hμ_ge 3
    have h1 : (D.card : ℝ) * ((ℬ.card : ℝ) / (D.card : ℝ) * (z * (n : ℝ))) ^ 3 ≤
        (D.card : ℝ) * (μ - 2) ^ 3 := mul_le_mul_of_nonneg_left hp3 (by positivity)
    have hrew : (D.card : ℝ) * ((ℬ.card : ℝ) / (D.card : ℝ) * (z * (n : ℝ))) ^ 3 =
        (ℬ.card : ℝ) ^ 3 * ((n : ℝ) ^ 3 * z ^ 3 / (D.card : ℝ) ^ 2) := by field_simp
    have hD2 : (D.card : ℝ) ^ 2 ≤ (H_val * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hh_up 2
    have h2 : (N : ℝ) * z ^ 3 / H_val ^ 2 ≤ (n : ℝ) ^ 3 * z ^ 3 / (D.card : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hz3 : 0 ≤ z ^ 3 := by positivity
      have hN2 : (N : ℝ) * (D.card : ℝ) ^ 2 ≤ (n : ℝ) * (H_val * (n : ℝ)) ^ 2 :=
        mul_le_mul hNn_r hD2 (by positivity) (by positivity)
      nlinarith only [hN2, hz3]
    have h3 : (ℬ.card : ℝ) ^ 3 * ((N : ℝ) * z ^ 3 / H_val ^ 2) ≤
        (ℬ.card : ℝ) ^ 3 * ((n : ℝ) ^ 3 * z ^ 3 / (D.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hcomb : (ℬ.card : ℝ) ^ 3 * ((N : ℝ) * z ^ 3 / H_val ^ 2) ≤
      (ℬ.card : ℝ) ^ 3 * ((max 1 (cap - 1) : ℕ) : ℝ) := hlow_b3.trans (hjensen.trans hup_r)
  have hfinal := le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (ℬ.card : ℝ) ^ 3)
  linarith

/-- Tiny-cubic range contradiction (`b < 0.02 n`): using `2 * s ≤ b^2` to force `212 ≤ b`,
the `j = 47` overlap bound `h ≤ (47 T / 46 + 47 / 100) n = H_tiny * n`, and exact falling-cube
Jensen vs cubic triple packing. -/
theorem tiny_cubic_contradiction (q : RankThreeQuotient D ℬ s) (hℬne : ℬ.Nonempty)
    {N n : ℕ} (hN_pos : 0 < N) (hNn : N ≤ n)
    {T S : ℝ} (hS_gt : (1 / 50 : ℝ) < S)
    (hb_up : (ℬ.card : ℝ) ≤ (1 / 50 : ℝ) * (n : ℝ))
    (hs_lo : S * (n : ℝ) ≤ (s : ℝ))
    (hoverlap : ∀ j : ℕ, 2 ≤ j → j ≤ ℬ.card →
      (D.card : ℝ) ≤ (j : ℝ) * T * (n : ℝ) / ((j : ℝ) - 1) + (j : ℝ) * (ℬ.card : ℝ) / 2)
    (hb211 : (211 : ℝ) ^ 2 < 2 * S * (N : ℝ))
    (hv2 : 2 < 211 * S / (47 * T / 46 + 47 / 100))
    (hmargin : (47 * T / 46 + 47 / 100) ^ 3 <
      (N : ℝ) * S ^ 3 * (S - 1 / 50) *
        (1 - 1 / (211 * S / (47 * T / 46 + 47 / 100))) *
        (1 - 2 / (211 * S / (47 * T / 46 + 47 / 100)))) :
    False := by
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hn_r : (0 : ℝ) < (n : ℝ) := by linarith
  have hS_pos : 0 < S := by linarith
  have hs_ge2 : 2 ≤ s := by
    have : (2 : ℝ) < (s : ℝ) := by nlinarith only [hb211, hs_lo, hNn_r, hS_pos]
    exact_mod_cast (le_of_lt this)
  have h2s_b2 := q.two_mul_s_le_sq_card hs_ge2 hℬne
  have hb_gt211 : 211 < ℬ.card := by
    by_contra hle; push Not at hle
    have h1 : 2 * s ≤ 211 * 211 := h2s_b2.trans (Nat.mul_le_mul hle hle)
    have h2 : 2 * (s : ℝ) ≤ (211 : ℝ) ^ 2 := by
      have : ((2 * s : ℕ) : ℝ) ≤ ((211 * 211 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    nlinarith only [h2, hs_lo, hb211, hNn_r, hS_pos]
  -- Apply `j = 47` overlap bound.
  set H_tiny : ℝ := 47 * T / 46 + 47 / 100
  have hh_up : (D.card : ℝ) ≤ H_tiny * (n : ℝ) := by
    have h47 := hoverlap 47 (by decide) (by omega)
    norm_num at h47
    have hrew : H_tiny * (n : ℝ) = 47 * T * (n : ℝ) / 46 + 47 * ((1 / 50 : ℝ) * (n : ℝ)) / 2 := by
      dsimp only [H_tiny]; ring
    linarith
  have hh_pos : (0 : ℝ) < (D.card : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hℬne
    have hf := (q.freq x₀ hx₀).trans (card_filter_le _ _)
    have : (s : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hf
    have : (0 : ℝ) < (s : ℝ) := by nlinarith only [hs_lo, hS_pos, hn_r]
    linarith
  have hH_pos : 0 < H_tiny := by nlinarith only [hh_pos, hh_up, hn_r]
  have hb_pos : (0 : ℝ) < (ℬ.card : ℝ) := by exact_mod_cast (by omega : 0 < ℬ.card)
  -- Average block size `μ = b * s / h ≥ v := 211 * S / H_tiny > 2`.
  set v : ℝ := 211 * S / H_tiny
  set μ : ℝ := (ℬ.card : ℝ) * (s : ℝ) / (D.card : ℝ)
  have hv_le_μ : v ≤ μ := by
    dsimp only [v, μ]
    rw [div_le_div_iff₀ hH_pos hh_pos]
    have hb211_r : (211 : ℝ) ≤ (ℬ.card : ℝ) := by exact_mod_cast (by omega : 211 ≤ ℬ.card)
    have h1 : 211 * S * (H_tiny * (n : ℝ)) ≤ (ℬ.card : ℝ) * (s : ℝ) * H_tiny := by
      have h2 : 211 * (S * (n : ℝ)) ≤ (ℬ.card : ℝ) * (s : ℝ) :=
        mul_le_mul hb211_r hs_lo (by positivity) (by positivity)
      nlinarith only [h2, hH_pos]
    nlinarith only [h1, hh_up, hS_pos]
  have hμ2 : 2 ≤ μ := by linarith
  have hsum_card : (D.card : ℝ) * μ ≤ ∑ X ∈ D, (X.card : ℝ) := by
    have hnat : ℬ.card * s ≤ ∑ X ∈ D, X.card := by
      calc ℬ.card * s = ∑ _x ∈ ℬ, s := by simp
        _ ≤ ∑ x ∈ ℬ, pointOccurs D x := sum_le_sum q.freq
        _ = ∑ X ∈ D, (ℬ ∩ X).card := point_double_count D ℬ
        _ = ∑ X ∈ D, X.card := sum_congr rfl fun X hX => by rw [inter_eq_right.2 (q.subset X hX)]
    have hr : (ℬ.card : ℝ) * (s : ℝ) ≤ ∑ X ∈ D, (X.card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hnat
    have hEq : (D.card : ℝ) * μ = (ℬ.card : ℝ) * (s : ℝ) := mul_div_cancel₀ _ (ne_of_gt hh_pos)
    linarith
  have hjensen := sum_falling_cube_ge D Finset.card hμ2 hsum_card
  -- Upper bound via `q.cubic_triple_sum_le` with `Lmax := D.card / (s - ℬ.card)`.
  have hsb_pos_r : (0 : ℝ) < (s : ℝ) - (ℬ.card : ℝ) := by nlinarith only [hs_lo, hb_up, hS_gt, hn_r]
  have hsb_pos : 0 < s - ℬ.card := by
    have hlt : ℬ.card < s := by exact_mod_cast (by linarith : (ℬ.card : ℝ) < (s : ℝ))
    omega
  set Lmax : ℕ := D.card / (s - ℬ.card)
  have hLmax : ∀ L ∈ D, chainRank D L = 2 → L.card ≤ Lmax := by
    intro L hL hrL
    have hquad := q.line_length_quad_bound hL hrL
    have h1 : L.card * (s - ℬ.card) ≤ D.card := by
      have : L.card * (s - ℬ.card) + L.card * ℬ.card = L.card * s := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    exact (Nat.le_div_iff_mul_le hsb_pos).2 h1
  have hup_nat := q.cubic_triple_sum_le hLmax
  have hmax_le : ((max 1 (Lmax - 1) : ℕ) : ℝ) ≤ (D.card : ℝ) / ((s : ℝ) - (ℬ.card : ℝ)) := by
    have hsb_cast : ((s - ℬ.card : ℕ) : ℝ) = (s : ℝ) - (ℬ.card : ℝ) :=
      Nat.cast_sub (by omega : ℬ.card ≤ s)
    have hL_le : (Lmax : ℝ) ≤ (D.card : ℝ) / ((s : ℝ) - (ℬ.card : ℝ)) := by
      rw [le_div_iff₀ hsb_pos_r, ← hsb_cast]
      exact_mod_cast Nat.div_mul_le_self D.card (s - ℬ.card)
    have h1_le : (1 : ℝ) ≤ (D.card : ℝ) / ((s : ℝ) - (ℬ.card : ℝ)) := by
      rw [le_div_iff₀ hsb_pos_r]
      obtain ⟨x₀, hx₀⟩ := hℬne
      have hf := (q.freq x₀ hx₀).trans (card_filter_le _ _)
      have : (s : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hf
      linarith
    by_cases h1 : Lmax ≤ 1
    · have hm : max 1 (Lmax - 1) = 1 := by omega
      rw [hm]; push_cast; exact h1_le
    · have hm : max 1 (Lmax - 1) = Lmax - 1 := by omega
      rw [hm]
      have : ((Lmax - 1 : ℕ) : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast Nat.sub_le Lmax 1
      linarith
  have hup_r : ∑ X ∈ D, (6 * (X.card.choose 3 : ℝ)) ≤
      (ℬ.card : ℝ) ^ 3 * ((D.card : ℝ) / ((s : ℝ) - (ℬ.card : ℝ))) := by
    have h1 : (6 * ∑ X ∈ D, X.card.choose 3 : ℕ) = ∑ X ∈ D, (6 * X.card.choose 3) := by rw [mul_sum]
    have h2 : ((∑ X ∈ D, (6 * X.card.choose 3) : ℕ) : ℝ) ≤ ((ℬ.card ^ 3 * max 1 (Lmax - 1) : ℕ) : ℝ) := by
      exact_mod_cast h1 ▸ hup_nat
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at h2
    have h2' : ∑ X ∈ D, (6 * (X.card.choose 3 : ℝ)) ≤ (ℬ.card : ℝ) ^ 3 * ((max 1 (Lmax - 1) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2
    exact h2'.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
  -- Combine Jensen and upper bound: `N * S^3 * (S - 1/50) * (1 - 1/v) * (1 - 2/v) ≤ H_tiny^3`.
  have hcomb : μ * (μ - 1) * (μ - 2) ≤ (ℬ.card : ℝ) ^ 3 / ((s : ℝ) - (ℬ.card : ℝ)) := by
    have h1 : (D.card : ℝ) * (μ * (μ - 1) * (μ - 2)) ≤
        (D.card : ℝ) * ((ℬ.card : ℝ) ^ 3 / ((s : ℝ) - (ℬ.card : ℝ))) := by
      have hrew : (D.card : ℝ) * ((ℬ.card : ℝ) ^ 3 / ((s : ℝ) - (ℬ.card : ℝ))) =
          (ℬ.card : ℝ) ^ 3 * ((D.card : ℝ) / ((s : ℝ) - (ℬ.card : ℝ))) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 hh_pos
  have hv_pos : 0 < v := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hf1 : 1 - 1 / v ≤ 1 - 1 / μ := by
    have := one_div_le_one_div_of_le hv_pos hv_le_μ; linarith
  have hf2 : 1 - 2 / v ≤ 1 - 2 / μ := by
    have := one_div_le_one_div_of_le hv_pos hv_le_μ
    have hrew1 : 2 / μ = 2 * (1 / μ) := by ring
    have hrew2 : 2 / v = 2 * (1 / v) := by ring
    linarith
  have h1v_pos : 0 < 1 - 1 / v := by rw [sub_pos, div_lt_one hv_pos]; linarith
  have h2v_pos : 0 < 1 - 2 / v := by rw [sub_pos, div_lt_one hv_pos]; linarith
  have hfac_le : (1 - 1 / v) * (1 - 2 / v) ≤ (1 - 1 / μ) * (1 - 2 / μ) :=
    mul_le_mul hf1 hf2 (le_of_lt h2v_pos) (by linarith)
  have hμ_rew : μ * (μ - 1) * (μ - 2) = μ ^ 3 * ((1 - 1 / μ) * (1 - 2 / μ)) := by field_simp
  have hstep1 : μ ^ 3 * ((1 - 1 / v) * (1 - 2 / v)) ≤ (ℬ.card : ℝ) ^ 3 / ((s : ℝ) - (ℬ.card : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hfac_le (by positivity : 0 ≤ μ ^ 3)
    linarith
  have hstep2 : (s : ℝ) ^ 3 * ((s : ℝ) - (ℬ.card : ℝ)) * ((1 - 1 / v) * (1 - 2 / v)) ≤ (D.card : ℝ) ^ 3 := by
    have hrew : μ ^ 3 = (ℬ.card : ℝ) ^ 3 * ((s : ℝ) ^ 3 / (D.card : ℝ) ^ 3) := by dsimp only [μ]; field_simp
    rw [hrew] at hstep1
    have hcancel : (s : ℝ) ^ 3 / (D.card : ℝ) ^ 3 * ((1 - 1 / v) * (1 - 2 / v)) ≤ 1 / ((s : ℝ) - (ℬ.card : ℝ)) := by
      rw [mul_assoc, div_eq_mul_one_div ((ℬ.card : ℝ) ^ 3)] at hstep1
      exact le_of_mul_le_mul_left hstep1 (by positivity)
    have hden : (0 : ℝ) < (D.card : ℝ) ^ 3 * ((s : ℝ) - (ℬ.card : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcancel (le_of_lt hden)
    have hL : (s : ℝ) ^ 3 / (D.card : ℝ) ^ 3 * ((1 - 1 / v) * (1 - 2 / v)) *
        ((D.card : ℝ) ^ 3 * ((s : ℝ) - (ℬ.card : ℝ))) =
        (s : ℝ) ^ 3 * ((s : ℝ) - (ℬ.card : ℝ)) * ((1 - 1 / v) * (1 - 2 / v)) := by field_simp
    have hR : 1 / ((s : ℝ) - (ℬ.card : ℝ)) * ((D.card : ℝ) ^ 3 * ((s : ℝ) - (ℬ.card : ℝ))) = (D.card : ℝ) ^ 3 := by
      field_simp
    linarith
  have hs3_lo : (S * (n : ℝ)) ^ 3 ≤ (s : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hs_lo 3
  have hsb_lo : (S - 1 / 50) * (n : ℝ) ≤ (s : ℝ) - (ℬ.card : ℝ) := by linarith
  have hD3_up : (D.card : ℝ) ^ 3 ≤ (H_tiny * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hh_up 3
  have hprod_lo : (S * (n : ℝ)) ^ 3 * ((S - 1 / 50) * (n : ℝ)) * ((1 - 1 / v) * (1 - 2 / v)) ≤
      (H_tiny * (n : ℝ)) ^ 3 := by
    have h1 : (S * (n : ℝ)) ^ 3 * ((S - 1 / 50) * (n : ℝ)) ≤ (s : ℝ) ^ 3 * ((s : ℝ) - (ℬ.card : ℝ)) :=
      mul_le_mul hs3_lo hsb_lo (by nlinarith only [hS_gt, hn_r]) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 - 1 / v) * (1 - 2 / v))
    linarith
  have hrew_n3 : (S * (n : ℝ)) ^ 3 * ((S - 1 / 50) * (n : ℝ)) * ((1 - 1 / v) * (1 - 2 / v)) =
      (n : ℝ) ^ 3 * ((n : ℝ) * S ^ 3 * (S - 1 / 50) * (1 - 1 / v) * (1 - 2 / v)) := by ring
  have hrew_H3 : (H_tiny * (n : ℝ)) ^ 3 = (n : ℝ) ^ 3 * H_tiny ^ 3 := by ring
  rw [hrew_n3, hrew_H3] at hprod_lo
  have hcancel3 := le_of_mul_le_mul_left hprod_lo (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)
  have hNn_final : (N : ℝ) * S ^ 3 * (S - 1 / 50) * (1 - 1 / v) * (1 - 2 / v) ≤
      (n : ℝ) * S ^ 3 * (S - 1 / 50) * (1 - 1 / v) * (1 - 2 / v) := by
    have hpos : 0 ≤ S ^ 3 * (S - 1 / 50) * (1 - 1 / v) * (1 - 2 / v) := by
      have : 0 < S - 1 / 50 := by linarith
      positivity
    nlinarith only [hNn_r, hpos]
  linarith

end QuotientAnalysis

end ProjectedGeometry

end FranklHeightSixRestrictions
