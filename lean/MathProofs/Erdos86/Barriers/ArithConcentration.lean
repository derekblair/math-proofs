import MathProofs.Erdos86.Barriers.ArithEnergy
import MathProofs.Erdos86.Barriers.RuzsaSpan

/-!
# Green–Sanders, Lemma 5.3

`arithConnectedConcentration` proves `ArithConnectedConcentration`, the qualitative form of
Green–Sanders Lemma 5.3 (numbering of arXiv:math/0605524v2): an `m`-arithmetically connected
`A ⊆ 𝔽₂^κ` with `0 ∉ A` has a `c(m)`-fraction of its elements in a subgroup `H` in which it has
density at least `c(m)`.

The proof is theirs, with Ruzsa's theorem in place of their Proposition 4.1, as their §4 allows.
If `|A| < 2^{m+1}`, the span of one element of `A` will do. Otherwise `A` has additive energy at
least `|A|³ / 4^{m+1}` (`energy_of_arithConnected`), the Balog–Szemerédi–Gowers theorem gives
`A', B' ⊆ A` of proportional size with `|A' + B'| ≤ K |A'|`, and the span `H` of `B'` contains
`B' ⊆ A ∩ H` and has at most `2^L K² |A|` elements (`card_spanSub_le_of_card_add_le`,
`exists_sub_of_energy`). Here `K` and `L` are `2^{O(m)}`, so `A ∩ H` is a `2^{-O(m)}`-fraction of
`A` and a `2^{-2^{O(m)}}`-fraction of `H`; Green and Sanders get `2^{-2^{Cm}}` and `2^{-Cm}`.
Only the qualitative statement is used (by `concentration`).
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Large energy concentrates on a subgroup**: if `Σ_d r_A(d)² ≥ 2τ |A|³`, some subgroup `H`
contains at least `τ |A| / 4` elements of `A` and has at most `2^L K² |A|` elements, whenever
`K τ¹¹ ≥ 73728` and `L ≥ 4 K⁴ / τ`. -/
theorem exists_sub_of_energy {A : Finset (V ι)} (hA : A.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hE : 2 * τ * (A.card : ℝ) ^ 3 ≤ ∑ d, (repr2 A d : ℝ) ^ 2) {K : ℝ}
    (hK : 73728 ≤ K * τ ^ 11) {L : ℕ} (hL : K ^ 4 * (4 / τ) ≤ L) :
    ∃ H : Sub ι, τ / 4 * A.card ≤ (A ∩ H.carrier).card ∧
      (H.carrier.card : ℝ) ≤ 2 ^ L * (K ^ 2 * A.card) := by
  have hnA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hτ11 : 0 < τ ^ 11 := by positivity
  have hKpos : 0 < K := lt_of_mul_lt_mul_right (by rw [zero_mul]; linarith) hτ11.le
  obtain ⟨D, hD, hDE⟩ := exists_popular_sums (by positivity : 0 < 2 * τ) hE
  have e : 2 * τ / 2 = τ := by ring
  rw [e] at hD hDE
  obtain ⟨A', hA', B', hB', hA'c, hB'c, hsum⟩ := balog_szemeredi_gowers hA hτ hD hDE
  have hA'pos : (0 : ℝ) < A'.card := lt_of_lt_of_le (by positivity) hA'c
  have hB'pos : (0 : ℝ) < B'.card := lt_of_lt_of_le (by positivity) hB'c
  have hA'ne : A'.Nonempty := card_pos.1 (by exact_mod_cast hA'pos)
  have hB'ne : B'.Nonempty := card_pos.1 (by exact_mod_cast hB'pos)
  have hA'le : (A'.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hA'
  -- `|A' + B'| ≤ K |A'|`
  have hdoub : ((A' + B').card : ℝ) ≤ K * A'.card := by
    have h1 : τ ^ 9 * ((A' + B').card : ℝ) ≤ 6144 * A.card := by linarith
    have h2 : τ ^ 2 * (A.card : ℝ) ≤ 12 * A'.card := by linarith
    have h3 : τ ^ 11 * ((A' + B').card : ℝ) ≤ τ ^ 11 * (K * A'.card) :=
      calc τ ^ 11 * ((A' + B').card : ℝ) = τ ^ 2 * (τ ^ 9 * ((A' + B').card : ℝ)) := by ring
        _ ≤ τ ^ 2 * (6144 * A.card) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6144 * (τ ^ 2 * A.card) := by ring
        _ ≤ 6144 * (12 * A'.card) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 73728 * A'.card := by ring
        _ ≤ K * τ ^ 11 * A'.card := mul_le_mul_of_nonneg_right hK hA'pos.le
        _ = τ ^ 11 * (K * A'.card) := by ring
    exact le_of_mul_le_mul_left h3 hτ11
  -- `K⁴ |A'| ≤ L |B'|`
  have hspread : K ^ 4 * A'.card ≤ L * B'.card := by
    have hK4 : 0 ≤ K ^ 4 := by positivity
    have hAB : (A.card : ℝ) ≤ 4 / τ * B'.card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
      linarith
    calc K ^ 4 * (A'.card : ℝ) ≤ K ^ 4 * A.card := mul_le_mul_of_nonneg_left hA'le hK4
      _ ≤ K ^ 4 * (4 / τ * B'.card) := mul_le_mul_of_nonneg_left hAB hK4
      _ = K ^ 4 * (4 / τ) * B'.card := by ring
      _ ≤ L * B'.card := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)
  refine ⟨spanSub B', ?_, ?_⟩
  · have hsub : B' ⊆ A ∩ (spanSub B').carrier := subset_inter hB' (subset_spanSub B')
    calc τ / 4 * A.card ≤ B'.card := hB'c
      _ ≤ (A ∩ (spanSub B').carrier).card := by exact_mod_cast card_le_card hsub
  · calc ((spanSub B').carrier.card : ℝ) ≤ 2 ^ L * (K ^ 2 * A'.card) :=
        card_spanSub_le_of_card_add_le hA'ne hB'ne hdoub hspread
      _ ≤ 2 ^ L * (K ^ 2 * A.card) := by gcongr

/-- **Green–Sanders, Lemma 5.3**, qualitative form: an `m`-arithmetically connected set `A` with
`0 ∉ A` has a `c(m)`-fraction of its elements in a subgroup in which it has density at least
`c(m)`. -/
theorem arithConnectedConcentration : ArithConnectedConcentration := by
  intro m
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 1 / ((2 : ℝ) ^ (m + 1)) ^ 2 / 2 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 73728 / τ ^ 11 := ⟨_, rfl⟩
  have hK : 73728 ≤ K * τ ^ 11 := by rw [hKdef, div_mul_cancel₀ _ (by positivity)]
  have hKpos : 0 < K := by rw [hKdef]; positivity
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈K ^ 4 * (4 / τ)⌉₊ := ⟨_, rfl⟩
  have hL : K ^ 4 * (4 / τ) ≤ L := by rw [hLdef]; exact Nat.le_ceil _
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (τ / 4 / (2 ^ L * K ^ 2)) (min (τ / 4) (1 / 2 ^ (m + 1))) :=
    ⟨_, rfl⟩
  have hc1 : c ≤ τ / 4 / (2 ^ L * K ^ 2) := by rw [hcdef]; exact min_le_left _ _
  have hc2 : c ≤ τ / 4 := by rw [hcdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ 1 / 2 ^ (m + 1) := by rw [hcdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcpos : 0 < c := by rw [hcdef]; positivity
  refine ⟨c, hcpos, fun κ _ _ A hA h0 hAC => ?_⟩
  have hnA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  by_cases hsmall : (A.card : ℝ) < 2 ^ (m + 1)
  · -- a small set: the span of one of its elements
    obtain ⟨a, ha⟩ := hA
    have h1 : (1 : ℝ) ≤ (A ∩ (spanSub {a}).carrier).card := by
      have hmem : a ∈ A ∩ (spanSub {a}).carrier :=
        mem_inter.2 ⟨ha, subset_spanSub {a} (mem_singleton_self a)⟩
      exact_mod_cast card_pos.2 ⟨a, hmem⟩
    have hH : ((spanSub {a}).carrier.card : ℝ) ≤ 2 := by
      have h := card_spanSub_le ({a} : Finset (V κ))
      rw [card_singleton, pow_one] at h
      exact_mod_cast h
    have h2m : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      rw [pow_succ]
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      linarith
    refine ⟨spanSub {a}, ?_, ?_⟩
    · calc c * A.card ≤ 1 / 2 ^ (m + 1) * A.card := mul_le_mul_of_nonneg_right hc3 hnA.le
        _ ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
            exact hsmall.le
        _ ≤ _ := h1
    · calc c * ((spanSub {a}).carrier.card : ℝ) ≤ 1 / 2 ^ (m + 1) * 2 :=
          mul_le_mul hc3 hH (Nat.cast_nonneg _) (by positivity)
        _ ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
            exact h2m
        _ ≤ _ := h1
  · -- a large set: energy, Balog–Szemerédi–Gowers and Ruzsa
    have hE := energy_of_arithConnected h0 hAC (not_lt.1 hsmall)
    have hE' : 2 * τ * (A.card : ℝ) ^ 3 ≤ ∑ d, (repr2 A d : ℝ) ^ 2 := by
      have hX : (0 : ℝ) < ((2 : ℝ) ^ (m + 1)) ^ 2 := by positivity
      rw [show 2 * τ * (A.card : ℝ) ^ 3 = (A.card : ℝ) ^ 3 / ((2 : ℝ) ^ (m + 1)) ^ 2 by
        rw [hτdef]; ring, div_le_iff₀ hX]
      linarith
    obtain ⟨H, hH1, hH2⟩ := exists_sub_of_energy hA hτ hE' hK hL
    have hpos : (0 : ℝ) < 2 ^ L * K ^ 2 := by positivity
    refine ⟨H, (mul_le_mul_of_nonneg_right hc2 hnA.le).trans hH1, ?_⟩
    calc c * (H.carrier.card : ℝ) ≤ τ / 4 / (2 ^ L * K ^ 2) * (2 ^ L * (K ^ 2 * A.card)) :=
          mul_le_mul hc1 hH2 (Nat.cast_nonneg _) (by positivity)
      _ = τ / 4 * A.card := by field_simp
      _ ≤ _ := hH1

end MathProofs.Erdos86.Barriers.GreenSanders
