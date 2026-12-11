import MathProofs.Erdos86.Barriers.SubgroupConcentration
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-!
# Ruzsa's analogue of Freiman's theorem over `𝔽₂`

Green and Sanders open their §4 with Ruzsa's theorem: a set `A` with `|A + A| ≤ K |A|` is
contained in a subgroup of size at most `K² 2^{K⁴} |A|`, which "could be used as it is" in place
of their Proposition 4.1, at the cost of one more exponential in the final bound. This file proves
it in the two-set form that the Balog–Szemerédi–Gowers theorem feeds it
(`card_spanSub_le_of_card_add_le`): if `|X + B| ≤ K |X|` and `K⁴ |X| ≤ L |B|`, the span of `B` has
at most `2^L K² |X|` elements. With `X = B` this is Ruzsa's bound with `2^{⌈K⁴⌉}` for `2^{K⁴}`
(`card_spanSub_le_of_doubling`).

By the Plünnecke–Ruzsa inequality, `|4B| ≤ K⁴ |X| ≤ L |B|` and `|2B| ≤ K² |X|`. So, by Ruzsa's
covering lemma, at most `L` translates `f + (B − B)`, `f ∈ F`, cover `3B`. Over `𝔽₂`,
`B − B = B + B`, and by induction every subset sum of `B` lies in `span F + (B + B)`.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Over `𝔽₂`, subtraction is addition. -/
lemma sub_eq_add_V (x y : V ι) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (add_self_V y)]

omit [DecidableEq ι] in
/-- Over `𝔽₂`, `A − B = A + B`. -/
lemma finset_sub_eq_add (A B : Finset (V ι)) : A - B = A + B := by
  ext x
  simp only [mem_sub, mem_add, sub_eq_add_V]

omit [DecidableEq ι] in
/-- **Plünnecke–Ruzsa**: `|nB| ≤ Kⁿ |X|` when `|X + B| ≤ K |X|`. -/
lemma card_nsmul_le {X B : Finset (V ι)} (hX : X.Nonempty) {K : ℝ}
    (hK : ((X + B).card : ℝ) ≤ K * X.card) (n : ℕ) :
    ((n • B).card : ℝ) ≤ K ^ n * X.card := by
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have h := (NNRat.cast_le (K := ℝ)).2 (pluennecke_ruzsa_inequality_nsmul_add hX B n)
  push_cast at h
  calc ((n • B).card : ℝ) ≤ (((X + B).card : ℝ) / X.card) ^ n * X.card := h
    _ ≤ K ^ n * X.card := by
        gcongr
        rw [div_le_iff₀ hXpos]
        exact hK

/-- **Ruzsa's theorem over `𝔽₂`**, two-set form: if `|X + B| ≤ K |X|` and `K⁴ |X| ≤ L |B|`, the
span of `B` has at most `2^L K² |X|` elements. -/
theorem card_spanSub_le_of_card_add_le {X B : Finset (V ι)} (hX : X.Nonempty) (hB : B.Nonempty)
    {K : ℝ} {L : ℕ} (hK : ((X + B).card : ℝ) ≤ K * X.card) (hL : K ^ 4 * X.card ≤ L * B.card) :
    ((spanSub B).carrier.card : ℝ) ≤ 2 ^ L * (K ^ 2 * X.card) := by
  have e2 : (2 • B : Finset (V ι)) = B + B := two_nsmul B
  have e4 : (4 • B : Finset (V ι)) = B + B + B + B := by
    rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl, succ_nsmul, succ_nsmul, succ_nsmul,
      succ_nsmul, zero_nsmul, zero_add]
  have h2 : ((B + B).card : ℝ) ≤ K ^ 2 * X.card := by
    have h := card_nsmul_le hX hK 2
    rwa [e2] at h
  have h4 : ((B + B + B + B).card : ℝ) ≤ L * B.card := by
    have h := card_nsmul_le hX hK 4
    rw [e4] at h
    exact h.trans hL
  -- Ruzsa covering: `3B ⊆ F + (B + B)` with `|F| ≤ L`
  obtain ⟨F, -, hFcard, hcover⟩ := ruzsa_covering_add hB h4
  rw [finset_sub_eq_add] at hcover
  -- every subset sum of `B` lies in `span F + (B + B)`
  have key : ∀ S : Finset (V ι), S ⊆ B → ∑ x ∈ S, x ∈ (spanSub F).carrier + (B + B) := by
    intro S
    refine Finset.induction_on S (fun _ => ?_) (fun b S hb ih hS => ?_)
    · obtain ⟨a, ha⟩ := hB
      refine mem_add.2 ⟨0, (spanSub F).zero_mem, a + a, add_mem_add ha ha, ?_⟩
      rw [sum_empty, add_self_V, zero_add]
    · obtain ⟨f, hf, u, hu, hfu⟩ := mem_add.1 (ih ((subset_insert b S).trans hS))
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_add.1 hu
      have h3 : a₁ + a₂ + b ∈ B + B + B :=
        add_mem_add (add_mem_add ha₁ ha₂) (hS (mem_insert_self b S))
      obtain ⟨f', hf', w, hw, hfw⟩ := mem_add.1 (hcover h3)
      refine mem_add.2 ⟨f + f', (spanSub F).add_mem _ hf _ (subset_spanSub F hf'), w, hw, ?_⟩
      rw [sum_insert hb, ← hfu, add_assoc f f' w, hfw]
      abel
  have hspan : (spanSub B).carrier ⊆ (spanSub F).carrier + (B + B) := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_spanSub.1 hx
    exact key S hS
  have hFle : F.card ≤ L := by exact_mod_cast hFcard
  have hspanF : ((spanSub F).carrier.card : ℝ) ≤ 2 ^ L := by
    have h := (card_spanSub_le F).trans (Nat.pow_le_pow_right (by norm_num) hFle)
    exact_mod_cast h
  calc ((spanSub B).carrier.card : ℝ) ≤ ((spanSub F).carrier + (B + B)).card := by
        exact_mod_cast card_le_card hspan
    _ ≤ ((spanSub F).carrier.card : ℝ) * (B + B).card := by exact_mod_cast card_add_le
    _ ≤ 2 ^ L * (K ^ 2 * X.card) := mul_le_mul hspanF h2 (Nat.cast_nonneg _) (by positivity)

/-- **Ruzsa's theorem over `𝔽₂`** (Green–Sanders §4): a set with `|A + A| ≤ K |A|` spans a subgroup
with at most `2^{⌈K⁴⌉} K² |A|` elements. -/
theorem card_spanSub_le_of_doubling {A : Finset (V ι)} (hA : A.Nonempty) {K : ℝ}
    (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ((spanSub A).carrier.card : ℝ) ≤ 2 ^ ⌈K ^ 4⌉₊ * (K ^ 2 * A.card) :=
  card_spanSub_le_of_card_add_le hA hA hK
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))

end MathProofs.Erdos86.Barriers.GreenSanders
