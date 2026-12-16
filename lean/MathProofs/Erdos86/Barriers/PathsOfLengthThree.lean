import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Paths of length three in a dense bipartite graph

The graph-theoretic half of the Balog–Szemerédi–Gowers theorem. If a relation `r` between finite
sets `A` and `B` holds for at least `δ |A| |B|` pairs, there are `A' ⊆ A` and `B' ⊆ B` with
`|A'| ≥ δ² |A| / 12` and `|B'| ≥ δ |B| / 4` such that any `a ∈ A'` and `b ∈ B'` are joined by at
least `δ⁶ |A| |B| / 6144` paths `a — b₁ — a₁ — b` (`paths_of_length_three`).

The proof is the usual dependent random choice, with the random vertex replaced by averaging:

* `card_filter_high_degree`: the vertices `A₁` of degree at least `δ |B| / 2` number at least
  `δ |A| / 2`;
* `exists_good_vertex`: by Cauchy–Schwarz some `b₀` has a neighbourhood `U` in `A₁` with
  `|U|² ≥ δ² |A₁|² / 8` in which at most `ε |U|²` pairs have fewer than `θ |B|` common neighbours
  (`ε = δ / 16`, `θ = δ³ / 128`);
* `card_filter_le_half`: `A'`, the vertices of `U` in at most `2 ε |U|` such pairs, is half of `U`;
* `card_filter_many_nbrs`: `B'`, the vertices with at least `δ |U| / 4` neighbours in `U`, has at
  least `δ |B| / 4` elements;
* `paths_ge`: each good neighbour `a₁ ∈ U` of `b` gives `θ |B|` paths from `a` to `b`.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset

/-- An indicator is nonnegative. -/
lemma boole_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

/-- An indicator is at most one. -/
lemma boole_le_one (p : Prop) [Decidable p] : (if p then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

/-- **Half of `U` is good**: if `Σ_{x ∈ U} f x ≤ ε |U|²` with `f ≥ 0`, at least half of `U` has
`f x ≤ 2 ε |U|`. -/
lemma card_filter_le_half {γ : Type} {U : Finset γ} {f : γ → ℝ} (hf : ∀ x, 0 ≤ f x) {ε : ℝ}
    (hε : 0 < ε) (hU : 0 < U.card) (hsum : ∑ x ∈ U, f x ≤ ε * (U.card : ℝ) ^ 2) :
    (U.card : ℝ) / 2 ≤ (U.filter fun x => f x ≤ 2 * ε * U.card).card := by
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hrest : ((U.filter fun x => ¬ f x ≤ 2 * ε * U.card).card : ℝ) * (2 * ε * U.card) ≤
      ε * (U.card : ℝ) ^ 2 := by
    calc ((U.filter fun x => ¬ f x ≤ 2 * ε * U.card).card : ℝ) * (2 * ε * U.card)
        = ∑ _x ∈ U.filter (fun x => ¬ f x ≤ 2 * ε * U.card), 2 * ε * (U.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ U.filter (fun x => ¬ f x ≤ 2 * ε * U.card), f x :=
          sum_le_sum fun x hx => (not_le.1 (mem_filter.1 hx).2).le
      _ ≤ ∑ x ∈ U, f x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hf x
      _ ≤ ε * (U.card : ℝ) ^ 2 := hsum
  have hrest' : ((U.filter fun x => ¬ f x ≤ 2 * ε * U.card).card : ℝ) ≤ U.card / 2 := by
    have h2 : ε * (U.card : ℝ) ^ 2 = U.card / 2 * (2 * ε * U.card) := by ring
    rw [h2] at hrest
    exact le_of_mul_le_mul_right hrest (by positivity)
  have hsplit : ((U.filter fun x => f x ≤ 2 * ε * U.card).card : ℝ) +
      ((U.filter fun x => ¬ f x ≤ 2 * ε * U.card).card : ℝ) = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := U) (fun x => f x ≤ 2 * ε * U.card)
  linarith

variable {α β : Type} (r : α → β → Prop) [∀ a b, Decidable (r a b)]

/-- The degree of `a` in `B`. -/
noncomputable def deg (B : Finset β) (a : α) : ℝ := ∑ b ∈ B, if r a b then (1 : ℝ) else 0

/-- The number of common neighbours of `x` and `y` in `B`. -/
noncomputable def codeg (B : Finset β) (x y : α) : ℝ :=
  ∑ b ∈ B, if r x b ∧ r y b then (1 : ℝ) else 0

/-- A degree is at most `|B|`. -/
lemma deg_le (B : Finset β) (a : α) : deg r B a ≤ B.card := by
  calc deg r B a ≤ ∑ _b ∈ B, (1 : ℝ) := sum_le_sum fun b _ => boole_le_one _
    _ = B.card := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- A codegree is nonnegative. -/
lemma codeg_nonneg (B : Finset β) (x y : α) : 0 ≤ codeg r B x y :=
  sum_nonneg fun _ _ => boole_nonneg _

/-- **High-degree vertices**: at least `δ |A| / 2` vertices of `A` have degree `≥ δ |B| / 2`. -/
lemma card_filter_high_degree {A : Finset α} {B : Finset β} (hB : B.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) (he : δ * A.card * B.card ≤ ∑ a ∈ A, deg r B a) :
    δ / 2 * A.card ≤ (A.filter fun a => δ / 2 * B.card ≤ deg r B a).card := by
  have hnB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hsplit := sum_filter_add_sum_filter_not A (fun a => δ / 2 * B.card ≤ deg r B a) (deg r B)
  have hlow : ∑ a ∈ A.filter (fun a => ¬ δ / 2 * B.card ≤ deg r B a), deg r B a ≤
      A.card * (δ / 2 * B.card) := by
    calc ∑ a ∈ A.filter (fun a => ¬ δ / 2 * B.card ≤ deg r B a), deg r B a
        ≤ ∑ _a ∈ A.filter (fun a => ¬ δ / 2 * B.card ≤ deg r B a), δ / 2 * (B.card : ℝ) :=
          sum_le_sum fun a ha => (not_le.1 (mem_filter.1 ha).2).le
      _ = (A.filter (fun a => ¬ δ / 2 * B.card ≤ deg r B a)).card * (δ / 2 * B.card) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ A.card * (δ / 2 * B.card) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  have hhigh : ∑ a ∈ A.filter (fun a => δ / 2 * B.card ≤ deg r B a), deg r B a ≤
      (A.filter fun a => δ / 2 * B.card ≤ deg r B a).card * B.card := by
    calc ∑ a ∈ A.filter (fun a => δ / 2 * B.card ≤ deg r B a), deg r B a
        ≤ ∑ _a ∈ A.filter (fun a => δ / 2 * B.card ≤ deg r B a), (B.card : ℝ) :=
          sum_le_sum fun a _ => deg_le r B a
      _ = (A.filter fun a => δ / 2 * B.card ≤ deg r B a).card * B.card := by
          rw [sum_const, nsmul_eq_mul]
  have h : δ / 2 * A.card * B.card ≤
      (A.filter fun a => δ / 2 * B.card ≤ deg r B a).card * B.card := by
    linarith
  exact le_of_mul_le_mul_right h hnB

/-- **Averaging over `B`** (dependent random choice): some `b₀ ∈ B` has a neighbourhood `U` in
`A₁` with `|U|² ≥ δ² |A₁|² / 8` containing at most `ε |U|²` pairs with fewer than `θ |B|` common
neighbours, where `θ = ε δ² / 8`. -/
lemma exists_good_vertex {A₁ : Finset α} {B : Finset β} (hB : B.Nonempty) {δ ε θ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hθε : θ = ε * δ ^ 2 / 8)
    (hdeg : ∀ a ∈ A₁, δ / 2 * B.card ≤ deg r B a) :
    ∃ b₀ ∈ B, δ ^ 2 * (A₁.card : ℝ) ^ 2 / 8 ≤ ((A₁.filter (r · b₀)).card : ℝ) ^ 2 ∧
      (∑ x ∈ A₁, ∑ y ∈ A₁, if r x b₀ ∧ r y b₀ ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0)
        ≤ ε * ((A₁.filter (r · b₀)).card : ℝ) ^ 2 := by
  have hnB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hθ0 : 0 ≤ θ := by rw [hθε]; positivity
  obtain ⟨u, hu⟩ : ∃ f : β → ℝ, ∀ b, f b = ((A₁.filter (r · b)).card : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ f : β → ℝ, ∀ b, f b = ∑ x ∈ A₁, ∑ y ∈ A₁,
      if r x b ∧ r y b ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have hsum_u : ∑ b ∈ B, u b = ∑ x ∈ A₁, deg r B x := by
    simp only [hu, deg, ← sum_boole]
    exact sum_comm
  have hsum_Φ : ∑ b ∈ B, Φ b ≤ (A₁.card : ℝ) ^ 2 * (θ * B.card) := by
    have h1 : ∑ b ∈ B, Φ b = ∑ x ∈ A₁, ∑ y ∈ A₁, ∑ b ∈ B,
        if r x b ∧ r y b ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0 := by
      simp only [hΦ]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    have h2 : ∀ x y,
        (∑ b ∈ B, if r x b ∧ r y b ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0) ≤
          θ * B.card := by
      intro x y
      by_cases hxy : codeg r B x y < θ * B.card
      · calc (∑ b ∈ B, if r x b ∧ r y b ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0)
            = codeg r B x y := sum_congr rfl fun b _ => by simp only [hxy, and_true]
          _ ≤ θ * B.card := hxy.le
      · calc (∑ b ∈ B, if r x b ∧ r y b ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0)
            = 0 := sum_eq_zero fun b _ => by simp only [hxy, and_false, ite_false]
          _ ≤ θ * B.card := by positivity
    calc ∑ b ∈ B, Φ b
        = ∑ x ∈ A₁, ∑ y ∈ A₁, ∑ b ∈ B,
            if r x b ∧ r y b ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0 := h1
      _ ≤ ∑ _x ∈ A₁, ∑ _y ∈ A₁, θ * (B.card : ℝ) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => h2 x y
      _ = (A₁.card : ℝ) ^ 2 * (θ * B.card) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hcs : (∑ b ∈ B, u b) ^ 2 ≤ B.card * ∑ b ∈ B, u b ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsum_u_low : A₁.card * (δ / 2 * B.card) ≤ ∑ b ∈ B, u b := by
    rw [hsum_u]
    calc (A₁.card : ℝ) * (δ / 2 * B.card) = ∑ _a ∈ A₁, δ / 2 * (B.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A₁, deg r B a := sum_le_sum hdeg
  have hsq_low : δ ^ 2 * A₁.card ^ 2 * B.card / 4 ≤ ∑ b ∈ B, u b ^ 2 := by
    have h0 : 0 ≤ (A₁.card : ℝ) * (δ / 2 * B.card) := by positivity
    have h1 : ((A₁.card : ℝ) * (δ / 2 * B.card)) ^ 2 ≤ B.card * ∑ b ∈ B, u b ^ 2 :=
      (pow_le_pow_left₀ h0 hsum_u_low 2).trans hcs
    have h2 : (B.card : ℝ) * (δ ^ 2 * A₁.card ^ 2 * B.card / 4) =
        ((A₁.card : ℝ) * (δ / 2 * B.card)) ^ 2 := by ring
    exact le_of_mul_le_mul_left (h2 ▸ h1) hnB
  have hΦε : (∑ b ∈ B, Φ b) / ε ≤ δ ^ 2 * A₁.card ^ 2 * B.card / 8 := by
    rw [div_le_iff₀ hε]
    calc ∑ b ∈ B, Φ b ≤ (A₁.card : ℝ) ^ 2 * (θ * B.card) := hsum_Φ
      _ = δ ^ 2 * A₁.card ^ 2 * B.card / 8 * ε := by rw [hθε]; ring
  have havg : ∑ _b ∈ B, δ ^ 2 * (A₁.card : ℝ) ^ 2 / 8 ≤ ∑ b ∈ B, (u b ^ 2 - Φ b / ε) := by
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← sum_div]
    linarith
  obtain ⟨b₀, hb₀B, hb₀⟩ := exists_le_of_sum_le hB havg
  have hΦ0 : 0 ≤ Φ b₀ := by
    rw [hΦ]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => boole_nonneg _
  have hΦ0' : 0 ≤ Φ b₀ / ε := div_nonneg hΦ0 hε.le
  refine ⟨b₀, hb₀B, ?_, ?_⟩
  · rw [← hu]
    linarith
  · rw [← hΦ, ← hu]
    have h1 : Φ b₀ / ε ≤ u b₀ ^ 2 := by
      have : 0 ≤ δ ^ 2 * (A₁.card : ℝ) ^ 2 / 8 := by positivity
      linarith
    rw [div_le_iff₀ hε] at h1
    linarith

/-- **Many neighbours in `U`**: if every vertex of `U` has degree `≥ δ |B| / 2`, at least
`δ |B| / 4` vertices of `B` have at least `δ |U| / 4` neighbours in `U`. -/
lemma card_filter_many_nbrs {U : Finset α} {B : Finset β} {δ : ℝ} (hδ : 0 < δ) (hU : 0 < U.card)
    (hdeg : ∀ a ∈ U, δ / 2 * B.card ≤ deg r B a) :
    δ / 4 * B.card ≤ (B.filter fun b => δ * U.card / 4 ≤ ((U.filter (r · b)).card : ℝ)).card := by
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU
  obtain ⟨w, hw⟩ : ∃ f : β → ℝ, ∀ b, f b = ((U.filter (r · b)).card : ℝ) := ⟨_, fun _ => rfl⟩
  have hw_le : ∀ b, w b ≤ U.card := fun b => by
    rw [hw]
    exact_mod_cast card_filter_le _ _
  have hsum_w : ∑ b ∈ B, w b = ∑ x ∈ U, deg r B x := by
    simp only [hw, deg, ← sum_boole]
    exact sum_comm
  have hlow : U.card * (δ / 2 * B.card) ≤ ∑ b ∈ B, w b := by
    rw [hsum_w]
    calc (U.card : ℝ) * (δ / 2 * B.card) = ∑ _a ∈ U, δ / 2 * (B.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ U, deg r B a := sum_le_sum hdeg
  have hsplit := sum_filter_add_sum_filter_not B (fun b => δ * U.card / 4 ≤ w b) w
  have hsmall : ∑ b ∈ B.filter (fun b => ¬ δ * U.card / 4 ≤ w b), w b ≤
      B.card * (δ * U.card / 4) := by
    calc ∑ b ∈ B.filter (fun b => ¬ δ * U.card / 4 ≤ w b), w b
        ≤ ∑ _b ∈ B.filter (fun b => ¬ δ * U.card / 4 ≤ w b), δ * (U.card : ℝ) / 4 :=
          sum_le_sum fun b hb => (not_le.1 (mem_filter.1 hb).2).le
      _ = (B.filter (fun b => ¬ δ * U.card / 4 ≤ w b)).card * (δ * U.card / 4) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ B.card * (δ * U.card / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  have hbig : ∑ b ∈ B.filter (fun b => δ * U.card / 4 ≤ w b), w b ≤
      (B.filter fun b => δ * U.card / 4 ≤ w b).card * U.card := by
    calc ∑ b ∈ B.filter (fun b => δ * U.card / 4 ≤ w b), w b
        ≤ ∑ _b ∈ B.filter (fun b => δ * U.card / 4 ≤ w b), (U.card : ℝ) :=
          sum_le_sum fun b _ => hw_le b
      _ = (B.filter fun b => δ * U.card / 4 ≤ w b).card * U.card := by
          rw [sum_const, nsmul_eq_mul]
  have h : δ / 4 * B.card * U.card ≤ (B.filter fun b => δ * U.card / 4 ≤ w b).card * U.card := by
    linarith
  have e : (B.filter fun b => δ * U.card / 4 ≤ w b) =
      B.filter fun b => δ * U.card / 4 ≤ ((U.filter (r · b)).card : ℝ) := by
    simp only [hw]
  rw [← e]
  exact le_of_mul_le_mul_right h hUpos

/-- **Counting paths**: each `a₁ ∈ U ⊆ A` adjacent to `b` with at least `θ |B|` common neighbours
with `a` gives `θ |B|` paths `a — b₁ — a₁ — b`. -/
lemma paths_ge {A U : Finset α} {B : Finset β} (hUA : U ⊆ A) {θ c : ℝ} (hθ : 0 ≤ θ) {a : α}
    {b : β} (hc : c ≤ ∑ a₁ ∈ U, if r a₁ b ∧ θ * B.card ≤ codeg r B a a₁ then (1 : ℝ) else 0) :
    θ * B.card * c ≤ ∑ a₁ ∈ A, ∑ b₁ ∈ B, if r a₁ b ∧ r a b₁ ∧ r a₁ b₁ then (1 : ℝ) else 0 := by
  have hinner : ∀ a₁, (∑ b₁ ∈ B, if r a₁ b ∧ r a b₁ ∧ r a₁ b₁ then (1 : ℝ) else 0) =
      if r a₁ b then codeg r B a a₁ else 0 := by
    intro a₁
    by_cases h : r a₁ b
    · simp only [h, true_and, ite_true, codeg]
    · simp only [h, false_and, ite_false, sum_const_zero]
  have hθB : 0 ≤ θ * (B.card : ℝ) := by positivity
  calc θ * B.card * c
      ≤ θ * B.card * ∑ a₁ ∈ U, if r a₁ b ∧ θ * B.card ≤ codeg r B a a₁ then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left hc hθB
    _ = ∑ a₁ ∈ U, if r a₁ b ∧ θ * B.card ≤ codeg r B a a₁ then θ * (B.card : ℝ) else 0 := by
        rw [mul_sum]
        exact sum_congr rfl fun a₁ _ => by split_ifs <;> simp
    _ ≤ ∑ a₁ ∈ U, if r a₁ b then codeg r B a a₁ else 0 := by
        refine sum_le_sum fun a₁ _ => ?_
        by_cases h1 : r a₁ b
        · by_cases h2 : θ * B.card ≤ codeg r B a a₁
          · simp only [h1, h2, and_self, ite_true]
          · simp only [h1, h2, and_false, ite_false, ite_true]
            exact codeg_nonneg r B a a₁
        · simp only [h1, false_and, ite_false, le_refl]
    _ ≤ ∑ a₁ ∈ A, if r a₁ b then codeg r B a a₁ else 0 := by
        refine sum_le_sum_of_subset_of_nonneg hUA fun a₁ _ _ => ?_
        split_ifs
        · exact codeg_nonneg r B a a₁
        · exact le_rfl
    _ = ∑ a₁ ∈ A, ∑ b₁ ∈ B, if r a₁ b ∧ r a b₁ ∧ r a₁ b₁ then (1 : ℝ) else 0 :=
        sum_congr rfl fun a₁ _ => (hinner a₁).symm

/-- **Paths of length three.** -/
theorem paths_of_length_three {A : Finset α} {B : Finset β} (hA : A.Nonempty) (hB : B.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (he : δ * A.card * B.card ≤ ∑ a ∈ A, ∑ b ∈ B, if r a b then (1 : ℝ) else 0) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, δ ^ 2 / 12 * A.card ≤ A'.card ∧ δ / 4 * B.card ≤ B'.card ∧
      ∀ a ∈ A', ∀ b ∈ B', δ ^ 6 / 6144 * A.card * B.card ≤
        ∑ a₁ ∈ A, ∑ b₁ ∈ B, if r a₁ b ∧ r a b₁ ∧ r a₁ b₁ then (1 : ℝ) else 0 := by
  have hnA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hnB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  -- the vertices of large degree
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Finset α, A₁ = A.filter fun a => δ / 2 * B.card ≤ deg r B a :=
    ⟨_, rfl⟩
  have hA₁A : A₁ ⊆ A := by rw [hA₁]; exact filter_subset _ _
  have hdegA₁ : ∀ a ∈ A₁, δ / 2 * B.card ≤ deg r B a := fun a ha => by
    rw [hA₁] at ha
    exact (mem_filter.1 ha).2
  have hA₁card : δ / 2 * A.card ≤ A₁.card := by
    rw [hA₁]
    exact card_filter_high_degree r hB hδ he
  -- the vertex `b₀` and its neighbourhood `U`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ / 16 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ ^ 3 / 128 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hθpos : 0 < θ := by rw [hθ]; positivity
  obtain ⟨b₀, -, hU2, hΦ⟩ :=
    exists_good_vertex r hB hδ hεpos (by rw [hθ, hε]; ring) hdegA₁ (θ := θ)
  obtain ⟨U, hU⟩ : ∃ U : Finset α, U = A₁.filter (r · b₀) := ⟨_, rfl⟩
  rw [← hU] at hU2 hΦ
  have hUA₁ : U ⊆ A₁ := by rw [hU]; exact filter_subset _ _
  have hU_low : δ * A₁.card / 3 ≤ U.card := by
    have h1 : (δ * A₁.card / 3) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
      have : 0 ≤ δ ^ 2 * (A₁.card : ℝ) ^ 2 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) two_ne_zero).1 h1
  have hU_low' : δ ^ 2 * A.card / 6 ≤ U.card := by nlinarith
  have hUpos : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hU_low'
  have hUpos' : 0 < U.card := by exact_mod_cast hUpos
  -- the bad partners of `x` in `U`
  obtain ⟨bad, hbad⟩ : ∃ f : α → ℝ,
      ∀ x, f x = ∑ y ∈ U, if codeg r B x y < θ * B.card then (1 : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have hbad0 : ∀ x, 0 ≤ bad x := fun x => by
    rw [hbad]
    exact sum_nonneg fun y _ => boole_nonneg _
  have hsum_bad : ∑ x ∈ U, bad x = ∑ x ∈ A₁, ∑ y ∈ A₁,
      if r x b₀ ∧ r y b₀ ∧ codeg r B x y < θ * B.card then (1 : ℝ) else 0 := by
    rw [hU, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [hbad, hU, sum_filter]
    by_cases hx : r x b₀
    · simp only [hx, true_and, ite_true]
      exact sum_congr rfl fun y _ => by by_cases hy : r y b₀ <;> simp [hy]
    · simp only [hx, false_and, ite_false, sum_const_zero]
  -- `A'` and `B'`
  obtain ⟨A', hA'⟩ : ∃ A' : Finset α, A' = U.filter fun x => bad x ≤ 2 * ε * U.card := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Finset β,
      B' = B.filter fun b => δ * U.card / 4 ≤ ((U.filter (r · b)).card : ℝ) := ⟨_, rfl⟩
  have hA'card : (U.card : ℝ) / 2 ≤ A'.card := by
    rw [hA']
    exact card_filter_le_half hbad0 hεpos hUpos' (hsum_bad ▸ hΦ)
  have hB'card : δ / 4 * B.card ≤ B'.card := by
    rw [hB']
    exact card_filter_many_nbrs r hδ hUpos' fun a ha => hdegA₁ a (hUA₁ ha)
  refine ⟨A', ?_, B', ?_, by linarith, hB'card, ?_⟩
  · rw [hA']
    exact (filter_subset _ _).trans (hUA₁.trans hA₁A)
  · rw [hB']
    exact filter_subset _ _
  -- counting paths
  intro a ha b hb
  have hab : bad a ≤ 2 * ε * U.card := by
    rw [hA'] at ha
    exact (mem_filter.1 ha).2
  have hbb : δ * U.card / 4 ≤ ((U.filter (r · b)).card : ℝ) := by
    rw [hB'] at hb
    exact (mem_filter.1 hb).2
  have hgood : δ * U.card / 8 ≤
      ∑ a₁ ∈ U, if r a₁ b ∧ θ * B.card ≤ codeg r B a a₁ then (1 : ℝ) else 0 := by
    have h1 : ((U.filter (r · b)).card : ℝ) ≤
        (∑ a₁ ∈ U, if r a₁ b ∧ θ * B.card ≤ codeg r B a a₁ then (1 : ℝ) else 0) + bad a := by
      rw [hbad, ← sum_boole, ← sum_add_distrib]
      refine sum_le_sum fun a₁ _ => ?_
      by_cases h1 : r a₁ b <;> by_cases h2 : θ * B.card ≤ codeg r B a a₁
      · simp [h1, h2, not_lt.2 h2]
      · simp [h1, h2, not_le.1 h2]
      · simp [h1, not_lt.2 h2]
      · simp [h1, not_le.1 h2]
    have h4 : 2 * ε * (U.card : ℝ) = δ * U.card / 8 := by rw [hε]; ring
    linarith
  calc δ ^ 6 / 6144 * A.card * B.card
      ≤ θ * B.card * (δ * U.card / 8) := by
        rw [hθ]
        have hB0 : 0 ≤ δ ^ 3 / 128 * (B.card : ℝ) * (δ / 8) := by positivity
        nlinarith
    _ ≤ ∑ a₁ ∈ A, ∑ b₁ ∈ B, if r a₁ b ∧ r a b₁ ∧ r a₁ b₁ then (1 : ℝ) else 0 :=
        paths_ge r (hUA₁.trans hA₁A) hθpos.le hgood

end MathProofs.Erdos86.Barriers.GreenSanders
