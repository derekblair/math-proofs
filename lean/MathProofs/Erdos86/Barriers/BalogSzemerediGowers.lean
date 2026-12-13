import MathProofs.Erdos86.Barriers.WalshFourier
import MathProofs.Erdos86.Barriers.PathsOfLengthThree
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The Balog–Szemerédi–Gowers theorem over `𝔽₂`

`repr2 A d = #{a ∈ A : a + d ∈ A}` counts the representations `d = a + b` with `a, b ∈ A`, and
`Σ_d repr2 A d ^ 2` is the additive energy of `A`.

* `exists_popular_sums`: if the energy is at least `c |A|³`, the sums with at least `c |A| / 2`
  representations carry at least `c |A|² / 2` of the ordered pairs of `A`;
* `balog_szemeredi_gowers`: from popular sums with parameter `τ`, there are `A', B' ⊆ A` with
  `|A'| ≥ τ² |A| / 12`, `|B'| ≥ τ |A| / 4` and `τ⁹ |A' + B'| ≤ 6144 |A|`;
* `balog_szemeredi_gowers_energy`: the same from energy at least `c |A|³`, with `τ = c / 2`.

For `a ∈ A'` and `b ∈ B'`, each of the at least `τ⁶ |A|² / 6144` paths `a — b₁ — a₁ — b` in the
graph of popular sums (`paths_of_length_three`) writes `a + b = d₁ + d₂ + d₃` with the popular
sums `(d₁, d₂, d₃) = (a + b₁, a₁ + b₁, a₁ + b)`, and distinct paths give distinct triples. Each
triple accounts for at least `(τ |A|)³` of the `|A|⁶` sextuples of `A`, and distinct elements of
`A' + B'` account for distinct sextuples.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of representations `d = a + b` with `a, b ∈ A`. -/
def repr2 (A : Finset (V ι)) (d : V ι) : ℕ := (A.filter fun a => a + d ∈ A).card

omit [DecidableEq ι] in
/-- A sum has at most `|A|` representations. -/
lemma repr2_le (A : Finset (V ι)) (d : V ι) : repr2 A d ≤ A.card := card_filter_le _ _

/-- Translating the summation variable. -/
lemma sum_add_left {M : Type} [AddCommMonoid M] (a : V ι) (g : V ι → M) :
    ∑ d, g (a + d) = ∑ d, g d :=
  Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl

/-- The representation counts add up to `|A|²`. -/
lemma sum_repr2 (A : Finset (V ι)) : ∑ d, (repr2 A d : ℝ) = (A.card : ℝ) ^ 2 := by
  calc ∑ d, (repr2 A d : ℝ) = ∑ d, ∑ a ∈ A, if a + d ∈ A then (1 : ℝ) else 0 := by
        simp only [repr2, sum_boole]
    _ = ∑ a ∈ A, ∑ d, if a + d ∈ A then (1 : ℝ) else 0 := sum_comm
    _ = ∑ _a ∈ A, (A.card : ℝ) := sum_congr rfl fun a _ => by
        calc ∑ d, (if a + d ∈ A then (1 : ℝ) else 0) = ∑ d, (if d ∈ A then (1 : ℝ) else 0) :=
              sum_add_left a fun z => if z ∈ A then (1 : ℝ) else 0
          _ = A.card := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
    _ = (A.card : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, sq]

omit [DecidableEq ι] in
/-- `#{v ∈ X : u + v ∈ Y} = #{d ∈ Y : u + d ∈ X}`, by the involution `v ↦ u + v`. -/
lemma card_filter_add_mem_comm (u : V ι) (X Y : Finset (V ι)) :
    (X.filter fun v => u + v ∈ Y).card = (Y.filter fun d => u + d ∈ X).card := by
  have hinv : ∀ v : V ι, u + (u + v) = v := fun v => by rw [← add_assoc, add_self_V, zero_add]
  refine card_nbij' (u + ·) (u + ·) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter] at hv ⊢
    exact ⟨hv.2, by rw [hinv]; exact hv.1⟩
  · intro d hd
    simp only [coe_filter] at hd ⊢
    exact ⟨hd.2, by rw [hinv]; exact hd.1⟩
  · intro v _
    exact hinv v
  · intro d _
    exact hinv d

/-- **Popular sums.** If `Σ_d r_A(d)² ≥ c |A|³`, the sums with at least `c |A| / 2`
representations carry at least `c |A|² / 2` of the ordered pairs of `A`. -/
theorem exists_popular_sums {A : Finset (V ι)} {c : ℝ} (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤ ∑ d, (repr2 A d : ℝ) ^ 2) :
    ∃ D : Finset (V ι), (∀ d ∈ D, c / 2 * A.card ≤ repr2 A d) ∧
      c / 2 * (A.card : ℝ) ^ 2 ≤ ∑ u ∈ A, ∑ v ∈ A, if u + v ∈ D then (1 : ℝ) else 0 := by
  obtain ⟨D, hD⟩ : ∃ D : Finset (V ι), D = univ.filter fun d => c / 2 * A.card ≤ repr2 A d :=
    ⟨_, rfl⟩
  refine ⟨D, fun d hd => by rw [hD] at hd; exact (mem_filter.1 hd).2, ?_⟩
  have hedges : ∑ u ∈ A, ∑ v ∈ A, (if u + v ∈ D then (1 : ℝ) else 0) =
      ∑ d ∈ D, (repr2 A d : ℝ) := by
    calc ∑ u ∈ A, ∑ v ∈ A, (if u + v ∈ D then (1 : ℝ) else 0)
        = ∑ u ∈ A, ((D.filter fun d => u + d ∈ A).card : ℝ) := by
          refine sum_congr rfl fun u _ => ?_
          rw [sum_boole, card_filter_add_mem_comm]
      _ = ∑ u ∈ A, ∑ d ∈ D, if u + d ∈ A then (1 : ℝ) else 0 := by simp only [sum_boole]
      _ = ∑ d ∈ D, ∑ u ∈ A, if u + d ∈ A then (1 : ℝ) else 0 := sum_comm
      _ = ∑ d ∈ D, (repr2 A d : ℝ) := by simp only [repr2, sum_boole]
  rw [hedges]
  have hsplit := sum_filter_add_sum_filter_not univ (fun d => c / 2 * A.card ≤ repr2 A d)
    fun d => (repr2 A d : ℝ) ^ 2
  have h1 : ∑ d ∈ univ.filter (fun d => c / 2 * A.card ≤ repr2 A d), (repr2 A d : ℝ) ^ 2 ≤
      A.card * ∑ d ∈ D, (repr2 A d : ℝ) := by
    rw [← hD, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast repr2_le A d) (Nat.cast_nonneg _)
  have h2 : ∑ d ∈ univ.filter (fun d => ¬ c / 2 * A.card ≤ repr2 A d), (repr2 A d : ℝ) ^ 2 ≤
      c / 2 * A.card * (A.card : ℝ) ^ 2 := by
    calc ∑ d ∈ univ.filter (fun d => ¬ c / 2 * A.card ≤ repr2 A d), (repr2 A d : ℝ) ^ 2
        ≤ ∑ d ∈ univ.filter (fun d => ¬ c / 2 * A.card ≤ repr2 A d),
            c / 2 * A.card * (repr2 A d : ℝ) := by
          refine sum_le_sum fun d hd => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (not_le.1 (mem_filter.1 hd).2).le (Nat.cast_nonneg _)
      _ ≤ ∑ d, c / 2 * A.card * (repr2 A d : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => by positivity
      _ = c / 2 * A.card * (A.card : ℝ) ^ 2 := by rw [← mul_sum, sum_repr2]
  have h3 : A.card * (c / 2 * (A.card : ℝ) ^ 2) ≤ A.card * ∑ d ∈ D, (repr2 A d : ℝ) := by
    nlinarith
  rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).eq_or_lt with h0 | hpos
  · calc c / 2 * (A.card : ℝ) ^ 2 = 0 := by rw [← h0]; ring
      _ ≤ ∑ d ∈ D, (repr2 A d : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact le_of_mul_le_mul_left h3 hpos

/-- **The Balog–Szemerédi–Gowers theorem** over `𝔽₂`, from popular sums: if every `d ∈ D` has at
least `τ |A|` representations and at least `τ |A|²` ordered pairs of `A` sum into `D`, there are
`A', B' ⊆ A` with `|A'| ≥ τ² |A| / 12`, `|B'| ≥ τ |A| / 4` and `τ⁹ |A' + B'| ≤ 6144 |A|`. -/
theorem balog_szemeredi_gowers {A D : Finset (V ι)} (hA : A.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hD : ∀ d ∈ D, τ * A.card ≤ repr2 A d)
    (hE : τ * (A.card : ℝ) ^ 2 ≤ ∑ u ∈ A, ∑ v ∈ A, if u + v ∈ D then (1 : ℝ) else 0) :
    ∃ A' ⊆ A, ∃ B' ⊆ A, τ ^ 2 / 12 * A.card ≤ A'.card ∧ τ / 4 * A.card ≤ B'.card ∧
      τ ^ 9 / 6144 * ((A' + B').card : ℝ) ≤ A.card := by
  have hnA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  obtain ⟨A', hA', B', hB', hA'c, hB'c, hpaths⟩ :=
    paths_of_length_three (fun u v => u + v ∈ D) hA hA hτ (by rw [mul_assoc, ← sq]; exact hE)
  refine ⟨A', hA', B', hB', hA'c, hB'c, ?_⟩
  have hR0 : ∀ d, (0 : ℝ) ≤ repr2 A d := fun d => Nat.cast_nonneg _
  -- `T s` weighs the triples of popular sums with sum `s` by their numbers of sextuples
  obtain ⟨T, hT⟩ : ∃ T : V ι → ℝ, ∀ s, T s =
      ∑ t ∈ (D ×ˢ D).filter (fun t => t.1 + t.2 + s ∈ D),
        (repr2 A t.1 : ℝ) * repr2 A t.2 * repr2 A (t.1 + t.2 + s) := ⟨_, fun _ => rfl⟩
  have hT0 : ∀ s, 0 ≤ T s := fun s => by
    rw [hT]
    exact sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hR0 _) (hR0 _)) (hR0 _)
  have hsumD : ∑ d ∈ D, (repr2 A d : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    rw [← sum_repr2 A]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ D) fun d _ _ => hR0 d
  have hupper : ∑ s, T s ≤ (A.card : ℝ) ^ 6 := by
    have h1 : ∑ s, T s = ∑ t ∈ D ×ˢ D,
        (repr2 A t.1 : ℝ) * repr2 A t.2 * ∑ d ∈ D, (repr2 A d : ℝ) := by
      simp only [hT, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      calc (∑ s, if t.1 + t.2 + s ∈ D then
              (repr2 A t.1 : ℝ) * repr2 A t.2 * repr2 A (t.1 + t.2 + s) else 0)
          = ∑ z, if z ∈ D then (repr2 A t.1 : ℝ) * repr2 A t.2 * repr2 A z else 0 :=
            sum_add_left (t.1 + t.2) fun z =>
              if z ∈ D then (repr2 A t.1 : ℝ) * repr2 A t.2 * repr2 A z else 0
        _ = ∑ z ∈ D, (repr2 A t.1 : ℝ) * repr2 A t.2 * repr2 A z := by
            rw [sum_ite_mem, univ_inter]
        _ = (repr2 A t.1 : ℝ) * repr2 A t.2 * ∑ d ∈ D, (repr2 A d : ℝ) := by rw [mul_sum]
    have h2 : ∑ t ∈ D ×ˢ D, (repr2 A t.1 : ℝ) * repr2 A t.2 * ∑ d ∈ D, (repr2 A d : ℝ) =
        (∑ d ∈ D, (repr2 A d : ℝ)) ^ 3 := by
      rw [← sum_mul, sum_product' (f := fun x y => (repr2 A x : ℝ) * repr2 A y), ← sum_mul_sum]
      ring
    have h3 : 0 ≤ ∑ d ∈ D, (repr2 A d : ℝ) := sum_nonneg fun d _ => hR0 d
    rw [h1, h2]
    calc (∑ d ∈ D, (repr2 A d : ℝ)) ^ 3 ≤ ((A.card : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ h3 hsumD 3
      _ = (A.card : ℝ) ^ 6 := by ring
  have hlower : ∀ s ∈ A' + B', (τ * A.card) ^ 3 * (τ ^ 6 / 6144 * A.card * A.card) ≤ T s := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    have hP := hpaths a ha b hb
    have hPcard : (∑ a₁ ∈ A, ∑ b₁ ∈ A,
        if a₁ + b ∈ D ∧ a + b₁ ∈ D ∧ a₁ + b₁ ∈ D then (1 : ℝ) else 0) =
        (((A ×ˢ A).filter fun q => q.1 + b ∈ D ∧ a + q.2 ∈ D ∧ q.1 + q.2 ∈ D).card : ℝ) := by
      rw [← sum_boole, sum_product' (f := fun x y =>
        if x + b ∈ D ∧ a + y ∈ D ∧ x + y ∈ D then (1 : ℝ) else 0)]
    have hinj : ((A ×ˢ A).filter fun q => q.1 + b ∈ D ∧ a + q.2 ∈ D ∧ q.1 + q.2 ∈ D).card ≤
        ((D ×ˢ D).filter fun t => t.1 + t.2 + (a + b) ∈ D).card := by
      refine card_le_card_of_injOn (fun q => (a + q.2, q.1 + q.2)) ?_ ?_
      · intro q hq
        simp only [coe_filter, mem_product] at hq ⊢
        refine ⟨⟨hq.2.2.1, hq.2.2.2⟩, ?_⟩
        have e : a + q.2 + (q.1 + q.2) + (a + b) = q.1 + b := by
          calc a + q.2 + (q.1 + q.2) + (a + b) = q.1 + b + (a + a) + (q.2 + q.2) := by abel
            _ = q.1 + b := by rw [add_self_V, add_self_V, add_zero, add_zero]
        rw [e]
        exact hq.2.1
      · intro q _ q' _ h
        simp only [Prod.mk.injEq] at h
        have h2 : q.2 = q'.2 := add_left_cancel h.1
        rw [h2] at h
        exact Prod.ext (add_right_cancel h.2) h2
    have hTQ : (((D ×ˢ D).filter fun t => t.1 + t.2 + (a + b) ∈ D).card : ℝ) *
        (τ * A.card) ^ 3 ≤ T (a + b) := by
      rw [hT, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun t ht => ?_
      rw [mem_filter, mem_product] at ht
      have hτA : 0 ≤ τ * A.card := by positivity
      calc (τ * A.card) ^ 3 = (τ * A.card) * (τ * A.card) * (τ * A.card) := by ring
        _ ≤ (repr2 A t.1 : ℝ) * repr2 A t.2 * repr2 A (t.1 + t.2 + (a + b)) :=
          mul_le_mul (mul_le_mul (hD _ ht.1.1) (hD _ ht.1.2) hτA (hR0 _)) (hD _ ht.2) hτA
            (mul_nonneg (hR0 _) (hR0 _))
    have hτA3 : 0 ≤ (τ * A.card) ^ 3 := by positivity
    calc (τ * A.card) ^ 3 * (τ ^ 6 / 6144 * A.card * A.card)
        ≤ (τ * A.card) ^ 3 *
            (((A ×ˢ A).filter fun q => q.1 + b ∈ D ∧ a + q.2 ∈ D ∧ q.1 + q.2 ∈ D).card : ℝ) := by
          rw [← hPcard]
          exact mul_le_mul_of_nonneg_left hP hτA3
      _ ≤ (τ * A.card) ^ 3 * (((D ×ˢ D).filter fun t => t.1 + t.2 + (a + b) ∈ D).card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hinj) hτA3
      _ ≤ T (a + b) := by rw [mul_comm]; exact hTQ
  have htotal : ((A' + B').card : ℝ) * ((τ * A.card) ^ 3 * (τ ^ 6 / 6144 * A.card * A.card)) ≤
      (A.card : ℝ) ^ 6 := by
    calc ((A' + B').card : ℝ) * ((τ * A.card) ^ 3 * (τ ^ 6 / 6144 * A.card * A.card))
        = ∑ _s ∈ A' + B', (τ * A.card) ^ 3 * (τ ^ 6 / 6144 * A.card * A.card) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ A' + B', T s := sum_le_sum hlower
      _ ≤ ∑ s, T s := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => hT0 s
      _ ≤ (A.card : ℝ) ^ 6 := hupper
  have h5 : (A.card : ℝ) ^ 5 * (τ ^ 9 / 6144 * ((A' + B').card : ℝ)) ≤
      (A.card : ℝ) ^ 5 * A.card := by
    calc (A.card : ℝ) ^ 5 * (τ ^ 9 / 6144 * ((A' + B').card : ℝ))
        = ((A' + B').card : ℝ) * ((τ * A.card) ^ 3 * (τ ^ 6 / 6144 * A.card * A.card)) := by
          ring
      _ ≤ (A.card : ℝ) ^ 6 := htotal
      _ = (A.card : ℝ) ^ 5 * A.card := by ring
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- **The Balog–Szemerédi–Gowers theorem** over `𝔽₂`: if the additive energy of `A` is at least
`c |A|³`, there are `A', B' ⊆ A` with `|A'| ≥ τ² |A| / 12`, `|B'| ≥ τ |A| / 4` and
`τ⁹ |A' + B'| ≤ 6144 |A|`, where `τ = c / 2`. -/
theorem balog_szemeredi_gowers_energy {A : Finset (V ι)} (hA : A.Nonempty) {c : ℝ} (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤ ∑ d, (repr2 A d : ℝ) ^ 2) :
    ∃ A' ⊆ A, ∃ B' ⊆ A, (c / 2) ^ 2 / 12 * A.card ≤ A'.card ∧ c / 2 / 4 * A.card ≤ B'.card ∧
      (c / 2) ^ 9 / 6144 * ((A' + B').card : ℝ) ≤ A.card := by
  obtain ⟨D, hD, hDE⟩ := exists_popular_sums hc hE
  exact balog_szemeredi_gowers hA (by positivity) hD hDE

end MathProofs.Erdos86.Barriers.GreenSanders
