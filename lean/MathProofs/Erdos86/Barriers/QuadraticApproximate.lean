import MathProofs.Erdos86.Barriers.QuadraticBarrier
import MathProofs.Erdos86.Barriers.Supersaturation

/-!
# PROOF.md Theorem 7: approximately quadratic graphs

`quadratic_approximate : Theorem7_approximate` proves the `Statements.lean` proposition as stated
there. Fix `η > 0`, `r = formsBound η` and `K = superBound r`. Let `G ⊆ Q_n` be square-free and
`H ⊆ Q_n` quadratic in every direction, with `|G △ H| ≤ δ n 2^{n-1}`. The `m` heavy directions of
`H` are given by `r` linear forms each (`QuadraticBarrier.exists_isRep_heavy`). If `m ≥ K`,
supersaturation (`Supersaturation.mul_two_pow_le`) gives `m (m - 1) 2^n ≤ 32 n K^2 |H \ G|`, so
`m (m - 1) ≤ 16 K^2 δ n^2`. Hence, if `32 K^2 δ < η^2`, then `m < K` or `m ≤ η n + 1`, and
`ρ(G) ≤ ρ(H) + δ ≤ 1/2 + 2η + (K + 1)/n + δ` (`density_le_of_approx`). Along the sequence `n → ∞`
and `δ → 0`; take `η = ε/4`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset Filter

namespace QuadraticApproximate

open LinearForms QuadraticBarrier Supersaturation

variable {n : ℕ}

/-- **Approximately quadratic graphs, fixed `η`.** Let `G ⊆ Q_n` be square-free and `H ⊆ Q_n`
quadratic in every direction, with `|G △ H| ≤ δ n 2^{n-1}` and `32 K^2 δ < η^2` for
`K = superBound (formsBound η)`. Then `ρ(G) ≤ 1/2 + 2η + (K + 1)/n + δ`. -/
theorem density_le_of_approx {G H : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hsf : SquareFree G) (hHc : H ⊆ cubeEdges n) (hquad : ∀ i, DirQuadratic H i) {η δ : ℝ}
    (hη : 0 < η) (hδ : (((G \ H) ∪ (H \ G)).card : ℝ) ≤ δ * (n * 2 ^ (n - 1)))
    (hsmall : 32 * (superBound (formsBound η) : ℝ) ^ 2 * δ < η ^ 2) :
    density G ≤ 1 / 2 + 2 * η + ((superBound (formsBound η) : ℝ) + 1) / n + δ := by
  obtain ⟨K, hK⟩ : ∃ K, K = superBound (formsBound η) := ⟨_, rfl⟩
  rw [← hK] at hsmall ⊢
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hNP : (0 : ℝ) < n * 2 ^ (n - 1) := mul_pos hN hP
  -- `ρ(G) ≤ ρ(H) + δ`.
  have hGH : (G.card : ℝ) ≤ H.card + δ * (n * 2 ^ (n - 1)) := by
    have h1 : G.card ≤ H.card + ((G \ H) ∪ (H \ G)).card := by
      calc G.card ≤ ((G \ H) ∪ H).card := card_le_card fun x hx => by
            by_cases hxH : x ∈ H
            · exact mem_union_right _ hxH
            · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hxH⟩)
        _ ≤ (G \ H).card + H.card := card_union_le _ _
        _ ≤ ((G \ H) ∪ (H \ G)).card + H.card :=
            Nat.add_le_add_right (card_le_card subset_union_left) _
        _ = H.card + ((G \ H) ∪ (H \ G)).card := add_comm _ _
    have h1' : (G.card : ℝ) ≤ H.card + (((G \ H) ∪ (H \ G)).card : ℝ) := by exact_mod_cast h1
    linarith
  have hdG : density G ≤ density H + δ := by
    rw [density, density, div_le_iff₀ hNP, add_mul, div_mul_cancel₀ _ hNP.ne']
    linarith
  have hdH := density_le_heavy hn hHc hη.le
  have hHG : ((H \ G).card : ℝ) ≤ δ * (n * 2 ^ (n - 1)) := by
    have h1 : (H \ G).card ≤ ((G \ H) ∪ (H \ G)).card := card_le_card subset_union_right
    have h1' : ((H \ G).card : ℝ) ≤ (((G \ H) ∪ (H \ G)).card : ℝ) := by exact_mod_cast h1
    linarith
  -- Few heavy directions of `H`.
  obtain ⟨L, g, hLg⟩ := exists_isRep_heavy hHc hquad hη
  have hK1 : 1 ≤ K := by
    have := two_le_superBound (formsBound η)
    omega
  have hm : ((heavyDirs H η).card : ℝ) ≤ K + η * n + 1 := by
    by_contra hcon
    have hcon : (K : ℝ) + η * n + 1 < (heavyDirs H η).card := not_le.mp hcon
    have hηn : 0 ≤ η * n := by positivity
    have hKm : K ≤ (heavyDirs H η).card := by
      have : (K : ℝ) ≤ (heavyDirs H η).card := by linarith
      exact_mod_cast this
    have hsup := mul_two_pow_le hHc hsf (heavyDirs_subset hn hη) hLg (by rw [← hK]; exact hKm)
    rw [← hK] at hsup
    have hm1 : 1 ≤ (heavyDirs H η).card := le_trans hK1 hKm
    have hsupR : ((heavyDirs H η).card : ℝ) * ((heavyDirs H η).card - 1) * 2 ^ n ≤
        K * (K - 1) * (32 * n * ((H \ G).card : ℝ)) := by
      have h := (Nat.cast_le (α := ℝ)).2 hsup
      push_cast [Nat.cast_sub hm1, Nat.cast_sub hK1] at h
      exact h
    -- `m (m - 1) ≤ 16 K^2 δ n^2`.
    have h2n : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hKK : (K : ℝ) * (K - 1) ≤ K ^ 2 := by nlinarith
    have hA : ((heavyDirs H η).card : ℝ) * ((heavyDirs H η).card - 1) * (2 * 2 ^ (n - 1)) ≤
        (16 * K ^ 2 * δ * n ^ 2) * (2 * 2 ^ (n - 1)) := by
      calc ((heavyDirs H η).card : ℝ) * ((heavyDirs H η).card - 1) * (2 * 2 ^ (n - 1))
          = ((heavyDirs H η).card : ℝ) * ((heavyDirs H η).card - 1) * 2 ^ n := by rw [h2n]
        _ ≤ K * (K - 1) * (32 * n * ((H \ G).card : ℝ)) := hsupR
        _ ≤ K ^ 2 * (32 * n * (δ * (n * 2 ^ (n - 1)))) :=
            mul_le_mul hKK (mul_le_mul_of_nonneg_left hHG (by positivity)) (by positivity)
              (by positivity)
        _ = (16 * K ^ 2 * δ * n ^ 2) * (2 * 2 ^ (n - 1)) := by ring
    have hA' := le_of_mul_le_mul_right hA (by positivity)
    -- `m - 1 > η n ≥ 0`, so `η^2 n^2 ≤ 16 K^2 δ n^2 < η^2 n^2 / 2`.
    have hm2 : η * n < ((heavyDirs H η).card : ℝ) - 1 := by linarith
    have hsq : (η * n) ^ 2 ≤ ((heavyDirs H η).card : ℝ) * ((heavyDirs H η).card - 1) := by
      nlinarith
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith [mul_pos (sub_pos.2 hsmall) hn2, sq_nonneg (η * n)]
  have hmn : ((heavyDirs H η).card : ℝ) / n ≤ η + (K + 1) / n := by
    rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    linarith
  linarith

end QuadraticApproximate

open QuadraticApproximate QuadraticBarrier Supersaturation

/-- **PROOF.md Theorem 7, approximate version**: a square-free sequence that differs by
`o(n 2^{n-1})` edges from a sequence described by quadratic Boolean predicates has `limsup`
density at most `1/2`. -/
theorem quadratic_approximate : Theorem7_approximate := by
  intro dim G H hdim hGH hδ ε hε
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = superBound (formsBound (ε / 4)) := ⟨_, rfl⟩
  have hδ0 : 0 < min (ε / 4) ((ε / 4) ^ 2 / (32 * (K : ℝ) ^ 2 + 1)) :=
    lt_min hη (by positivity)
  filter_upwards [tendsto_atTop.1 hdim (⌈((K : ℝ) + 1) / (ε / 4)⌉₊ + 1),
    (tendsto_order.1 hδ).2 _ hδ0] with t ht hδt
  have hn : 0 < dim t := by omega
  have hN : (0 : ℝ) < dim t := by exact_mod_cast hn
  have hNP : (0 : ℝ) < dim t * 2 ^ (dim t - 1) := mul_pos hN (by positivity)
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = (((G t \ H t) ∪ (H t \ G t)).card : ℝ) /
      ((dim t : ℝ) * 2 ^ (dim t - 1)) := ⟨_, rfl⟩
  rw [← hδdef] at hδt
  have hδle : (((G t \ H t) ∪ (H t \ G t)).card : ℝ) ≤ δ * (dim t * 2 ^ (dim t - 1)) := by
    rw [hδdef, div_mul_cancel₀ _ hNP.ne']
  have hδnn : 0 ≤ δ := by
    rw [hδdef]
    positivity
  have hδ1 : δ < ε / 4 := lt_of_lt_of_le hδt (min_le_left _ _)
  have hδ2 : 32 * (K : ℝ) ^ 2 * δ < (ε / 4) ^ 2 := by
    have h := lt_of_lt_of_le hδt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  have h1 := density_le_of_approx hn (hGH t).2.1 (hGH t).2.2.1 (hGH t).2.2.2 hη hδle
    (by rw [← hK]; exact hδ2)
  rw [← hK] at h1
  have h2 : ((K : ℝ) + 1) / dim t ≤ ε / 4 := by
    rw [div_le_iff₀ hN]
    have hc := Nat.le_ceil (((K : ℝ) + 1) / (ε / 4))
    have ht' : ((⌈((K : ℝ) + 1) / (ε / 4)⌉₊ : ℕ) : ℝ) + 1 ≤ dim t := by exact_mod_cast ht
    rw [div_le_iff₀ hη] at hc
    nlinarith
  linarith

end MathProofs.Erdos86.Barriers
