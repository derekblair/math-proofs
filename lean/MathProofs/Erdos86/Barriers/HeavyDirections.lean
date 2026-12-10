import MathProofs.Erdos86.Barriers.Seeds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Heavy directions

A direction of `G ⊆ Q_n` is heavy at level `η` if it retains at least `(1/2 + η) 2^{n-1}` of its
`2^{n-1}` edges (`heavyDirs`). Every `G ⊆ Q_n` has density at most `1` (`density_le_one`) and at
most `1/2 + η + |heavy|/n` (`density_le_heavy`): a heavy direction contributes at most `2^{n-1}`
edges and any other direction fewer than `(1/2 + η) 2^{n-1}`. The barrier modules bound the number
of heavy directions under structural hypotheses on their predicates.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace HeavyDirections

variable {n : ℕ}

/-- Densities of cube subgraphs are at most `1`. -/
theorem density_le_one {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hGc : G ⊆ cubeEdges n) : density G ≤ 1 := by
  have hD : (0 : ℝ) < n * 2 ^ (n - 1) := mul_pos (by exact_mod_cast hn) (by positivity)
  rw [density, div_le_one hD]
  have h := card_le_card hGc
  rw [card_cubeEdges] at h
  exact_mod_cast h

/-- The directions of `G` retaining at least `(1/2 + η) 2^{n-1}` edges. -/
noncomputable def heavyDirs (G : Finset (Fin n × Finset (Fin n))) (η : ℝ) : Finset (Fin n) :=
  univ.filter fun k => (1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G k : ℝ)

/-- **Heavy directions.** For every `G ⊆ Q_n`, `ρ(G) ≤ 1/2 + η + |heavyDirs G η|/n`. -/
theorem density_le_heavy {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hGc : G ⊆ cubeEdges n) {η : ℝ} (hη : 0 ≤ η) :
    density G ≤ 1 / 2 + η + ((heavyDirs G η).card : ℝ) / n := by
  classical
  have hP : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  -- Count edges direction by direction.
  have hdir : ∀ k : Fin n, ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) ≤
      (if k ∈ heavyDirs G η then (2 : ℝ) ^ (n - 1) else 0) + (1 / 2 + η) * 2 ^ (n - 1) := by
    intro k
    split_ifs with hk
    · have hsub : (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G) ⊆
          univ.filter fun x : Finset (Fin n) => k ∉ x := by
        intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, mem_cubeEdges.1 (hGc hx.2)⟩
      have h1 := card_le_card hsub
      rw [card_filter_not_mem] at h1
      have h1' : ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) ≤ 2 ^ (n - 1) := by
        exact_mod_cast h1
      have : (0 : ℝ) ≤ (1 / 2 + η) * 2 ^ (n - 1) := by positivity
      linarith
    · rw [heavyDirs, mem_filter] at hk
      have : ¬ ((1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G k : ℝ)) := fun h => hk ⟨mem_univ _, h⟩
      rw [dirCount] at this
      linarith [not_le.mp this]
  have hsum : (G.card : ℝ) ≤
      (heavyDirs G η).card * 2 ^ (n - 1) + n * ((1 / 2 + η) * 2 ^ (n - 1)) := by
    rw [card_eq_sum_dir G]
    push_cast
    calc ∑ k : Fin n, ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ)
        ≤ ∑ k : Fin n, ((if k ∈ heavyDirs G η then (2 : ℝ) ^ (n - 1) else 0) +
            (1 / 2 + η) * 2 ^ (n - 1)) := sum_le_sum fun k _ => hdir k
      _ = (heavyDirs G η).card * 2 ^ (n - 1) + n * ((1 / 2 + η) * 2 ^ (n - 1)) := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  rw [density, div_le_iff₀ (mul_pos hN hP)]
  have e : (1 / 2 + η + ((heavyDirs G η).card : ℝ) / n) * (n * 2 ^ (n - 1)) =
      n * ((1 / 2 + η) * 2 ^ (n - 1)) + ((heavyDirs G η).card : ℝ) * 2 ^ (n - 1) := by
    field_simp
  rw [e]
  linarith

end HeavyDirections

end MathProofs.Erdos86.Barriers
