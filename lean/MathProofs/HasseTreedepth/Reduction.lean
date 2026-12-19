import MathProofs.HasseTreedepth.Residue
import MathProofs.HasseTreedepth.Primes
import Mathlib.Algebra.Field.ZMod

/-!
# The counting reduction

`exists_coloring_iff_exists_prime`: with `|V| = r s`, the graph with edge ends
`left right : E → V` has a balanced proper `r`-coloring if and only if, for some prime `p` in
the window `(D, cutoff D]` with `D = windowBase V E r s`, the number of linear extensions of the
gadget poset `P'(p) = (Elem V E r p s, prec left right)` is not divisible by `p`.

Modulo every prime in the window, `e(P'(p)) ≡ A_p · M` (`extCount_residue`) with `p ∤ A_p`
(`residueFactor_coprime`). If a balanced proper coloring exists then `0 < M ≤ D! · 2^D`, so
some prime in the window does not divide `M` (`exists_prime_not_dvd`); otherwise `M = 0`.
-/

universe u v

namespace HasseTreedepth

open Finset

section Reduction

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The base `D` of the prime window: petals, vertices, edges and class size. -/
def windowBase (V : Type u) (E : Type v) [Fintype V] [Fintype E] (r s : ℕ) : ℕ :=
  Fintype.card (Petal V E r) + Fintype.card V + Fintype.card E + s

omit [DecidableEq V] [DecidableEq E] in
/-- Number of maps `V → Fin r` times the petal factorial is at most `D!`. -/
theorem colorings_mul_factorial_le (r s : ℕ) :
    r ^ Fintype.card V * (Fintype.card (Petal V E r)).factorial ≤
      (windowBase V E r s).factorial := by
  set N := Fintype.card (Petal V E r)
  set n := Fintype.card V
  have hD : windowBase V E r s = N + (Fintype.card V + Fintype.card E + s) := by
    simp only [windowBase, N]
    omega
  have hrn : r ^ n ≤ (N + 1) ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, pow_zero]
    · refine Nat.pow_le_pow_left ?_ n
      have hN : N = n * r + n * r + Fintype.card E * (r * r) := Petal.card_eq
      have : r ≤ n * r := Nat.le_mul_of_pos_left r hpos
      omega
  calc r ^ n * N.factorial ≤ (N + 1) ^ n * N.factorial := Nat.mul_le_mul_right _ hrn
    _ ≤ (N + 1) ^ (Fintype.card V + Fintype.card E + s) * N.factorial :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = N.factorial * (N + 1) ^ (Fintype.card V + Fintype.card E + s) := Nat.mul_comm _ _
    _ ≤ (N + (Fintype.card V + Fintype.card E + s)).factorial := Nat.factorial_mul_pow_le_factorial
    _ = (windowBase V E r s).factorial := by rw [hD]

theorem petalSum_le_window {r : ℕ} (s : ℕ) (left right : E → V) :
    petalSum (V := V) (E := E) (r := r) s left right ≤
      (windowBase V E r s).factorial * 2 ^ windowBase V E r s :=
  ((petalSum_le s left right).trans (colorings_mul_factorial_le r s)).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

/-- **The counting reduction**, for any base `D ≥ windowBase V E r s` of the window. With
`|V| = r s`, a balanced proper `r`-coloring exists iff some prime `p` in the window
`(D, cutoff D]` does not divide `e(P'(p))`. -/
theorem exists_coloring_iff_exists_prime_of_le (left right : E → V) (r s : ℕ)
    (hn : Fintype.card V = r * s) {D : ℕ} (hWD : windowBase V E r s ≤ D) :
    (∃ k : V → Fin r, Balanced s k ∧ Proper left right k) ↔
      ∃ p : ℕ, p.Prime ∧ D < p ∧ p ≤ cutoff D ∧
        ¬ p ∣ extCount (prec left right) (univ : Finset (Elem V E r p s)) := by
  have hD : windowBase V E r s =
      Fintype.card (Petal V E r) + Fintype.card V + Fintype.card E + s := rfl
  constructor
  · intro h
    have hle : petalSum (V := V) (E := E) (r := r) s left right ≤ D.factorial * 2 ^ D :=
      (petalSum_le_window s left right).trans
        (Nat.mul_le_mul (Nat.factorial_le hWD) (Nat.pow_le_pow_right (by norm_num) hWD))
    obtain ⟨p, hp, hDp, hpc, hpM⟩ := exists_prime_not_dvd D
      (petalSum (V := V) (E := E) (r := r) s left right) (petalSum_pos h) hle
    refine ⟨p, hp, hDp, hpc, fun hdvd => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hres := extCount_residue (left := left) (right := right) hp (by omega) (by omega) hn
    rw [(ZMod.natCast_eq_zero_iff _ _).2 hdvd] at hres
    rcases mul_eq_zero.1 hres.symm with h1 | h1
    · exact residueFactor_coprime hp (by omega) (by omega) (by omega)
        ((ZMod.natCast_eq_zero_iff _ _).1 h1)
    · exact hpM ((ZMod.natCast_eq_zero_iff _ _).1 h1)
  · rintro ⟨p, hp, hDp, -, hndvd⟩
    by_contra h
    have hres := extCount_residue (left := left) (right := right) hp (by omega) (by omega) hn
    rw [petalSum_eq_zero h, Nat.cast_zero, mul_zero] at hres
    exact hndvd ((ZMod.natCast_eq_zero_iff _ _).1 hres)

/-- **The counting reduction.** With `|V| = r s`, a balanced proper `r`-coloring exists iff
some prime `p` in the window `(D, cutoff D]` does not divide `e(P'(p))`. -/
theorem exists_coloring_iff_exists_prime (left right : E → V) (r s : ℕ)
    (hn : Fintype.card V = r * s) :
    (∃ k : V → Fin r, Balanced s k ∧ Proper left right k) ↔
      ∃ p : ℕ, p.Prime ∧ windowBase V E r s < p ∧ p ≤ cutoff (windowBase V E r s) ∧
        ¬ p ∣ extCount (prec left right) (univ : Finset (Elem V E r p s)) :=
  exists_coloring_iff_exists_prime_of_le left right r s hn le_rfl

end Reduction

end HasseTreedepth
