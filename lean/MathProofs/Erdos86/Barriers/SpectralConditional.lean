import MathProofs.Erdos86.Barriers.SpectralCosets
import MathProofs.Erdos86.Barriers.HeavyDirections

/-!
# SPECTRAL.md: the algebra-norm claims, conditional on Green–Sanders

`Spectral_main`, `Spectral_bounded` and `Spectral_linear` are not proved here. They need the
quantitative idempotent theorem of Green and Sanders, which is not in Mathlib. This module states
its direction form as an explicit hypothesis, `GreenSandersDir` (a `Prop`, not an axiom), and
derives the three claims from it, so that this hypothesis is exactly the remaining gap.

* `spectral_main_of_greenSanders`: under `GreenSandersDir`, a direction of algebra norm at most
  `M` is a Boolean function of membership in at most `k(M)` affine cosets, and `spectral_cosets`
  bounds the number of such directions that retain `1/2 + η` of their edges.
* `spectral_bounded_of_main`: if every direction has algebra norm at most `M`, every heavy
  direction at level `ε/2` is counted by `Spectral_main`, so `ρ ≤ 1/2 + ε/2 + C/n`
  (`HeavyDirections.density_le_heavy`).
* `spectral_linear_of_main`: density `1/2 + ε` forces at least `(3ε/4) n` heavy directions at
  level `ε/4`, and at most `C(M, ε/4)` of them have algebra norm at most `M`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset Filter HeavyDirections

/-- **Green–Sanders quantitative idempotent theorem, direction form.** For every `M` there is
`k(M)`, independent of `n`, such that every direction predicate of Fourier algebra norm at most
`M` is a Boolean function of membership in at most `k(M)` affine cosets. This is the consequence
SPECTRAL.md draws from Green and Sanders (finite binary setting: *Boolean functions with small
spectral norm*, arXiv math/0605524): a Boolean function on `F₂^{n-1}` of algebra norm at most `M`
is a signed sum of boundedly many coset indicators, hence a function of their membership bits.
It is not proved here and is not one of the `Statements.lean` propositions; it is used only as an
explicit hypothesis. -/
def GreenSandersDir : Prop :=
  ∀ M : ℝ, ∃ k : ℕ, ∀ (n : ℕ) (G : Finset (Fin n × Finset (Fin n))) (i : Fin n),
    algebraNorm G i ≤ M → DirFunOfCosets G k i

open scoped Classical in
/-- **SPECTRAL.md, Theorem**, first assertion, from `GreenSandersDir` and `spectral_cosets`. -/
theorem spectral_main_of_greenSanders (hGS : GreenSandersDir) : Spectral_main := by
  intro M η hη
  obtain ⟨k, hk⟩ := hGS M
  obtain ⟨C, hC⟩ := spectral_cosets k η hη
  refine ⟨C, fun n G hGc hsf => le_trans (card_le_card fun i hi => ?_) (hC n G hGc hsf)⟩
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1, hk n G i hi.2.2⟩

open scoped Classical in
/-- **SPECTRAL.md, Theorem**, "In particular", from `Spectral_main`: with every algebra norm at
most `M`, all heavy directions at level `ε/2` are counted, so `ρ ≤ 1/2 + ε/2 + C(M, ε/2)/n`. -/
theorem spectral_bounded_of_main (hmain : Spectral_main) : Spectral_bounded := by
  intro dim G M hdim hG ε hε
  have hη : 0 < ε / 2 := by positivity
  obtain ⟨C, hC⟩ := hmain M (ε / 2) hη
  filter_upwards [tendsto_atTop.1 hdim (⌈(C : ℝ) / (ε / 2)⌉₊ + 1)] with t ht
  obtain ⟨hGc, hsf, hnorm⟩ := hG t
  have hn : 0 < dim t := by omega
  have hN : (0 : ℝ) < dim t := by exact_mod_cast hn
  have h1 := density_le_heavy hn hGc hη.le
  have hsub : heavyDirs (G t) (ε / 2) ⊆ univ.filter (fun i : Fin (dim t) =>
      (1 / 2 + ε / 2) * 2 ^ (dim t - 1) ≤ (dirCount (G t) i : ℝ) ∧
        algebraNorm (G t) i ≤ M) := by
    intro i hi
    rw [heavyDirs, mem_filter] at hi
    rw [mem_filter]
    exact ⟨hi.1, hi.2, hnorm i⟩
  have hheavy : ((heavyDirs (G t) (ε / 2)).card : ℝ) ≤ C := by
    exact_mod_cast (card_le_card hsub).trans (hC (dim t) (G t) hGc hsf)
  have h2 : ((heavyDirs (G t) (ε / 2)).card : ℝ) / dim t ≤ ε / 2 := by
    rw [div_le_iff₀ hN]
    have hc := Nat.le_ceil ((C : ℝ) / (ε / 2))
    have ht' : ((⌈(C : ℝ) / (ε / 2)⌉₊ : ℕ) : ℝ) + 1 ≤ dim t := by exact_mod_cast ht
    rw [div_le_iff₀ hη] at hc
    nlinarith
  linarith

open scoped Classical in
/-- **SPECTRAL.md, Theorem**, "More explicitly", from `Spectral_main`: density `1/2 + ε` gives at
least `(3ε/4) n` heavy directions at level `ε/4`, at most `C(M, ε/4) ≤ (ε/4) n` of which have
algebra norm at most `M`. -/
theorem spectral_linear_of_main (hmain : Spectral_main) : Spectral_linear := by
  intro M ε hε _
  have hη : 0 < ε / 4 := by positivity
  obtain ⟨C, hC⟩ := hmain M (ε / 4) hη
  refine ⟨⌈(C : ℝ) / (ε / 4)⌉₊ + 1, fun n G hN hGc hsf hdens => ?_⟩
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- At least `(3ε/4) n` heavy directions at level `ε/4`.
  have h1 := density_le_heavy hn hGc hη.le
  have hA : 3 * ε / 4 * n ≤ ((heavyDirs G (ε / 4)).card : ℝ) := by
    have h : 3 * ε / 4 ≤ ((heavyDirs G (ε / 4)).card : ℝ) / n := by linarith
    rwa [le_div_iff₀ hnR] at h
  -- At most `C` of them have algebra norm at most `M`.
  have hsub : heavyDirs G (ε / 4) ⊆ (univ.filter fun i : Fin n => M < algebraNorm G i) ∪
      univ.filter (fun i : Fin n => (1 / 2 + ε / 4) * 2 ^ (n - 1) ≤ (dirCount G i : ℝ) ∧
        algebraNorm G i ≤ M) := by
    intro i hi
    rw [heavyDirs, mem_filter] at hi
    rw [mem_union, mem_filter, mem_filter]
    rcases lt_or_ge M (algebraNorm G i) with h | h
    · exact Or.inl ⟨hi.1, h⟩
    · exact Or.inr ⟨hi.1, hi.2, h⟩
  have hcard : ((heavyDirs G (ε / 4)).card : ℝ) ≤
      ((univ.filter fun i : Fin n => M < algebraNorm G i).card : ℝ) + C := by
    exact_mod_cast ((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (hC n G hGc hsf) _)
  -- `C ≤ (ε/4) n`.
  have hCn : (C : ℝ) ≤ ε / 4 * n := by
    have hc := Nat.le_ceil ((C : ℝ) / (ε / 4))
    have hN' : ((⌈(C : ℝ) / (ε / 4)⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hN
    rw [div_le_iff₀ hη] at hc
    nlinarith
  linarith

end MathProofs.Erdos86.Barriers
