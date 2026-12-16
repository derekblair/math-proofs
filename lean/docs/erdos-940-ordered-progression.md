# Uniform progression lower bound for ordered r-full representations (Erdős #940 dossier, PR #142)

**[PROVED]** All 9 modules in [`lean/MathProofs/Erdos940/`](../MathProofs/Erdos940/) are kernel-checked at Lean 4.35.0 + Mathlib `56a005855` with `-DwarningAsError=true`. Their only axioms are `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, and zero `set_option` overrides.

This formalization extends the original dossier's two helper modules (`LocalLift.lean`, `LocalProduct.lean`) into a complete, unconditional end-to-end Lean proof of the full written theorem in `research/verified-combinatorics-frontiers/erdos-940/PROOF.md`.

## Headline statements

Let `Erdos940.IsRFull r n` hold when `0 < n` and every prime `p ∣ n` satisfies `p ^ r ∣ n`. Let `Erdos940.orderedRFullCount r X a M` be `T_r(X; a, M)`, the cardinality of the set of ordered `r`-tuples `x : Fin r → ℕ` of positive `r`-full integers with `∑ j, x j ≤ X` and `∑ j, x j ≡ a [MOD M]`.

| Theorem | Statement |
|---|---|
| `Erdos940.erdos940_ordered_progression_coprime` | For every `r ≥ 4`, there exist uniform constants `c > 0` (`ℝ`) and `C > 0` (`ℕ`) independent of `a, M, X` such that `c * (X / M) ≤ T_r(X; a, M)` whenever `1 ≤ M`, `a.Coprime M`, and `C * M ^ r ≤ X`. |
| `Erdos940.erdos940_ordered_progression` | For every `r ≥ 5`, the coprimality condition can be dropped: there exist uniform `c > 0`, `C > 0` such that `c * (X / M) ≤ T_r(X; a, M)` whenever `1 ≤ M` and `C * M ^ r ≤ X`. |
| `Erdos940.uniform_solCount_lower` | Uniform local density bound: `localDensityConst r ≤ solCount r (coeffVec r ⟨a % Q, _⟩) a M / M ^ (r - 1)` for all `1 ≤ M` under `(4 ≤ r ∧ a.Coprime M) ∨ 5 ≤ r`. |
| `LocalObstruction.binomial_first_lift` / `normalized_binomial_permutation` | Exact small-prime binomial lifting identity and bijective congruence perturbation map (ported from the dossier). |
| `LocalObstruction.product_lower` | Elementary finite-product lower bound `1 - ∑ f ≤ ∏ (1 - f)` on `ℚ` for `0 ≤ f ≤ 1` (ported from the dossier and invoked directly in `GlobalCount`). |

## Proof map

All modules live under `lean/MathProofs/Erdos940/` and are imported by the default target via `lean/Mathproofs.lean`.

| Module | Role |
|---|---|
| `LocalLift` | Ported dossier module `LocalObstruction`: `congruence_linear_plus_multiple`, `lifting_permutation`, `powerTail`, `remTerm`, `binomial_first_lift`, `normalized_binomial_permutation`. |
| `LocalProduct` | Ported dossier module `LocalObstruction`: `product_lower`. |
| `Defs` | `IsRFull`, `isRFull_pow`, `isRFull_mul_pow`, `orderedRFullFinset`, `mem_orderedRFullFinset`, `orderedRFullCount`, `solCount`, `solCount_eq_zmod`. |
| `FiniteFamily` | Section 1 construction: `constC`, `primeCutoff`, `smallPrimes`, `liftExp`, `smallModulus`, `powerExp`, CRT + large-prime-avoidance bases `exists_disjoint_bases`, finite coefficient family `coeffVec`, `maxCoeff`, `badLargePrimes`, `maxBadPrimes`. |
| `SmallPrimeLift` | Section 2a: `small_prime_solCount_lower` proving `p ^ (k * (r - 1)) ≤ solCount r d a (p ^ k) * p ^ (liftExp r p * (r - 1))` using `LocalObstruction.normalized_binomial_permutation` and `binomial_first_lift`. |
| `GaussSum` | Section 2b analytic core: elementary roots of unity, additive character `addCharP`, cyclic discrete logarithm `unitPowEquiv`, multiplicative characters `mulCharP`, Gauss sum norm `gaussSumP_norm` (`‖τ(χ_ℓ)‖ = √p`), power-sum character expansion `power_exp_sum_eq`, Fourier inversion `fourier_solCount_prime`, general-`a` error `solCount_prime_error_general`, and improved nonzero-`a` error `solCount_prime_error_nonzero`. |
| `LargePrimeLift` | Section 2b lifting: `shiftTail`, `primSolCount`, `large_prime_hensel_lift` (reusing `LocalObstruction.lifting_permutation`), `large_good_prime_lower`, `large_bad_prime_lower`. |
| `GlobalCount` | Sections 2c and 3: CRT multiplicativity `solCount_eq_prod_primeFactors`, telescoping tail bound `sum_inv_mul_sqrt_tail`, `uniform_solCount_lower` (combining small, bad-large, and good-large primes via `LocalObstruction.product_lower`), box counting `orderedRFullCount_lower_general`, and headline theorems `erdos940_ordered_progression_coprime` and `erdos940_ordered_progression`. |
| `Main` | Barrel module re-exporting `LocalLift`, `LocalProduct`, and `GlobalCount`. |

## Scope and preserved dossier

- **Ordered representations only.** The theorems count **ordered** `r`-tuples `x : Fin r → ℕ` of positive `r`-full integers (`T_r(X; a, M)`), not distinct sum values. They provide no lower density theorem for the distinct sums in Erdős #940 and do not refute any distinct-value claim of Beyer de Ryke (arXiv:2609.35772).
- The original dossier files under `research/verified-combinatorics-frontiers/erdos-940/` remain unmodified (all 7 checksums in `SHA256SUMS` intact).
- The accompanying preprint is [`preprints/verified-combinatorics-frontiers/paper.tex`](../../preprints/verified-combinatorics-frontiers/paper.tex); full verification logs are in [`VERIFY-142.md`](../../VERIFY-142.md).
