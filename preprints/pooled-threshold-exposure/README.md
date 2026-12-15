# Exact dealer entropy for pooled threshold exposure

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof map](../../lean/docs/pooled-threshold-exposure.md) · [Verification receipt](../../VERIFY-174.md)

A dealer shares one field element in each of several disjoint contexts. Any `kⱼ + 1` cells of context `j` must recover its secret. Observers may see any `kⱼ` cells locally. Across contexts, they may pool up to `B` cells subject to all those caps.

**The minimum seed entropy is `min(∑ kⱼ, max(B, max kⱼ))` field words.** The converse holds for all finite fields and all finite randomness laws. The one-word-per-cell construction uses a subfield with distinct context points and enough nonzero evaluation points for each context. Its extension degree must exceed the maximum of `∑ eⱼ(kⱼ − eⱼ)` over capped profiles with the target total. The same optimum holds for the richer mixed policy of Section 1.

| Eight contexts of 15 cells, threshold 5, budget 8 | Independent local polynomials | Pooled optimum |
|---|---:|---:|
| Uniform 128-bit seed words | 32 | 8 |
| Entropy in bits | 4,096 | 1,024 |
| Share words | 120 | 120 |

If observers may pool all subthreshold sets together, the formula returns the full sum of the caps. The saving depends on the exposure family.

## Lean entry points

```lean
import MathProofs.PooledExposure

#check PooledExposure.headline
#check PooledExposure.atom_bound
#check PooledExposure.Parameters.mixed
#check PooledExposure.Tree.exact_history
#check PooledExposure.Tree.simulation
#check PooledExposure.bad_scales
#check PooledExposure.Example.optimum
```

The [source argument](../../research/pq-pooled-exposure-threshold-jets/PROOF.md) specifies the model. The formalization covers the entropy theorem, interpolation, the determinant degree bound, counting exceptional scales, classical adaptive observations and online simulation, and the finite-field example. It leaves permission enforcement, endpoint behavior, quantum states and cryptographic transport outside the model.

## Reproduction and citation

The [verification receipt](../../VERIFY-174.md) records the Lean pin, commands, kernel audit, TeX environment and hashes. The 6-page PDF was built twice from the same source.

| Artifact | SHA-256 |
|---|---|
| `paper.tex` | `6b4f7f2a240599dd03984c31c7331c8744ca59d6216c1d2c2e4b2ed83ee71a38` |
| `paper.pdf` | `fcf32523b7acc58f04f89d4d17751053f7c47dff5ce74360f90a50bc89f9f2a5` |

```bibtex
@misc{mathproofs2026pooled,
  title = {Exact Dealer Entropy for Pooled Threshold Exposure},
  year = {2026},
  note = {math-proofs repository, pull request \#174, preprint \texttt{preprints/pooled-threshold-exposure/}}
}
```
