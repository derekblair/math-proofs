# Sparse-case lemmas and small-tilt anchor pilot

- `UltraSparse.lean` proves the literal upper signed moment when
  0 < p < 1, n ≥ 1, np ≤ (1/32)^169, and 0 ≤ x ≤ 168/169.
  Its more useful general lemma bounds the moment by 1+z/(1-z)
  whenever (np)^(1-x) ≤ z < 1. This follows from the pointwise
  tilted mass bound ((np)^(1-x))^k and a geometric sum.
- `ActualSignedScore.lean.inc` identifies the tilted self-mode term
  with the actual binomial summand and proves the uniform untilted
  squared-score bound 2/l on each q=np box with 0<l≤q≤n/2.
  The proof uses the exact binomial count variance. This supplies
  the score bound to `finite_signed_curvature_chord`.
- `anchor-pilot.py` covers 1 ≤ n ≤ 64 and 1/64 ≤ q ≤ n/2 at
  x=1/8, with both signs. Each box avoids an interior integer
  intensity, so the signed count set is fixed; at an integer
  endpoint the switched term vanishes exactly. For rational q,
  the tilted mass is the eighth root of the self-mode mass times
  the seventh power of the ordinary mass. Directed integer eighth
  roots bound the endpoint differences. The tilted mass peaks at
  the fit k, so its interior bound is the larger endpoint value
  on these fixed-sign boxes. The signed curvature chord adds the
  exact squared-width correction. The resulting anchor bound is
  17/16. The pilot is an external exact rational replay, not a Lean
  kernel certificate of its 2,922 boxes. It does not verify other
  tilts or n above 64. Lean separately closes the missing 0<q≤1/64
  at this anchor for both signs and all n.

## Reproduce

With Lean 4.34.1 and Mathlib pinned to
`d13f23b723b8a846827a245b89c10fc7d3f11612`:

```sh
lake env lean /path/to/sparse/UltraSparse.lean
lake env bash /path/to/sparse/verify-fit.sh lean -j1 --stdin
python3 /path/to/sparse/anchor-pilot.py 64
```

Lean exited 0 in both runs, with only propext, Classical.choice and
Quot.sound for `signedHighMoment_ultrasparse` and `selfMode_fit_score_cover`.
The 34,662-byte standalone input SHA-256 is
`5abf9568d5c360a1343da7e6c95dc305a9a8110915b6bb814fc53186f75db12b`.
The same Lean run verifies both small-intensity anchor lemmas and
`anchor_weight_eighth`, the exact weight identity used by the script.
The 350,504-byte fit replay SHA-256 is
`79068dc6ca4226936f9fa083dac31f6da6fded7955209ceb3991f2fc61f77868`.
The Python pilot exited 0: 2,922 cells, 5,844 signed comparisons, maximum
bound 989391188421107/15832967439974400 in n=44, [15,16], below 1/16.
The full conjecture remains open in this draft.
