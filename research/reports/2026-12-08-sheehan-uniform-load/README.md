# A barrier for retuning uniform weights in the second-Hamilton-cycle argument

**Scope:** a formal obstruction to one parameter template, not a graph counterexample or a solution to Sheehan's conjecture. This draft does not modify the separate domination example or its review pin.

[Liu–Liu–Ning, arXiv:2611.06985v1, §§3.2–3.3](https://arxiv.org/html/2611.06985v1#S3) combine red-stable transversals with Thomassen's condition. Their separate uniform coordinate loads are bounded by `k α^k` and `2k β α^(k−1)`. Their path-cover base case uses `2β ≤ α`. Certifying that each corrected coordinate ratio is at most one with those worst-case load bounds requires

- `(1−p)(1+2k β α^(k−1)) ≤ α`
- `p(1+k α^k) ≤ β`.

The Lean theorems `UniformLoad.no_k15` and `UniformLoad.no_k16` show that these inequalities are inconsistent for `0≤α<1`, `β≥0` and `2β≤α`, over any linearly ordered field. In the paper's graph application `k=r−1`; `k=15` would reach even degree 16, whereas odd degree 17 already follows by parity. The result does not exclude a different local-lemma estimate, combined rather than separate event bounds, other laws or actual smaller coordinate loads.

## Proof

Set `a=α`, `b=β`, `B=a/2`, `c=2k a^(k−1)`. Dividing the two inequalities by their positive factors and adding shows
`1 ≤ a/(1+c b) + b/(1+c B)`.
For `0≤b≤B` the inverse secant gives `1/(1+cb) ≤ 1−cb/(1+cB)`: the numerator of the difference over the common positive denominator is `c²b(B−b)`. The resulting affine upper bound takes values `a` at zero and `(3a/2)/(1+k a^k)` at `B`. Both are strictly below one.

For the second endpoint, use the elementary lower tangent inequality for `x^(n+1)` at a nonnegative rational point `t`. Lean proves it by induction, adding a nonnegative square times `n t^(n−1)` in the induction step. The certificates use `t=6991/10000` for `k=15` and `7099/10000` for `k=16`: the corresponding affine lower bound for `1+k a^k−3a/2` is positive throughout `[0,1]`. No differentiation, numerical optimization or floating-point inference is used by the proof.

## Replay and evidence

Use Lean 4.34.1 (Lean release commit `5045d0056413266e57c625dcd7c365b10e377c52`) and an already-built Mathlib checkout at `d13f23b723b8a846827a245b89c10fc7d3f11612`, including its package dependencies. From this directory:

```sh
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
export LEAN_PATH="$(find "$MATHLIB_DIR/.lake" -maxdepth 8 -type d -path '*/.lake/build/lib/lean' | paste -s -d ':' -)"
lean --trust=0 -DwarningAsError=true UniformLoad.lean
sha256sum UniformLoad.lean
```

Author replay: exit 0; each final theorem's axiom output was `[propext, Classical.choice, Quot.sound]`; source SHA-256 `6700ce2bff427e29eabdd5487fd7a12bc6eef26d7a6a5fa761f9593da610a14f`. No admitted proof, native decision oracle, custom axiom, or graph-level Lean claim. Independent exact-head review pending.

Dec 8 UTC literature check: verified the specific inputs against the primary paper. Searches by title, authors and lower-degree improvements did not establish priority. An existing public discussion suggested trying smaller parameters, so the claimed contribution is only the precise, machine-checked obstruction to that retuning template. AI-assisted reasoning and Lean implementation; no verified Neon session or human mathematical review was used for this artifact.
