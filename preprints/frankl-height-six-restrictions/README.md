# Density and Structural Restrictions for Height-Six Frankl Counterexamples and Sharp Three-Term Cubic Star-Moment Asymptotics (PR #147)

This preprint documents the Lean 4 formalization of the proved increment of pull request
`#147` (`research/reports/2026-11-29-frankl-height-six/`) beyond PR `#138`
(`FranklHeightSix.headline`), comprising 11 submodules plus umbrella under
[`lean/MathProofs/FranklHeightSixRestrictions/`](../../lean/MathProofs/FranklHeightSixRestrictions/)
(12 files, 8,445 lines, Lean 4.35.0 + Mathlib `56a005855`, zero `sorry`, zero
`native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Sauer–Shelah VC height bound & PR #138 complement bridge**
   (`VCHeight`, `Normalized`):
   `FranklHeightSixRestrictions.counterexample_card_le_sauer_shelah`,
   `FranklHeightSixRestrictions.normalized_complementFamily`, and
   `FranklHeightSixRestrictions.isMinimum_complement_params`.
2. **Universal plane cap, three pair planes, point witnesses, and conditional linear propagation**
   (`UniversalPlane`, `ThreePairPlanes`, `PointWitness`, `LinearPropagation`):
   `FranklHeightSixRestrictions.counterexample_universal_rank_three_plane_cap`,
   `FranklHeightSixRestrictions.six_rank_two_exterior_cover`,
   `FranklHeightSixRestrictions.three_distinct_pair_planes_no_cutoff`,
   `FranklHeightSixRestrictions.minimal_deletion_dichotomy`,
   `FranklHeightSixRestrictions.pointSystem_of_minimal`,
   `FranklHeightSixRestrictions.card_mul_le_residual_of_two_layers`, and
   `FranklHeightSixRestrictions.conditional_linear_family_bound` /
   `conditional_sharper_linear_family_bound`.
3. **Strong rank-three plane occupancy caps** (`PlaneOccupancyCap`):
   unconditional `rank_three_u_le_t` (`g + l <= t`), exact block-hypergraph double count
   `rank_three_double_count`, and strong caps `< 0.70t` (`t >= 45,999`), `< 0.691t`
   (`t >= 276,000`), and `< 0.69t` (`t >= 365,700`) with direct `FranklHeightSix.IsMinimum 6 F`
   corollaries.
4. **Ambient third-intersection bounds and unconditional long rank-two lines at `n >= 23,000`**
   (`AmbientThirdIntersection`):
   Bonferroni, Cauchy–Schwarz, and weighted rank-four star-moment bounds forcing large
   low-rank sets (`> 0.113n`, `> 0.1242n`, `> 0.12477n`) and, via point separation
   (`IsMinimum.separating`) and `PlaneOccupancyCap`, unconditional long rank-two lines
   (`> 0.02607n`, `> 0.02925n`, `> 0.02952n`) for every `FranklHeightSix.IsMinimum 6 F`
   with `n >= 23,000` (bundled in `frankl_height_six_restrictions_isMinimum_headline`).
5. **Sharp three-term cubic star-moment asymptotics and `PG(2, q)` sharpness**
   (`StarMoment`, `ProjectivePlaneSharpness`):
   explicit finite bounds `alpha/4 + 2 alpha^2` (`0 <= alpha <= 1/8`) and
   `alpha/4 + (3/2) alpha^2 + 28 alpha^3` (`0 <= alpha <= 1/16`), constructive sharp
   third-order upper envelope `<= -4 + eps` as `alpha -> 0` for all literal finite nonempty
   intersection-closed families, and explicit `PG(2, q)` projective-plane families proving
   exact `-4` sharpness along primes (bundled in
   `frankl_height_six_restrictions_star_moment_headline`).

## Explicit scope note

The written finite ground-label cutoffs (`n < 64,000,000` down to `n < 23,000`), the
high-mass bridge ruling out `t > 19n`, and the projected quartic/cubic cell certificates
in the preserved PR #147 dossier remain unformalized in Lean and are excluded from the
preprint's theorem claims.

## Files and PDF status

- `paper.tex` — pure-ASCII LaTeX manuscript claiming strictly what the 12 Lean files
  prove (100% of `\lean{...}` declarations verified against fresh Lean 4.35.0 `.olean`
  constant dumps).
- `paper.pdf` — compiled PDF (**10 pages**, 423,920 bytes, SHA-256
  `4c3f69748a3dc41c4fe6cfc1bcfa477dea46c774a0a4847d49a8256386d5d44a`) matching `paper.tex`
  (SHA-256 `512ed40ce5fbc09be3915251f836e4b5c55200caa7c3327d594ca471fee36af4`). Rebuild on
  any LaTeX or Tectonic host with:
  ```sh
  pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
  ```
- Verification receipt: [`../../VERIFY-147.md`](../../VERIFY-147.md).
- Lean family documentation: [`../../lean/docs/frankl-height-six-restrictions.md`](../../lean/docs/frankl-height-six-restrictions.md).
- Preserved original research dossier: [`../../research/reports/2026-11-29-frankl-height-six/`](../../research/reports/2026-11-29-frankl-height-six/).

## Citation

```bibtex
@misc{frankl-height-six-restrictions-2026,
  title        = {Density and Structural Restrictions for Height-Six Frankl Counterexamples and Sharp Three-Term Cubic Star-Moment Asymptotics},
  year         = {2026},
  howpublished = {Lean 4 formalization in \texttt{derekblair/math-proofs}, PR \#147},
  note         = {Module \texttt{MathProofs.FranklHeightSixRestrictions}}
}
```
