# Density and Structural Restrictions, High-Mass Bridge, Unconditional 23,000 Ground-Label Cutoff, and Sharp Three-Term Cubic Star-Moment Asymptotics for Height-Six Frankl Counterexamples (PR #147)

This preprint documents the complete Lean 4 formalization of pull request `#147`
(`research/reports/2026-11-29-frankl-height-six/`) beyond PR `#138`
(`FranklHeightSix.headline`), comprising 17 submodules plus umbrella under
[`lean/MathProofs/FranklHeightSixRestrictions/`](../../lean/MathProofs/FranklHeightSixRestrictions/)
(18 files, 17,536 lines, Lean 4.35.0 + Mathlib `56a005855`, zero `sorry`, zero `admit`,
zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Unconditional 23,000 ground-label cutoff and bilateral PR #138 + PR #147 framing**
   (`ProjectedGeometry`, `ProjectedCertificates`, `Main`):
   `FranklHeightSixRestrictions.frankl_height_six_restrictions_cutoff_headline`
   (`12 <= n < 23,000` and `4n + 10 <= |F|`),
   `FranklHeightSixRestrictions.ProjectedCertificates.isMinimum_ground_lt_23000`
   (re-exported as `FranklHeightSixRestrictions.isMinimum_ground_lt_23000`, with immediate
   corollaries `< 24,000`, `< 26,000`, `< 35,000`, `< 50,000`, `< 80,000`, `< 990,000`,
   `< 64,000,000`), via projected rank-3 quotient geometry and pure kernel `decide`
   verification of all 11 adaptive quartic cells (155 checked `q`-steps, GCD-free `PFrac`
   arithmetic) plus analytic cubic and tiny-cubic cells across all three `(T, K)` regimes.
2. **Unconditional high-mass bridge `|F| <= 38n` (`t <= 19n`) for `n >= 23,000`**
   (`MinimumPointSystem`, `HighMassLines`, `HighMassLowCover`, `HighMassCoplanar`):
   `FranklHeightSixRestrictions.HighMassCoplanar.isMinimum_high_mass_bound` (re-exported
   as `FranklHeightSixRestrictions.isMinimum_high_mass_bound`, proved strictly upstream of
   `ProjectedGeometry` and `ProjectedCertificates`), via retained-plane tuple injections,
   three seeded long-line stages (`1 + ceil(2.8 sqrt(n))`, `171`, `101`, `71`), exterior
   near-cover bound `< 2,435`, one-line `0.865n` cap, two-noncoplanar exclusion, and
   coplanar 2/3/4-line exclusions.
3. **Sauer–Shelah VC height bound & PR #138 complement bridge**
   (`VCHeight`, `Normalized`):
   `FranklHeightSixRestrictions.counterexample_card_le_sauer_shelah`,
   `FranklHeightSixRestrictions.normalized_complementFamily`, and
   `FranklHeightSixRestrictions.isMinimum_complement_params`.
4. **Universal plane cap, three pair planes, point witnesses, and conditional linear propagation**
   (`UniversalPlane`, `ThreePairPlanes`, `PointWitness`, `LinearPropagation`):
   `FranklHeightSixRestrictions.counterexample_universal_rank_three_plane_cap`,
   `FranklHeightSixRestrictions.six_rank_two_exterior_cover`,
   `FranklHeightSixRestrictions.three_distinct_pair_planes_no_cutoff`,
   `FranklHeightSixRestrictions.minimal_deletion_dichotomy`,
   `FranklHeightSixRestrictions.pointSystem_of_minimal`,
   `FranklHeightSixRestrictions.card_mul_le_residual_of_two_layers`, and
   `FranklHeightSixRestrictions.conditional_linear_family_bound` /
   `conditional_sharper_linear_family_bound`.
5. **Strong rank-three plane occupancy caps** (`PlaneOccupancyCap`):
   unconditional `rank_three_u_le_t` (`g + l <= t`), exact block-hypergraph double count
   `rank_three_double_count`, and strong caps `< 0.70t` (`t >= 45,999`), `< 0.691t`
   (`t >= 276,000`), and `< 0.69t` (`t >= 365,700`) with direct `FranklHeightSix.IsMinimum 6 F`
   corollaries.
6. **Ambient third-intersection bounds and unconditional long rank-two lines at `n >= 23,000`**
   (`AmbientThirdIntersection`):
   Bonferroni, Cauchy–Schwarz, and weighted rank-four star-moment bounds forcing large
   low-rank sets (`> 0.113n`, `> 0.1242n`, `> 0.12477n`) and, via point separation
   (`IsMinimum.separating`) and `PlaneOccupancyCap`, unconditional long rank-two lines
   (`> 0.02607n`, `> 0.02925n`, `> 0.02952n`) for every `FranklHeightSix.IsMinimum 6 F`
   with `n >= 23,000` (bundled in `frankl_height_six_restrictions_isMinimum_headline`).
7. **Sharp three-term cubic star-moment asymptotics and `PG(2, q)` sharpness**
   (`StarMoment`, `ProjectivePlaneSharpness`):
   explicit finite bounds `alpha/4 + 2 alpha^2` (`0 <= alpha <= 1/8`) and
   `alpha/4 + (3/2) alpha^2 + 28 alpha^3` (`0 <= alpha <= 1/16`), constructive sharp
   third-order upper envelope `<= -4 + eps` as `alpha -> 0` for all literal finite nonempty
   intersection-closed families, and explicit `PG(2, q)` projective-plane families proving
   exact `-4` sharpness along primes (bundled in
   `frankl_height_six_restrictions_star_moment_headline`).

## Explicit scope note

The remaining finite ground-label range `12 <= n < 23,000` has not been searched, no upper
bound on `|F|` below `n = 23,000` beyond Sauer–Shelah is claimed, and height six remains
open. All `.py` and `.js` scripts under `research/reports/2026-11-29-frankl-height-six/`
were audited as text only and never executed.

## Files and PDF status

- `paper.tex` — **updated tranche-2 pure-ASCII LaTeX manuscript** claiming strictly what
  all 18 Lean files prove (100% of `\lean{...}` declarations verified against fresh
  Lean 4.35.0 `.olean` constant dumps). This file governs.
- `paper.pdf` — **historical tranche-1 PDF** (**10 pages**, 423,920 bytes, SHA-256
  `4c3f69748a3dc41c4fe6cfc1bcfa477dea46c774a0a4847d49a8256386d5d44a`), built on the
  coordinator desk from pre-extension tranche-1 `paper.tex` (SHA-256
  `512ed40ce5fbc09be3915251f836e4b5c55200caa7c3327d594ca471fee36af4`). **PDF rebuild
  pending on a TeX-equipped host** (`dominic` has no LaTeX installation) to reflect the
  tranche-2 `paper.tex` additions (high-mass bridge `t <= 19n`, kernel-verified projected
  quartic/cubic certificates, and unconditional `n < 23,000` cutoff). Rebuild with:
  ```sh
  pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
  ```
- Verification receipt: [`../../VERIFY-147.md`](../../VERIFY-147.md).
- Lean family documentation: [`../../lean/docs/frankl-height-six-restrictions.md`](../../lean/docs/frankl-height-six-restrictions.md).
- Preserved original research dossier: [`../../research/reports/2026-11-29-frankl-height-six/`](../../research/reports/2026-11-29-frankl-height-six/).

## Citation

```bibtex
@misc{frankl-height-six-restrictions-2026,
  title        = {Density and Structural Restrictions, High-Mass Bridge, Unconditional 23,000 Ground-Label Cutoff, and Sharp Three-Term Cubic Star-Moment Asymptotics for Height-Six Frankl Counterexamples},
  year         = {2026},
  howpublished = {Lean 4 formalization in \texttt{derekblair/math-proofs}, PR \#147},
  note         = {Module \texttt{MathProofs.FranklHeightSixRestrictions}}
}
```
