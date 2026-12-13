# Minimum height-six Frankl counterexamples: four size bands and a reduction of the last two

[`paper.tex`](paper.tex) records pull request #138 at the scope at which it is established
(the updated `paper.tex` governs tranche 8; [`paper.pdf`](paper.pdf) is the historical 36-page
tranche-7 PDF pending regeneration on a machine with Tectonic/LaTeX). The verification receipt is
[`VERIFY-138.md`](../../VERIFY-138.md) at the repository root.

## Result

A *counterexample of height at most six* is a nonempty union-closed family of distinct
nonempty finite sets with these two properties:
- no chain has more than six members;
- no element lies in more than half of the members.

A *minimum* counterexample has the fewest members and, among those, the smallest universe.
Its universe has `n` points. A *critical pair* `(x, y)` is a point `x` in exactly half of the
members and an undominated point `y` in more than half of the members avoiding `x`. `N11` and
`N00` count the members containing both points and neither.

| Statement | Status |
|---|---|
| \|F\| ≥ 4n − 2 (Tian) | **Proved in Lean**, unconditionally (`FranklHeightSix.tian_bound`) |
| \|F\| ≥ 4n + 2 | **Proved in Lean, assuming the height-five theorem** (`FranklHeightSix.floor_bound`) |
| \|F\| ≥ 4n + 4 | **Proved in Lean, assuming the height-five theorem** (`FranklHeightSix.third_band_bound`). The core, \|F\| ≠ 4n + 2 when n ≥ 8, is `IsMinimum.card_ne_four_mul_add_two` |
| \|F\| ≥ 4n + 6 | **Proved in Lean, assuming the height-five theorem** (`FranklHeightSix.fourth_band_bound`). The core, \|F\| ≠ 4n + 4 when n ≥ 8, is `IsMinimum.card_ne_four_mul_add_four` |
| \|F\| ≥ 4n + 8 | **Proved in Lean, assuming the height-five and twelve-element theorems and `FifthBandRest`** (`FranklHeightSix.fifth_band_bound`). The core, \|F\| ≠ 4n + 6 when n ≥ 13 and every critical pair has N11 + N00 ≤ 2n, is `IsMinimum.card_ne_four_mul_add_six` |
| \|F\| ≠ 4n + 8 when n ≥ 13 and every critical pair has N11 < n | **Proved in Lean** (`IsMinimum.card_ne_four_mul_add_eight`) |
| \|F\| ≠ 4n + 8 when n ≥ 13, no point lies in three three-element members, and every critical pair has N11 + N00 ≤ 2n | **Proved in Lean** (`IsMinimum.card_ne_four_mul_add_eight_of_triples`) |
| A critical pair of \|F\| = 4n + 6 or 4n + 8 with N11 ≤ n has N11 + N00 ≤ 2n, when n ≥ 13 and no point lies in three three-element members | **Proved in Lean** (`CriticalPair.card_add_le_of_le`). This excludes the case (p, q) = (1, 1) of both bands |
| A critical pair of \|F\| = 4n + 6 or 4n + 8 has two distinct large cross unions, when n ≥ 13 and no point lies in three three-element members | **Proved in Lean** (`CriticalPair.two_large_crosses`). A cross union is X ∪ Y with X containing x but not y and Y containing y but not x; it is large if it misses at least three points. This excludes the case (p, q) = (2, 0) of both bands with at most one large cross union |
| Two nested extra members have gap at most four | **Proved in Lean** (`TwoZero.nested_gap_five_absurd`). Every `TwoZero` pair is incomparable or has nested gap at most four (`TwoZero.nestedGapSmall`). The proof uses direct incidence counting, without weighted pairing or finite checks |
| Two incomparable extra members cannot both have three-point complements | **Proved in Lean** (`TwoZero.incomparable_three_absurd`). Rectangle packing and averaging give `W ≤ 3R + 6`, against Vaughan's weight bound. Every pair satisfies `SmallCrossFree` (`TwoZero.smallCrossFree`) |
| Nested configurations are impossible, whether the smaller complement is attached or atomic | **Proved in Lean** (`TwoZero.nested_attached_absurd`, `TwoZero.nested_atomic_absurd`, `TwoZero.nested_absurd`). This eliminates audit gap G1 and replaces the pull request's two nested censuses, without a finite check |
| Incomparable configurations with an attached complement (size ≥ 5, both attached, paired with size 3, or paired with an atomic complement) are impossible | **Proved in Lean** (`TwoZero.incomparable_attached_five_absurd`, `TwoZero.incomparable_both_attached_absurd`, `TwoZero.incomparable_attached_three_absurd`, `TwoZero.incomparable_one_attached_absurd`). This replaces the pull request's two one-attached censuses |
| Incomparable configurations with two atomic complements are impossible for every `n ≥ 13` | **Proved in Lean** (`TwoZero.incomparable_both_atomic_absurd`, combining analytic exclusions for `min(b, c) ≤ 4`, `b - h ≤ 4, c ≥ 5`, and `b, c ≥ 5, n ≥ 66` with twelve pure kernel-`rfl` checks in `BothAtomicCert.lean` on `13 ≤ n ≤ 65`). Replaces the pull request's two both-atomic censuses. Hence no `TwoZero` pair and no critical pair of bands `k = 3, 4` exists for `n ≥ 13` (`TwoZero.absurd`, `CriticalPair.absurd`; earlier `BoundedCrossFree` and `card_lt_1024` retained unchanged) |
| `|F| ≥ 4n + 10` for all `n ≥ 1024` | **Proved in Lean**, assuming only Vaughan's three-sets theorem (`FranklHeightSix.headline_of_large`; neither `HeightFive` nor `FranklTwelve` is needed) |
| `|F| ≥ 4n + 10` for all `n ≥ 13` | **Proved in Lean**, assuming only Vaughan's three-sets theorem (`FranklHeightSix.headline_of_thirteen`; neither `HeightFive` nor `FranklTwelve` is needed) |
| The purely bounded residual configurations (`n < 1024`) ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `BoundedResidualLargeCrossRest 3` and `BoundedResidualLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_boundedResidualLargeCrossRest`). All residual case hypotheses (`BoundedResidualLargeCrossRest`, `BandRest`, `LastTwoBandsExcluded`) are now discharged from `FranklTwelve` and `VaughanThree` (`boundedResidualLargeCrossRest_of_published`, `bandRest_of_published`, `lastTwoBandsExcluded_of_published`) |
| The four cases of `BandRest 3` and `BandRest 4` ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `BandRest 3` and `BandRest 4` as hypotheses (`FranklHeightSix.headline_of_bandRest`) |
| The two remaining cases ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `AtMostOneExtra 3` and `AtMostOneExtra 4` as hypotheses (`FranklHeightSix.headline_of_atMostOneExtra`). Given `FranklTwelve` and `VaughanThree`, `AtMostOneExtra k` is equivalent to `BandRest k` for k = 3, 4 (`bandRest_iff_atMostOneExtra`) |
| The configurations with two large cross unions ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_twoLargeCrossRest`). Given `FranklTwelve` and `VaughanThree`, `TwoLargeCrossRest k` is equivalent to `AtMostOneExtra k` for k = 3, 4 (`atMostOneExtra_iff_twoLargeCrossRest`) |
| The incomparable and small-gap configurations ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `ResidualLargeCrossRest 3` and `ResidualLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_residualLargeCrossRest`). Given `FranklTwelve` and `VaughanThree`, these are equivalent to `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4` (`twoLargeCrossRest_iff_residualLargeCrossRest`) |
| The other incomparable configurations and small nested gaps ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `SmallResidualLargeCrossRest 3` and `SmallResidualLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_smallResidualLargeCrossRest`). These are equivalent to the previous residual hypotheses (`residualLargeCrossRest_iff_smallResidualLargeCrossRest`) |
| The five cases left without Vaughan's theorem ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `FifthBandRest` and `SixthBandRest` as hypotheses (`FranklHeightSix.headline_of_bandRests`) |
| \|F\| ≥ 4n + 10 (the pull request's headline, all `n`) | **Proved in Lean, assuming `FranklTwelve` and `VaughanThree`** (`FranklHeightSix.headline_of_franklTwelve_vaughanThree`; `HeightFive` is not needed, and `headline_of_published` retains it as an optional third argument). All six size bands, audit gap G1, and all six C++ censuses of PR #138 are completely replaced by kernel-checked Lean proofs. Not proved unconditionally: `FranklTwelve` and `VaughanThree` remain external published hypotheses |

Details of the Lean results:
- The development is in
  [`lean/MathProofs/FranklHeightSix/`](../../lean/MathProofs/FranklHeightSix/), with scope
  document [`lean/docs/frankl-height-six-near-floor.md`](../../lean/docs/frankl-height-six-near-floor.md).
- The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
  They have no `sorry` and no `native_decide`.
- The repository's CI builds them, through `lean/Mathproofs.lean`.
- The height-five theorem (Shimizu, Zenodo 23244603; Wang, Zenodo 23252932) enters as the
  explicit hypothesis `HeightFive` in the earlier band-by-band bounds, and only to give `n ≥ 8`.
  It is no longer needed for `Headline` (`headline_of_franklTwelve_vaughanThree`), because
  `FranklTwelve` already gives `n ≥ 13 ≥ 8` (`headline_of_published` retains it as an optional
  third argument).
- The twelve-element case of Frankl's conjecture (Vučković–Živković) enters as the explicit
  hypothesis `FranklTwelve`, and only to give `n ≥ 13`, as in the pull request.
- Vaughan's three-sets theorem (2004), "any union-closed family that contains three 3-sets with
  a common element satisfies Frankl's conjecture" in the form reported by Pulaj
  (arXiv:1903.02317, Theorem 7), enters as the explicit hypothesis `VaughanThree`. It supplies
  the sparse-triple weight bound in the sixth band's case (p, q) = (1, 0), in the case (1, 1)
  of both bands, and in the incomparable exclusions.
- All pull-request case hypotheses (`BoundedResidualLargeCrossRest 3, 4`, `BandRest 3, 4`,
  `LastTwoBandsExcluded`, and every equivalent earlier residual hypothesis) are now completely
  discharged from `FranklTwelve` and `VaughanThree` (`boundedResidualLargeCrossRest_of_published`,
  `bandRest_of_published`, `lastTwoBandsExcluded_of_published`). Nested pairs are impossible
  whether the smaller complement is attached or atomic (`TwoZero.nested_absurd`), incomparable
  pairs with an attached complement are impossible (`TwoZero.incomparable_one_attached_absurd`),
  and incomparable pairs with two atomic complements are impossible for every `n ≥ 13`
  (`TwoZero.incomparable_both_atomic_absurd`). Thus no `TwoZero` pair and no critical pair of
  bands `k = 3, 4` exists for `n ≥ 13` (`TwoZero.absurd`, `CriticalPair.absurd`). Audit gap G1
  is completely discharged. For every `n ≥ 13`, `|F| ≥ 4n + 10` is proved from `VaughanThree`
  alone (`FranklHeightSix.headline_of_thirteen`); adding `FranklTwelve` gives the full `Headline`
  (`FranklHeightSix.headline_of_franklTwelve_vaughanThree`). Only the external published theorems
  (`FranklTwelve` and `VaughanThree`, plus `HeightFive` for the earlier per-band statements)
  remain unformalized hypotheses.
- Two weight bounds replace Vaughan's theorem in other arguments: the top of the family avoiding
  both coordinates and the trace weight (Remarks 6.7 and 8.3 of the paper). In the case (1, 1)
  the top also replaces the pull request's disjoint-support bound and its kernel-checked banks
  for 13 ≤ n ≤ 63 (Remark 11.5). In the case (2, 0) with at most one large cross union, the
  pull request's local caps enter the averaging itself, which replaces its computer census for
  13 ≤ n ≤ 99 (Remark 12.23). For nested gaps of at least five, direct incidence counting
  replaces the pull request's weighted pairing and its finite checks (Theorem 12.14). For
  incomparable pairs with two three-point complements, rectangle packing and averaging give the
  contradiction without a finite check (Theorem 12.15). For attached nested and incomparable
  configurations, the height-two chain `E ⊂ C_a ⊂ C_z ⊂ U` gives `d_B ≤ 1` directly, closing
  every attached nested case without audit gap G1 or finite checks (Theorems 12.16 and 12.18).
  The nested atomic case and the one-attached case are excluded completely for `n ≥ 13` by
  keeping both rectangle products on the left of the weight ceilings and combining `(d − 1)² ≤ W_out`
  with a five-level projection quota on the active rows (Theorems 12.16 and 12.18, with the
  earlier tail bounds `n < 512` and `n < 64` in Remarks 12.17 and 12.19). Incomparable
  both-atomic pairs are excluded completely for `n ≥ 13` by combining four analytic exclusions
  (`b − h ≤ 3`, `b − h = 4` for `n ≥ 18`, `(b, c) ∈ {(3, 4), (4, 4)}`, and `b, c ≥ 5` for
  `n ≥ 66`) with twelve pure kernel-`rfl` checks covering `13 ≤ n ≤ 65` (Theorem 12.20, with the
  earlier `n < 1024` tail bound in Remark 12.21). None of the pull request's six external C++
  censuses is used.
- The partner coordinate is chosen by minimality, not by the height-five theorem.

The paper makes no claim of a solution of the height-six case and no claim of priority.

## Build

The historical 36-page tranche-7 PDF (`paper.pdf`, sha256
`9ae125fd3dfa9b66bc88554cd3f052c27c2153c2e8026dc9d26ced13384bd442`) was built offline with
Tectonic 0.17.0 and its cached bundle. `paper.tex` has since been updated for tranche 8 (complete
both-atomic exclusion and `Headline` from `FranklTwelve` and `VaughanThree`); `paper.pdf` awaits
regeneration on a machine with Tectonic or LaTeX installed:

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --keep-logs --outdir <dir> paper.tex
```

That `SOURCE_DATE_EPOCH` is 2026-12-10T00:00:00Z. With it, repeated builds are
byte-identical. `VERIFY-138.md` records the build and verification details.

## Citation

```bibtex
@misc{mathproofs2026franklheightsix,
  title = {{Minimum height-six Frankl counterexamples: four size bands and a reduction of the last two}},
  howpublished = {math-proofs preprint
                  \href{https://github.com/derekblair/math-proofs/blob/master/preprints/frankl-height-six-near-floor-December-10-2026/paper.pdf}{math-proofs:frankl-height-six-near-floor}},
  year = {2026},
  month = dec,
  note = {Draft of 10 December 2026. Lean formalization in lean/MathProofs/FranklHeightSix/.}
}
```
