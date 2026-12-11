# Minimum height-six Frankl counterexamples: four size bands and a reduction of the last two

[`paper.tex`](paper.tex) and [`paper.pdf`](paper.pdf) record pull request #138 at the
scope at which it is established. The verification receipt is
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
| The four cases of `BandRest 3` and `BandRest 4` ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `BandRest 3` and `BandRest 4` as hypotheses (`FranklHeightSix.headline_of_bandRest`) |
| The two remaining cases ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `AtMostOneExtra 3` and `AtMostOneExtra 4` as hypotheses (`FranklHeightSix.headline_of_atMostOneExtra`). Given `FranklTwelve` and `VaughanThree`, `AtMostOneExtra k` is equivalent to `BandRest k` for k = 3, 4 (`bandRest_iff_atMostOneExtra`) |
| The configurations with two large cross unions ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_twoLargeCrossRest`). Given `FranklTwelve` and `VaughanThree`, `TwoLargeCrossRest k` is equivalent to `AtMostOneExtra k` for k = 3, 4 (`atMostOneExtra_iff_twoLargeCrossRest`) |
| The five cases left without Vaughan's theorem ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `FifthBandRest` and `SixthBandRest` as hypotheses (`FranklHeightSix.headline_of_bandRests`) |
| \|F\| ≥ 4n + 10 (the pull request's headline) | Stated exactly (`FranklHeightSix.Headline`), **not proved**. The configurations with two large cross unions are argued in the pull request's dossier, on paper and with exact computer checks, but are neither formalized nor claimed here |

Details of the Lean results:
- The development is in
  [`lean/MathProofs/FranklHeightSix/`](../../lean/MathProofs/FranklHeightSix/), with scope
  document [`lean/docs/frankl-height-six-near-floor.md`](../../lean/docs/frankl-height-six-near-floor.md).
- The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
  They have no `sorry` and no `native_decide`.
- The repository's CI builds them, through `lean/Mathproofs.lean`.
- The height-five theorem (Shimizu, Zenodo 23244603; Wang, Zenodo 23252932) enters as the
  explicit hypothesis `HeightFive`, and only to give `n ≥ 8`.
- The twelve-element case of Frankl's conjecture (Vučković–Živković) enters as the explicit
  hypothesis `FranklTwelve`, and only to give `n ≥ 13`, as in the pull request.
- Vaughan's three-sets theorem (2004), "any union-closed family that contains three 3-sets with
  a common element satisfies Frankl's conjecture" in the form reported by Pulaj
  (arXiv:1903.02317, Theorem 7), enters as the explicit hypothesis `VaughanThree`. It is used
  only in the sixth band's case (p, q) = (1, 0) and in the case (1, 1) of both bands, to show
  that no point lies in three three-element members, as in the pull request. The case (2, 0)
  uses it only through those cases (`CriticalPair.ground_lt_both`).
- The remaining gap is `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4`: every critical pair of
  a minimum counterexample with \|F\| = 4n + 6, respectively 4n + 8, that has two distinct large
  cross unions has N11 ≤ n. Since two distinct large cross unions are two members containing
  both points besides the staircase, these are the configurations of the case (p, q) = (2, 0)
  with two large cross unions, which the pull request calls two actually realized large
  complements. Given `FranklTwelve` and `VaughanThree`, they are equivalent to the third
  tranche's hypotheses `AtMostOneExtra 3` and `AtMostOneExtra 4` (every critical pair has
  N11 ≤ n), and so to its hypotheses
  `BandRest 3` and `BandRest 4` (every critical pair has N11 + N00 ≤ 2n), because the case
  (1, 1) is proved. `BandRest 3` is the second tranche's `FifthBandRest`, and its
  `SixthBandRest` implies `BandRest 4`. Given `HeightFive`, the first tranche's hypothesis
  `RemainingBandsExcluded` implies all of these case hypotheses
  (`remainingBandsExcluded_iff`, `bandRests_of_lastTwoBandsExcluded`,
  `bandRest_four_of_sixthBandRest`, `atMostOneExtra_of_bandRest`,
  `twoLargeCrossRest_of_atMostOneExtra`).
- Outside three cases the proofs do not use Vaughan's theorem: two weight bounds replace it,
  the top of the family avoiding both coordinates and the trace weight (Remarks 6.7 and 8.3 of
  the paper). In the case (1, 1) the top also replaces the pull request's disjoint-support
  bound and its kernel-checked banks for 13 ≤ n ≤ 63 (Remark 11.5). In the case (2, 0) with at
  most one large cross union, the pull request's local caps enter the averaging itself, which
  replaces its computer census for 13 ≤ n ≤ 99 (Remark 12.14). No proof uses the pull
  request's computer checks.
- The partner coordinate is chosen by minimality, not by the height-five theorem.

The paper makes no claim of a solution of the height-six case and no claim of priority.

## Build

The PDF was built offline with Tectonic 0.17.0 and its cached bundle. No TeX installation
was used or changed:

```sh
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --keep-logs --outdir <dir> paper.tex
```

That `SOURCE_DATE_EPOCH` is 2026-12-10T00:00:00Z. With it, repeated builds are
byte-identical. `VERIFY-138.md` records the page count, the fonts and the digest.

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
