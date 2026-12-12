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
| Two nested extra members have gap at most four | **Proved in Lean** (`TwoZero.nested_gap_five_absurd`). Every `TwoZero` pair is incomparable or has nested gap at most four (`TwoZero.nestedGapSmall`). The proof uses direct incidence counting, without weighted pairing or finite checks |
| Two incomparable extra members cannot both have three-point complements | **Proved in Lean** (`TwoZero.incomparable_three_absurd`). Rectangle packing and averaging give `W ≤ 3R + 6`, against Vaughan's weight bound. Every pair satisfies `SmallCrossFree` (`TwoZero.smallCrossFree`) |
| Nested configurations are impossible, whether the smaller complement is attached or atomic | **Proved in Lean** (`TwoZero.nested_attached_absurd`, `TwoZero.nested_atomic_absurd`, `TwoZero.nested_absurd`). This eliminates audit gap G1 and replaces the pull request's two nested censuses, without a finite check |
| Incomparable configurations with an attached complement (size ≥ 5, both attached, paired with size 3, or paired with an atomic complement) are impossible, and both-atomic forces `n < 1024` | **Proved in Lean** (`TwoZero.incomparable_attached_five_absurd`, `TwoZero.incomparable_both_attached_absurd`, `TwoZero.incomparable_attached_three_absurd`, `TwoZero.incomparable_one_attached_absurd`, `TwoZero.incomparable_both_atomic_large_absurd`). This replaces the pull request's two one-attached censuses. Every `TwoZero` pair is incomparable, has two atomic complements and `n < 1024` (`TwoZero.boundedCrossFree`, `TwoZero.card_lt_1024`, `CriticalPair.card_lt_1024`) |
| `|F| ≥ 4n + 10` for all `n ≥ 1024` | **Proved in Lean**, assuming only Vaughan's three-sets theorem (`FranklHeightSix.headline_of_large`; neither `HeightFive` nor `FranklTwelve` is needed) |
| The purely bounded residual configurations (`n < 1024`) ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `BoundedResidualLargeCrossRest 3` and `BoundedResidualLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_boundedResidualLargeCrossRest`). Equivalent to `SmallResidualLargeCrossRest` and `ResidualLargeCrossRest` (`smallResidualLargeCrossRest_iff_boundedResidualLargeCrossRest`, `residualLargeCrossRest_iff_boundedResidualLargeCrossRest`) |
| The four cases of `BandRest 3` and `BandRest 4` ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `BandRest 3` and `BandRest 4` as hypotheses (`FranklHeightSix.headline_of_bandRest`) |
| The two remaining cases ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `AtMostOneExtra 3` and `AtMostOneExtra 4` as hypotheses (`FranklHeightSix.headline_of_atMostOneExtra`). Given `FranklTwelve` and `VaughanThree`, `AtMostOneExtra k` is equivalent to `BandRest k` for k = 3, 4 (`bandRest_iff_atMostOneExtra`) |
| The configurations with two large cross unions ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_twoLargeCrossRest`). Given `FranklTwelve` and `VaughanThree`, `TwoLargeCrossRest k` is equivalent to `AtMostOneExtra k` for k = 3, 4 (`atMostOneExtra_iff_twoLargeCrossRest`) |
| The incomparable and small-gap configurations ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `ResidualLargeCrossRest 3` and `ResidualLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_residualLargeCrossRest`). Given `FranklTwelve` and `VaughanThree`, these are equivalent to `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4` (`twoLargeCrossRest_iff_residualLargeCrossRest`) |
| The other incomparable configurations and small nested gaps ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `VaughanThree`, `SmallResidualLargeCrossRest 3` and `SmallResidualLargeCrossRest 4` as hypotheses (`FranklHeightSix.headline_of_smallResidualLargeCrossRest`). These are equivalent to the previous residual hypotheses (`residualLargeCrossRest_iff_smallResidualLargeCrossRest`) |
| The five cases left without Vaughan's theorem ⇒ \|F\| ≥ 4n + 10 | **Proved in Lean**, with `HeightFive`, `FranklTwelve`, `FifthBandRest` and `SixthBandRest` as hypotheses (`FranklHeightSix.headline_of_bandRests`) |
| \|F\| ≥ 4n + 10 (the pull request's headline, all `n`) | Stated exactly (`FranklHeightSix.Headline`), **not proved for `n < 1024`** (proved for all `n ≥ 1024` from `VaughanThree` alone in `headline_of_large`). The remaining purely bounded configurations (`n < 1024`, incomparable with two atomic complements; audit gap G1 and the nested and one-attached families discharged) are argued in the pull request's dossier with two exact C++ censuses, and are neither formalized nor claimed here |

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
  (arXiv:1903.02317, Theorem 7), enters as the explicit hypothesis `VaughanThree`. It supplies
  the sparse-triple weight bound in the sixth band's case (p, q) = (1, 0), in the case (1, 1)
  of both bands, and in the size-three incomparable exclusion. The remaining case hypotheses
  inherit it through those arguments.
- The remaining gap is purely bounded (`n < 1024`): `BoundedResidualLargeCrossRest 3` and
  `BoundedResidualLargeCrossRest 4`, stating that every critical pair of a minimum counterexample
  with `|F| = 4n + 6`, respectively `4n + 8`, and every `TwoZero` pair satisfying
  `BoundedCrossFree` has `N11 ≤ n`. This leaves only incomparable pairs with two atomic
  complements (not both of size 3) and `n < 1024`: `BoundedCrossFree` says exactly that the pair
  is incomparable, both complements are atomic, and `n < 1024`. Nested pairs are impossible
  whether the smaller complement is attached or atomic (`TwoZero.nested_absurd`), and so are
  incomparable pairs with one attached complement (`b ≤ 4`) and one atomic complement (`c ≥ 4`)
  (`TwoZero.incomparable_one_attached_absurd`), for every `n ≥ 13`. Audit gap G1 (nested
  attached `B`) is completely discharged (`TwoZero.nested_attached_absurd`). For `n ≥ 1024`, `|F| ≥ 4n + 10` is proved from `VaughanThree` alone
  (`FranklHeightSix.headline_of_large`). Given `FranklTwelve` and `VaughanThree`, the bounded
  hypotheses are equivalent to `SmallResidualLargeCrossRest`, `ResidualLargeCrossRest`,
  `TwoLargeCrossRest`, `AtMostOneExtra` and `BandRest`
  (`smallResidualLargeCrossRest_iff_boundedResidualLargeCrossRest`,
  `residualLargeCrossRest_iff_boundedResidualLargeCrossRest`,
  `twoLargeCrossRest_iff_residualLargeCrossRest`, `atMostOneExtra_iff_twoLargeCrossRest`,
  `bandRest_iff_atMostOneExtra`). `BandRest 3` is `FifthBandRest`, and `SixthBandRest` implies
  `BandRest 4`. Given `HeightFive`, `RemainingBandsExcluded` implies all of these case hypotheses
  (`remainingBandsExcluded_iff`, `bandRests_of_lastTwoBandsExcluded`,
  `bandRest_four_of_sixthBandRest`, `atMostOneExtra_of_bandRest`,
  `twoLargeCrossRest_of_atMostOneExtra`).
- Two weight bounds replace Vaughan's theorem in other arguments: the top of the family avoiding
  both coordinates and the trace weight (Remarks 6.7 and 8.3 of the paper). In the case (1, 1)
  the top also replaces the pull request's disjoint-support bound and its kernel-checked banks
  for 13 ≤ n ≤ 63 (Remark 11.5). In the case (2, 0) with at most one large cross union, the
  pull request's local caps enter the averaging itself, which replaces its computer census for
  13 ≤ n ≤ 99 (Remark 12.22). For nested gaps of at least five, direct incidence counting
  replaces the pull request's weighted pairing and its finite checks (Theorem 12.14). For
  incomparable pairs with two three-point complements, rectangle packing and averaging give the
  contradiction without a finite check (Theorem 12.15). For attached nested and incomparable
  configurations, the height-two chain `E ⊂ C_a ⊂ C_z ⊂ U` gives `d_B ≤ 1` directly, closing
  every attached nested case without audit gap G1 or finite checks (Theorems 12.16 and 12.18).
  The nested atomic case and the one-attached case are then excluded completely for `n ≥ 13`:
  both rectangle products are kept on the left of the weight ceilings, and the height-two bound
  `(d − 1)² ≤ W_out` is combined with a five-level projection quota on the active rows
  (Theorems 12.16 and 12.18, with the earlier tail bounds `n < 512` and `n < 64` in Remarks 12.17
  and 12.19). The remaining infinite tail (`n ≥ 1024`, both complements atomic) is proved
  directly (Theorem 12.20). No proof uses the pull request's computer checks.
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
