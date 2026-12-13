# Minimum height-six Frankl counterexamples: four size bands and a reduction of the last two

[`paper.tex`](paper.tex) records pull request #138 at the scope at which it is established
(the updated `paper.tex` governs tranche 9 — the **unconditional** Lean proof of `Headline`;
[`paper.pdf`](paper.pdf) is the 40-page tranche-9 PDF built from it). The verification receipt is [`VERIFY-138.md`](../../VERIFY-138.md) at the
repository root.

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
| Vaughan's three-sets theorem (`VaughanThree`) | **Proved in Lean, unconditionally** (`FranklHeightSix.vaughanThree`, via Poonen's weighting criterion, pair collapse, and pure kernel-`rfl` certificates in `Published/VaughanCert.lean`) |
| Bošnjak–Marković `n ≤ 11` theorem (`FranklEleven`) and `n ≥ 12` for every counterexample | **Proved in Lean, unconditionally** (`FranklHeightSix.franklEleven`, `Counterexample.twelve_le_ground`, via Marković's `FCFive` and pure kernel-`rfl` certificates in `Published/FranklElevenCert.lean`) |
| `|F| ≥ 4n + 10` for all `n ≥ 13` | **Proved in Lean, unconditionally** (`FranklHeightSix.headline_of_thirteen_uncond`; earlier conditional `headline_of_thirteen` retained) |
| `|F| ≥ 4n + 10` at `n = 12` | **Proved in Lean, unconditionally** (`FranklHeightSix.headline_of_twelve`, via `Twelve/RegularAndBands.lean`, `Twelve/Cert.lean`, `Twelve/TwoZeroTwelve.lean`, and `vaughanThree`) |
| \|F\| ≥ 4n + 10 (the pull request's headline, all `n`) | **Proved in Lean, unconditionally** (`FranklHeightSix.headline : Headline`, zero external hypotheses; combining `Counterexample.twelve_le_ground`, `headline_of_twelve`, and `headline_of_thirteen_uncond`). All six size bands, audit gap G1, all six C++ censuses of PR #138, `VaughanThree`, and the small-universe lower bound (`n ≤ 11` + `n = 12`) are completely machine-checked in Lean 4 with standard axioms only. All earlier conditional statements (`headline_of_franklTwelve`, `headline_of_franklTwelve_vaughanThree`, `headline_of_published`, etc.) are retained unchanged |

Details of the Lean results:
- The development is in
  [`lean/MathProofs/FranklHeightSix/`](../../lean/MathProofs/FranklHeightSix/), with scope
  document [`lean/docs/frankl-height-six-near-floor.md`](../../lean/docs/frankl-height-six-near-floor.md).
- The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
  They have no `sorry` and no `native_decide`.
- The repository's CI builds them, through `lean/Mathproofs.lean`.
- **Unconditional `Headline` (`FranklHeightSix.headline`).** Zero external hypotheses remain:
  - Vaughan's three-sets theorem (2004) is proved unconditionally as `FranklHeightSix.vaughanThree`
    (`Published/Poonen.lean`, `Published/PairCollapse.lean`, `Published/VaughanCert.lean`,
    `Published/VaughanThree.lean`), immediately yielding `|F| ≥ 4n + 10` unconditionally for all
    `n ≥ 13` (`FranklHeightSix.headline_of_thirteen_uncond`).
  - The Bošnjak–Marković eleven-element case of Frankl's conjecture (2008) is proved
    unconditionally as `FranklHeightSix.franklEleven` (`Published/FCFive.lean`,
    `Published/FranklElevenCert.lean`, `Published/FranklElevenA.lean`,
    `Published/FranklElevenB.lean`), forcing `n ≥ 12` for every counterexample
    (`Counterexample.twelve_le_ground`).
  - All six size bands at `n = 12` are excluded directly (`Twelve/RegularAndBands.lean`,
    `Twelve/Cert.lean`, `Twelve/TwoZeroTwelve.lean`, yielding `FranklHeightSix.headline_of_twelve`).
  - Combining `Counterexample.twelve_le_ground`, `headline_of_twelve`, and
    `headline_of_thirteen_uncond` proves `FranklHeightSix.headline : Headline` with no external
    hypotheses. `HeightFive` and `FranklTwelve` are no longer needed for `Headline`.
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

## Separate twelve-point supplement

Theorem 13.17 proves the result for grounds of size at most eleven. The
inequality `n ≥ 12` in the closing discussion is its consequence for
counterexamples. Theorem 13.18 handles the six size bands at twelve points.

The [supplement](../../lean/MathProofs/FranklTwelve/Reduction.lean) proves two
cases of the full twelve-element theorem. In a union-closed family with a
nonempty member on at most twelve points, some point lies in at least half the
members if either condition holds.

- No four-element member is contained in a five-element member.
- There are `t` triples and `q` four-sets with `11t + 7q < 51`.

The full `FranklTwelve` statement remains open in Lean.
[`franklTwelve_iff_residual` and the proof map](../../lean/docs/frankl-height-six-near-floor.md#supplement-on-the-twelve-element-theorem)
specify the remaining families. This supplement is independent of the paper's
62-file proof of the height-six bound.

## Build

`paper.pdf` (40 pages, sha256
`a31fbb01990e69bebd20d8d5c5d22958c7f44ebf1662ba6cf0c44197df3dcde8`) was built from the
tranche-9 `paper.tex` (unconditional `FranklHeightSix.headline : Headline`, 62 Lean files,
30,223 lines, commit `ef635da14`) with pdflatex (TinyTeX), two passes, no undefined
references. It can also be rebuilt offline with Tectonic:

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
