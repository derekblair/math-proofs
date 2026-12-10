import MathProofs.FranklHeightSix.Main

/-!
# Height-six Frankl counterexamples

Umbrella module for the Lean formalization of PR #138
(`research/dossiers/frankl-height-six-near-floor/`, preprint
`preprints/frankl-height-six-near-floor-December-10-2026/`). Scope:
`lean/docs/frankl-height-six-near-floor.md`.

* `FranklHeightSix.Basic`: counterexamples, minimum counterexamples, `Headline`, `HeightFive`.
* `FranklHeightSix.Small`: no member has fewer than three points; height five forces `n ≥ 8`.
* `FranklHeightSix.Deletion`: deleting a coordinate injectively keeps a counterexample.
* `FranklHeightSix.Minimality`: Tian's Lemmas 2.1–2.3 (separation, even size, a critical
  coordinate, the sets `C_a`, undominated coordinates).
* `FranklHeightSix.Staircase`: the partner, the staircase, Tian's `|F| ≥ 4n - 2`, floor pairs.
* `FranklHeightSix.Height`: counting union-closed families of height at most one or two; height
  lost below a chain of larger members or along a lift.
* `FranklHeightSix.LargeClosure`: `|U \ C_a| ≥ 3` forces the members avoiding `a` to have
  height at most three.
* `FranklHeightSix.CrossBound`: deficit cancellation, principal complements and the
  cross-complement bound.
* `FranklHeightSix.LowWeight`: union-closed families of excess at most three have at most six
  members.
* `FranklHeightSix.Floor`: averaging and the floor exclusion `|F| ≥ 4n + 2`.
* `FranklHeightSix.Trim`: per-coordinate cell bounds with trimmed fibres; averaging over pairs.
* `FranklHeightSix.Band.Basic`: the band `|F| = 4n + 2k`, its cells and shared tools.
* `FranklHeightSix.Band.Regular`: the three cases closed by averaging and low weight.
* `FranklHeightSix.Band.Exceptional`: the exceptional case (rectangle, traces, incidence,
  projection, height bounds) and its integer facts `ExceptionalBounds`.
* `FranklHeightSix.ThirdBand.Scalar`, `FranklHeightSix.ThirdBand`: the third band (`k = 1`),
  `|F| ≥ 4n + 4`.
* `FranklHeightSix.FourthBand.Scalar`, `FranklHeightSix.FourthBand`: the fourth band (`k = 2`),
  `|F| ≥ 4n + 6`.
* `FranklHeightSix.Main`: `tian_bound`, `floor_bound`, `third_band_bound`, `fourth_band_bound`
  and the reduction `headline_of_lastTwoBandsExcluded` of `Headline` to the two unformalized
  bands.
-/
