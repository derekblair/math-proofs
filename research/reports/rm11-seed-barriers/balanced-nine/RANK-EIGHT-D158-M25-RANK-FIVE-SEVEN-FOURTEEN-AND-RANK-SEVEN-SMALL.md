# Three correction counts excluded in the 25-point branch

This is an exact external exclusion of three cases in the
25-point, affine-rank-eight, weight-136, distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It is not an end-to-end Lean certificate or a full-class exclusion.
Five signed classes in this branch remain open.

## Rank-five class 7: fourteen corrections

Of 239 radical slots, 28 fail the prior joint moment sieve.
Across the remaining 211 slots, 2,122,267 projected joins
give 890,211 seeds and 1,745,876,096 normalized physical
lifts. The full local checker finds 27,195,364 scalar rows,
17,214,180 rank-six phase rows, and 3,329,400 signed pins.

All 32 interleaved physical shards finish. The [affine
quotient](RANK-EIGHT-D158-M25-RANK-FIVE-AFFINE-PIN-QUOTIENT.md)
covers all signed pins in 121,439 representatives. The
optimized exact opposite replay rejects all 191,603 quota
calls. A separate checker recounts the quotas and evaluates
256 signed Walsh controls on the representatives. The plain
opposite replay is not part of this result.

## Rank-seven class 0: five and seven corrections

The local solver puts each supplied radical in coordinate 6,
then works with the two 64-point halves. On each half the
solver builds the complete marginal Walsh bank using exact
suffix reachability for the site-count, zero-count and
single-frequency menus. The join checks the paired palette;
the signed mass and rank-six phase tests then give physical
pins. No frequency pairs are omitted.

The centered group stabilizing the radical preserves both
halves and all conditions on the active bank. It is enough to
pair one representative per active-bank orbit with the entire
inactive bank, since any feasible pair moves together. For
every slot the implementation enumerates attained active
images and verifies the image count against the original bank.

- **Five corrections:** 49 normalized slots. The completely
  unquotiented local replay yields 30 pins; both exact
  opposite configurations reject all 180 calls. The active
  quotient reduces this to two pins, which both configurations
  also reject. All 30 raw signed pins pass direct Walsh
  readback.
- **Seven corrections:** 328 normalized slots. The active
  quotient leaves 6,420 pins before the full 5,040-element
  centered-group quotient reduces them to 51 representatives.
  Both opposite configurations reject all 197 calls; direct
  Walsh readback independently checks all 51 representatives
  and every admissible quota. The full-group quotient marks
  only attained images of retained rows. On the raw
  count-five test it agrees with direct lexicographic orbit
  minimization.

## Replay

Concatenate [part 0](m25-r5-j7-and-r7-small-part-00) and
[part 1](m25-r5-j7-and-r7-small-part-01), then base64-decode.
The gzip SHA-256 is
`ca25e20bb3e3c16ae282b0debda3fdfd3ce47b7e583d438218446564282e4319`.
After extraction, run `bash replay-r5.sh` for rank five and
`bash replay-r7.sh 5` or `bash replay-r7.sh 7` for rank seven.
