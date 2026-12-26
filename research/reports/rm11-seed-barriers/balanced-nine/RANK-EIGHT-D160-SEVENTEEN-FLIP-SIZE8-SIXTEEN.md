# Sixteen local corrections are excluded on an eight-site side

In the 17-flip case at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the eight-site side now needs 12 or 14 local corrections. This is a partial computational result, not Lean-verified.

The rank-five side and the high rank-six weights have already been excluded. For this replay include the rank-six centered weights 58, 76 and 82; the independent curvature check for weight 58 also applies. With 16 local corrections the total pair count is (p=0,1). The opposite side has 15 spectral sites, count (1-p), and weight (145-3p-w) if the small centered weight is (w). The only one of these six pairs not included in this run is ((0,60)), which already has no scalar candidate in the [high-count census](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE8-LOW-COUNTS.md). All opposite cases have full affine rank by the low-correction lemma.

Use the exact affine-basis exchange bank for the opposite signed spectrum. At one correction the correction site is forced by the XOR of the centered spatial support. This is an unpaired correction since (p=0), so its sign is forced. Reconstruct and test the opposite signed phase and pins. Mark the opposite centered zeros and, when present, the unpaired correction site. These marked points must belong to the small centered support outside at most (p) positions: a zero outside the other centered support requires a collapsed pair, while both centers are nonzero at an unpaired correction.

The small centered support is a union of two-site cosets of its period line. For each of the 127 period lines, project the marked positions to the quotient. With (p=1), allow one marked point to lie outside, deleting its projected position when it was the only marked member of that coset. Complete the projected marked set to the appropriate small support size. Its nonconstant absolute character-sum histogram must equal one of the exact histograms of the normalized small shapes for that weight; affine recoding preserves this histogram. The checker conservatively retains any branch requiring more than three added quotient points. It retains none in the entire replay.

| Opposite corrections | Opposite weight | Shape candidates | Scalar | Rank six | Pins | Geometry passes |
|---:|---:|---:|---:|---:|---:|---:|
|0|66|510|510|0|0|0|
|0|84|916|916|211|211|0|
|1|63|0|0|0|0|0|
|1|69|15788|9089|1738|1738|0|
|1|87|137077|87869|37869|19888|0|

The generator visits 1,788,661 unsigned shapes and 228,948,608 signed rows. All 154,291 scalar-prefiltered rows were passed to the replay, which completed with zero geometry passes.

## Replay

From `exploratory/`:
```bash
set -euo pipefail
g++ -O3 -std=c++20 rank-eight-d160-w17-opp-target-shapes.cpp -o /tmp/rm9-w17-gen
g++ -O3 -std=c++20 rank-eight-d160-w17-size8-r6-k16-opp-geometry.cpp -o /tmp/rm9-w17-geom
printf '%s\n' '0 84' '0 66' '1 87' '1 69' '1 63' > /tmp/rm9-w17-target
/tmp/rm9-w17-gen 7 1 /tmp/rm9-w17-target | /tmp/rm9-w17-geom
```
