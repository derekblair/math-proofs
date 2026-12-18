# Radical capacity screens 1,786 larger nine-flip templates

This is an exact necessary-condition screen at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not a Lean proof and does not exclude the nine-flip branch.

The [full-rank short-side reduction](RANK-EIGHT-D160-NINE-FLIP-FULL-RANK-SHORT-SIDES.md) limits the selected low-pair side to ten, eleven, or twelve spectral sites, each of affine rank seven. Apply the [radical-half XOR correlation bound](RANK-EIGHT-D160-LARGER-HULL-RADICAL-SCREEN.md) to each signed scalar-compatible shape. At T=9 and size s the required opposite correlation is `2*k + 2*(w-(87-s))/3 + 4*p`. The replay takes the maximum over parity choices, radicals and support halves. If it is below the threshold at p=0 the row is impossible; otherwise its excess sets an upper bound on p. These are template/count rows after deduplicating two surviving parity choices, not numbers of Boolean functions.

| Side size | Rows tested | Excluded even at zero pairs |
|---:|---:|---:|
|10|76|8|
|11|229|29|
|12|1,481|240|

Some of these exclusions overlap earlier full replays and should not be added to those counts. The one remaining ten-site template is not removed by this test. The remaining eleven- and twelve-site cases require stronger conditions.

```bash
set -euo pipefail
cd exploratory
for s in 10 11 12; do
  python3 rank-eight-d160-basis-only-relation-bank.py "$s" 7 |
  python3 rank-eight-d160-w9-short-hull-screen.py "$s" 7
done | python3 rank-eight-d160-w9-larger-hull-radical-screen.py 9
```
