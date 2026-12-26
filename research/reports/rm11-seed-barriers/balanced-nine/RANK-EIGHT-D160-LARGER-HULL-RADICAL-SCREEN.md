# Radical-XOR correlation cuts on full-rank ten- and eleven-site sides

This is a necessary-condition screen at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), not a Lean proof. It removes signed template/count rows, not whole flip counts.

For a side with s occupied spectral sites and centered weight w, the opposite centered weight is 128+T−3p−w, and there are 40−T−s opposite spectral sites. Consequently the necessary opposite correlation is
`2*k + 2*(w-(60+3*T-s))/3 + 4*p`.
The [radical-half XOR argument](RANK-EIGHT-D160-NINE-SITE-RADICAL-CAPACITY.md) does not assume s=9. The code forms the baseline polar matrices for both allowed phases, then takes the maximum correlation upper bound over them and over all radicals and support halves. If this maximum falls below the threshold for p=0, no pair count can work. Otherwise each pair requires four more and the excess yields a cap. The bounds do not assume the smaller pair caps from the short-direction reductions, so they can be intersected with those caps afterward.

Starting from the signed affine templates that pass the scalar and moment screen, we deduplicate the same signed template/count surviving two parity modes.

| Total flips | Side size | Rows tested | Excluded even at zero pairs |
|---:|---:|---:|---:|
|11|10|103|11|
|11|11|336|41|
|13|10|130|13|

The thirteen-flip nine-site control also excludes weight 99 at count thirteen, as before. The larger survivors still require additional checks.

```bash
set -euo pipefail
cd exploratory
for s in 10 11; do
  python3 rank-eight-d160-signed-relation-direct.py "$s" 7 |
  python3 rank-eight-d160-w11-short-hull-screen.py "$s" 7
done | python3 rank-eight-d160-larger-hull-radical-screen.py 11

python3 rank-eight-d160-w13-full-nine-ten-screen.py 10 |
awk '{print $1,$3,$4,$5,$6,$7,1,$2}' |
sort -u |
python3 rank-eight-d160-larger-hull-radical-screen.py 13
```
