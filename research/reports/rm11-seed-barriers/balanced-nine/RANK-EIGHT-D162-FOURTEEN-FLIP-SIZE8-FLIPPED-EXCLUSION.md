# Fourteen flips at distance 162: flipped rank-five eight-site sides excluded

This eliminates a specific deficient eight-site branch of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The remaining quadratic phase possibilities are not decided here.
These are exact computations, not Lean verification.

Consider a rank-five eight-site side whose phase differs from q0
on its entire spectral hull and nowhere else. The local
[earlier exclusions](RANK-EIGHT-D162-FOURTEEN-FLIP-SHORT-SIDE-REDUCTION.md)
leave correction counts 10, 12 and 14. Normalize its six
affine-basis signs to positive; the two extra points with
their signs are classified up to the five coordinate permutations
by their individual weights, intersection weight and signs.
The scalar palette on the hull leaves only centered weights
52, 76 and 100.

For p total collapsed pairs the opposite side has 15 sites,
spatial weight 142−3p−w and count k'=14−p−k. When k'≤2 that
side has full affine rank. The affine-basis exchange generator
tested 1,788,661 unsigned shapes and all 228,948,608 signings
and retained 8,000,631 necessary scalar rows for the targeted
weights and counts. The opposite checker allows up to 4−k'
occupied paired sites wherever applicable, a safe relaxation.
For one or two corrections the spatial-support XOR fixes
the singleton or the pair displacement, respectively.

For k=14 the opposite count is zero. The three weights 90,
66 and 42 have no rank-six scalar phase. For k=10 and small
weight 76 or 100, the p≥2 opposite targets fail the scalar
or exact pin check. In particular w=76,p=2 has target
(k',w')=(2,60), with 912 rank-six scalar correction rows
and zero necessary pins. For k=12 and small weight 76, p=1
and p=2 likewise fail; for weight 100 all targets fail.
The remaining exact local tests, allowing every admissible
number j of **occupied** paired sites, are:

| k | w | j | Signed shapes per j | Local outcome |
|---:|---:|---:|---:|---|
| 10 | 52 | 0–4 | 1 | No projected rows |
| 10 | 76 | 0–1 | 13 | No projected rows |
| 10 | 100 | 0–1 | 5 | No projected rows |
| 12 | 52 | 0–2 | 1 | j=0: 6,534 rank-six phases, zero pins; j>0: no projected rows |
| 12 | 76 | 0 | 13 | 124,155 rank-six phases, zero pins |

The exact local lift uses the
[same affine shear normalization](RANK-EIGHT-D162-FOURTEEN-FLIP-SHORT-SIDE-REDUCTION.md),
now keeping the sign and multiplicity of paired corrections
at projected zeros. Paired signs must match the nonzero
Walsh sign at the chosen lift. Unpaired signs are forced
where the centered row is nonzero and must agree with any
nonzero Walsh sign.

```sh
c++ -O3 -std=c++20 rank-eight-d162-fourteen-def-s8-opp15.cpp -o /tmp/s8-opp
c++ -O3 -std=c++20 rank-eight-d162-fourteen-def-s8-opp15-cuts.cpp -o /tmp/s8-opp-cuts
/tmp/s8-opp 7 2 | /tmp/s8-opp-cuts 7 | awk '/pins=[1-9]/ {sub(/^.*k=/,"k="); sub(/ nodes=.*$/,""); print}' | sort -u
c++ -O3 -std=c++20 rank-eight-d162-w14-size8-flipped-paired.cpp -o /tmp/s8-local
python3 rank-eight-d162-w14-flipped-size8-forms.py | while read -r row; do /tmp/s8-local $row || exit; done
```
