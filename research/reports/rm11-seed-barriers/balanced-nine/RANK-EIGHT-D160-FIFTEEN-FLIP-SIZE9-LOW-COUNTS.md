# Nine-site sides at fifteen flips require at least seven local corrections

This is a partial exact result at half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). No Lean verification is claimed.

## Scalar shape screen

Normalize any signed affine basis of a nine-site support to (0,e_1,\ldots,e_r), with positive signs. The remaining sites and signs determine the centered row. Coordinate permutations of the basis are exhausted by keeping the multiplicity of every column pattern in the extra-site incidence matrix, with the extra labels and signs in order. This can keep redundant forms but does not lose any.

For full rank, use the necessary correction parity imposed by the XOR of the centered spatial support. On all frequencies the scalar palette must be attainable with that parity. There are no surviving shapes below six corrections; at six the only forms have weight 84 and negative extra site 3 or 7. For deficient rank, counts through five are excluded by the earlier low-count/odd-count lemma. At six corrections the only surviving deficient alternatives have rank six and weight 72, in the zero-XOR mode with affine flag vector zero and flag constant one. The normalized signed forms have positive extras ((15,51),(15,55),(31,39)). Rank four has no surviving scalar shape even at counts 8 through 14.

The deficient census includes the Parseval count test and all possible local phase flags. The phase change for a zero-XOR rank-six hull is supported on its affine hyperplane and is the indicator of that hyperplane times an affine flag. For rank five only the constant flag is possible, and at lower rank there is no change. Under the axis permutations preserving the extras it suffices to enumerate the possible support sizes of the flag vector inside each column-pattern class.

## The six-correction obstruction

In the deficient survivors the changed flag is constant, so its contribution to the phase is affine. At zero XOR, the quadratic polar matrix of the reference phase is the Gram matrix (XX^{\mathsf T}) of the six spatial correction columns. Since (X\mathbf{1}=0), all rows of (X) lie in (\mathbf{1}^\perp\subseteq\mathbb F_2^6). This space has radical (\langle\mathbf{1}\rangle); the induced form on its quotient has dimension four. Thus the polar rank is at most four, not the required six. The exact two-fiber checks independently agree: 16,574, 12,577 and 11,753 scalar lifts for the three forms, with zero rank-six phases, over all occupied-pair counts.

At full rank, choose the correction terms by their sign at a peak. An occupied paired term can have either sign, otherwise the centered sign is fixed. Exact cardinality cuts impose the signed palette at every frequency, using the fixed negative-count parity. The support XOR is checked before rebuilding the phase. There are 61,440 scalar placements for each of the two full-rank forms, all with rank six, but neither has even one signed pin pass. This covers all possible occupied-pair counts.

## Replay

From `exploratory/`, with assertions enabled:
```bash
set -euo pipefail
python3 rank-eight-d160-w15-size9-scalar-screen.py
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r7-k6.cpp -o /tmp/rm9-nine-full
for e in 2 3; do /tmp/rm9-nine-full 6 "$e" -1 9; done
g++ -O3 -std=c++20 rank-eight-d160-w15-size9-r6-k6.cpp -o /tmp/rm9-nine-def
R6_K6=1 python3 rank-eight-d160-w15-size9-scalar-screen.py |
  while read -r x y s t w b v; do
    for j in {0..6}; do R6_TOTAL=15 /tmp/rm9-nine-def 6 "$j" "$x" "$y" "$w" "$s" "$t" "$b" "$v"; done
  done
```
