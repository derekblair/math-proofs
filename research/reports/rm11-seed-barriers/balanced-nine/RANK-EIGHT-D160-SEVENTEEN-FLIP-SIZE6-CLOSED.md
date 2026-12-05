# Seventeen flips at half-distance 160: the size-six direction is excluded

Under the [short-direction reduction](RANK-EIGHT-D160-SEVENTEEN-FLIP-SHORT-DIRECTIONS.md), the last size-six possibility is rank four, centered weight 72 and 16 local corrections. This replay excludes it. Together with the earlier rank-three and [rank-five](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE6-RANK5.md) exclusions, every hypothetical 17-flip solution must have a short side of size eight and no side of size six or less. This is an exact partial result, not a Lean proof or a solution to the full problem.

## Replay

The rank-four projection checker produces 242 quotient count rows for each normalized spectral shape, extra point 3 or 7. A spectral affine map with translation 1 and columns ((3,5,1,9)) carries the extra-3 shape onto the extra-7 shape. Its signed dual map transports the two complete quotient shelves (equality over all 242 keys). The stabilizer for the extra-3 shape has 48 affine permutations. Its signed dual action reduces that shelf to 19 representatives; the checker verifies that all transformed keys remain in the original set.

The remaining period has eight sites. Normalize the affine shear at successive independent occupied quotient positions exactly as in the rank-five replay. Then take a signed subset representative for one specified coset under the 168 linear automorphisms of the three-dimensional period. This subgroup preserves the site-zero anchor constraints. Every other coset is searched without a period-orbit restriction.

The lift search uses the zero XOR and the (|T|\in\{2,6\}) tests on the seven nonzero period frequencies. At each of them, the permitted scalar values provide a relaxation of the phase bits. For a quadratic Boolean phase (q) and fixed period frequency (v), the function (x\mapsto q(x,v)+q(x,0)) is affine on the quotient. So the checker can prune a partial placement as soon as every one of the 32 possible affine functions is inconsistent with some forced phase bit. At leaves the checker still reconstructs the exact phase and checks rank and signs. The opposite mean capacity and exact scalar checks are the same as in the rank-five replay, with centered weight 72. This permits an extra one-special-site relaxation when applicable. No row survives.

The 19 representatives yielded 705,652 scalar lifts after the affine pruning, 574,660 with phase rank six, and 9,872 with the signed pins. These give 4,176 possible no-pair budgets and 8,336 one-pair budgets. Both counts become zero in the opposite means check.

Run from `exploratory/` with assertions enabled:
```bash
set -euo pipefail
g++ -std=c++20 -O3 rank-eight-d160-w17-size6-low-projection.cpp -o /tmp/rm9-project4
g++ -std=c++20 -O3 rank-eight-d160-w17-size6-rank4-period-orbits.cpp -o /tmp/rm9-lift4
/tmp/rm9-project4 4 3 0 > /tmp/rm9-r4-3
/tmp/rm9-project4 4 7 0 > /tmp/rm9-r4-7
python3 rank-eight-d160-w17-size6-rank4-equivalence.py /tmp/rm9-r4-3 /tmp/rm9-r4-7
python3 rank-eight-d160-w17-size6-rank4-orbits.py 3 < /tmp/rm9-r4-3 |
  /tmp/rm9-lift4 4 16 19 3
```
