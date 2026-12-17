# Excluding both-zero pressure for the 19-hole split at the 1,371 endpoint

This appendix excludes only the **zero collision pressure on both shores** 9/10 independent-hole cases at score 1,371 for the prescribed eight-leaf star in Q9. The positive-pressure 9/10 cases (profiles 2,3,5) and other normal forms remain open; the global interval is still **1,370–1,371**. This is not a claim about unrestricted Erdős #86 or a Lean formalization.

## Fields and pressure

Take the independent-hole normal form of the earlier 12/15 appendix: Q8 with canonical signed adjacency A, where A²=8I. Write f for the vector of retained signs, zero at holes. A retained field t at x is f(x)(Af)(x), hence an integer in 0,…,8. At holes set t=0; the normal form has (Af)(x)=0 there. Thus Af=t f and A(t f)=8 f. A retained field has the parity of q(x), the number of adjacent holes. Holes have q=0. We number the shores 0 and 1 with 9 and 10 holes, respectively.

At 1,371 the signed retained-edge sum is E=328. For either shore with i holes and opposite shore with j holes, enumerate counts of fields 0,…,8 with:

* population 128−i, sum E, squared sum 8(128−j);
* collision pressure C = (8j − (number of odd fields))/2, a nonnegative even integer.

For the last parity, floor(q/2) and binomial(q,2) agree modulo two. Each same-shore distance-two pair of holes is counted at exactly two common neighbors. The squared moment follows from A²=8I on each shore. All enumeration loops are finite: the exceptional field counts outside {2,3} are bounded by the exact nonnegative deficit sum (t−2)(t−3), which is 18 or 20 on the two shores.

Enumeration gives eight profiles on shore 0 (IDs 0…7 in the source order) and one on shore 1, whose retained fields lie in {2,3,4} and pressure is zero. Profile 0 cannot occur: its occupied field-6 vertex needs a signed sum 6 and weighted signed sum 8 toward fields 2,3,4 in just eight edges. The direct finite signed-neighbor test in the independent verifier finds no such counts. Profiles 2,3,5 have positive pressure on shore 0; the other four (1,4,6,7) have zero pressure on both shores.

Pressure is measured **on the shore whose vertices have the displayed fields**. In particular the unique profile of the 10-hole shore has pressure zero; positive pressure in the 9-hole shore comes from distance-two collisions *among the opposite 10 holes*. No positive-pressure case is addressed by this appendix.

## Zero pressure: all supports up to Hamming isometry

Zero pressure on both shores means no same-shore holes are distance 2. The holes are independent, so cross-shore distance 1 is also excluded. Their union is a binary (8,19,3) code. The exhaustive classification of P. R. J. Östergård, T. Baicheva, and E. Kolev, [*Optimal binary one-error-correcting codes of length 10 have 72 codewords*](https://doi.org/10.1109/18.761273), IEEE Trans. Inf. Theory 45 (1999), Table I on p. 1230, has 216 inequivalent codes. The [authors' data page](https://users.aalto.fi/~pat/72.html) gives the official [19.txt](https://users.aalto.fi/~pat/opt/19.txt) representatives. The replay relies on the **published completeness theorem**, not on proving code classification from scratch. It independently verifies the file digest, all code sizes, minimum distances and parity profiles:

| Even words in input representative | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| Representatives | 1 | 7 | 76 | 98 | 29 | 5 |

Hamming isometries permute the axes and translate by a bit-vector, preserving or swapping entire shores. Normalize the 98 representatives having 10 even words by xor with 1. This gives 174 relevant representatives. The lower adjacency signs can be transported under any such isometry: the canonical signing and its transported signing both have product −1 on each square, so their pointwise edge-sign ratios have product +1 on squares. Squares generate the cycle space of the cube: in a closed word of coordinate steps, commute distinct neighboring steps using squares and cancel adjacent equal steps. Thus their ratio is a vertex-gauge coboundary, obtained by multiplying edge ratios along a path from a basepoint. Gauge transformation preserves every t field and hole of the transported configuration. No symmetry of a hypothetical signing is imposed.

Pair each of the 174 supports with profiles 1,4,6,7. A pure Python solver-free cross-check eliminates 687 of these 696 pairs by exact vertex-domain propagation, using only the two local signed sums and global exact type counts. Its nine residual pairs all have profile 6, at official zero-based code IDs 23,27,87,89,92,136,138,163,188. The residual CNF uses exact one-hot fields, exact type counts, local signed-neighbor tables, and two modulo-four switching congruences. Writing f=U−2B, where U is occupancy (and B=0 at holes), these are Af=t f and A(t f)=0 modulo four. Both RHS are reduced by extracting their second binary bit using the known field parity q. The square-norm and signed-sum consequences used in the CNF are necessary, so UNSAT suffices even though the model is not intended to encode the full signing problem. Both independent textual positive-hint LRAT verifiers accepted all nine traces.

## Replay

Obtain the official 19.txt at the authors' link above and save it locally. The required SHA-256 is 5b04e9f719783a50241269052eb889cc700db8e3b10c1be35d21313732c177b3. The authors' input and generated artifacts are not mirrored here. Use Python 3 with asserts enabled, a C++20 compiler, and CaDiCaL 2.1.2.

    CADICAL=/path/to/cadical bash replay.sh /path/to/19.txt

The default run checks the exact geometry census, both independent checkers for the nine residual positive-hint traces, and the pinned CNF/LRAT hashes. Set CHECK_REFERENCE_HASHES=0 for a different CaDiCaL binary's trace; reconstruction, geometry checks and LRAT verification still run. The optional replay_fixed.py rechecks every fixed-support/profile pair with the two LRAT checkers rather than using domain propagation on the first 687.
