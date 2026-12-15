# Full finite slope-two affine strips

**Theorem.** Take a finite abelian group M, an automorphism T, and
arbitrary translations v_e. Between two shores indexed by integer
levels the left-to-right matching steps are 0,1,2 with fiber transports
I,I,b ↦ T b+v_e. There is a simple power-of-two cycle of length at most
32|M₂|, where M₂ is the 2-primary subgroup. For odd M a simple C4, C8,
C16 or C32 exists. The same holds for a wrapped strip with marked cyclic
period N>7, so long as the marked lifts are the stated strip and the
fiber identifications are affine. Interchanging the first two matchings,
shifting the right levels down one and reversing levels gives slope −1
with the same bound.

First suppose M is odd. Use a_i=|(T^i-I)M|.
* If a1≥10 and a2≥3, the [large-image chart](../slope-two-large-image/README.md)
  verifies the strict two-profile union bound on its 1,324 exact nodes.
* If a1≤9 and a2≥3, [the small-image proof](SMALL-IMAGE.md) checks the same
  chart against all minimal mixed collision covers, including the eight
  ternary subsets with equal cosets. These are precisely the five numerical
  cases there, since a2 divides a1 and both are odd.
* If a2=1 and T≠I, then T²=I and a1≥3. Treat matched prefix exponents
  modulo two. In the exact 568-node chart each word returns with exponent
  zero and its endpoint lamp relation is in the inherited lattice. Every
  potential same-shore, same-level collision at equal exponent has its
  own strict child, adding the difference and its T-shift. Saturating
  at powers of two is sound because doubling is injective on M.
  If no equal-exponent collision occurs, the two or fewer other equations
  are each a single coset of the kernel of T-I and cannot cover M. Thus
  there is a starting fiber point giving a simple cycle. The verifier also
  supports a base-square leaf with v_e+T v_e=0, by solving (T-I)b=−v_e
  via halving, though none occurs in this 568-node chart.
* If T=I, the 4,998-node chart uses the same collision descent with
  exponents modulo one and all words started at b=0. Exact saturated
  integer lattice inclusion proves closure and supplies a strict child
  for every possible same-level, same-shore collision until a simple word
  is found. There are no mixed collisions in this case.

All tapes have length a power of two, at most 32. Their maximum
same-shore level spans are 7, 7, 6 and 6, respectively. The three steps
are distinct modulo N>7. A same-level base comparison in these charts
therefore has no untracked nonzero winding, and the same path argument
applies in the marked cyclic case.

For general M, project to the odd quotient M/M₂; above any one of its
simple cycles the first-return permutation is affine on the 2-group
fiber. If its order is 2^a u with u odd, average the u-step orbit under
the 2^a-th power. Multiplication by u is invertible on this fiber, so
this average exists, and affine transport preserves the average.
It is fixed by the 2^a-th power. Its exact period is a power of two at
most |M₂|. Follow that many laps of the projected simple cycle: different
positions have different projected vertices, and a collision at the
same position between two laps would contradict injective prefix
transport and the exact first-return period. The resulting cycle is
simple and meets the stated length bound.

Replay with `sh replay.sh` from this folder (Python 3, SymPy 1.14).
The three checkers reconstruct tapes with signed suffix powers and
use exact integer HNF, including an independent GF(2) saturation check
for involutions. The pure translation certificate replay has 4,998
nodes: 1,867 of length 4, 368 of length 8, 2,011 of length 16 and
752 of length 32. The nontrivial involution replay has 568 nodes:
436 of length 16 and 132 of length 32. The small-image replay checks
every node and all the relevant weighted subsets; its expected
summary is in FINAL.log. Separately, `DyadicOrbit.lean` kernel-checks the 2-group affine
orbit theorem (with its cardinal bound) and injectivity of the lifted
vertices given injective base positions and prefix transports. With the
repository's Lean/Mathlib toolchain run `lake env lean /path/to/DyadicOrbit.lean`.
Lean does not verify the graph hypotheses or chart replays end to end.
The result does not cover unrelated slopes or the full Erdős–Gyárfás
conjecture.

Optional generators, not required for verification: from this
folder, after copying the previous chart to `affine-scale-2.json`, run
`python3 other-slope-odd-period.py 1 2 30000` and
`python3 invol-two-variable.py 2 80000 2`; independently replay the
resulting exact JSONs with the supplied checkers. The first large-image
certificate is shared with its preceding appendix, not duplicated here.
