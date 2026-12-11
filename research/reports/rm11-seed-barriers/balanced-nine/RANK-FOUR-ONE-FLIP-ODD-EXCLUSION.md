# The one-flip sixteen-defect profile also forces even occupancy

In the last rank-four, weight-160 case of Lou–Xu–Wang Open Problem 1,
both remaining profiles now require even occupancy in all spatial
fibers. This note excludes the nonconstant-parity part of
(t,m,w)=(2,16,1); the [twenty-defect exclusion](RANK-FOUR-M20-ODD-EXCLUSION.md)
handles (0,20,0). The even cases, and thus rank four, remain open.
These are exact integer replays, not Lean verification.

The half-sum has the same support 110 and empty distinguished
fiber as in the twenty-defect note. Thus a nonconstant parity
ell forces exactly one exceptional active sector with two low
coefficients, and every singular energy is 56. The same fixed
separators exclude ell independent of the exceptional half
direction p. With ell=p there are two possible magnitude
patterns for the exceptional projection after the local +11
pattern is discarded.

## At least five common ternary zero sectors

Here v on the dual four-space equals -epsilon except for
one sign flip at x. Therefore the mean of Y on active
sector a is
```
-4 + 2 sigma(a) epsilon(x) (-1)^(a dot x).
```
The means are -2 on ten sectors and -6 on six sectors.
The latter sectors need at least one low coefficient,
because the two high values are both 1 modulo three
and the mean is 0 modulo three. In the former sectors,
a single low coefficient is impossible: it would alter
the sum modulo three, whereas the mean is 1 modulo three.
If more than five of these ten sectors had any lows, the
total would be at least 6+2*6=18. Thus at least five of
the ten have no low coefficients.

In a sector with no low coefficients, the V spectrum is
constant modulo three. Its ternary spatial projection is
zero on every nonzero radical fiber. Consequently for
some common five-element set of eligible active directions,
every non-origin v row has zero ternary Walsh projection
on those directions.

For every local u row in the parity-equal branch, the checker
enumerates every sign of v on its complement up to global
sign. Its exact ternary zero mask determines whether one
of the common five-sets is possible. There are 3,312 eligible
five-sets over the sixteen choices of x, falling into 347
orbits of the stabilizer of the exceptional active direction.
For each orbit, the retained integer rows cannot sum to
either necessary total. Fixed integer certificates verify
all 694 contradictions, in addition to the 80 checks for
independent ell and p. The verifier uses no numerical solver.

Replay: run `python3 rank-four-one-flip-odd-exclusion.py`
with NumPy and the adjacent certificate files.
