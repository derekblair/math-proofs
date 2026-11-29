# A 336-column exact cover for triangle-profile exteriors

Fix a canonical two-zero configuration from the
[112,204-class front end](../tomar-triangle-zero-orbits/PROOF.md).
The external lines still needed have depth sequences 0112 and
1111. Both types can be selected by one ordinary exact cover,
rather than choosing all permutations of the one-zero lines before
checking if the eight no-zero lines exist.

## Required pairs and candidate rows

There are 48 missing pairs between zeros and depth-two points:
each zero still needs six partners, after using its three
two-zero lines. There are 96 missing pairs between zeros and
singleton points: each of the eight zeros lacks three points of
each of the four singleton colors. Each of twelve depth-two
points still needs all eight singletons whose colors are outside
its pair of plane labels, giving 96 required depth-two/singleton
pairs. Finally the singleton points of distinct colors give
96 required pairs (six unordered color pairs, each with 4×4
point choices). These are disjoint types of columns, 336 total.

A candidate 0112 line chooses one of 48 zero/depth-two pairs and
one unused-at-that-zero singleton of each of the two complementary
colors. There are three available literal points in each of those
colors, hence 48·9=432 candidate rows. Each row covers six
columns: one zero/depth-two, two zero/singleton,
two depth-two/singleton, and one distinct-color singleton pair.
A 1111 candidate chooses one literal point of each singleton
color, so there are 4⁴=256 such rows, each covering its six
distinct-color singleton pairs. The combined instance has 688
rows. Covering every column exactly once forces 48 one-zero
lines (one per zero/depth-two pair), then eight no-zero lines
(six remaining singleton pairs per line).

Every abstract valid exterior extends the fixed two-zero
configuration by an exact cover. Conversely a cover fills all
missing pairs of precisely these four types. The types are chosen
so they neither duplicate earlier two-zero pairs nor pair
two points of one selected plane with an exterior line. Each
other unresolved pair lies in a selected plane. Thus the
standard triangle interiors and fixed shared lines can be added
to obtain an abstract 40-point 2-(40,4,1) design with four
distinguished 13-point subplanes. None of these pair conditions
implies the additional orthogonal resolutions of the actual
order-12 plane, or even an embedding in any projective plane.

## Exact controls and limits

The executable uses the smallest uncovered column and reversible
row deletion. Its third status, budget, is distinct from none
(an exhaustively unsatisfiable instance). On the first 16
canonical emitted seeds, a fixed deterministic budget of 120,000
nodes per seed found ten exact exteriors and left six unresolved.
The Python audit independently reconstructs complete 40-point
designs with the four specified subplanes from all ten reported
covers, checks all 780 distinct pairs occur exactly once in the
130 lines, and checks the 13 lines in each specified plane.
These are ten literal designs, not ten isomorphism types.

From this directory:

    node exterior.js SEEDS.jsonl 0 16 120000 | diff -u SAMPLE.jsonl -
    python3 audit.py | diff -u AUDIT.log -

SEEDS.jsonl stores exactly the first 16 rows of the earlier canonical
emitter. No claim is made about runs on the remaining 112,188 rows,
the scope of the unresolved searches, complete exterior counts,
whether any exterior passes an actual-plane gate, cap three or
the existence of a projective plane of order 12.
