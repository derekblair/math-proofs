# Affine-empty proof transfer between different Tomar charts

For one chart, retain exactly nine zero vertices Z and, for each unordered
singleton-color pair {p,q}, its three depth-two twins with their three-element
zero neighborhoods. The six groups of three triples are allowed to be
multisets; twins remain distinguished when equal. This is the *affine
profile*. Do not retain either the partition of Z into three radial
triples, or which grid cells pair the two complementary depth types
via 0022 lines.

A literal one-zero assignment labels each retained incidence of zero
vertex z and twin t of type {p,q} with one member of singleton class p
and one of singleton class q. It must be a permutation of each class
on that twin's three zeros; for the three twins of one type, the nine
ordered singleton pairs occur exactly once; and for each z and p, its
three incident appearances of singleton class p use its three symbols
exactly once. This list is exactly the independent literal Latin-table
condition. All other kinds of line are irrelevant to these constraints:
their pair-incidences are of other membership types, and their literal
pre-existing validity is part of the chart. In particular the affine
one-zero emitter itself uses only these six triple groups.

An isomorphism of profiles consists of any permutation of the nine zeros,
any permutation of the four singleton colors acting on the six unordered
pairs, and any permutation of the three twins within each moved pair.
Transfer a literal assignment incidence-by-incidence and rename singleton
colors accordingly. This transports all permutations, pair-uniqueness
and zero-symbol conditions above, and clearly has an inverse. It is
equivariant for the independent singleton-symbol permutations, up to
conjugating their four factors by the plane permutation. Consequently
it gives a bijection after quotienting by singleton-symmetry. The
existing gauge gives exactly one representative per such orbit, so the
total number of normalized one-zero assignments is preserved. This need
not fix each named sign case, and no sign-by-sign count transfer is used.

Thus an exact independent negative affine proof for one profile member
excludes every chart with that profile. A positive count cannot transfer
projection or concrete-resolution feasibility: 0022 and radial geometry
have intentionally been forgotten. A positive member still needs its
own exact chart and concrete checks.

## Exact canonical keys

Fix the six type colors. Refine ordered cells of zeros by their
multisets of incident (type, other two refined cells) triples. Split
cells in deterministic lexicographic order. If ambiguous, individualize
each member of the first nonsingleton cell and take the least key of the
resulting branches. At a leaf code literally the sorted multiset of
sorted triple images in each group. Induction on the recursion gives
invariance to zero renaming: isomorphic problems have isomorphic
refinements, then their sets of branches correspond. Conversely exact
key equality gives an isomorphism by composing the actual leaf zero maps
and matching repeated triples arbitrarily within the proper type.

For the plane action, first minimize the sorted multiset of six-colored
degree vectors over the 24 permutations of the four singleton colors.
Only the minimizing plane permutations need the more expensive exact
zero canonization. An isomorphism carries the entire set of minimizing
plane choices bijectively, hence pruning preserves invariance. A collision
on the full literal key still implies an actual profile isomorphism.
The implementation uses full strings, never hash-only keys.

## Scope

The bounded pilot inventories exact compression opportunities; it does
not run a new production exclusion, nor extrapolate a global speedup.
The broad 4,096-chart rank-stratified pilot and exact initial contiguous
16,384 charts have different distributions. Positive realization remains
open outside already checked scopes. No old proof protocol was changed.

## Measured scoped controls

The union of initial contiguous and rank-stratified charts consists of
20,458 distinct charts, mapping to 10,003 full S9 x S4 profiles (maximum
multiplicity 44). Retaining fixed plane labels gives 13,400 profiles.
In the rank-stratified 4,096 alone there are already 4,094 full profiles.
Sampling sparsely across chart ranks can hide local repetitions; neither
ratio is a population estimator.

Among 6,034 previously fully counted (non-projected-rejected) exact
controls, 4,709 full profiles contain 1,325 duplicate count checks,
all identical. The 5,948 affine-empty charts in this union represent
4,667 negative profile classes. 11 mixed projection-status profile
classes and 12 mixed concrete gate-count classes confirm the reason
for strictly limiting reuse to affine feasibility/count. For instance,
contiguous ranks 2184 and 2185, same packet [29387,5637428,128550912],
have the same profile and 512 normalized exteriors each but their
first-line exterior support failure counts are 336 and 416 respectively.

## Replay

Place this folder next to the earlier production sources (directive
require('../project') from this folder). From the parent folder, regenerate
master and manifests with the compact old protocol. Then:

    TOMAR_FAST_GRIDS=1 node manifest.js --range 0 16384 > structural-transfer/CONTIGUOUS.manifest
    TOMAR_FAST_GRIDS=1 node structural-transfer/plane-pilot.js MANIFEST.log structural-transfer/CONTIGUOUS.manifest
    TOMAR_FAST_GRIDS=1 node structural-transfer/status-audit.js RUN{0,1,2,3}.log ternary-audit/{9216,2048}.original.log
    TOMAR_FAST_GRIDS=1 node structural-transfer/geometry-distinction.js RUN{0,1,2,3}.log ternary-audit/{9216,2048}.original.log

The latter two commands use exact earlier status streams. Regenerate them
with the compact pilot replay and the separately archived ternary benchmark,
or supply the exact matching streams extracted from their original replays.
No production acceleration was enabled, and no runtime improvement or
global representative count is claimed here.
