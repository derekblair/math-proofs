# Tomar trivial-stabilizer symbolic two-grid stripes

## Exact necessary test

A chart's three antipodal grid components correspond to
(01,23), (02,13), (03,12) in singleton-color-pair notation. Remove either
whole component. Each retained twin still has its exact three zero
neighbors. Assign a pair of singleton symbols to every such incidence.
Require a permutation of each symbol class at each twin; all nine
distinct ordered symbol pairs across the three twins of its type;
and no repeated symbol at a fixed zero and singleton color among the
retained incidences. An actual one-zero assignment restricts to such a
partial assignment. Therefore partial infeasibility is independent of
the omitted component, the 0022 grid-cell connectivity, and any
subsequent geometry. Partial feasibility says nothing about extension.

There are two independent exact decision procedures. The literal
solver enumerates all order-three Latin tables within each retained
type, and packs their exact 108-bit occupied zero-symbol masks, with
four rather than six type options and no need to cover any omitted
slots. Repeated masks are identical for this decision. It tries every
disjoint choice, choosing the type with fewest available options first.
The F3 solver keeps the four exact type equations in the established
gauge and all pairwise zero/color disequalities for retained slots.
At three slots the sum-to-zero equation is necessary for distinct
ternary symbols; at fewer slots that equality is not imposed. Signs
on the absent nonstar type are irrelevant; the other four choices
are exhausted. Within-type affine parametrization is complete: any
permutation on three symbols is affine, and two differing affine row
slopes would give an equal column somewhere, so the Latin rows share
one slope, with the intercepts an affine permutation of row number.

Both procedures normalize the two retained star-type first rows
to the identity: fix any naming of color zero and rename each present
adjacent singleton class independently. There is no residual global
gauge condition on any specified type. This normalization is exact
for feasibility and survives transporting the labeled equation
system under any partial profile isomorphism. The cached profile
forgets zero labels and individual twin names and canonicalizes
the six pair colors under S4. The two absent colors are literally
empty lists. Exact key equality gives a literal profile isomorphism;
never use a hash collision as an equality.

## Certificate coverage without leaf enumeration

For a fixed canonical packet of trivial zero stabilizer,
let U_i be the two-canonical-grid-pair representatives obtained by
choosing the smaller grid index in each transpose pair of component i.
Transposition is free. The original compatible plane kernel flips an
even number of coordinates; the two least orientation representatives
are (min,min,min) and (min,min,max). Therefore the whole domain is the
Cartesian product U_0 x U_1 x all(G_2). The mixed-radix chart ordinal
uses the actual indices in the original three grid lists.

An exact negative fixing coordinates v,w erases their entire product
stripe in coordinate u. Prefer an omitted u with largest axis size.
For each fixed j,k on the other two axes, either the whole stripe fails
the u-omitted test or the remaining u-coordinate choices are literally
the intersection of two bitsets: those compatible with v against the
w-omitted test, and those compatible with w against the v-omitted test.
Build these pair-compatibility bitsets on first use. Compute the rank
count by exact population counts; no individual chart needs to be
parsed, projected, or solved for a negative stripe. Residual triples may
be emitted in original rank order to the unchanged original exact
literal/geometry checker. A positive affine profile never bypasses a
concrete check.

Persist each negative profile representative with fixed coordinates,
canonical profile key, both exact negative solver results and a replay
manifest. Allow reuse only on exact key equality. For each packet retain
the dimensions, pair-certificate ids, uncovered mask per surviving
stripe, and exact original packet/rank offsets. The disjoint packet
ranges and cover arithmetic can be verified independently. A killed
packet job never credits any negative or residual rank until its full
receipt verifies. Keeping original per-chart output for residuals is
possible; skipped chart status codes must be labeled symbolic, not
pretend to be old projected or affine output.

## Limits

This pilot does not exhaust the full s=1 stratum. A 512-chart
rank-stratified pilot checks both partial solvers with cache; a separate
32-packet experiment chooses packets via chart-rank midpoint sampling,
then includes their entire chart domains. Summing whole packet sizes
after chart-based sampling size-weights them again; it is not an
unbiased whole-stratum coverage estimator. Paired complete-packet
baseline and residual runs compare exact retained statuses and verify
every skipped baseline chart was independently negative before geometry.
Suitability for wider use depends on measured component sizes and
cross-packet cache reuse. The independent old proof protocol remains
unchanged.

## Exact simultaneous extension batch

A second algorithm, separate from the benchmarked necessary test, can
decide all omitted-axis choices at once. Enumerate disjoint masks for
the four present types, once per fixed pair of grids. Their union's
complement is exactly the mask that must be supplied by the two absent
types. Because they have complementary singleton-color pairs, their
ambient masks occupy disjoint coordinate sets. Split the complement
accordingly. Invert each omitted type's attainable local-mask list to a
bitset of omitted-axis values realizing it. The intersection of the
two bitsets exactly identifies the omitted grid values admitting this
particular left-side choice; union over choices. A chart is affine
feasible iff marked after exact enumeration. All bits marked permits
early positive termination. At an imposed depth/node budget,
unmarked bits are unknown unless all partial assignments were exhausted.
No budget cutoff ever certifies infeasibility.

On six controlled packets, the 25,000-node per-stripe version fully
resolved only 13 of 92 stripes. It validated 36 known affine negatives
and three known positives among reached non-projected charts. The other
79 stripes exhausted the cap and are not certified negative. This simple
literal mask enumeration is not a useful production replacement without
a further compression of its partial assignment interface.

## Measured paired runtime and outcome

Exact 512-rank relaxation audit: 1,102 independent partial comparisons,
294 rejected charts, all three old nonempty charts retained. Exact
32-whole-packet benchmark: 1,700 charts, 724 symbolic skips, 976 residual;
12 packets (274 charts) entirely skipped. The 724 skips were independently
verified against the original protocol (8 original projected failures,
716 original affine-empty). Every retained exact original status agreed
by ID. Original complete scan 35.87 user CPU seconds; residual old scan
24.00 seconds plus 14.16 seconds for stripe certificates, so no net
speedup here. Running independent literal only on negative profiles
retained identical scope, but still took 14.31 user CPU s. Do not deploy
this generally on small products based on these controls.

A production experiment should bucket by the largest axis and probable
profile reuse, and use a fixed budget before falling back to unchanged
old leaf verification. Preserve versioned negative representative keys
and exact packet interval receipts. Determine a real speedup with
independent chart-rank and high-product controls before any whole run.
