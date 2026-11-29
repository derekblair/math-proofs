# Exact pure-profile exhaustion on ambient charts 01–15

The preceding [Petersen chart reduction](../tomar-five-plane-zero-skeletons/PURE-C5.md)
establishes exactly the 16 normalized zero/singleton skeletons in
`charts/`. The two implementations in the present bundle use different
normalizations of the singleton copies. They agree on physical chart
identity by selected-plane labels, the literal ten zero-pair map, and the
fifteen disjoint-pair zero choices.

For charts 01–15, `ambient.cpp` uses an ambient pair-cover approach.
Generate every 4-set with the required selected memberships: the union
of its membership labels contains all five planes, the pairwise label
intersections coincide, there are at most two containing planes, and
the forbidden single-plane all-depth-two profile is absent. The last
profile is absent by the elementary internal incidence count cited
in the independent factor proof. A depth-two pair assigned to a zero
must use that zero on its line. Encode the six ordinary pair columns
plus, for each such line, the extra column identifying its singleton.
Covering all extra columns enforces the one-per-singleton property.

Preplace all ten two-zero lines and the fifteen one-plane (1,1,3,3)
lines with the canonical twin order of the preceding reduction.
Branch on any uncovered column with a smallest number of remaining
rows and try every row containing it and using only uncovered columns.
A branch with a zero available row count for some column cannot
complete; this is direct exact cover, not a node budget. Invoke the
driver **without arguments**; the optional older symmetry experiment
is not needed for this normalized input.

At depths divisible by five with at least 100 rows known, the
necessary frontier uses a designated selected plane p=0 and each of
its four matched omissions. There are 27 exterior points and nine
retained colors in each test. Each already chosen tangent of a
retained color must be in a class of nine disjoint exterior triples,
one per retained color. To test only a necessary condition, allow
every chosen row and every not-yet-used row whose columns are still
uncovered, disregard conflicts between additional rows apart from
their exterior triples, and test locally for a class for each chosen
row. A certified failure in this larger set is a real obstruction:
every class of a full valid cover would use available or previously
chosen rows and therefore be present in the relaxation. Its search
has no cutoff, testing every legal next role triple. This relaxation
does not claim a successful partial test can be extended.

At an emitted leaf, test all thirteen actual individual resolutions
on the designated plane and, if those all pass, check the global
line-load condition by enumerating closed 13-point subplanes from
fans. In all 15 completed charts no leaf was emitted after the
necessary frontier, so their conclusion does not require those later
terminal tests. Chart 00 uses the stronger independent factor route;
the optional uncompleted chart-00 ambient run is not used here.
