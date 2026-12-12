# Degree 7: two old vertices and large splits

This extends [DEGREE7-SEVEN-SIX.md](DEGREE7-SEVEN-SIX.md).
A degree-7 counterexample needs at least 29 H-edges.
Here d=5 is excluded, as are all positive-component splits
at d=6,7. This is still paper and exact replay, not the
full degree-7 result or a Lean proof.

## Two old vertices, d=5

The interior positive components must have at least 15
edges in total. With a single positive component, only
orders 7,9,11 are possible. At order eleven, the hereditary
rooted safe-bridge checker excludes all factor-critical
graphs at the 15-edge floor. It gives 133,488 admissible
isomorphism types before the exact factor-critical test.
The faster replay uses the same deletion caps as the
degree-8 proof. A simple eight-cycle newly formed at an
insertion must go through that vertex. A K6 likewise must
include the inserted vertex and can only be formed when
its insertion degree is five. The cumulative edge floors
and per-insertion degree caps therefore still cover every
valid minimum-degree deletion sequence.

At order nine use the verified degree-8 rooted-chart bank,
a superset for ambient degree at most seven. It has 12
factor-critical charts at floor 15 with maximum H-degree
at most seven. Let m be the number of ambient old edges
and b the number of them lost in H. Enumerate all retained
old H subsets and pad the actual slack vector to
C-15-m-b, from |H|=14+C-m-b-sum r. Enumerate every ambient
old contact mask in J. Each old H-edge requires its two
contact rows to cover J. For each old, retain the required
minimum of 7-d_M(x)-r_x-|A_x| peripheral H-neighbors, if
positive. Keep their own spokes and actual G masks into J.
Use the per-root and missing-old-pair projection tests
from DEGREE8-PARTIAL. Each clause is necessary independently
and only retains actual selected edges. No chart survives.

At order seven C>=15. The seven-port obstruction forbids
an H-edge disjoint from J. There is no H-edge from an
isolated H[I] vertex to J, so every further H-edge joins
one of the two olds to J. At C=15,16 each old has at most
five contacts. At C>=17 the existing dense7 certificate
improves this to at most two. Neither reaches 29 total
even using the trivial maximum 21 for C in the latter
case.

For splits, a seven-vertex component can have at most 12
edges whenever another positive component exists. A
split J9+K3 or J7+J5 is excluded by the new projection
below (53 and 1,891 cases). A J7 plus one or two triangles
would need J7 with at least nine edges, already excluded
with one triangle by DEGREE8-MIDDLE. Two J5 components,
with or without a triangle, would need total at least
12, already excluded. A J5 plus one or more triangles
is excluded by the earlier split tests. Three triangles
are excluded, and at most two isolated triangles cannot
reach the floor. These cases include smaller total index.

## Splits at d=6 and d=7

The edge floors are 22 and 29. Use component caps
(3,10,12,18,14,27) on the positive indices 1..6 for
these split cases: index 3 uses the disjoint-edge port
obstruction, index 4 the previous order-nine exact chart
bank, index 5 the degree-seven order-eleven check above,
and index 6 the earlier degree-eight order-thirteen
exclusion at 28. Intersect these caps with the previous
pair exclusions. In particular J9+K3 is excluded at
edge sum >=15, J7+J5 at edge sum >=15, two J5 at edge
sum >=12, any J5+K3, and any three triangles.

At d=6 the only surviving arithmetic and pair possibilities
are index splits 4+2 and 3+3. They give 179 and 14,687
projected pairs, all zero. At d=7 the only remaining
possibilities are 4+3 and 6+1. For 4+3 there are 82 tests,
all zero. For 6+1 the order-thirteen component would have
at least 26 edges. The degree-8 rooted checker rerun at
that floor gives 29 charts, none factor-critical.

The generic projection keeps both selected H interiors.
For each second-component vertex choose its complete
ambient contact mask in the first component. For each
second-component H-edge, its endpoints' masks must
cover every first-component H-edge. Retain the ambient
degree cap and check for C8 after each addition. Extra
ambient edges inside either component are omitted. An
actual completion would pass a branch; no surviving
branch is claimed realizable beyond this projection.

## Replay

Build the C++17 sources with assertions enabled.
```sh
./component_degree7_fast 5 15
./component_degree8_middle 4 12 >/tmp/degree7-J9
./component_degree8_middle 3 7 >/tmp/degree7-J7
./component_degree8_middle 6 26
python3 factor_critical_five_degree8.py >/tmp/degree7-J5
printf 'FC 3 6 5 3\n' >/tmp/degree7-J3
grep '^FC' /tmp/degree7-J9 | awk '$2>=15' | ./two_old_degree7 9
./split_degree7_general 9 3 15 /tmp/degree7-J9 /tmp/degree7-J3 19 3
./split_degree7_general 7 5 15 /tmp/degree7-J7 /tmp/degree7-J5 12 10
./split_degree7_general 9 5 22 /tmp/degree7-J9 /tmp/degree7-J5 19 10
./split_degree7_general 7 7 22 /tmp/degree7-J7 /tmp/degree7-J7 12 12
./split_degree7_general 9 7 29 /tmp/degree7-J9 /tmp/degree7-J7 19 12
```

[Compact exact output](degree7-two-old-splits.log).
Single J13/J15 and the other degree-7 old counts are not
settled by this packet.
