# Sharp C8-free strong-clique bound for every Δ ≥ 7

For finite simple C8-free graphs with maximum degree at most
Δ, where Δ≥7, the strong-clique number is at most 7Δ−21.
Start with K7 and attach Δ−6 distinct pendant edges at each
core vertex to attain the bound. This is a paper proof with
independently audited exact C++ replays, not an end-to-end
Lean proof. The earlier degrees are identified in [DEGREE8-MATCHING.md](DEGREE8-MATCHING.md).
[Matching-seven rigidity](MATCHING-SEVEN-RIGIDITY.md) supplies
the matching-number bound internally, without the previous
external matching-proof dependency.
This proves the C8 case in the degree range Δ≥7 of
[Conjecture 7 of Cames van Batenburg, Kang and Pirot](https://arxiv.org/abs/1903.06087),
restated as [Conjecture 5 by Cho, Choi, Kim and Park](https://arxiv.org/abs/2003.10139).
No priority claim is made in this dossier.

## Seven matching edges at degree 7

Let H be a strong-clique edge set in G. Suppose H contains
seven pairwise disjoint edges. For each pair of those edges,
keep exactly one actual G-edge joining their endpoints.
These bridges are distinct across the 21 pairs and the
resulting fourteen-vertex skeleton is a subgraph of G.

Build skeletons starting with one matched pair. Append a
new matched pair and choose one of the four possible
bridges to each previous pair. Reject a bridge if it
exceeds degree seven or joins endpoints of an existing
simple seven-edge path. The latter condition is exactly
when the new edge creates a C8. The initial pair addition
by itself is disjoint and cannot create a cycle. Suppress
isomorphic stages, always respecting the prescribed pairs.
The fast replay refines invariant vertex colors using
both mate and neighbor colors before canonical labeling.
The separate reference replay tries all pair permutations
and all pair endpoint flips. Both return stage counts
1,4,15,19,3,1 for two through seven pairs and exactly the
same final skeleton: K7 with one private pendant edge at
each core vertex.

Every core vertex is saturated in G at degree seven.
The selected leaves cannot have edges among themselves:
such an edge, two spokes and a length-five path between
their core vertices make a C8. An outside vertex cannot
meet two selected leaves, since its two incidences, their
two spokes and a length-four core path make a C8.
Consequently any edge with both endpoints off the core
can meet or bridge to at most two of the seven chosen
matching edges. It cannot be in H. Thus all H-edges are
among the 28 core-incident edges of the skeleton. This
also classifies equality within the matching-seven class.

## Remaining Tutte–Berge cases

For a maximum-cardinality Tutte–Berge minimizer U in H,
the components of H-U are odd and factor-critical. Their
indices sum to i, the matching number is |U|+i, and
d=7-|U| is at least i. A putative violation has 29 H-edges.
The prior [seven-/six-old cases](DEGREE7-SEVEN-SIX.md)
and [two-old and large-split cases](DEGREE7-TWO-OLD-SPLITS.md)
cover d=0,1,5 and all splits at d=6,7. A single large
component at d=6 or 7 either has order 13 or 15 respectively
(and then supplies matching number seven) or is too small
to give the required 22 or 29 interior H-edges: the previous
caps give at most 14 for order eleven and at most 27 for
order thirteen. Zero positive components cannot reach
either floor.

For d=2,3,4 use the following exact certificate. For each
interior chart J and ambient old chart M surviving the
weighted test, protect the entire J edge set and one H
matching spoke per old. Tutte–Berge equality requires
that a maximum matching use all olds separately, and
exactly i edges inside J. List every i-matching in J by
its set of unused vertices. Each old spoke can then go
to an unused J vertex not yet used by another old, or to
a fresh peripheral vertex. Keep all G-edges of M, no extra
old-old edges, and all J and spoke H-edges. For each
disjoint pair of retained H-edges require some ambient
bridge. Branch on all allowable cross endpoint pairs,
rechecking satisfied clauses after every insertion.
The same exact degree-seven and length-seven path
conditions apply. Because all J-edges remain in H, the
unused set alone suffices to identify each matching choice.
An actual witness would pass one branch.

- **Five olds, d=2.** The interior charts are empty, one
  triangle, two triangles, or one factor-critical J5.
  All J5 charts and the double triangle fail the matching
  projection. An empty chart leaves ambient masks 183 and
  184; both fail the exact no-triangle anchor test.
  One triangle leaves four ambient masks 0,1,19,183.
  Use effective slot C-b to enumerate old weights with
  the exact loss b, then the full triangle anchor test of
  DEGREE8-MATCHING. The loss/weight budget is
  m+b+sum r<=C+6. All 46 joint weighted keys fail.
- **Four olds, d=3.** The floor is one interior H-edge.
  J5 plus a triangle and three triangles were already
  excluded. The weighted filter has no rows for one
  triangle. The double triangle and every single J5
  or J7 chart fail the matching projection.
- **Three olds, d=4.** The interior floor is eight.
  A split J7 plus a triangle or two J5 components fails
  the generic split test at that floor. Other splits
  are insufficient or already forbidden by J5+triangle
  or three triangles. For a single J7 or J9 use the
  matching projection: all fail. A single J5 has 8–10
  edges and four possible charts. Use the direct three-old
  contact and peripheral tests from DEGREE8-MIDDLE at cap
  seven, now with budget m+b+sum r<=C−8. All four fail.

Degree 7 is therefore closed. For Δ≥8 invoke
[DEGREE8-MATCHING.md](DEGREE8-MATCHING.md) and its
predecessors. Where those packets invoke the CCKP matching
bound, substitute [the internal proof for C8](MATCHING-SEVEN-RIGIDITY.md).
[Lean status](LEAN-STATUS.md) covers only verified
sublemmas, not this theorem or the full finite search.

## Exact replay

Build all named C++ sources as C++17, with assertions
enabled. The graph bank from component_degree8_middle
is a superset when the target ambient cap is seven.
```sh
./seven_matching_skeleton_degree7 >/tmp/degree7-skeleton
./seven_matching_skeleton_reference_degree7 >/tmp/degree7-skeleton-ref
cmp /tmp/degree7-skeleton /tmp/degree7-skeleton-ref
printf 'FC 0\n' >/tmp/degree7-J0
printf 'FC 3 6 5 3\n' >/tmp/degree7-J3
printf 'FC 6 6 5 3 48 40 24\n' >/tmp/degree7-J33
python3 factor_critical_five_degree8.py >/tmp/degree7-J5
./component_degree8_middle 3 7 >/tmp/degree7-J7
./component_degree7_fast 4 9 >/tmp/degree7-J9
for u in 3 4 5; do
  for c in 0 3 {5..19}; do
    ./small_cover_boost "$u" 7 "$c" -1 all >"/tmp/degree7-weak.$u.$c"
  done
done
match () {
  ./interior_matching_degree7 "$1" "$2" "$3" "$4" "/tmp/degree7-J$5" <"/tmp/degree7-weak.$1.$4"
}
match 5 0 0 0 0
match 5 3 1 3 3
match 5 6 2 6 33
for c in {5..10}; do match 5 5 2 "$c" 5; done
for c in 0 3; do
  for b in {0..9}; do
    ./five_old_focused_boost_degree7 5 7 "$((c-b))" -1 all >"/tmp/degree7-fivebudget.$c.$b"
  done
done
for M in 183 184; do cat /tmp/degree7-fivebudget.0.* | ./five_old_no_triangle_anchor_degree7 "$M"; done
for M in 0 1 19 183; do
  awk -v m="$M" '$1=="W" && $5==m' /tmp/degree7-fivebudget.3.* | ./five_old_triangle_anchor_degree7 3 3 7
done
tail -1 /tmp/degree7-weak.4.3
match 4 6 2 6 33
for c in {5..10}; do match 4 5 2 "$c" 5; done
for c in {7..19}; do match 4 7 3 "$c" 7; done
./split_degree7_general 7 3 8 /tmp/degree7-J7 /tmp/degree7-J3 12 3
./split_degree7_general 5 5 8 /tmp/degree7-J5 /tmp/degree7-J5 10 10
./three_old_five_degree7 5 </tmp/degree7-J5
for c in {8..19}; do match 3 7 3 "$c" 7; done
for c in {9..18}; do match 3 9 4 "$c" 9; done
```

[Compact exact output](degree7-final.log).
