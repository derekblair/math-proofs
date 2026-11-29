# Degree 7: seven and six old vertices

This continues the sharp [degree-8 proof](DEGREE8-MATCHING.md).
At degree 7 a counterexample would have at least 29 H-edges.
The paper argument and exact checks below rule out the cases
d=7-|U| in {0,1}; they do not yet prove the full conjecture.

## Seven old vertices

The weighted filter of DEGREE8-MATCHING is run with
ambient degree 7. It leaves 302,990 rows over 262 canonical
ambient old charts. The seven matched spokes must be in the
same strong clique. The matching bridge projection now
rejects any attempted edge above degree 7. It leaves exactly
the same six old charts as at degree 8: one clique of order
0,2,3,4,5,6 plus old isolates. At each of these charts,
for every possible number b of lost old H-edges rerun the
weighted bound with slack budget m_complement-1-b. It
leaves 81,672 padded rows before joint relabeling.

Apply the anchored projection from DEGREE8-MATCHING with
cap 7 and exact lost-core H-edges. For K4, K5 and K6 this
already excludes all 647,307,34 relabeling keys. For smaller
cores, strengthen it by the following pair checks on the
full ambient anchor row S and its true Q subset.

For any two nonanchor olds u,v, lower bound their full
ambient common-neighbor stock and their true common
H-neighbor stock separately by the earlier exclusive
and anchor bounds. Subtract their actual ambient overlap
in S. Retain up to three guaranteed common neighbors
outside S, keeping the two old edges and, for a vertex true
at both, all forced edges to Q outside the intersection
of their two anchor masks. This is the union of the two
forced rows. It is safe to discard all other edges. If
uv is a missing old pair and both outside H stocks are
positive, independently test one exterior common neighbor
true at least one end, or two exclusive true neighbors with
a forced bridge. In the first alternative retain only the
forced row of a true end. In the second retain both forced
rows plus the edge between the two actual exclusive
neighbors. These are necessary projections, not claims
of simultaneous extendability across different pairs.
All 42,606,356 keys for core orders 0,2,3 give zero.

## Six old vertices

The only interior positive component possible is a triangle.
If present, the matching number is seven. A size-seven
matching must use one triangle edge and match every old
to distinct exterior vertices. At most one old can match
to the unused triangle vertex. For each of all 156 simple
old charts on six vertices up to relabeling, test all choices
of that one old or none. As in DEGREE8-MATCHING, branch on
all possible ambient bridges for each missing matching-pair
connection. The degree-7 checker leaves none. This pass
covers all 32,768 labeled old charts, not just a subset of
the prior degree-8 weak charts.

With no triangle the matching number is six, and again
every old is matched to an exterior H-neighbor. Now the
same matching bridge test leaves 14 old chart types among
the weak charts. The exact old loss budget for six olds is
m+b+sum r<=13, with m=|E(G[U])|. Pad within 0<=t_x<=7;
this never loses a host because total available slack
capacity is 42-2m>=13-m-b. Each old has at least one H
neighbor by the spanning matching. Jointly canonicalize
the old chart and padded weights, and retain all possible
placements of actual old H losses.

The anchored test extends to a nonisolated old anchor q:
keep its known old edges exactly and use ambient peripheral
capacity 7-d_M(q). The forced cross-neighbor implication
to Q and its exclusive lower bound are only used for x
not adjacent to q in the old chart. For a retained old
H-edge xy, points of Q must meet one endpoint only if
q is different from both x,y and misses both of them.
For a common true peripheral of x,y keep the union of
the applicable forced rows. If xy is missing the outer
two-spoke disjunction still works regardless of the
anchor's old edges. At each insertion only actual known
edges are retained and both degree and C8 are checked.

With an isolate preferred as anchor, the 14 charts leave
one joint weighted row with old mask 623, b=0 and
t=(4,3,3,3,1,6). This chart is a K4 with one pendant and
one isolated old. Re-anchor at the richest old, the pendant.
The nonisolated-anchor test then excludes this row too.

## Replay

Build the matching and anchored C++17 sources with
assertions enabled. Use the executable basenames below.
```sh
./seven_old_closures_degree7 run >/tmp/c8-7-7weak
./seven_old_matching_degree7 </tmp/c8-7-7weak
./seven_old_matching_budget_degree7 run >/tmp/c8-7-7budget
for k in 0 2 3; do ./seven_old_anchor2_degree7 "$k" </tmp/c8-7-7budget; done
for k in 4 5 6; do ./seven_old_anchor_degree7 "$k" </tmp/c8-7-7budget; done

./small_cover_boost 6 7 0 -1 all | ./six_old_matching_degree7 0
./small_cover_boost 6 7 3 -1 all | ./six_old_matching_degree7 3
for b in $(seq 0 13); do
  ./six_old_focused_boost_degree7 6 7 "-$b" -1 all >"/tmp/c8-7-6budget.$b"
done
for M in 0 1 3 35 39 103 615 623 751 1775 5871 5887 6143 8191; do
  cat /tmp/c8-7-6budget.* | ./six_old_no_triangle_anchor_degree7 "$M"
done
printf 'W 6 7 0 623 4 3 3 3 1 6\n' | ./six_old_richest_anchor_degree7 623
```

[Compact exact output](degree7-seven-and-six-old.log).
Other degree-7 cases and full Lean verification remain open.
