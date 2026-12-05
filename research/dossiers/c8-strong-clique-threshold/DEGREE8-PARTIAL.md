# Degree 8: reductions for a possible violation

The established sharp threshold in this dossier is still
[degree 9](DEGREE9.md). This packet is a partial graph proof with
exact finite searches, not a complete degree-8 result or a Lean
verification. A degree-8 violation would have at least 36 edges.

## Five old vertices

Use the projection and notation of [DEGREE9.md](DEGREE9.md).
With five old vertices the edge identity at degree 8 becomes

    |E(H)| = 40 - m - b - sum r_x + C.

Thus m+b+sum r_x <= C+4, with the same J chart shapes as at
degree 9. The C=0 weak-row generator is empty. When nonempty,
it suffices to test padded rows with sum of slacks C+4-m.
We impose the degree cap on every retained subgraph of G,
including contact vertices and retained petals.

Here are three further sound projection tests for a fixed
tuple of contact masks in J. Let L_x=8-t_x and let
n_x=max(0,L_x-|A_x|). All N-neighbors counted by n_x
are peripheral, outside U and J.

1. Known lower bounds for common ambient neighbors and true
   common H-neighbors can be established by the exclusive
   argument and the anchor inequality of DEGREE9-PARTIAL.
   Subtract |A_x intersect A_y| to get peripheral lower
   bounds. Retain up to three distinct common peripheral
   neighbors. For those known true in both old H rows,
   their J-contact mask must cover J together with each
   old mask separately.
2. If xy is a missing old pair, two nonempty peripheral exclusive
   H-neighbor sets supply a forced edge and thus an
   exterior path x-p-q-y. If J has a length-three path
   between a contact of x and a contact of y, this is
   impossible. One exclusive set is then empty, giving
   at least min(n_x,n_y) common peripheral G-neighbors.
   A length-four J path forbids any such common peripheral
   G-neighbor, since it instead closes a cycle with x-p-y.
3. More generally, for each missing xy with n_x,n_y>0,
   either there is a shared peripheral neighbor that is in
   H at one of x,y, or there is a length-three exterior
   path x-p-q-y with H-edges xp,yq and forced G-edge pq.
   The first case needs a J-cover condition for at least
   one old, the second for each chosen old endpoint. The
   two branches can be tested on the complete old-and-J
   projection, which detects cycles using other olds too.

Every added edge is an edge present in the actual graph
under the relevant case. Tests for different old pairs are
performed separately, without assuming their witnesses are
disjoint or jointly realizable. This can only weaken the test.

## Six old vertices with no positive component

When d=1 and C=0, the 60 weak labeled rows all have a K4 old
core and two isolated olds. Core weights are all three and an
isolated old q has weight at most three. Each of its four
ambient common-neighbor sets with the core olds has size at
least three. They lie in a universe of size at most eight,
so two intersect. Put their core vertices in the middle of
a spanning K4 path, subdivide its middle edge at the
intersection, and close through q and two distinct other
common neighbors at the path ends. This is the same simple-C8
construction as in DEGREE9-PARTIAL. C=3 at d=1 remains open.

## Completion of the five-old case

The single five-vertex component tests pass at all C=5..10;
C=3 is a single triangle and also passes. The double-triangle
alternative at C=6 initially leaves one joint old row:
old edge mask 1 and weights (1,1,3,3,3). For this row use
one further projection test on each pair: whenever n_x,n_y
are positive and at least one is two or more, there exist
distinct peripheral H-neighbors p of x and q of y. Retain
just each own H-spoke and actual J-contact mask. Both masks
must meet their own old J-cover condition. No matching between
different pairs of olds is assumed. This test eliminates the
last row.

## One or no old vertices

The required edge floors inside I are C>=28 at d=6 and C>=36
at d=7. The established component caps from the degree-9 proofs
are 3,10,19,24,33 at positive indices 1,2,4,5,6. A component
of index 3 in a true split has at most 12 edges, since its
13-edge port exclusion forbids every disjoint H-edge. These
caps leave only a single J13 or split J9+J5 at d=6, and a
single J15 or split J13+triangle at d=7. The latter split
requires the J13 to have at least 33 edges.

For the hereditary removal sequence, use the earlier bounds
on minimum degree at orders 8–10 and 14–15. At orders 11–13 the
minimum degree in a retained H-restriction is at most four.
Otherwise in a bipartite graph four vertices in the larger
part have neighborhoods of size at least five in a universe
of at most six. Each successive pair intersection around the
four chosen vertices has size at least four. A distinct
representative per pair gives a C8. In a 2-connected
nonbipartite graph, Brandt–Faudree–Goddard Theorem 1.7
applies at minimum degree five, and Dirac gives circumference
at least ten; weak pancyclicity then gives C8. Disconnected
components under this degree hypothesis each have order at
least six, with order six being forbidden K6, so need order
at least 14. A cut graph under the same hypothesis must have
two endblocks of order at least seven. An endblock of order six
would again be K6, since each of its five noncut vertices has
all its neighbors in the block. At the only possible order 13,
both endblocks have seven vertices and share one cut vertex.
Either block has at least 16 H-edges (six noncut vertices of
degree at least five and at least two at the cut). The other
block supplies a disjoint H-edge, excluded by the seven-port
bound. These bounds apply to an H-restriction of an actual
strong clique, not to every arbitrary C8-free graph.

Enumerate graphs by adding a previously deleted
minimum-degree vertex, requiring that all other degrees be
at least its degree after insertion. The cutoff at each
intermediate size is obtained by subtracting the per-size
deletion cap. At each stage test the hereditary safe-bridge
condition. A nonedge is statically unavailable if an endpoint
is saturated at degree 8 in H, or its endpoints are joined by
a length-seven H-path. The new rooted test fixes an H-edge ab.
Every H-edge outside the union of the two closed ambient
neighborhoods requires an additional G-edge from a or b to
one of its endpoints. Branch on all choices for one such
uncovered H-edge, with the degree cap and length-seven path
test always applied to the growing retained projection. Any
actual G-completion would supply a surviving branch. Reset
between roots: this is a necessary condition, not a joint
completion claim.

No projected chart survives at order 13/28 or order 14 on
the descent to 15/36. No chart survives at order 13/33
either. For the J9+J5 split the only factor-critical J9
chart at the required floor 18 has exactly 18 edges, so J5
must be K5. Assign all ambient cross-neighborhoods of the
five vertices, retaining just actual H-edges on each side
and the selected cross-edges. The union of the two contact
masks of each J5 edge must cover J9. Reject any cycle of
length eight or degree above eight in this projection.
The exact result is zero completions. This closes d=6,7.

## Replay and open scope

```sh
c++ -O3 -std=c++17 small_cover_boost.cpp -o /tmp/c8-weak
for p in exclusive disj two_root; do
  c++ -O3 -std=c++17 five_old_${p}_degree8.cpp -o /tmp/c8-$p
done
for C in 0 3 5 6 7 8 9 10; do
  /tmp/c8-weak 5 8 "$C" -1 all >"/tmp/c8-eight-$C"
  tail -1 "/tmp/c8-eight-$C"
  case "$C" in
    0) ;;
    3) /tmp/c8-exclusive 3 3 8 <"/tmp/c8-eight-$C" ;;
    8) /tmp/c8-disj 8 5 8 <"/tmp/c8-eight-$C" ;;
    *) /tmp/c8-exclusive "$C" 5 8 <"/tmp/c8-eight-$C" ;;
  esac
done
/tmp/c8-disj 6 6 8 </tmp/c8-eight-6
grep -Fx 'W 5 8 6 1 1 1 3 3 3' /tmp/c8-eight-6 | /tmp/c8-two_root 6 6 8
/tmp/c8-weak 6 8 0 -1 all

c++ -O3 -std=c++17 component_degree8_rootbridges.cpp -o /tmp/c8-rooted
c++ -O3 -std=c++20 split_degree8_oldfree.cpp -o /tmp/c8-split
/tmp/c8-rooted 6 28
/tmp/c8-rooted 7 36
/tmp/c8-rooted 6 33
/tmp/c8-rooted 4 18 | tee /tmp/c8-nine
/tmp/c8-split </tmp/c8-nine
```

Logs: [five-old cases](degree8-five-old.log) and
[large components](degree8-large-components.log). At degree
8, d=0, d=1 with C=3, and d=3,4,5 are not resolved here.
Degree 7 and end-to-end Lean verification remain open.
