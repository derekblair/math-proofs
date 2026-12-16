# Small even-check cores force a simple 16-cycle

Let M be a finite simple graph with no C4 or C8. Let B be
a nonempty independent set consisting of degree-four vertices,
such that every vertex outside B has an even number of B-neighbors.
If |B|<=18, then M has a simple C16.

Consequently an auxiliary graph M that also avoids C16 has no
such even-check support of size below 19. In the high/cubic
doubling setting a C16 in M lifts to a simple C32 in the original
graph. This is not a claim that a small even support is unavoidable,
or an unrestricted Erdős–Gyárfás result.

## Why short-cycle embeddability matters

Pair the B-neighbors of each outside check arbitrarily, and
project each pair to an edge of a graph F on B. The choice can
be made independently at any owner. Because M has no C4, F is
simple. A C4 in F cannot reuse the same owner at adjacent edges
(the owner pairs are disjoint). If opposite edges reuse an owner,
that owner meets all four sites, and a different side owner and
the repeated owner together give an M C4. Otherwise all four
owners are distinct and the projected C4 lifts to an M C8. Thus
F is C4-free. As there are no unmatched incidences and B is
independent of degree four, F is four-regular.

The wedge count gives |B|>=13. At size 13 each pair of sites has
exactly one common neighbor, so the 26 edges would partition
into unique triangles, impossible. At size 14 each site has
exactly one other site lacking a common neighbor; hence at most
one incident edge is nontriangular. The nontriangular incidence
count is even at each site (triangles through any site consume
disjoint pairs of its incidences), so no such edge exists.
Again 28 edges cannot partition into triangles.

For each remaining size 15,16,17,18, exact enumeration of simple
4-regular C4-free F yields 2,1,5,64 isomorphism types, respectively.
The included exact verifier checks on every type two facts:
1. F contains a simple C8.
2. For every disjoint pair of edges, it is impossible that all
   three perfect matchings on their four sites can replace the
   two edges while preserving simplicity, 4-regularity and
   C4-freeness.

If a genuine outside check had four or more B-neighbors, two of
its projected pairs could be freely re-paired on the same four
sites in all three ways, with all other pairs unchanged. The
projection lemma holds for all three choices, contradicting
fact 2. Thus every interacting check has precisely two B-neighbors
and is the unique owner of one projected edge. Fact 1 now lifts
with eight distinct check owners and eight distinct B vertices
to a genuine simple C16 in M. No assumption is needed about
extra edges between the check sites or outside this support.

## Replay and validation scope

Run python3 verify.py to verify all literal graphs, all candidate
switches, all projected C8s, and independently find a simple
C16 in each literal subdivided graph by disjoint-antipodal-half
path enumeration. To independently regenerate every isotype
catalog, pass the path to nauty geng as the sole argument. The
geng flags are '-q -f -d4 -D4 n'; it is a C4-free rather than
induced-only filter, without a connectivity restriction. The
finite exhaustive argument uses that standard graph generation
step; literal witness checking by itself is not a coverage
proof. No Lean or novelty claim.

## What arbitrary low-width cuts must look like

Let B now have any size and remain an independent degree-four
even-neighborhood support. Suppose some order cut has exactly nine
members S of B on one side; the cut's actual number of crossing
edges is at most 11. Pair every check, obtaining F as above. The
projected cut has size at most the actual cut: each crossing
projected edge must use a distinct actual crossing spoke because
the projections use distinct spokes. Since F is 4-regular,
the restriction to its nine sites S therefore has at least 13
edges, by 2e(F[S])=36-cut_F(S,B-S).

The exact nine-site upper bound on edges of a C4-free graph of
maximum degree at most four is 13. There are exactly nine such
13-edge isomorphism types, and each contains a C8. These finite
facts are replayed by prefix.py and nauty: check every type at 13
edges, and that geng outputs nothing at 14. Edge deletion covers
all stronger edge counts. Thus e(F[S])=13 and F[S] has a C8.

Assume now M also has no C16. Some owner of the displayed
projected C8 would have to repeat, or it would lift to a simple
C16. Such a repeated owner has two disjoint pairs with all four
endpoints inside S. Independently swap those two pairs to the
two other perfect matchings on the same four vertices. The
projection argument gives simple C4-free graphs each time, and
their restriction to S remains a 13-edge graph of maximum
degree at most four. But prefix.py checks that on each of the
nine exact 13-edge types no pair of disjoint edges permits all
three matchings. This is a contradiction.

Thus ANY degree-four independent even-check support in
C4/C8/C16-free M forces width at least 12, in EVERY vertex
order. More strongly, the cut immediately after the ninth
support member already has at least 12 crossing edges, and
so does the last-nine cut. There is no assumption about
synchrony or uniform degree of the outside checks. These cuts
exist because the small-support result above gives |B|>=19.
The argument also locates a C16 wherever any such cut has
width <=11, without requiring an assumption that all cycles
in M avoid C16. Width 12 is a necessary threshold; sharpness
for this setting is not established here.

## Obstruction to an unrestricted projected C8 lift

The claim that any projected C8 lifts to a simple C16 is false
even for connected finite M with no C4/C8/C16, all support
variables degree four, and every interacting check even.

Start with eight variables in cyclic order and a check (one
subdivision) on each cycle edge. Identify the checks of edges
0 and 3. The actual graph consists of a C6 and C10 sharing
exactly one check; each variable has degree two. The support
variables are independent; the merged check has degree four,
all others degree two. This exact seed is checked by prefix.py.
Add one disjoint alternating cycle of length >16, with enough
extra variables that the total number N is even and as large
as desired. Pairing the merged check back to its original two
edges gives the projected C8, but its doubled walk repeats it.

Raise all variables from degree two to degree four by adding
two matchings on the variable set in succession. Each matched
pair gets a new degree-two check (a length-two path), not a
direct edge. Keep the invariant that no new cycle of length at
most 16 containing an added check has appeared. Let R be a
maximum ball size of radius 14 in any graph of max degree four
(e.g. 1+2(3^14-1)), and take N>5R+2.

During one round with unmatched variable u, if another
unmatched variable v has distance >14, add its matching path;
any short cycle would require an old alternate path of length
at most 14. Otherwise all unmatched variables are in u's
radius-14 ball, so at least (N-R)/2 paths are matched in that
round. Pick one unmatched v. At most 2R current matched paths
touch either of the two balls about u,v at their variable
ends. Consequently choose an unprotected matched path a-b
having both endpoints far from u,v. Delete it (including its
degree-two check), and add two paths u-a and v-b through distinct
new checks. This increases the matching size by one.

A cycle using just one new path has a far old segment. With
both new paths, the two old paths must pair their four
endpoints either by (u,b),(v,a), which include far segments,
or by (u,v),(a,b). In the latter case the old a-b path is longer
than 14, by the invariant for the removed matched path.
No shorter cycle is created. Protect a single initial
cross-component variable match in round one, which is safe
by infinite initial distance, to ensure connectivity. Protect
all first-round matches by only swapping second-round paths
in the second round. The end graph has degree four at all
variables, and each check has degree two except the original
merged check of degree four. No C4/C8/C16 was introduced,
and the explicit projected C8 still repeats its owner when
lifted. This is a written construction with a literal seed,
not a finite whole-graph production/census claim.

Run python3 prefix.py with optional path to geng to independently
check the prefix-size obstruction and literal nonlifting seed.

## Stronger width-fourteen bound: exact owner partition audit

Suppose instead that a cut of M has exactly eleven support sites S
on one side and width at most thirteen. For any legitimate check
pairing, its projected four-regular graph F has at most thirteen
crossing edges at this cut, so its induced subgraph on S has at
least sixteen edges (2e=44-cut_F). Keep any sixteen of those edges.
The resulting simple projected graph J is C4-free, with maximum
degree at most four on eleven sites. Keep track of each edge's
actual owner, even if other pairs of the same owner were discarded.

If two selected edges have the same owner their endpoints are
disjoint. Switching them to either other pairing on the four
sites must preserve simplicity, maximum degree at most four and
C4-freeness of the sixteen selected edges, by the projection
theorem applied to the two alternative whole-owner pairings.
All other selected edges stay unchanged. Thus actual edge-owner
groups are blocks of a partition, with each pair in any block
passing the triple-reconnection test within J. This condition is
only necessary, so checking all such partitions is conservative.

There are 650 exact isomorphism types of C4-free simple
maximum-degree-four eleven-site graphs with sixteen edges, by
geng -q -f -D4 11 16:16. In each type, enumerate every partition
into blocks compatible with the pairwise switch test. The
independent verifier owner-width.py uses restricted-growth
enumeration: scan edges in fixed order, put the next edge in
any compatible already opened block, or in the unique new block.
This covers every unlabeled owner partition exactly once.

For a given partition build the incidence graph of the eleven
sites and their check blocks. It embeds as an ordinary subgraph
of the actual M if the partition is induced by true owner equality:
each group is one outside check; keep just its selected spokes.
Every examined partition contains a forbidden simple cycle:
- 7,450 partitions have a projected C8 with all eight owners distinct,
  which lifts to an actual simple C16;
- among the remaining partitions, literal adjacency half-path
  enumeration finds C4 in 1,679 and C8 in 5.
No partition remains. An earlier independent search starting
instead from requirements to cover every projected C8 by a merge,
then checking remaining coarsenings, also found no residual;
the included restricted-growth verifier does not rely on that
earlier search.

Thus with C4/C8/C16-free M, any degree-four independent even support
forces at least fourteen crossing edges at the cut after its
eleventh member in ANY order (and also at the last-eleven cut).
These cuts exist by the earlier support-size bound. No claim is
made that threshold fourteen is sharp or that every long clean
strand contains an even support. If M is an auxiliary graph
of an Erdős–Gyárfás counterexample, the asserted C4/C8/C16-free
condition follows from doubling into the original graph.

Replay: python3 owner-width.py, optionally passing the path to
nauty geng to regenerate the exact eleven-site catalog.

Ordinary Lean `WidthArithmetic.lean` checks the two degree-sum endpoints only; none of the graph enumerations, lifting arguments, or conjecture is claimed as an end-to-end Lean theorem. `bash replay.sh /path/to/nauty-geng` rebuilds the literal graph catalogs and checks the frozen output. For nauty and its exact graph enumeration see the [official authors' project](https://pallini.di.uniroma1.it/).
