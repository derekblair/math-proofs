# Stable deficit-17 pure-outward cohort, actual host 63

This is the e=0 calculation. At n=33 the marked center p has d=n−17=16
incoming leaf branches and one reserved outgoing leaf; the remaining
outward forest spends fifteen vertices. The target tournament order is
63. The previously pinned weighted direct census had exactly 1,091,711,076
words, of which 78,185,232 pass a single median center and 999,616,363
more a directed outward arm. This packet examines exactly the remaining
13,909,481 words. Final completion is stated by AUDIT.log; no positive
incoming excess, finite n≤32 or Lean conclusion follows from this packet.

## Exact group membership and disjointness

An outward branch profile consists of its order b, count l of attached
leaf vertices (vertices with no children when rooted at the branch
attachment), its guaranteed rooted-profile surplus d, and the multiset
of recursively recorded positive child profiles. Hidden negative
children are aggregated using their total order, attached leaf total, and
child count capped at two, behind the grouping. Capped count is only used
to distinguish whether the branch root itself is a leaf when regarded as
unrooted. Summing counts of underlying branch choices as signed rooted
multisets gives exact weights. The old direct test accesses only the
profile's size and seat surplus, or follows a retained positive child;
therefore the grouped replay reproduces the *actual set* of old misses.
The compressed records include all 49,253 exact disjoint groups and no
literal expansion is needed for most of their weight.

The proof uses independently verified rootless branch seat caps U_1=1,
U_b=2b−2 at 2≤b≤15 (the previous [small-order and deficit proof chain](https://github.com/derekblair/math-proofs/pull/234)), and improvements for paths, low leaves and verified directed spines.
The old source's 4b−2l−4 expression in the initial surplus table is
always at least 2b−2 because l≤b−1, so does not strengthen that table.
Any analogous generic candidate in the literal helper is not needed
when it is weaker than the independent universal caps. The refined
negative aggregation uses the classical
[Dross–Havet](https://arxiv.org/abs/1812.05167) leaf bounds and the
ordinary path/three-leaf bounds in addition to U. No order-16 capacity
premise is needed in this pure outward row.

Each literal is uniquely represented by its sorted rooted signed forest:
any non-p vertex lies in a branch of order≤15 and cannot have the
required degree≥17, and p has exactly 16 incoming arcs. On an old
miss p has fewer than 16 outgoing branches: achieving 16 requires
all singleton jobs and passes the centered rule. The indicated
orientation of the distinguished center is therefore unique. The
groups and their weighted literal expansions distinguish strict
reversal classes, disjoint from any e>0 cohort and all classes meeting
the higher cutoff. In the complete e=0 row, the all-singleton balanced
star at n=33 is already certified and its two orientations represent
the same normalized word, not two independent classes.

## Grouped adaptive median cores at actual order 63

For a fixed h, enumerate every median-order tournament pattern on h
ordered positions (adjacent arcs are forward). A connected core
containing p can extend along any retained positive child edge and
take any initial number of interchangeable p-inleaves. Some central
positions may be unused. At every selected positive branch node its
hidden negative components attach to that node and can be represented
as one left job with mass M and attached-leaf count E. For M=E all
components are singletons, with exact seat count M. Otherwise a
capacity of max(M,2M−2) suffices: for each branch choose its known
unrooted-copy guarantee and greedily fit all in the same pool; any
allocated vertex already has the correct orientation to the selected
core node, so each branch's eventual root is properly attached. The
ordinary incoming leaves of p still outside the core are one left
job with equal order and cap, and every off-core positive child is
its own right job with the recorded cap.

The improved negative-aggregate DP strengthens this without revealing
a single literal negative forest. A component of order b and E'
attached leaves has true unrooted leaf count E' or E'+1 depending on
its root degree. Take the larger applicable cap of those alternatives,
bounded by U_b and the named leaf bounds. This gives a safe surplus
s for the component type (b,E'). For each integer threshold theta,
maximize across all partitions with given total M,E the total size
of the component types whose surplus is at least theta. This is an
ordinary unbounded two-parameter integer DP. The maximum such size
plus theta, over nonempty prefixes, is a valid total pool guarantee:
sort the actual components in decreasing upper surplus, and through
any component its cumulative used size plus its surplus is at most
the corresponding worst bound. This is sharp for the conservative
queue model given only those abstract types, not a claim about exact
minimum branch unavoidability. Independent Python recurrences
recompute all negative envelopes that the guide uses.

Fix any one block pattern and a core injection respecting each selected
arc. At distance d into the block from a lane of external width W,
let c be the number of compatible central vertices strictly between
the attachment and that lane, including unused block positions. Median
feedback supplies at least floor((W+d+1)/2)−c compatible outside
neighbors. If a job has order b and supplied cap u, and cumulative
included mass is P, the condition is
P≤floor((W+d+1)/2)−c−u+b. Equivalently, the required lane width is the
maximum of 2P+2(u−b)+2c−d−1, after sorting by descending signed
offset. Consecutive slices of a median order are median orders, so
only enumerated patterns can occur. The common split L+h+R=63 is
fixed *before* the pattern is known: for each pattern take the union
of intervals of allowable L over all fitting injections, and then
intersect those unions. A nonempty intersection is a certificate
for every literal in the entire profile group.

The recorded witness guide gives one injection for every model in each
accepted group, with core vertices identified by their profile paths
or interchangeable incoming p-leaf index. The independent audit
enumerates the actual ordered median patterns by explicit permutations,
reconstructs all jobs from those paths, and recomputes the literal
prefix deadlines and group partition. The full prior direct census,
first grouped pass, refined grouped pass and literal expansion are
disjoint. Grouped target vertices are represented by explicit profile
paths, with bit masks used only for the small local median positions
and a BigInt for legal split intervals.

## The actual literal remainder and stable lift

Only exact groups failing both grouped stages are expanded. The literal
generator builds all signed rooted trees of the small hidden sizes,
conditioned on the attached leaf counts and required old surplus.
Repeated positive profile labels are lifted by multisets without
duplication. Every group expansion is matched to its pinned weight.
The resulting literal solver is ported with BigInt for target vertex
membership, explicit adjacency lists, and a mandatory fixture that
places target vertex 32 in the marked core and tests its actual arc.
Its actual host63 embedding certificates use a common split and
check all ordered median models, with exact leaf jobs, attachment
orientations and independently recomputed deadlines.

To lift to n=33+r, add r incoming leaf jobs at p; no other vertices
or group words are changed. Add 2r places to the left lane and none
to the right, so the host becomes 63+2r. For each pattern the same
core still fits. Every left deadline increases by exactly r. The
aggregate p-leaf job grows by r at unchanged surplus, or in literal
certificates insert identical-deadline p leaves immediately after an
existing one. At least one existing incoming p-leaf is outside any
core used (at most h−1 can be in the core). All prefixes increase by
at most r, ensuring every certificate lifts, and all right deadlines
remain unchanged. The same elementary lift applies to the old
center/path certificates. No inference by shrinking a host is used.
