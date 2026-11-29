# Exact cycle counts from vertex transitivity below triple girth

**Theorem.** Let a connected, simple, vertex-transitive graph be given
as ordinary adjacency lists, with n vertices, fixed degree Δ≥3, and
girth g. Put D=Δ−1. For integer h with 2g≤h<3g, write C=h−2g.
One can deterministically count unoriented simple h-cycles exactly
in time O~(n + D^(g/2+C)). The soft factor is a fixed polynomial in
log n for fixed Δ. No generators or automorphisms are input. Vertex
transitivity is a promise, not something the algorithm verifies.
For h<2g an ordinary transfer alone costs O~(n) for h=O(log n);
for degree ≤2 the connected case is direct. The girth need not be input.

## Rooted transfer and exceptional walks

Pick any root o. The BFS depths d(v) and tree determine g as the
minimum of d(u)+d(v)+1 over nontree edges uv. Each nontree edge
gives a simple cycle of at most that length. Conversely take any
shortest cycle through o (exists by transitivity) and its nontree
edge; the two cyclic distances from o to its ends sum to at most
g−1, so the estimate there is at most g.

Let T_o count cyclically nonbacktracking closed walks of length h
starting at o, oriented and with indexed start. Compute it in O(nh)
integer additions: for each first dart, advance counts on darts with
no immediate reversals and require no reversal across the closing seam.
A simple h-cycle contributes 2h ordinary rooted oriented words in total.

Any linearly nonbacktracking nonempty closed subwalk contains a
simple cycle: take a shortest repeated-vertex subsegment; length
one or two is forbidden by simplicity or the interior nonbacktracking
condition. So in a cyclically nonbacktracking word, consecutive
appearances of any repeated vertex are at least g steps apart.
Thus for h<2g all closed words are simple, and for h<3g every
vertex appears at most twice, counting the cyclic indexing.

For every nonsimple word, mark one of the 2q indices belonging
to its q distinct repeated vertices. Rotate to that mark,
keeping the old start offset (one of h possible indices).
This bijection on marked index objects is valid even when the word
is periodic. The repeat-rooted word has a unique decomposition at
its next return to the same vertex into two ordered, linearly
nonbacktracking closed arcs, each of length between g and g+C;
accept a pair only if both cyclic seams avoid immediate reversal.
Let M_o be the sum of 1/q over all these ordered pairs rooted at o.
Each original nonsimple word gets total weight 2 over its marks;
therefore the desired count is exactly

  n (T_o − h M_o/2) / (2h).

Here transitivity applies to both T_o and the marked-root value M_o.

## Enumerating rooted short arcs

An arc of length a between g and g+C becomes cyclically
nonbacktracking after successively removing inverse first/last
darts. The remaining length is positive: otherwise the peel ends
at an interior reversal, and a one-edge closed graph walk is
impossible. The remaining length is at least g, and below 2g, so
the core is a simple cycle. The removed prefix is a stem of length
s≤(a−g)/2; its reverse is the removed suffix. The stem itself is
simple since s<g and it is linearly nonbacktracking. At its core
attachment, its last edge differs from both cycle edges by linear
nonbacktracking on both sides. If an earlier stem vertex were on
the core, the remaining stem segment to the attachment and a
shorter core path would be different simple paths with the same
endpoints and total length at most s+(a−2s)/2 = a/2 <g. Their
union would contain a shorter cycle. Thus a stem is disjoint from
its core except at the attachment. Conversely any such stem and
oriented rooted core concatenate uniquely to such an arc.

For a prescribed core length m=g+c at a prescribed attachment,
enumerate its two simple half paths by depth-first search and
group by terminal vertex. A half of length l has at most
O(D^(max(0,l−floor((g−1)/2)))) candidates per terminal:
remove its last max(0,l−floor((g−1)/2)) edges, enumerate that
suffix from the terminal, and its remaining prefix is unique
for each suffix's first vertex (two distinct such short paths
would yield a simple cycle shorter than g). Join equal endpoint
lists and test interior disjointness. Total cost and number of
oriented cores are O~(D^(g/2+c)); the two halves represent each
oriented core once. Enumerating stems costs O(D^s) possibilities;
for the corresponding core c=a−2s−g≤C−2s. Including all lengths
and stem sizes and first/last root ports, total time and storage
in rooted arc records are O~(D^(g/2+C)). All local search sets can
be stored by vertex IDs without clearing an n-array per stem.

## Counting the repeat weight without looping over pairs

Group arcs by length, stem size and first/last root neighbor; only
join groups whose lengths sum to h and whose seams are legal. There
are polynomially many such group pairs. A nonroot stem vertex,
including its attachment, occurs twice in its arc considered with
its terminal root omitted. It cannot occur in the other arc, since
three appearances violate h<3g. The root occurs once in each arc
under this convention, and is in both cores exactly when both stems
are empty. It follows that for any legal pair

  q = |V(core 1) ∩ V(core 2)| + s1+s2 + [s1+s2>0].

It suffices within each group pair to compute the histogram of
q0=|V(core 1) ∩ V(core 2)|, then multiply each coefficient by the
reciprocal of its positive q.

For DISTINCT underlying simple cycles, their common vertex-edge
subgraph consists of paths, permitting isolated vertices. It cannot
contain a cycle because a proper subgraph of a simple cycle is a
forest. Its number of components is at most 49: divide each core
cycle of length <2g into at most seven contiguous path segments
of length at most floor((g−1)/2). Two such segments together have
length <g, hence form a forest. Their intersection is empty or
connected, by uniqueness of simple forest paths. At most 49 such
intersections cover all common vertices, so at most 49 components
are needed. Write R=49, or any separately certified tighter cap.

For a core record enumerate all O(h²) contiguous undirected
subpaths as features, including length-one vertex features.
Identify reversal canonically. A common path component of ℓ
vertices has ℓ−t+1 common features of t vertices for t≤ℓ, and
none for t>ℓ. For an integer z≥0 and 1≤j≤R set F_j(t)=(z^t−1)^j for
t≥0 and F_j(−1)=0. Assign a matched feature of t vertices weight

  F_j(t) − 2 F_j(t−1) + F_j(t−2).

The linear combination telescopes on each component, giving
the power sum p_j=Σ_components (z^ℓ−1)^j. Now recover
∏_components (1+(z^ℓ−1))=z^q0 as Σ_{t=0}^R e_t. Here e_t is the
elementary symmetric polynomial in the values z^ℓ−1, evaluated
as a fixed rational polynomial in the p_j (Newton identities).
For example its exact expansion is

  e_t = (1/t!) Σ_{π∈S_t} (−1)^(t−#cycles(π))
                          ∏_{B a cycle of π} p_|B|.

For every monomial ∏ p_j, emit tuples of subpath features from each
arc record, with the weight product attached to one side. Include
the empty tuple for the constant. Aggregate equal tuple keys on each
side and take their weighted dot product by sorting. Therefore the
monomial sum over arc pairs costs O(P h^O(R)), where P is total arc
records, without explicit materialization of the pair relation.
Feature tuple keys are exact sequences of vertex IDs. To exclude
equal underlying cores, repeat the dot with keys augmented by the
unoriented cyclic core ID and subtract it. Add back the actual
z^m contribution of equal cores by grouping directly on that ID
instead of applying the component formulas to a cycle.

The resulting integer is Σ z^q0. Compute it at 0,1,…,h and use
exact interpolation to obtain the histogram. All intermediate bit
lengths are polynomial in h and log n (e.g. each product contributes
O(Rh log(h+1)) bits, and denominators in finite interpolation can be
represented by factorial products of O(h log h) bits). Combine exact
reciprocal weights using a common denominator h! if desired. BFS and
the bounded-degree Moore bound imply g=O(log n), and by assumption
h<3g, so the integer operations and key sorts cost only polylog factors.

This also gives near-linear exponent when C=o(log n), and is
polylog-near-linear whenever D^(g/2+C)≤n. For h=2g+C the prior
graph-only transitive balanced-half signed join has the different
leading exponent g+C/2; the present exponent g/2+C is smaller
by (g−C)/2 before the same n input term. It does not assume weights
on host edges, count induced cycles, or apply at h=3g where three
appearances can occur.

## Comparators and independent controls

Classical nonbacktracking transfer and the 2g boundary are prior.
Dehghan–Banihashemi, https://arxiv.org/abs/1903.08332, compute
lengths below 2g using the directed-edge matrix in bipartite graphs.
Their https://arxiv.org/abs/1905.13228 also gives cospectral
obstructions at and beyond 2g, which do not preclude this method
because it uses full adjacency. The degree-bounded counting
algorithm of Björklund–Husfeldt–Kaski–Koivisto,
https://doi.org/10.4230/LIPIcs.ISAAC.2018.17, gives the broader
connected-balancer algorithm with a full private-subset factor,
without the symmetry and relative-girth assumptions used here.
Recent https://arxiv.org/abs/2607.27147 is fixed-length listing
with a different output and time model. No global priority claim.

Run python replay.py using only the standard library. It directly
checks the rooted moment join and recovered histogram against
literal cycle-pair overlaps on small fixtures, then compares the
count from interpolation and rooted trace against an independent
global simple-path DFS. The control uses independently audited
small R rather than the conservative bound of 49, and sums over all
roots to include deliberately nontransitive controls. This is
numerical replay, not a Lean proof or a speed benchmark.

### An infinite same-input separation for the explicit half enumerator

Take the bipartite degree-6 Cayley graphs from Lubotzky, Phillips
and Sarnak (https://doi.org/10.1007/BF02126799, fixed p=5 and
admissible primes q). They are vertex-transitive and have
g≥(4/3) log_5(n)−O(1). Set h=2g. Our bound is O~(n) by the
Moore bound 5^(g/2)=O(n). In contrast, the previous explicit
balanced-half implementation must visit every nonbacktracking
rooted prefix of length g−1 to enumerate paths of length g.
All such prefixes are already simple by girth, and there are
6·5^(g−2)=Ω(n^(4/3)) of them. This is an actual work lower bound
for that enumerator on the same adjacency input and requested
length, not a lower bound for arbitrary exact counting algorithms.
