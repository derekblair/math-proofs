# Few terminal lengths force a single block in the unmatched exterior

D denotes {4,8,16,…}. Work in the minimum-order counterexample and
unmatched disconnected exterior setting of the [preceding ring note](../erdos-gyarfas-ring-phase/PROOF.md).
Each exterior component is a connected simple dyadic-free two-pole,
and for component orders n,m the minimum counterexample has
N=2(n+m)+13 vertices. A terminal spectrum is the set of lengths of
actual simple paths between its two degree-two endpoints. kT denotes
the k-fold Minkowski sum, with independently chosen paths.

## 1. A genuine tile lemma

Let H be a biconnected dyadic-free two-pole of order h with exact
degree-two portals, others of degree at least three. Its portals
may be adjacent or share neighbors. Assume 4h+1<N. The following
repairs give smaller minimum-degree-three simple graphs:

- two fresh copies, one identified seam and one edged seam,
  cost 2h−1, forcing (2T+1)∩D;
- two fresh copies, both seams edged, with one subdivided;
  double the result at its sole degree-two midpoint, cost
  4h+1, forcing (2T+3)∩D;
- three fresh copies, each of the three seams independently
  identified or edged, cost 3h−3+j for j edged seams, forcing
  (3T+j)∩D for each j=0,1,2,3.

All identifications use disjoint pairs of ports across copies.
In the first case the two old copies have only one shared vertex.
In the third case each pair of distinct old copies shares at most
one vertex, even when all three seams are fused. Thus no two
edges of different copies can have both endpoints identified,
and no two vertices **within** one copy are identified. A new
edged seam connects ports not used by any fusion, so cannot
duplicate an original edge or another seam. In particular
adjacent portals do not create parallel edges for these repairs.
An identified port has four distinct neighbors, an edged port
degree three, and the doubled midpoint degree four. All
other degrees are unchanged.

Any simple cycle changing copies at a seam traverses the full
ring: a copy has only two attachment vertices, and after a
genuine crossing the cycle must continue through the other
attachment, since revisiting the first would repeat a vertex.
Internal edges, including a literal portal edge, traverse inside
a copy only, so do not provide a shortcut past a seam. Other cycles
are wholly within an old copy. A simple cycle at the doubled
midpoint cannot use edges in both macro copies because that
midpoint is their unique common vertex. Thus the required dyadic
cycles must have the displayed actual path-sum offsets.

**T has at least three distinct lengths and is not a three-term
arithmetic progression.** For at most two lengths, the odd offsets
1 and 3 in the two-copy rings must use the same unique opposite-
parity pair, which cannot yield two powers in D with difference
two.

Suppose T={a,a+d,a+2d} for positive a,d. The odd-offset hits
force odd d. For d=1, if a=1 the actual length-one portal edge
together with a simple length-three portal path makes a C4.
For a≥2 the candidates for the two offset hits are 2a+2,2a+4
and 2a+4,2a+6 respectively. Two distinct powers ≥6 cannot differ
by at most four, so both hit P=2a+4∈D. If P=8, a=2 and the
3T+3 interval is [9,15], which fails. For P≥16 the 3T+0
interval [3a,3a+6]=[3P/2−6,3P/2] lies strictly between P and 2P.

For d≥3, the two available opposite-parity pairs have sums
2a+d and 2a+3d. Using the same pair for both offsets cannot work.
Using the small pair for +1 and large pair for +3 gives two
ordered powers with ratio below 3, so that ratio must equal 2;
the exact equation gives d=2a−1. Reversing the pairing gives
the reverse power order with ratio also below 3, hence d=2a+5.
For d=3 only the first case can occur and T={2,5,8} has 3T all
divisible by 3. For every other odd d, d≥5, so the four shifts
j=0,1,2,3 are in distinct residue classes modulo d; they require
four distinct powers in [3a,3a+6d+3], whose endpoint ratio
must be at least 8. If d=2a−1 the ratio is 5−1/a<8.
If d=2a+5 it is 5+11/a<8 for a≥4. For a=1,2,3 the smaller
pair hit is 4a+8; only a=2 gives a power, but then T={2,11,20}
again has all 3T divisible by 3. This exhausts the AP case.

## 2. Decomposing an articulated exterior component

Let P be one of the actual exterior components, of order n,
and suppose it has a cut vertex. Consider its block-cut tree.
A leaf block cannot be a bridge: its non-cut endpoint would
have degree one in P. Any other leaf block with no terminal
away from its unique cut vertex has internal minimum degree
at least three except possibly at that cut vertex, whose internal
degree is **at least two** because the block is biconnected
and not a bridge. If its degree is already at least three,
this leaf block is a strictly smaller counterexample; if it is
two, joining two copies just at that vertex fixes all degrees
at size at most 2n−1<N. A simple cycle stays in one copy.
This excludes every such leaf block, including the case
where the only marked terminal of the block were itself that
cut vertex. Hence each leaf block contains a distinct marked
terminal away from cut vertices. There are only two terminals,
so the block-cut tree is a path with exactly two leaf blocks.

Each nonbridge block has exactly two relevant ports: its two
incident cut vertices if internal, and the unique cut vertex
and actual marked terminal if an end block. All other vertices
get their degree in P entirely from their edges in the block,
with no further defects. Both ports have internal degree at
least two. If either degree were at least three, the block has
at most one degree-two vertex and is forbidden by the same
direct/one-vertex double construction. Both are therefore
exactly two. This proves these are genuine biconnected
dyadic-free two-poles; no assertion about internal exact
degrees was needed before this reduction.

There are t≥2 nonbridge blocks. Between them, bridge blocks
each contribute a forced edge. A terminal path must pass
through every block in order. Conversely choosing any portal
path independently in each nonbridge block yields a simple
terminal path, since the block-cut tree is a path and distinct
blocks intersect only at consecutive joints. Thus S_P equals
the Minkowski sum of their individual spectra, plus the number
of bridge blocks.

For any two finite nonempty integer sets A,B, |A+B|≥|A|+|B|−1:
take the strictly increasing sums along a monotone lattice
path across the grid of their ordered elements. If |A|=|B|=3
and equality 5 holds, every monotone lattice path has precisely
those same five ordered sums. Every cell on each antidiagonal
lies on one such path at the same rank; hence cells of the
same rank have the same value. Comparing ranks 1 and 2
forces both triples to be arithmetic progressions of the same
step.

If every nonbridge block has 4h+1<N, Section 1 gives each
spectrum size at least three and no three-term progression.
Any two have sum cardinality at least six (otherwise both
are size three in the equality case just ruled out). Adding
the other blocks increases cardinality by at least two each.
Consequently
                         |S_P| ≥ 2t+2 ≥ 6.

In particular this applies automatically to the smaller pole.
It also applies to the larger articulated pole whenever
n−m≤53: the independently proved generic two-pole floor
25 ([exact two-pole order-24 exclusion](https://github.com/derekblair/math-proofs/tree/aac2661d8)) ensures that a second block contributes at least 24
vertices not in the first, even if they meet at one cut vertex.
So every block has h≤n−24, and
4h+1≤4n−95<2(n+m)+13 when n−m≤53. In general a pole
with exactly five terminal lengths is therefore biconnected,
or else has n−m≥54 and contains a block with 4h+1≥N
(the theorem does not decide that remaining case).

## 3. An arithmetic-only limitation

This is a separate abstract model, **not a graph**. At orders
(n,m)=(25,31) and N=125, take X={4,14,15,16,23} and
Y={14,15,16,21,23,25,28,30}. The exact replay checks all
inherited individual and joint offsets, and every mixed or
self ring licensed by the **actual strict** repair sizes
M−k+j<N and 2M+1<N. This includes five copies of X with
M=N and a fusion (j≤4); it excludes the doubled +3
closure on two Y copies since 4·31+1=125 is not smaller.
Each checked requirement has an explicit dyadic witness.
Thus the already-proved ring and cross-offset **arithmetic**
cannot alone eliminate a five-length pole. It does not
refute a graph-level theorem. The unresolved case includes a
biconnected pole with exactly five actual terminal lengths.
No full-conjecture, witness, or Lean claim is made.
