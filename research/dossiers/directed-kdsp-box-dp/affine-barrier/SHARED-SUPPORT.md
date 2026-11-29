# Affine separator obstruction persists on the entire conflict support

A strengthening of RESULT.md for directed positive-weight 3-DSP.
Every nonterminal vertex belongs to exactly two *terminal-shortest*
DAGs. No terminal is in another label's shortest DAG. No nonterminal
is mandatory for any label considered independently. Nevertheless
there is precisely one pairwise vertex-disjoint shortest tuple, and
the old chain vertices in that tuple give the same linear crossing
lower bound for every balanced affine cut. Thus computing exact
paired endpoint support, removing foreign terminals, retaining only
multi-label vertices, or single-commodity mandatory-vertex pruning
does not remove the example. There is still no lower bound on
nonaffine separators or on general directed k-DSP running time.

## Construction

Use the same positive old coordinates z(i,r) from RESULT.md, for
i=0,1,2 and r=0,…,N−1. Let U=max(z)=8·64^(N−1), the largest
coordinate at the first stage. Put chain offset O_i=(10+40i)U+3iN.
The nominal distances at old vertex x(i,r) are

    Q_h(x(i,r)) = O_i+r+z_h(i,r).

Add each internal anchor a_i after its own i-chain, with

    Q_h(a_i) = O_i+N−4U·[h=i+1 mod 3].

Add internal vertex g, with

    Q(g)=(O_0+10U+N)·(1,1,1)+(5U,8U,0).

Fix T greater than every Q_h by 20U. An internal arc u→v
designated label h gets weight Q_h(v)−Q_h(u). A source arc
s_h→v gets weight Q_h(v); an arc v→t_h gets T−Q_h(v).
There are no arcs into sources or out of targets.

1. Every i has its own chain from s_i through x(i,0),…,x(i,N−1),
   followed by a_i, then t_i. All these edges are designated i.
2. For j=i+1 mod 3, put a_i→x(i,r) for every r, designated j.
   The route to a_i for j is a direct arc s_j→a_i unless i=1;
   for i=1 route s_2→g→a_1.
3. The shortcut exit from x(i,r) is directly to t_j unless i=0;
   for i=0 route x(0,r)→g→t_1.
4. For the remaining third label h=i+2 mod 3, add s_h→x(i,r)
   directly to every old vertex to attain the remaining prospective
   distance coordinate. There are no other edges.

## The actual, not merely nominal, shortest supports

Every internal arrow weight is positive. For every commodity h and
internal arrow u→v of weight w, Q_h(v)−Q_h(u)≤w, with equality
only for its designated label. Here are all the checks:

- Own chain: the designated Q_i increments by one; the other
  coordinates strictly decrease along the stages, hence their
  increments are strictly smaller. To the final anchor Q_i still
  increments by one and all nonown coordinates lose a positive
  last-stage z_h (and possibly another 4U).
- Anchor spoke a_i→x(i,r), label j=i+1: the increment is
  4U−(N−r)+z_j(i,r)>0. Each other coordinate's increment is
  at most U−(N−r), strictly less. The size 4U>N follows already
  for N≥3.
- Entering g from chain 0, label 1: its increment exceeds all
  others since (g_1−g_0)=3U and (g_1−g_2)=8U, whereas each old
  coordinate difference has magnitude at most U. The common
  offset of g already exceeds the whole old chain 0.
- Leaving g for a_1, label 2: its increment is positive by
  the common offsets. The differences Q_h−Q_2 (h=0,1) are
  5U,8U at g but 4U at a_1, so both other increments are
  strictly smaller.

Every old vertex now has a source-to-vertex tight route for every
h: own chain or assigned anchor spoke or third source edge.
Therefore its Q_h is the exact uncapped distance by telescoping,
and its projective position is exactly z(i,r). It is below T so
the capped positions from the source model are unchanged.

Fix h. Every s_h→t_h walk has length ≥T, because every first arc
is Q_h-tight, every internal arc is bounded below by its Q_h
difference, and every possible final arc into t_h is Q_h-tight.
Equality holds iff every internal arc is h-tight. This gives
exactly N+1 shortest routes: the full own chain plus one shortcut
for each stage in chain h−1 mod 3. Starting through a third-label
direct edge into chain h+1 mod 3 never reaches t_h using h-tight
arcs. The stated support follows, including anchors shared between
their own and designated shortcut labels, and g shared by 1 and 2.
No shortest route enters another source or leaves another target.
The baseline and each shortcut for a given label are pairwise
internally disjoint **from one another in that pair**, so neither
any anchor nor any other nonterminal is individually mandatory.

## Disjointness and the cut

A shortcut for h uses a_(h−1 mod 3), occupied by the baseline
of h−1. Thus in any mutually disjoint tuple one shortcut forces
the other two shortcuts. But shortcuts 1 and 2 both use g, so
the only disjoint tuple is the three baselines.

Apply the previous affine cut lemma to the 3N old shared points.
If balance is instead on all nonterminal vertices, include the four
additional conflict vertices a_0,a_1,a_2,g. Each balanced side then
contains at least N−3 old points; replace N by this lower bound in
the smaller-side argument. Each crossing old arc lies in the unique
tuple and has both endpoints in the retained conflict support.
This proof does not require the auxiliary dead third-source arcs
to remain in the shortest DAGs: they are used only in the original
distance computations, as in the actual capped-position model.

## Replay

`python shared_support.py` runs Dijkstra from each source and
backwards from each target; reifies complete terminal-shortest arc
supports; enumerates all N+1 tight paths per label; and independently
compares all (N+1)^3 tuples for pairwise disjointness.
For N=3,5,7,9,12,20 this verifies 9 to 60 old shared vertices,
and exactly one tuple among 64 to 9,261 triples of shortest paths.
Exact finite arithmetic, not a graph-level Lean certificate.
As in RESULT.md, individual integer weights can use O(N) bits.

`../../toolchain/lean-4.34.1-linux/bin/lean SharedSupportCore.lean`
kernel-checks the integer positivity and strict dominance for the
three new internal arrow kinds and the three-way unique-baseline
logic. Only standard axioms occur. This is a partial formalization;
the reduction from the full graph to its tight route shapes is
proved above on paper and checked exactly on the finite controls.
