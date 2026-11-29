# All three exact shortest supports, with no removable arcs

This strengthens the affine balanced-cut example in [the base construction](RESULT.md) and
[the shared-support variant](SHARED-SUPPORT.md). Every one of its 3N old vertices is on the
terminal-shortest DAG of every commodity. More strongly all arcs
are in the union of the three terminal-shortest DAGs, and every
nonterminal is in at least two, so both support restrictions leave
the entire graph unchanged (aside from temporarily removing and
reinstalling private terminals). Exactly one disjoint tuple exists;
it contains all three alternating chains. The affine lower bound
therefore survives actual endpoint support and distance recomputation.
Nothing here bounds nonaffine separators or unrestricted algorithms.

## Positions and paths

Use the old coordinates z(i,r) from [the base construction](RESULT.md). Their maximum
U=8·64^(N−1) is positive and U>N+1 for N≥3. Let B=1000U.
The three nominal forward distance coordinates of x(i,r) are
B+r+z_h(i,r). For each i write h1<h2 for the other two labels.
Following chain i, put internal anchors a(i,h1) and a(i,h2),
with nominal potentials

    a(i,h1): B+N + (−4U at h1, zero otherwise).
    a(i,h2): B+N+1 + (−5U at h1, −8U at h2, zero at i).

Three pairwise gates have potentials B(1,1,1) plus these triples:

    gate        offsets in units of U
    g01           (100, −100,    0)
    g02           (300,    0, −400)
    g12           (  0,  100, −100)

Take T=20U+max Q_h over all nonterminals. For each label h the
intended routes are its full own chain (including both anchors)
and 2N shortcuts. A shortcut selects any old vertex x(i,r) on
either foreign chain i. It goes through a(i,h) to reach x(i,r).
The gates on a shortcut are:

    h=0: s0 → a(i,0) → x(i,r) → g01 → g02 → t0.
    h=1: s1 → g01 → a(i,1) → x(i,r) → g12 → t1.
    h=2: s2 → g02 → g12 → a(i,2) → x(i,r) → t2.

The graph is the union of these indicated paths, including the
three baseline paths, with each distinct indicated arc inserted
once. Every arc has exactly one indicated commodity. There are
no arcs into sources or out of targets. A nonterminal arc u→v
designated h has weight Q_h(v)−Q_h(u); s_h→v has weight Q_h(v)
and u→t_h has weight T−Q_h(u).

## Positive weights and strict potential inequalities

For each internal arc, its designated increment is positive and
strictly greater than each competing coordinate increment.

- On the own chain the own coordinate increases by 1 and every
  other coordinate decreases relative to it. From the last chain
  vertex to the first anchor, the competing old coordinates
  were strictly positive and drop to 0 or −4U; across the two anchors
  they drop by U and 8U respectively. The −5U value on the second
  anchor is important for strictness.
- Each a(i,h)→x(i,r) spoke has designated increment at least
  4U−(N+1). Compared to any competing increment it gains at
  least 3U from the anchor offsets, and can lose at most U from
  old-coordinate differences.
- The arc x(i,r)→g01 designated 0, when i≠0, has designated
  increment at least 99U−r>0. At g01 the designated coordinate
  exceeds each other one by at least 100U; the old differences
  have magnitude ≤U. This proves strict dominance. The same
  comparison applies to x(i,r)→g12 designated 1.
- For g01→a(i,1), the label-1 increment is at least
  92U+N>0. At g01 the other coordinates exceed coordinate 1
  by at least 100U, versus at most 8U at the anchor. Thus
  label 1 wins strictly. Likewise g12→a(i,2) is strictly label 2.
- Gate edge g01→g02 has increments (200,100,−400)U and is
  strictly label 0. Edge g02→g12 has increments (−300,100,300)U
  and is strictly label 2.

All nominal coordinates lie between 600U and 1300U, with
T=1320U, so every terminal arc has positive weight as well. Every
weight is integral and at most 1320U=10560·64^(N−1), so its
bit length is at most 6(N−1)+14.
This is permitted by the paper's positive-real arithmetic
model. It is not a family with O(log N)-bit weights.

## True shortest DAGs and disjointness

Fix h. Every walk from s_h that can reach t_h starts and ends
on h-designated terminal arrows. It never sees a foreign
terminal: no other source can be entered, and any other target
is a dead end. Telescoping with Q_h shows length at least T,
with equality exactly when all internal arcs are h-designated.
Walking only h-designated arcs yields exactly the h baseline
and the 2N shortcuts indicated above. Each indicated arc has a
complete such route, so every arc is in its own terminal-shortest
DAG and none is in another. The DAGs meet at vertices only.

At each old vertex x and for every h there is an h-tight prefix
of one such route, giving actual forward distance Q_h(x) by the
same lower bound. All these distances are below T. Thus capping
does not affect them and their projective positions are exactly
the original z. Taking the union of actual shortest DAG arcs
deletes no graph arc, and recomputing forward/backward
distances leaves them exactly unchanged.

If two commodities take shortcuts, they meet at their pairwise
gate. If exactly one takes a shortcut through a foreign chain,
it uses one anchor of that chain, already used by its baseline.
Hence no shortcut is possible in a disjoint tuple. All three
baselines are mutually disjoint, so give the unique tuple.
Neither a gate nor any other nonterminal is mandatory for any
single commodity, as its own baseline and its foreign shortcuts
have disjoint interiors.

The old 3N vertices and crossings are exactly the ones in the
first affine example. If balance is imposed on all nonterminals
rather than just the old set, the nine extra internal vertices
change the guaranteed old mass on either side by at most nine,
a constant; the same lower bound remains linear. This does not
control algorithms allowed to use arbitrary nonlinear positions
or a separator not required to balance the indexed old vertices.

## Exact replay

`python all_three_support.py` independently computes actual
forward/backward distances, compares designated arcs with
true terminal-shortest support, recomputes after taking support
union, and enumerates all paths and all 3-tuples. Runs cover
N=3,5,7,9,12,20,35, up to 105 all-three old vertices and
357,911 tuples. This is exact arithmetic and a general paper
proof, not an end-to-end graph Lean verification.

Pinned Lean 4.34.1 also verifies the gate/anchor/spoke arithmetic
and the three-label uniqueness implication in [AllThreeSupportCore.lean](AllThreeSupportCore.lean)
(with only standard axioms). The full graph construction and shortest
support proof remain paper plus exact finite controls.
