# Raising girth while preserving cyclic type words

Let R be a red Hamilton cycle on a finite vertex set with assigned types,
and prescribe any blue cyclic type word with the same multiplicities.
Optionally lock some labeled vertices in specified positions of an
initial compatible blue Hamilton cycle, provided locked vertices have
pairwise red distance at least g. For g≥3 put

    B_g = 1 + 4(1+3+...+3^(g−1)).

If each type has more than B_g unlocked vertices, there is a blue
Hamilton cycle with the given type word and locked positions whose union
with R is simple and has girth at least g.

In particular, any simple graph with a displayed decomposition into
two Hamilton cycles has, for every sufficiently large sheet number,
a cover of that degree and prescribed minimum girth in which **both**
displayed cycles lift to single Hamilton cycles. Repeat each base cycle's
type order over the sheets, using the base vertex as type. The type
configuration gives exactly the correct four neighbors over each base
vertex, so the type map is a local bijection.

## A type-preserving switch

Take any compatible initial blue cyclic listing. Temporarily allow
parallel copies of an edge of different colors, counted as a length-two
cycle. Minimize lexicographically the colored cycle counts up to length
g−1. Suppose a shortest bad cycle Q has length ℓ<g. It uses both colors
since each pure color spans the entire graph. In particular Q has a
red run between two distinct red/blue transition vertices. Not all
transition vertices can be locked, since that red run would then have
length at least g. Choose an unlocked transition vertex b. The cycle Q
uses just one of its two incident blue edges.

Select an unlocked c of the same type outside the radius-(ℓ+1) ball
around b in the current union. This radius is at most g; the maximum
degree four gives the bound B_g. Exchange the **positions** of b and c
in the blue cyclic order. The memberships and locked positions are
unchanged. If the old blue neighbors of b are a,a' and those of c are
d,d', the four inserted edges join c to a,a' and b to d,d'. Write
X={b,a,a'} and Y={c,d,d'}. These two triples are disjoint and every
old path between them has length at least ℓ, since every vertex in each
triple is at most one step from its center.

## Why shortest cycles decrease

A new cycle of length at most ℓ contains an inserted edge. Between
inserted edges the cycle follows retained old paths. No such path
can connect X to Y, by the separation bound. Thus the number of
inserted edges is even.

- With two inserted edges sharing c, the retained path joins a to a'.
  It avoids b: if it used b internally, either subpath from b to a or a'
  together with its removed blue edge would have been a shorter cycle in
  the old graph. Replacing c by b maps the new cycle to an old affected
  cycle of the same length using **both** blue edges at b. The analogue
  for two inserted edges sharing b maps to an old cycle using both at c.
- With two disjoint inserted edges, each retained path joins one of the
  centers to one of its own old blue neighbors. Its length is at least
  ℓ−1, or the removed blue edge would have closed a shorter old cycle.
  Thus the new cycle has length at least 2ℓ.
- With four inserted edges both centers already have their two cycle
  edges. The two retained paths join a to a' and d to d', avoiding the
  centers. Each has length at least ℓ−2, by closing it through its old
  center. Again the new cycle has length at least 2ℓ.

The first case is the only one that can yield a new short cycle. Its
map is injective within each side, since the exchange is reversible.
The images for the two sides cannot overlap: an old cycle of length at
most ℓ cannot visit both b and c by their separation. None of the images
is Q because Q has just one blue edge at b and does not reach c. There
are no old or new cycles shorter than ℓ, and the affected count at ℓ
strictly decreases. Unaffected cycles retain their edges. This
contradicts lexicographic minimality and proves the theorem.

## Already-feasible closed domination with a near-maximum deficit

The [alternating-window construction](../quartic-closed-deficit/CLOSED-DEFICIT.md)
can therefore also be made to have a known blue closed-dominating set
independent in red of the minimum possible size n/3. Choose its even
spacing G at least six. Within each window choose exactly G red vertices
of the window's parity, including the middle protected vertex, excluding
the two outer protected vertices and the first and last red positions
of the window. There are enough such vertices: there are 3G/2 of class
δ, at most three of these are excluded, and 3G/2−3≥G. Independence holds
both within and across windows. The set S has size n/3.

Use membership in S as the two types. Every protected path now has blue
word 010, selected in its center. Complete the blue cyclic word by
putting all remaining vertices into 010 blocks; lock the three actual
positions of every protected triple. There are arbitrarily many
unlocked vertices of each type, so the typed switch yields arbitrary
girth without changing the word. Every closed blue neighborhood then
contains exactly one selected vertex. As any blue-closed dominator
covers at most three vertices per selected vertex, n/3 is minimum.
These examples have a feasible minimum-size set but no feasible
near-maximum red-independent set. They do not settle the separate
high-girth existence question.

## Checks

[Lean](TypedGirthSwitch.lean) verifies the strict finite injection
inequality and the length arithmetic. The graph case analysis and
cover argument are written, not formalized end to end. The independent
[replay](replay-typed-switch.py) verifies exact short cycle counts after
every switch, the preserved 010 assignment on the protected window
example, and local bijectivity for a two-Hamilton-cycle cover of K5.
No priority claim is made.
