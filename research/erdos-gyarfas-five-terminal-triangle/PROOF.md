# No cubic terminal triangle in an exact-five balanced side

Let H be a connected simple dyadic-free two-pole of order h, with
two marked degree-two terminals a,t and all other vertices of
degree at least three. Let N be the minimum order of a counterexample
to the unrestricted Erdős–Gyárfás conjecture and assume (2h≤N).
Suppose H has exactly five distinct actual terminal path lengths S,
and ((S+2)\cap D=\varnothing), for (D=\{4,8,16,\dots\}).
For an actual balanced cut side, the order and forbidden translate
follow from [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1)
and closing each terminal path via its old cut vertex. This note
excludes a whole local geometry without excluding all such sides:
**if a has two cubic neighbors, they cannot be adjacent.**

## Triangle and the two exits

The generic half-size ≥5 theorem and its exact-five transfer imply
that H is biconnected and its terminals are nonadjacent. If the two
cubic neighbors x,y of a are adjacent then triangle axy has exactly
two edges to the rest of H, xu and yv. The exit vertices u,v are
distinct (otherwise a-x-u-y-a is a four-cycle), and neither is t
(otherwise a has a terminal path of length two, violating S+2).
The remainder R=H−{a,x,y} is connected: if it had multiple
components every such component would have both exits, or else
deleting its sole triangle attachment vertex would contradict
biconnectivity. Both exits are therefore in one component, and
no other component can occur.

Both exit vertices are cubic in H. Otherwise, if both were high,
R would have only t of degree two; identifying the two defects of
two disjoint copies of R gives minimum degree three at strictly
smaller order, with old cycles only. If just one is high, then the
other exit and t are two degree-two defects and R is a proper
smaller two-pole. It has ≥5 terminal lengths between t and that
exit. Every such length lifts into S by both offsets 2 and 3
(the two ways around the old triangle from a). For any nonempty
finite set W, (W+2) and (W+3) have a union with at least
(|W|+1) elements. This contradicts exact five. Thus x,y,u,v
are all cubic in H.

Every simple path a→t leaves the triangle exactly once. If it
returned through the other exit, both attachment edges would
already have been used and it could not subsequently reach
t outside. Let W be the set of lengths of paths to t within R
from either u or v. Independently, each such path admits the two
simple initial routes of length 2 or 3, so
[
                   S=(W+2)\cup(W+3).
]
The union has cardinality (|W|+r), where r is the number
of maximal consecutive runs in W (equivalent to counting each
missing successor once). Thus W is either a length-four consecutive
interval or three values consisting of a consecutive pair and
one isolated value. Also a longest path must take the length-three
initial route: otherwise we could lengthen it by one. Relabel so
this path begins (a,x,y,v,ldots,t). On its integer-indexed
spine P, chord 0–2 is mandatory, and indices 0,1,2,3,L have
exactly one extra (nonbackbone) incidence apiece. Vertex 1's only
unused neighbor is u. If it lies on P then its index requires
the same exact extra-incidence cap. These are actual degree
conditions, not just constraints on lengths.

There are also useful exit–exit shift comparators, not used in
the finite proof below. If T is the u–v path spectrum in R,
its +3 and +4 translates avoid D by the two old routes across
the triangle. The edge uv is absent (otherwise there is a four-cycle
through x,y); joining u,v and doubling at t forces T+1 to hit D.
If T+2 missed D, a fresh midpoint z on u–z–v would leave
the proper two-pole z,t, whose ≥5 lengths each lift to two
adjacent lengths in S. Thus T+2 must hit D as well. This
does not require the two witnesses to use the same dyadic power.

## Complete terminal-triangle certificate

The earlier five-spectrum spine bound gives L≤527. Enumerate
both admitted W run types, test the order-independent constraints
(S,S+1,2S+1) hitting D and (S+2) missing D, and use both the
ear-span capacity and grouped interval contact-union filters.
These are the same safe filters as in the terminal-peeling work;
they bound **distinct** contacts, not a number of boundary edges.
The bound and parity for the tree-ear matrix are
[
 d_{ik}≥d_{ij}+d_{jk}+2,qquad
 d_{ik}\equiv d_{ij}+d_{jk}\pmod 2quad(i<j<k).
]
They give at most five distinct contacts in general here. None
of the 136 admitted profiles has a five-contact matrix, so all
possible representatives are supported by the previous
two-/three-/four-contact engine. Counts: 3,628 arithmetic
profiles, 232 span-cap survivors, and 136 final domains after
the grouped contact-union bound. The finite universe is
independent of the graph order h.

The exact reconstruction keeps a spanning tree in each outside
component containing one real chosen power ear and fixes one actual
boundary edge per contact. Its tree edges are represented by
positive weighted arms and optional stem, suppressing degree-two
internal vertices and contracting zero-length stems. Therefore
a candidate prefix weighted path/cycle lifts to an actual one.
The standard exact-five transfer limits saturated two-contact
components to at most one. It is enough to cover every P vertex
with some nonbackbone item; the representation need not retain
all old terminal paths. Code first inserts the mandatory chord
0–2, and it disallows a second extra incidence at 0,1,2,3,L
or at the unused cubic branch neighbor of 1 if on P.
Each subsequent insertion rejects a dyadic cycle or an actual
portal path of length outside S. Hence any literal H supplies
a valid represented cover. The engine exhausts all such
necessary represented covers, rejecting all 136 with 3,116
exact states, and no relaxed survivor. The signed native DFS
only accelerates weighted-path checking; pair/portal constraints
and enumeration are Python, and the positive-weight simple
path semantics are the same as the inherited reference solver.

## Complementary purely structural result for the nontriangle star

Now suppose a has two **nonadjacent** cubic neighbors x,y.
Their four external neighbors are distinct: repetition across
the arms would give a four-cycle through a, and equality within
an arm is impossible in a simple graph. No such neighbor is t,
as that would give terminal length two. Put R=H−{a,x,y}.

The remainder R is connected. Each component must meet both
x and y, or deleting its only attachment vertex in H would
contradict biconnectivity. If there were two components, each
receives exactly one edge from x and one from y. Choose a
component B not containing t. Its two input endpoints are
distinct. If either remains of degree ≥3 there, B has at most
one degree-two defect and direct use or strict one-defect
doubling contradicts minimality. Otherwise B is a proper
two-pole and has ≥5 internal terminal lengths.
Fix a y→t path through t's component. Its concatenation after
a→x, an x→y excursion through B, and then the fixed suffix
y→t gives ≥5 distinct lengths. The direct a→y route followed
by the same suffix gives a strictly shorter sixth. This
rules out the disconnected local deletion.

At least **two** of the four external neighbors are cubic
in H. If none is cubic, R has sole defect t and is impossible
by smaller doubling. If exactly one is cubic, label the arm
x so that both its outward neighbors are high. Delete
{a,x}. The result is connected (R is connected, and y
retains both external neighbors), with precisely two defects
y and t. Both high external neighbors of x retain degree at
least three, the surviving portal t loses no edge, and y
loses only a. Its ≥5 lengths lift with the old prepended
edge a–y, so its whole spectrum is S−1. Now its portal y
has one cubic neighbor and one high neighbor, and the
ordinary cubic/high peel yields the proper pole of spectrum
S−2. The earlier **two-unit-translation exclusion** applies:
its arithmetic/compressed certificate requires only the
three actual spectra S,S−1,S−2 in such dyadic-free
half-size poles, and the original S+2 prohibition. It does
not use the mechanism producing the translations.
Thus exactly one cubic external neighbor is impossible too.

In particular the triangle exclusion plus this theorem force
at least two cubic vertices in the second neighborhood of each
portal that has two cubic neighbors. As at least one original
portal of every balanced exact-five side already has two cubic
neighbors by the two-peel theorem (the two old portal neighborhoods
cannot overlap, by the length-two test), this is an actual
depth-two restriction on every such side. Zero/one-peel cases
with this local geometry are not all excluded.
