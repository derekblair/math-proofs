# No order-62 support-28 core has degree surplus two

In the order-62 K4-free maximum-degree-12 branch, assume there is no
13-vertex set avoiding ambient triangles and ambient lone edges. Let F
be an edge-minimal triangle-Ramsey core of support 28. Here the surplus
A is the sum of the active F-degrees minus 8 per vertex. This packet
excludes A=2 only. By the [support-28 surplus bound](../erdos151-order62-support28-surplus-bound/PROOF.md),
at least two active vertices are exceptional, so at A=2 there are
exactly two degree-nine centers e,f; all other active vertices have
degree eight. In an ambient nonisolated link both independence and
maximum degree are at most four, so the F-edge codegrees are 2,3,4
by the inherited minimal-core lower bound. Mark these edges low,
middle, and high. Write L,H for their low and high counts. The inherited
Seymour inequality and triangle incidence count give L≤H and
H−L≡0 mod 3. The [book-degree-three theorem](../erdos151-book-degree-three-coloring/PROOF.md)
excludes H=0.

This adapts the [support-29 surplus-two proof](../erdos151-support29-surplus-two/PROOF.md)
to its genuinely larger link catalogue. The least-surplus support-28
atlas uses the k=28−p cut and both exact local precoloring methods.
The ordinary chart set has seven types and the degree-nine set has
53 types (one additional type relative to the prior proof). The exact
overlap replay below handles all 53, not just the earlier catalogue.
The local facts used here are checked on the seven surviving ordinary
charts. A high-bearing ordinary center has two independent high slots.
Their union of neighborhoods is all six other slots and their
intersection consists of two low slots. A low spoke to one of those
common slots is a *bridge sent* by this center; its two witnesses are
precisely the high neighbors. The number of lows at every ordinary
center is even. Two lows at a no-high center are nonadjacent and have
disjoint link neighborhoods; four lows at a high-bearing center are
pairwise nonadjacent. Twin low slots in an ordinary link have two high
neighbors, and twin middle slots have at least one high neighbor.

## The exceptional pair is not adjacent

If a low edge is a bridge at both ends, each witness sees two adjacent
high slots; its two witnesses must therefore be the exceptional centers
e,f. Conversely two ordinary vertices high to both e and f, if adjacent
in F, are joined by a doubly sent bridge. If ef is an F-edge, the
ordinary high pair is independent, so there are no doubly sent bridges.
Let C count crossing highs between the exceptions and ordinary
centers, let E∈{0,1} be whether ef is high, and let H_o count ordinary
high slots. Then L≥H_o≥2C and 2H=H_o+C+2E, implying C≤2E.
Also C is even by these incidence counts. If E=0, then H=0.
If E=1 and C=0, there can be at most one high-bearing ordinary vertex,
and no 2-regular high graph on it. Then H=L=1, but the sole low edge
cannot touch an ordinary vertex of even low degree and cannot be ef.
If E=1 and C=2, there are exactly two high-bearing ordinary vertices
u,v, joined by their remaining high edge, and H=L=4. The lows are
exactly their four bridges. Any ordinary receiver would receive from
both, contradicting nonadjacency of its two low slots. But each sender
can send at most one low to the exceptions since one exceptional edge
there is high. Thus ef is absent in F.

## Shared highs and the terminal finite overlap

Classify high-bearing ordinary vertices by whether they are high to
both, one, or neither of e,f, with sizes p,q,r and groups P,Q,R.
Let D=e(F[P]). The doubly sent bridges are exactly these D edges.
The high-incidence count is H=2p+3q/2+r, q is even, and
L≥2(p+q+r)−D, so q/2+r≤D. If p=0 this implies H=0.
For p>0, ef is absent even in the ambient graph: a high edge from
e to a member of P already has four F-witnesses, the ambient cap, and
f was not one. Write Cbar=N_F(e)∩N_F(f), c=|Cbar|. Every P vertex
has two bridge neighbors in Cbar and two additional neighbors on
each exceptional unique side by its local chart; hence c≤7.
The 2p−2D bridges leaving P have distinct receivers in Cbar−P:
two at one receiver would give twin low slots with neighbors e,f,
forcing that receiver into P. Thus c≥3p−2D.

For p=1, q=r=D=0. Both distinct bridge receivers would have exactly
one low since H=L=2, impossible. For p=2, D≤1. With q=0 an isolated
single R high vertex is impossible, so r=0 and H=L=4. If D=0 all
four distinct recipients have only one low; if D=1 the spare fourth
low must link the two distinct external recipients. It gives twin
low slots at each with witnesses e,f, impossible. The other p=2
case has q=2,r=0,D=1 and all seven lows are bridges. The two Q vertices
a,b are high to each other and to opposite exceptions (the same
exception would violate high-slot independence). Neither can be
adjacent to its opposite exception, again by high-slot independence
at the other Q vertex. A Q bridge cannot target an exceptional or
the other Q vertex because those possible targets are high or absent.
A P receiver already has two sent lows and cannot receive only one
more by parity or both by nonadjacency of its four low slots, since
a,b are adjacent. A recipient of a bridge leaving P gets exactly
one additional Q bridge by even low degree. The P and Q bridges
share an exceptional witness, which contradicts disjoint witness
pairs in the ordinary two-low no-high chart.

In the 53 exceptional charts at most five slots are high; the only
five-high type consists of a high C4 and one isolated high slot in
the high-induced graph. If p=5, then D=4 and c=7 from the bounds.
Each of the two vertices on one unique side is then adjacent to all
five P vertices, giving codegree at least five to its spoke, impossible.

It remains to consider p=3 or 4. For every unordered pair of
exceptional charts, the replay tries all overlap subsets of size
c≤7 and all induced-graph isomorphisms between them. Slot degrees
determine P; the overlap determines D. At every matched ordinary
vertex it tests whether one of the seven ordinary charts admits
the observed partial link: exceptional slots with the known
degrees, all neighbors of these slots with their exact membership
in both neighborhoods, all known edges and nonedges among them,
and the forced low bridge slots. Data seen on only one side never
asserts a cross nonedge. The count bounds and even/congruence
conditions are tested afterward. This is a necessary overapproximation,
so a true core would appear in it. Both correspondence variable
orders visit 3,178 completed partial overlap matchings and retain
40 numerical placements. All have p=4, q=2, c=D=4 and r≤3; both
exceptional links are the same five-high template
`[240,240,448,448,259,259,15,15,60]` up to the replay labeling.

The overlap P is its high C4 on both sides. Fix an opposite pair u,v
in P. Their two exclusive middle neighbors on the e side are the same
pair X, and those on the f side the same pair Y, by the literal
exceptional template. At either u or v, the ordinary chart forces
minimum degree one between X and Y. The only possible triangle
witnesses for an edge from u or v to x∈X are e and the neighbors of
x in Y: the two common slots have both their low-edge witnesses
already, the other exception is not adjacent to x, and same-side
adjacency would form a triangle in the link through e. If x has
cross degree one, its u/v slots are twin lows with neighbors e and
the sole cross neighbor, although its e-spoke is middle. This is
impossible; likewise every y∈Y has degree two. The cross graph is
therefore complete bipartite. Now at each of its four vertices the
u/v slots are twin middles, so that vertex has a high spoke. None
is high to either exceptional center. Repeat for the other opposite
pair, whose middle slots are disjoint at each side, obtaining eight
distinct R vertices, contrary to r≤3.

## Replay and scope

Run `bash replay.sh` here. It regenerates both input atlases, compares
the direct and subcube precoloring passes, and runs the correspondence
replay in literal and fewest-options-first orders against the committed
receipt. The inherited ambient/core reductions and scalar inequalities
are separate mathematical inputs. This is not end-to-end Lean, and
does not exclude larger surplus at support 28, lower support, or the
full Erdős problem.
