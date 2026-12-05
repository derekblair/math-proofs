# Degree 10: four Tutte–Berge cases closed

In the C8-free strong-clique problem at degree 10, a violation
has at least 50 H-edges. This supplement rules out it when the
maximal Tutte–Berge witness from [DEGREE11.md](DEGREE11.md)
has $d=7-|U|$ in $\{0,1,3,4\}$. It does not settle degree 10:
$d=2,5,6,7$ are not covered here. These are audited paper
deductions and exact finite checks, not an end-to-end Lean proof.

## The seven-cover and six-old cases

For a missing old pair $ah$ and a third old $b$, suppose
$|N_a|\ge5$ and $|N_a\cap N_b|\ge3$. Then
$|S_a\cap S_h|\ge2$ if $|N_h|\ge3$, and at least one if
$|N_h|\ge2$. Otherwise choose distinct $p,q$ in
$N_h\setminus S_a$. The strong-clique exclusive-set argument
joins them to all of $B=N_a\setminus S_h$. There are at least
four vertices in $B$, and at least two in $B\cap N_b$.
Choose four distinct $i_1,i_2,i_3,i_4$ in $B$, with
$i_2,i_3$ in $N_b$. The simple cycle
$a,i_1,p,i_2,b,i_3,q,i_4,a$ is a C8.

At $d=0$, the weighted census in DEGREE12 at degree 10 has
just 13 padded slack vectors on five old-graph orbits.
The mask below encodes the complement on the lexicographic
pair bits of old vertices 0 through 6. A bound based on
padded slack remains safe for the actual smaller vector.
For olds of zero padded slack we have $N_x=S_x$.
These are explicit closing patterns for every exceptional
mask:

- **16382:** Heavy olds 0,1 form an edge. The light graph
  has $K_4$ on 3–6 and old 2 adjacent only to 6. Use the old
  order $h_1,h_2,a,c,b$ with $a=4,c=3,b=2$. Keep the
  heavy edge and $ac$, and subdivide $h_2a,cb,bh_1$.
  The light missing edge $cb$ has at least five middles.
  Olds $a,b$ are nonadjacent with at least five shared
  $N$ neighbors; use the improved bound at each heavy end
  (both have at least three exterior H-neighbors). Two
  middles of size at least two and a third of size at least
  five can be picked distinctly.
- **40958:** Heavy olds 0,1 form an edge. On the light
  graph the hubs 5,6 are joined to each other and to the
  three independent leaves 2,3,4. Use the same old order
  with $a=5,c=2,b=3$. The heavy-to-$a$ pair has at least
  one choice by the original bound; heavy-to-$b$ has at
  least two by the improved bound with partner $c$.
  The leaf pair $cb$ has at least six choices. Choose
  middles in that order.
- **32703:** Heavy olds 1,2 form an edge, the core 3–6
  is $K_4$, and light $b=0$ is isolated. Choose distinct
  zero-slack $a,c$ from the core, which is possible
  because there is at most one unit of light slack.
  Each of $N_a,N_c$ has size seven. For either such old
  $x$, $|N_x\cap N_b|\ge4$: if its exclusive set is small
  subtract two and then at most one extra $S_b$ member,
  and if the isolate's exclusive set is small use
  $|N_b|\ge9$ and $S_x=N_x$. Use the same old order,
  subdividing $h_2a,cb,bh_1$. At least one heavy has
  three exterior H-neighbors and both have at least two.
  Thus the heavy end bounds are at least one and two,
  and the light missing edge has at least five choices.
- **32767:** The $K_4$ and the unique zero-slack isolate
  close by the argument in the next paragraph; the two
  other isolates are unused.
- **259967:** The heavy olds 4,5,6 span a triangle. Two
  distinct nonadjacent zero-slack light olds $a=0,b=1$
  have at least six shared exterior neighbors and each
  misses every heavy. Take an old path of length two
  through the heavy triangle and close through $a,b$,
  subdividing the two heavy-to-light edges (at least
  two choices each by the improved bound) and $ab$
  (at least six). This produces a C8.

For $d=1$, the small-cover check leaves 30 of 17,912,832
tuples. Each old graph is $K_4$ and two isolates, with
all seven padded units of slack on one isolate. For
the full isolate $q$ and each core vertex $a$, outside
sizes are 10 and 7. The exclusive set on the $q$ side
has size at least three, so each core shares at least
five members of $N_q$. Some two cores share a member
of $N_q$ (four sets of size five cannot be disjoint on ten).
Place that pair on the middle edge of a spanning $K_4$
path and subdivide it by their shared member. Join the
path ends through $q$ and two other distinct exterior
vertices, using the intersections of size at least five.
This gives a C8.

## Four old vertices

At $d=3$, a violation requires $C=|E(H[I])|\ge10$.
If $C=10$, all four old degrees in H are full and there
are no old G-edges. All four have $N_x=S_x$ of size 10,
so the equal-size exclusive bound gives a common four-set
via a tree as before. For $C\ge11$, either there is one
connected factor-critical seven-vertex component, or the
positive indices split as two plus one, with a factor-critical
five-vertex component $J_5$ and $K_3$. (Pure index-one
components hold at most nine edges.) In the split,
J5 has at least seven edges. For each such graph,
split53.cpp tests cross edges to the triangle. For each
opposite pair of H-edges at least one crossing bridge
is necessary; and each Hamilton cycle of the eight vertices
whose within-component edges are supplied by H forbids
having all its cross edges. The exact search branches
on an unsatisfied bridge clause, pruning a forbidden cycle.
All 146 labeled factor-critical five-graphs give zero.
Using only H within components is a relaxation of G.

For one seven-vertex component $J$, $C\ge13$ is covered by
factor_ports.cpp at 13 through 16 and dense7.cpp above 16.
At $C=11,12$, every old $x$ has at least $20-C$ exterior
H-neighbors since $t_x=d_x+r_x\le C-10$. If its contact mask
in $J$ is $A$, at least $20-C-|A|$ of these neighbors are
distinct vertices outside $J$. Their masks must pass
the adjacent port test with $A$ from DEGREE11. In addition
a pair of distinct such neighbors cannot meet opposite
endpoints of a length-four simple path in $J$: this path,
two contact edges and their length-two path via $x$ form
a C8. We can repeat a mask only when two distinct vertices
with that mask would pass the same pair test.

The exact petals census verifies each connected factor-critical
seven-graph at these two densities. If any old mask passes
the necessary stock and pair tests, the entire list is exactly
$B$ and $B\cup\{v\}$ with $|B|=3$ and $v\notin B$, and
every allowed peripheral mask for $B$ is exactly $\{v\}$.
Thus all four olds see $B$. If two see $v$ they already have
a fourth shared middle between that pair. If fewer than two
see $v$, at least three have mask $B$ and require at least
five distinct peripheral neighbors each, all adjacent to
$v$. Two such old sets must share a vertex, since $v$ has
at most nine neighbors outside the connected $J$. Use that
shared vertex as the fourth middle between those two olds.
In either case the three shared vertices in $B$ complete a C8
alternating through all four old vertices.

## Three old vertices

First, any H containing a $K_6$ obeys $|H|\le7\Delta-21$
for $\Delta\ge6$. For an H-edge outside the clique, its two
contact masks cover the clique edges. If its endpoints
have distinct clique contacts across the masks, a spanning
path of $K_6$ gives a C8 with the three outside edges.
Thus one endpoint sees at least five clique vertices and
the other sees none. Two distinct rich vertices would
give a C8 by inserting them between disjoint neighbor
pairs on a six-cycle in $K_6$. So all outside H-edges
share the same rich $z$. If it sees all six, the total
is at most $(6\Delta-15)+(\Delta-6)$. If $z$ misses clique
vertex $x$, any exterior H-spoke $xt$ would need a bridge
to an outside H-edge $zy$; $t$ is not $z,y$, and $x$ sees
neither. Bridge $tz$ yields a path $x,t,z,c$ to a clique
neighbor $c$ of $z$, and bridge $ty$ yields $x,t,y,z,c$.
Close by a length-five or length-four clique path,
respectively. Thus $x$ has no H-spoke and the total is
at most $(5\Delta-10)+(\Delta-5)\le7\Delta-21$.
The no-outside-edge case is immediate from $6\Delta-15$.

For $d=4$ a violation needs $C\ge20$. If there is a
seven-vertex component, it has at least 17 edges (at most
three others) and the dense-component test bounds the whole
H by $21+3\cdot2$. Without a component of index at least
three, the only possible split is two complete $K_5$.
The two cliques must have a crossing matching of size two
in G; otherwise every cross edge shares one endpoint,
and H-edges in opposite cliques avoiding it are not
strongly adjacent. Two length-three paths inside the
cliques between the crossing endpoints close a C8.

The other possibility is one connected factor-critical
nine-vertex component with at least 20 H-edges. We may
assume K6-free by the first paragraph. A C8-free graph
on nine vertices has a vertex of degree at most four
(Dirac and Bondy); deleting it leaves at least 16 edges.
On eight vertices a further minimum-degree deletion
has degree at most three (Dirac), leaving at least 13
edges on seven vertices. Thus the exact checker can
start from all K6-free seven-graphs with 13+ edges,
then add a degree-at-most-three and a degree-at-most-four
vertex, filtering the indicated bounds and final
factor-criticality. For each output J, form a superset
of all possible G-bridges by permitting any missing
edge individually addable without a C8 in J. Even this
relaxation fails to bridge some pair of disjoint J-edges
in every case. The replay checks 47 final isomorphism
types; a separate run retained all 440 raw candidates.

## Replay and scope

C++17: run small_cover.cpp with arguments 10 10,
weight_cover.cpp with 10, and factor_ports.cpp,
ports_petals.cpp, split53.cpp and nine_cap.cpp with
no arguments. Corresponding exact logs are included.
The remaining branches at degree 10 and all smaller
admissible degrees are outside this partial result.
