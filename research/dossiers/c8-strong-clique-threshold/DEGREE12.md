# Sharp C8-free strong-clique bound for degree at least 12

For a finite simple graph with no 8-cycle and maximum degree at most
$\Delta\ge12$, the strong clique number is at most $7\Delta-21$.
Hairy $K_7$ attains it. At $\Delta\ge13$, every equality edge set
is hairy $K_7$ on its edge endpoints, not necessarily as a host graph.
This is an independently audited paper proof with exact finite replay,
not an end-to-end Lean result. See the [baseline](C8-THRESHOLD.md) for
the original conjecture and the pinned corrected CCKP matching input.

Use the baseline notation: $H$ is the edge set of a strong clique, $U$
a Tutte–Berge witness, $d=7-|U|$, $I=V(H)-U$, $C=|E(H[I])|$,
$N_x=N_H(x)\cap I$, and $S_x=N_G(x)\cap I$. The matching input is
$\nu(H)\le7$. It suffices to add the degree 12–16 cases to
[degree 17 and above](DEGREE17.md). The following budgets decrease and
required common-neighbor lower bounds improve as $\Delta$ increases.

## Component caps

On eight vertices a C8-free graph has at most 22 edges: by Ore a
nonedge has degree sum at most seven, and the other six vertices
hold at most 15 edges. At every order $n\ge8$, minimum degree at
least $n/2$ implies Hamiltonicity by Dirac and at least $n^2/4$
edges. [Bondy's theorem](https://doi.org/10.1016/0095-8956(71)90016-5)
then makes the graph pancyclic or complete balanced bipartite. Both
contain an 8-cycle. Thus repeatedly delete a vertex of degree at most
$\lfloor(n-1)/2\rfloor$ down to order eight. For index $t=\lfloor n/2\rfloor$
the resulting edge caps at $t=0,\ldots,7$ are $0,3,10,21,26,35,46,59$
(using the complete graph cap for $t\le3$ and $n\le2t+1$ otherwise).
The sequence is nondecreasing and superadditive for index sums at most
seven. Tutte–Berge gives $C\le f(d)$. For $4\le d\le7$,
$f(d)\le12d-21$ and $|E(H)|\le(7-d)\Delta+C$ suffices.

## At most six old vertices

Put $m=|E(G[U])|$, $d_x=\deg_{G[U]}(x)$,
$r_x=\Delta-d_x-|N_x|\ge0$, and $t_x=d_x+r_x$.
The exact count is
$|E(H)|=(7-d)\Delta+C-\sum r_x-2m+|E(H[U])|$.
Thus a violation gives $\sum r_x\le C+20-d\Delta-m$.
We pad the vector $r$ to the maximum allowed by the cap on $C$;
increasing $r$ can only weaken both tests below.

For missing old pair $xy$, one of $N_x\setminus S_y$ and
$N_y\setminus S_x$ has size at most two by the baseline C8 argument.
Since $|S_x|\le\Delta-d_x$, either branch gives
$|N_x\setminus N_y|\le2+r_y+\max(0,d_y-d_x)$: in the first
branch add $|S_y\setminus N_y|\le r_y$; in the second use
$|S_x|-|N_y|+2$. Over a rooted complement tree on four vertices
the first-exit union bound gives common-neighbor count at least
$\Delta-6-d_{\rm root}-\sum_{x\to y}\max(0,d_y-d_x)-\sum_{x\in T}r_x$.
Four common neighbors give $K_{4,4}$. Three suffice if two of those
four olds have a common old neighbor outside the four: use a length-six
alternating path between the pair through all four and three exterior
vertices, closing by the length-two path through the extra old.

Also test cyclic orders of lengths $r=4,5,6$ on old vertices with
exactly $8-r$ missing edges. Each missing $xy$ has at least
$\Delta-2-\max(t_x,t_y)$ possible exterior middle vertices. Sort
these bounds. If the $i$th is at least $i$, choosing in that order
gives distinct middle vertices and an 8-cycle. This is a sufficient
condition on lower bounds, not an exact matching test of unknown sets.

For $d=1$ ($C\le3$), exact replay at 12 tests 5,870,592 graph/weight
tuples and excludes all. For $d=2$ ($C\le10$), it tests 13,440 and
leaves exactly the five labeled copies of $K_4$ and an isolate $q$,
with $m=6$ and $r=0$. There $N_x=S_x$, outside sizes 9 on $K_4$
and 12 at $q$. For every core vertex $a$, $|N_q-N_a|\ge3$, forcing
$|N_a-N_q|\le2$ and $|N_q\cap N_a|\ge7$. Two core vertices share
at least two members of $N_q$. Take a $K_4$ path $a,b,c,d$ and
subdivide $bc$ using a shared exterior neighbor $z$. Close by
$d,x,q,y,a$, choosing $x,y$ distinct and avoiding $z$ from the
sets of size at least seven. This gives an 8-cycle. The same
construction works if $\Delta$ is larger, with sizes increased.

For $d=3$, a violation at 12 needs $C\ge16$. The positive component
indices cannot split (cap $10+3$), and six vertices hold at most
15 edges, so there is one seven-vertex component $J$.
If $C=16$, the violation forces all four $U$ vertices to have H-degree
12 and $H[U]$ empty; full degree gives $G[U]$ empty too. Outside
sets then equal their G-sets and each has size 12. On every missing
pair both equal-size exclusive sets are at most two, giving a shared
intersection of size at least six by a tree. At $C\ge17$, the dense
component census enumerates each seven-vertex graph with at least
17 edges. An outside vertex cannot see both endpoints of any spanning
path, since that would close an 8-cycle. Across all 7,547 such
graphs every allowed outside neighbor set has size at most two,
and no two allowed sets cover all edges of $J$. An H-edge disjoint
from $J$ therefore cannot be strongly adjacent to every edge of $J$.
With all H-edges meeting $J$, at most $21+4\cdot2$ edges are possible.
For a violation at $\Delta>12$ the lower bound on $C$ instead is
$3\Delta-20>16$, so the same dense cut applies.

## Seven old vertices and equality

For $d=0$ use the baseline complement $F$, $m=|E(F)|$,
$a_x=\deg_F(x)$ and slack $e_x=\Delta-(6-a_x)-|N_x|$.
A violation gives nonempty $F$ and $\sum e_x\le m-1$.
Enumerate one graph per exact relabeling orbit using all 7! maps and
pad each slack vector to sum $m-1$. Use cyclic orders of lengths
4, 5, 6 or 7 with exactly $8-r$ missing edges. The same sorted
lower-bound test uses $\min(\Delta-8+a_x-e_x,\Delta-8+a_y-e_y)$
at the missing pair $xy$. At 12, all 1,043 nonempty graph orbits
and 12,411,811 graph/slack tuples pass.

At equality for $\Delta\ge13$, the component caps for $d\ge4$
are strict; $d=3$ needs $C\ge3\Delta-21\ge18$, already excluded.
The equality budgets for $d=1,2$ are at most their strict budgets
at 12, since the extra unit is offset by $d(\Delta-12)\ge1$.
The same small-cover tests and K4 construction apply. For $d=0$,
a nonempty complement permits $\sum e_x\le m$. Decrease one
positive coordinate if necessary; the sum is then at most $m-1$,
and actual lower bounds at $\Delta\ge13$ dominate the tested bounds
at 12. Thus $F$ is empty and the baseline equality classification
gives hairy $K_7$. No uniqueness at 12 or bound at degrees at most
11 is claimed here.

## Replay

Compile and run small_cover.cpp, dense7.cpp and weight_cover.cpp
with C++17, no arguments. Their exact outputs are included.
The small-cover program also reports a coarse d=3 census not used
in the proof. The complete graph-to-check argument and its pinned
matching dependency are not verified end-to-end in Lean.
