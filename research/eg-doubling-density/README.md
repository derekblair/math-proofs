# Cubic-vertex count in a minimal Erdős–Gyárfás counterexample

Let G be a counterexample of minimum order and then minimum size.
Write h for the number of vertices of degree at least four, ℓ for
the number of vertices of degree three, ℓ₀ for the degree-three vertices
with no high-degree neighbor, and E for the sum, over high-degree
vertices, of their degree excess above four. Use the notation and
doubling reduction of [Ducoffe–Dumitru, Lemma 3.5](https://arxiv.org/html/2609.28594v1).
The high-degree set is independent by edge minimality. Every low-degree
vertex has at most two high-degree neighbors by vertex minimality.
The doubled graph M has h vertices and one edge for each degree-three
vertex with two high-degree neighbors. It is simple, 2-degenerate,
and has neither C4 nor C8 (the latter two would lift to C8 and C16).

**Strengthening.** For each h in the following ranges,
`ℓ ≥ 2h + d + ℓ₀ + E`:
 
| h | d |
|---|---:|
| 6–8 | 5 |
| 9–10 | 6 |
| 11–13 | 7 |
| 14–15 | 8 |
| at least 16 | 9 |

In particular, at order n≥54 every such minimal counterexample has
at least (2n+9)/3 degree-three vertices, versus (2n+3)/3 from the
earlier edge bound on M. This does not assert that any counterexample
exists. Nor does it improve the proportion 2/3 asymptotically.

## Count and finite reduction

Let ℓᵢ count low-degree vertices with i high-degree neighbors.
The number of edges across the partition is ℓ₁+2ℓ₂=4h+E.
Since ℓ₂=|E(M)|, the exact identity is
`ℓ-2h = ℓ₀ + E + (2h-|E(M)|)`.
Thus a single deficit bound for M controls all three contributions.
For h≤15 and n≥54, the claimed aggregate bound also follows directly
from n≥3h+9, since ℓ=n-h. For h≥16 it follows by the table.

In reverse degeneracy order, every inserted vertex chooses zero,
one or two earlier neighbors. Deficit 2v-e starts at zero and
increases by 2, 1 or 0, respectively. A fresh C4 or C8 must
use the new vertex and its two new edges; its other segment is a
simple path of length 2 or 6 between the selected neighbors.
This gives a complete finite search. To extend an exclusion from
order k to every larger order, keep just the first k vertices of
a reverse degeneracy order. The prefix would have had no larger
deficit.

A safe order quotient used in `count_ordered.cc`: among all valid
orders choose one with lexicographically minimum sequence of
earlier-neighbor masks, read low-index bit first as the least
significant bit and compare masks as unsigned integers. If two
successive vertices are nonadjacent, swapping them does not change
earlier degrees on any vertex. Their masks have the same earlier
index set and are merely swapped; later relabeling does not affect
the first differing mask. Thus in some valid order all such
commuting adjacent masks are nondecreasing. No assumption of global
vertex transitivity or graph symmetry is made.

The five exclusions are (prefix order, allowed deficit):
(6,4), (9,5), (11,6), (14,7), (16,8).
Five witness graphs establish the matching tight deficits for
h=6 through 21 within the C4/C8 restricted 2-degenerate class, by
literal prefix replay. They are not minimum-degree-three graphs.
For h≥22 the table supplies only the lower bound.

## Barrier to a proportional improvement from finitely many cycle lengths

For any fixed R, take a finite 4-regular Cayley graph of girth > R
with two positive generators. Such a graph exists without any high-girth
assumption in the final result: on the finite set of reduced free-group
words of length ≤R, extend each partial generator multiplication to
a permutation, independently. Its inverse agrees with inverse multiplication
whenever the latter stays within the set. Every nonempty reduced word
of length ≤R acts nontrivially, as is seen by following it from the
empty word. The Cayley graph of the finite generated permutation group
therefore has girth >R, two incoming and two outgoing edges at every
vertex.

Take L copies of its vertex labels, in levels 1 through L. Replace each
base arc u→v by an edge from (u,i) to (v,i+1) for each i<L. A vertex has
at most two neighbors later in level order, so the strip is 2-degenerate.
Projection is locally injective, implying that any cycle projects to
a nonbacktracking closed walk. Therefore the strip has girth >R.
For base order w, it has wL vertices and 2w(L-1) edges: its
deficit is bounded independently of L. A partial final level gives
the same bounded-deficit conclusion at all larger orders. Thus the
combination of 2-degeneracy and exclusion of any fixed finite list
of cycle lengths alone cannot yield a multiplicative saving on
2h. It also cannot force an unbounded additive deficit. This does
not prevent stronger bounds using all dyadic lengths or coupling M
back to its embedding in G.

## Replay and scope

`g++ -O3 -std=c++20 count_ordered.cc -o scan` builds the order search;
run `./scan 16 8` for the largest exclusion, or substitute the other
pairs above. `count.cc` omits the order quotient. `count_midpoint.cc`
uses disjoint length-three half-paths instead of a depth-six path
query. `python3 replay.py` checks the literal witness graphs and
a concrete base girth fixture in SL(2,11), with 1,320 vertices and
13,120 checked reduced nonempty words through length eight.
With two numeric arguments, it also performs the midpoint prefix
exhaustion. This is computer-assisted, not formalized in Lean,
and does not resolve the Erdős–Gyárfás conjecture.
