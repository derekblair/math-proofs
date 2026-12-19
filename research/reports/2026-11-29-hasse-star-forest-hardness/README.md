# Counting linear extensions is #W[1]-hard even near disjoint stars

**Written theorem.** Exact linear-extension counting is #W[1]-hard
under deterministic FPT Turing reductions, parameterized by the
size of a supplied modulator of the undirected Hasse graph to a
disjoint union of stars and isolated vertices. Consequently it is
#W[1]-hard by Hasse feedback vertex number, by Hasse treedepth, and by
Hasse treewidth. The query posets also have bounded height as a
function of the source parameter.

[Eiben, Ganian, Kangas and Ordyniak, ESA 2016](https://doi.org/10.4230/LIPIcs.ESA.2016.39)
gave decision W[1]-hardness by Hasse treewidth and explicitly left
the counting-level strengthening open. The reduction here is
independent of their Equitable Coloring gadgets. It uses the
standard #W[1]-complete problem of counting k-cliques
([Flum and Grohe](https://doi.org/10.1137/S0097539703427203)).
Passing to k labeled color copies and keeping edges only for
adjacent distinct original vertices converts each k-clique into
exactly k! multicolored cliques. It therefore suffices to recover
the exact number of multicolored cliques. We do not claim membership
in #W[1] or hardness under parsimonious reductions.

## 1. Multicolored clique as selectable flows with unary weights

There are k≥2 color classes. Give the vertices in each class
distinct positive IDs at most N, where N also bounds the total
source vertex count. Write m=binom(k,2). Return zero immediately
if a color or a color-pair edge domain is empty.

Build a forward network with a source, m serial injector nodes,
m pair nodes (one for each color pair i<j), k color nodes, and
a sink. An arc is a distinguishable selectable item with a
positive fixed integer weight; arbitrary subsets are allowed,
including several parallel items. At all internal nodes require
conservation of selected weight, with prescribed source supply T.
A pair is routed from its own injector to its pair node, then to
its two colors; each color routes to the sink. Both the source
and the serial injector chain precede all pair and color nodes.

Separate the integer weight of each item into a tag and a payload:
weight = W·tag + payload. Choose

    B > k N²,           A(x)=B x+x²,
    Amax = B N+N²,     C > k Amax,      U=m(1+C)Amax.

Adding up to k IDs' codes cannot carry out of the square digit
in base B, and at most k codes cannot carry into the C-scaled
role. Let H exceed 2m+2 and twice the number of all real edge
options plus two. Let W exceed the sum of the payloads of all
candidate items, and also exceed U. The following are all items;
d_L,d_R count a color's left and right pair incidences.

| Arc family | Candidate items | Tag | Payload |
|---|---|---:|---:|
| source to first injector | one forced item | H+2m | U |
| injector a to its pair (i,j) | actual input edge (x,y) | 2 | A(x)+C A(y) |
| injector a to next injector, or from the last to sink | one item for each carry q in [0,U] | H+2(m−a) | q |
| pair to its left color i | each candidate x of color i | 1 | A(x) |
| pair to its right color j | each candidate y of color j | 1 | C A(y) |
| color to sink | each candidate x of that color | k−1 | (d_L+C d_R)A(x) |

Set T=W(H+2m)+U. All these item domains and magnitudes have
size f(k)·poly(N): the carry domains are determined from U
before W is computed, so this uses no recursion in the scale.
In any exact conserving subset, tags and payloads match
separately since no possible sum of payloads reaches W.

The source must use its sole item. Inductively, an injector a
receives exactly one carry (the forced source item for a=1).
If it selects h carry items and q real edge items, its tag
equation is

    H+2(m−a+1) = h[H+2(m−a)] + 2q.

The choice of H rules out h=0, even if every edge item were
used, and h≥2 overshoots the incoming value. Thus h=q=1.
The corresponding payload equation fixes the outgoing carry
to the incoming carry minus the chosen real-edge payload.
Starting at U, every sequence of m real edges has legal
nonnegative residuals by the definition of U. Consequently
each injector chooses exactly one real edge and has a unique
carry item once its edge is fixed.

At a pair node, a tag of 2 forces exactly two outgoing items.
The incoming payload has both a strictly positive low digit
and a strictly positive high digit in base C. Since two left
payloads cannot carry, the two outputs have to be one of each
role. Digit separation then forces the appropriate two
endpoint IDs of the selected input edge. At a color node the
incoming tag is k−1, so precisely one selector is chosen.
For either role of size s, the payload equation in base C says

    sum A(x_i) = s A(x).

Now base B gives sum x_i=sx and sum x_i²=sx². Hence
sum (x_i−x)²=0, so every selected incident ID agrees with the
chosen color ID. Thus the chosen edges form a multicolored
clique. Conversely every such clique uniquely specifies all
selected items and carries. Every successful subset uses
exactly 1+m+m+2m+k=4m+k+1 items, so its sign (−1)^(subset size)
is fixed.

## 2. Convert selectable cuts into an order-polytope integral

Number the network nodes in their layer order. Use K=1+2m+k
real nodes, with the sink numbered K+1. Write each selectable
item as (i,j,d), i<j, with weight d. For any candidate subset
S write its cut load L_t(S)=sum of d on its arcs i≤t<j. The
constant load L_t(S)=T for every t=1,...,K is equivalent to
the prescribed source supply and conservation at every
internal node, by taking successive differences.

Create a poset with an anchor chain x_1<...<x_K. In the order
polytope these labels also name their continuous coordinates;
set x_(K+1)=1, not a poset vertex. For each item (i,j,d), add
one root z and d−1 new private predecessors below z. Require
x_i<z<x_j if j≤K, or only x_i<z if j=K+1. Also add D_i
private vertices below x_i for each anchor. Do not add any of
these optional vertices' other relations except transitive
consequences. The displayed relations form an acyclic generating
DAG and its Hasse edges are a subset of its generating edges.
Removing the K anchors leaves a star for each item, together
with isolated vertices, or subgraphs thereof. The Hasse graph
has treedepth at most K+2, and any directed path visits at most
K anchors and K+1 item centers, plus at most one private leaf,
so the poset height is also bounded by 2K+2.

Fix the ordered anchor coordinates. Integrating an item root
and its predecessors gives

    ∫ from x_i to x_j of z^(d−1) dz = (x_j^d−x_i^d)/d.

Independent padding vertices contribute x_i^D_i. Thus the
volume V of this order polytope, multiplied by the product of
all d, is the integral over 0<x_1<...<x_K<1 of

    (product_i x_i^D_i) · (product_items (x_j^d−x_i^d)).

For exponent vector a, the ordered-simplex monomial integral
is the product, over t=1,...,K, of (t+sum_{i≤t} a_i)^(−1).
This follows by integrating x_1, then x_2, and so on. In the
product expansion choose the negative term x_i^d exactly when
the item is in S. Relative to the all-positive endpoint choice,
the exponent prefix at t increases by precisely L_t(S).

## 3. Extract every cut condition with one prime residue

Use a prime p greater than K+1 and T+1+sum_items d. Write
β_t for the sum of d over arcs whose ending node is at most
t, and set

    D_1 = p−T−1−β_1,
    D_t = p−1−(β_t−β_(t−1))     for 2≤t≤K.

The padding is nonnegative, and cumulative summation gives

    t + β_t + sum_{i≤t} D_i = tp−T.

The product of denominators for subset S is therefore
∏_t [tp+(L_t(S)−T)]. If L_t(S)=T, the factor is exactly tp,
whose p-adic valuation is one since t<p. Otherwise
0<|L_t(S)−T|<p, so the factor is a unit modulo p. Multiply
the full rational integral by K!·p^K·∏d before reducing
modulo p. Term by term this rational sum has denominators
coprime to p after cancellation; all terms missing any load
condition vanish, and a term meeting every condition
contributes exactly its sign, since ∏_t t=K!. Hence the
residue recovers the required signed subset count modulo p
from **one** exact #LE query for this item set. We never
pretend that arbitrary rationals reduce modulo p.

For the oracle conversion use the standard
[order-polytope volume identity](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf),
V=e(P)/|P|!. It follows alternatively by dividing the unit
cube into its labeled order simplices. Do the normalization
as exact integer/rational arithmetic before reduction.
No volume approximation is involved.

In fact the same reduction works with only e(P) modulo the
supplied prime p. If S_sink is the weight of all items ending
at the virtual sink, the number of real poset labels is
|P|=Kp−T+S_sink by telescoping the padding formula. The final carry
bundle contains the distinct payloads 0 and 1, so
S_sink≥2WH>T since H>2m+2 and W>U.
Also S_sink−T<p. Thus Kp≤|P|<(K+1)p<p² and
v_p(|P|!)=K. Consequently p^K/|P|! is the reciprocal of an
integer prime unit. Either the exact-count oracle or this
input-prime residue oracle is sufficient.

## 4. Reconstruction, resources and verification

For each prime, remove the known fixed sign of the surviving
subsets. Their coefficient is the clique count modulo p. Use
k distinct primes all exceeding the displayed
threshold and N. Successive doubling intervals contain
primes by Bertrand's theorem, so all selected primes are at
most 2^k times the threshold (up to endpoint rounding).
Their product exceeds N^k, an upper bound on the source
count. The Chinese remainder theorem recovers the unique
exact count in that range.

There are exactly k queries, one per prime, each with
K=1+2m+k supplied anchors.
All weights and the full weight sum before prime selection
are f(k)·poly(N) in numerical value, not just in bit length.
There are at most Kp padding labels and sum d item labels;
thus the graph queries are explicitly representable in FPT
time with a fixed polynomial exponent. Prime search by
bounded trial division or sieving is still FPT, and the
exact factorial, oracle result, modular arithmetic and CRT
all have polynomial bit length in the explicit query sizes.
This establishes the announced FPT Turing reduction.

The exact replays compare the flow encoding to literal
multicolored cliques, the rational extraction to independent
labeled ideal counts, and check all denominator cancellations.
Lean verifies endpoint moment consistency, radix separation,
prime-local reduction, and the hit/miss product calculation.
The full graph/volume and parameterized complexity proof is
written mathematics, not a single Lean theorem. No priority
claim is made: indexed primary results were checked, but
the direct Google endpoint was inaccessible.

Run the standalone checks from the repository root:

    bash research/reports/2026-11-29-hasse-star-forest-hardness/check.sh

The serial-flow replay tests all 4,096 graphs with three colors and
two vertices in each color. The interval-star replay checks 120 exact
grouped ideal counts, 60 independently literal labeled counts, and
both positive and negative signed coefficients. A second independent
replay tests seven further target/prime fixtures. Lean also verifies
the exact star forest remaining after anchor deletions, the padded
denominators, the serial tag balance, the single-star integral and
the iterated monomial prefix integral. The overall reduction, the
full order-polytope composition and the complexity-class conclusion
are still not assembled into a single Lean theorem.

The subsequent Lean bundle checks actual arbitrary-subset injector
normalization and residual carry uniqueness, pair-role separation,
the actual oracle size and exact factorial valuation, and the
weighted compatibility-factor counting bijection. The
[promised normal-form membership report](INTERVAL-STAR-MEMBERSHIP.md)
gives a reverse FPT Turing reduction, so the supplied interval-star
normal form is #W[1]-complete in that reduction sense. It is not
membership for general star-modulator posets or general bounded
Hasse treewidth. The new modular replay covers 96 exact
labelled-ideal versus factor-graph count comparisons.

The separate [Hasse-forest upper bound](HASSE-FOREST-UPPER.md)
puts the broader problem with a supplied Hasse feedback set below
weighted circuit counting under FPT Turing reductions. Unlike the
interval normal form, it does not give #W[1] membership. It avoids
enumerating the tensor quadrature by placing its grid choices in
a weighted counting circuit, and is checked against labelled ideal
counts by an additional exact finite-field replay.
