# Exact sparse six-cycle counting via certified rectangular path plans

**Result.** The weighted six-layer cyclic contraction, and the number
of simple (non-induced) six-cycles in a loop-free undirected simple
graph, can be computed exactly in
O(m^(3289/2048+ε)) = O(m^(1.60595703125+ε)) time for every fixed ε>0,
plus O(n) if isolated vertices must be explicitly read.
The second result also allows signed O(log m)-bit integer edge
weights, taking the sum of the products on simple cycles. No
condition on degrees, number of cycles, or supplied decomposition
is needed. This does not give the fastest detection or listing
algorithm. The result is an explicit rectangular improvement
of the known path-plan framework, not a priority claim.

## Primary benchmark and precise comparison

[Dalirrooyfard–Vuong–Vassilevska Williams, arXiv:1904.03741,
§5.1 equation (4) and §5.5](https://arxiv.org/pdf/1904.03741)
analyze the Yuster–Zwick degree-profile path plans and explicitly
use square slicing M(a,b,c)≤a+b+c−(3−ω)min(a,b,c), rather than
genuinely rectangular matrix multiplication. Their square-certified
c6 expression at ω=9/4 is 13/8 = 1.625. The same arithmetic
operations work for exact weighted colored cycle contraction, as
explained in [Subgraph Counting in Subquadratic Time for Bounded
Degeneracy Graphs, ICALP 2025, §6 Lemma 6.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.124/LIPIcs.ICALP.2025.124.html).
The bound above beats this named square-certified comparison with
the **same arithmetic recurrence and weighted colored model**,
not just an older numerical square exponent. It also transfers
to simple unsigned or signed counts as below.
The much older [Alon–Yuster–Zwick count via trace,
§6](https://people.csail.mit.edu/virgi/6.890/papers/cycles-ayz.pdf)
uses the dense O(n^ω) model and inclusion–exclusion on short
walk supports. [Vassilevska Williams–Westover, ITCS 2025](https://arxiv.org/abs/2411.07499)
give uncolored listing O~(m^(8/5)+t), which can be faster when
t is small and addresses a different output model from a scalar
without t. No claim about optimality of exact scalar counting
or priority over all recent work is made.

## Exact layered path evaluation

Fix a cyclic sequence of k=6 vertex layers, with arbitrary signed
weights on arcs from one layer to the next, including the closing
layer-to-layer relation. Each tuple consisting of one vertex per
layer has its product counted once. For k=4 the same algorithm is
also used as a smaller primitive. Assign every layer vertex its
total incident degree in the two adjacent topology relations.
Zero degree vertices do not participate. Partition each layer
into dyadic classes and solve each class profile separately.
There are O(log^k m) profiles, with no overcount. For an exponent
vector d∈[0,1]^k, each layer in the profile has O(m^(1−d_i))
vertices and any of its in/out degrees is O(m^d_i).

Let P[i,l] be an exponent upper bound for the weighted path
matrix from layer i to layer i+l through consecutive profile
vertices (indices cyclic); use 1≤l≤k−1. Base P[i,1]=1.
To append or prepend a single relation, enumerate every previously
materialized path **endpoint pair** times the neighbors of the
shared endpoint. Aggregate products by endpoint pair. Cost
≤P[i,l−1]+d_{i+l−1} or P[i+1,l−1]+d_{i+1} respectively.
If a predecessor was computed densely, reading all its entries
is included in its charge; no individual path witnesses are
enumerated after aggregation. Otherwise, split at i+s and
multiply the two shorter matrices with shape
(1−d_i,1−d_{i+s},1−d_{i+l}). Cost is the maximum of the
two shorter construction charges and the rectangular exponent
W for that shape. Take the minimum of the options:
this is exactly the primary equation (4), with a new backend.

Use [Amanov–van den Berg–Zuiddam, Theorem 1.2](https://arxiv.org/html/2610.30054v1):
sorting the axes x≥y≥z, W=x+y if z(x+y)≤xy, otherwise
W=(xy+xz+yz)²/(4xyz). It bounds full materialization over a
field, including all pair-size input/output floors. For
coordinatewise monotonicity, in the curved region the derivative
with respect to x is (y+z)²/(4yz)−yz/(4x²)>0; analogous
formulas hold for the other two axes. The strict curved
condition on the smallest axis implies each axis a satisfies
a>bc/(b+c). The flat branch is nondecreasing; continuity
covers all crossings and zero axes. Padding with larger
shape dimensions is therefore sound.

For a chosen pair i,j construct two complementary arc path
matrices and take their entrywise pairing with the latter
transposed. This sums the cyclic products once, because paths
meet just at their endpoint roles. Scan one already materialized
matrix and look up the other. The closing time exponent is
at most their maximum. Alternatively, anchor one vertex in
the smallest allowed layer: for each root do a one-source
layered weighted dynamic program for the closed length-k walk,
scanning O(m) edges, giving exponent 2−d_i. Minimize over both
alternatives. Because the layers are disjoint tagged copies,
they do not require color-coding, independent random choices,
or an injectivity test inside this primitive.

## Certificate over every real degree profile

The exact-integer verifier works with closed boxes in [0,1]^k
whose coordinates are integer multiples of 1/4096. A general
degree profile need not itself lie on the grid. Within each box
use upper endpoints for d in path extension costs and lower
endpoints for its complement in dense shapes and the root-DFS
cost. For the curved W, if integer-scaled axes are X,Y,Z, its
scaled exponent is (XY+XZ+YZ)²/(4XYZ); round upward by exact
integer quotient. The flat branch gives the exact integer X+Y.
Thus each plan whose upper score passes provides a rigorous
whole-box certificate, not sampled testing. Any cyclic rotation
and reversal is allowed in comparing the profile costs: reversing
paths and transposing their factors preserves all costs and the
cyclic contraction. Restrict to d0 minimal and, in the C++
check, d1≤d_{k−1}; the Python checker uses only minimal d0.
Monotone intersection tightening preserves every profile obeying
these inequalities. Every division of a failing box produces
two closed halves that cover it. A unit-width uncovered box
aborts rather than counting as proved.

The C++ and independent Python verifiers use different split
order and different symmetry quotient, and both terminate
with every box covered for k=6 at scaled target 6578/4096.
For the k=4 correction routines they also certify 6144/4096=1.5.
Both computations are self-contained and use exact arithmetic;
the main exponent is not inferred from a floating point maximum.
For every fixed ε select finite rectangular schemes for the
finite padded ceiling shapes, absorbing polylog and constants.
Degree-class/bin comparison can be implemented via bounded
power comparisons since all box denominators are fixed.
The certificate search is constant in input size or can be
hard-coded as plans. For signed O(log m)-bit inputs choose
fixed rational bilinear schemes for the needed padded shapes
(with ε slack). Their finite list of denominators has a
prime p not dividing them; use all fixed identities modulo a
power p^L exceeding twice a polynomial bound on the absolute
answer/intermediate hom-count outputs, with L=O(log m).
Identities over Q with coefficients whose denominators are
invertible remain valid modulo this prime power by clearing
denominators; the selected schemes are not changed for the
ring. Decoding these sums from centered residues is exact.
This makes the arithmetic bound a word-RAM bound with
standard O(log m)-bit words (fixed multiple word constants),
up to harmless polylogs for dictionaries and setup.

## From closed walks to actual simple six-cycles

The six-copy lift of an undirected weighted adjacency matrix W
gives trace(W⁶) via the six-layer primitive. It initially
counts repeated original vertices in different layer copies.
Apply Möbius inversion on partitions of the six roles.
For a partition π identify roles in its blocks, producing a
weighted multigraph quotient. Its homomorphism sum assigns
ordinary vertices freely to the resulting roles; a quotient
edge of multiplicity r contributes W[u,v]^r. A loop gives zero.
The coefficient is ∏_{B∈π} (−1)^(|B|−1)(|B|−1)!. This identity
follows by collecting each particular map according to the
refinement lattice beneath its kernel partition, where the
sum of these coefficients is 1 for injective maps and 0
otherwise. Divide the injective sum by 12 for cyclic rotations
and reflection. Extra host edges are not excluded.

A restricted-growth-string enumeration of Bell(6)=203
partitions gives 41 loop-free partitions, of which 40 proper
ones aggregate to these nine quotients and coefficients:

| Underlying graph and edge multiplicities | Coefficient |
|---|---:|
| Single edge of multiplicity 6 | +4 |
| Triangle, every edge doubled | −4 |
| Two-edge path, multiplicities 2 and 4 | −12 |
| Diamond, common central edge doubled | +9 |
| 4-cycle with one tripled edge | +6 |
| 3-edge star, every edge doubled | +4 |
| 3-edge path, every edge doubled | +3 |
| Two triangles sharing just their root, all edges single | −3 |
| 4-cycle with one attached doubled pendant edge | −6 |

These can also be checked by an Eulerian walk classification:
tree bridges get even multiplicity; exactly five distinct
edges and one repeated edge allow only the listed 4-cycle
with attachment or the diamond; six distinct edges on at
most five vertices give the figure-eight. The literal
partition enumeration is bundled so none of the multiplicity
types or coefficients depends on an informal picture.

Trees are evaluated by standard leaf elimination in O(m) for
these fixed sizes. For each original edge uv one can compute
all triangle codegrees q_uv=(W²)[u,v] in O(m^(18/13+ε)):
if either endpoint has degree ≤Δ=m^(5/13), scan that endpoint.
For both endpoints high, enumerate all relevant wedges with
low center in O(mΔ), and multiply the high-core square for
high centers in O((m/Δ)^(9/4+ε)); the two charges balance.
The same method works for entrywise squared weights. Thus
the doubled triangle uses its own squared-weight triangle
sum and the diamond is Σ_(u,v ordered) W[u,v]² q_uv².
The figure-eight is Σ_u t_u² where
t_u=Σ_v W[u,v] q_uv is the rooted triangle sum. Quotient
homomorphism counts permit repeated labels between separate
arms, as required for these squared expressions.
The one-tripled-edge 4-cycle uses the 4-layer primitive with
one weight array W³ entrywise. For the pendant variant use
node weight D(u)=Σ_x W[u,x]² on its 4-cycle attachment role,
folding it into one outgoing layer edge. Both are O(m^(1.5+ε))
by the independent k=4 certificate. All these costs are
below the strict six-layer bound. Exact arithmetic, signed
weights, labeled role multiplicities, and undefined color
code biases therefore do not alter the final count.
