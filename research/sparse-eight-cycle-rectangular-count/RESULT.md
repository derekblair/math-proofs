# Exact sparse eight-cycle counting with rectangular plans and quotient blocks

**Result.** For every fixed ε>0, exact weighted eight-layer cyclic
contraction and exact simple non-induced C8 counting in arbitrary
loop-free undirected graphs take O(m^(55/32+ε)) = O(m^(1.71875+ε))
time, plus O(n) if isolated vertices are explicitly read. Signed
O(log m)-bit integer edge weights are allowed, taking sums of
products. This is a scalar result, not a listing/detection result.

The named same-model weighted colored cycle benchmark is
[ICALP 2025, Subgraph Counting in Subquadratic Time for Bounded
Degeneracy Graphs, Lemma 6.1 and §6 equation (2)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/html/LIPIcs.ICALP.2025.124/LIPIcs.ICALP.2025.124.html):
its explicit even-cycle formula
(ωk−4/k)/(2ω+k−2−4/k) gives 7/4 at k=8 and ω=9/4.
The underlying [Dalirrooyfard–Vuong–Vassilevska Williams
analysis, §5.1 equation (4)](https://arxiv.org/pdf/1904.03741)
explicitly used square slicing, not the full rectangular curve.
The new bound is a strict comparison to that stated same-model
guarantee with the same square input. Much newer uncolored
output-sensitive listing from [Nakos–Ngo–Panayi](https://arxiv.org/abs/2605.30564)
has exponent (2k²−k+1)/(k²+1)=29/17 for cycle length 2k=8
**plus the output t**; it is not an exact scalar comparison.
No priority over unknown alternatives is asserted.

## Layered cyclic scalar

For fixed degree profiles d_i∈[0,1] each layer has O(m^(1−d_i))
candidate vertices and each has O(m^d_i) neighbors. Partition
each layer by dyadic degrees; the O(log^8 m) profile classes
are disjoint. Let P[i,l] bound the cost of computing the weighted
path table from copy i to copy i+l; base P[i,1]=1. Append/prepend
costs are P[i,l−1]+d_{i+l−1} and P[i+1,l−1]+d_{i+1}, since each
already aggregated endpoint pair extends over one adjacency
list. Splitting at t=i+s costs the maximum of both subpath
charges and W(1−d_i,1−d_t,1−d_{i+l}), where W is the explicit
all-field rectangular curve in
[Amanov–van den Berg–Zuiddam, Theorem 1.2](https://arxiv.org/html/2610.30054v1).
For sorted x≥y≥z, W=x+y if z(x+y)≤xy, and otherwise
W=(xy+xz+yz)^2/(4xyz). It is coordinatewise nondecreasing:
the partial derivative with respect to x in the curved branch
is (y+z)^2/(4yz)−yz/(4x²)>0 because x>yz/(y+z), and the other
partials follow symmetrically from the strict branch condition
on the smallest variable. Flat regions are nondecreasing and
the pieces join continuously. Input/output dense scans are
included in this curve.

The scalar can pair any two complementary path tables in
a lookup pass, paying at most their max construction charge,
or use layered weighted dynamic programming from every root
of any role in time O(m^(2−d_i)). Take the minimum.
This evaluates each profile exactly, not via color-coding.
The bundled exact rational interval checker certifies every
continuous degree profile at 7040/4096=55/32. A box uses upper
degrees in combinatorial enumeration and lower degrees in
padded rectangular dimensions and root exponent; exact integer
ceil division bounds the curved expression on the 1/4096
grid. Rotations place a minimum degree at role 0, optionally
reflecting to order its two neighbors. Splitting boxes uses
two closed halves; unit-width uncovered boxes abort. The
alternative Python check changes split order and doesn't use
reflection. Both verifiers can be read independently as
finite exhaustive certificates rather than measured run time.

For smaller blocks below we only need simple colored-cycle
bounds: for cycle length 3, 4, 5 or 6 choose a degree threshold
Δ and either anchor a high role (cost m²/Δ) or enumerate
the two complementary paths of lengths at most ceil(k/2)
(cost mΔ^(ceil(k/2)−1)). This gives ≤m^(5/3) for lengths
3–6 (for 3 and 4 it gives m^(3/2)). The same primitive
supports arbitrary layered weights.

## From trace to simple C8; why every proper quotient is affordable

The eight-copy lift computes trace(W^8), including repeated
original vertices. Möbius inversion over all set partitions
of the eight roles extracts injective maps, with coefficient
∏_(parts T) (−1)^(|T|−1)(|T|−1)! and quotient edge weight
W[u,v]^r for multiplicity r. Loops vanish. Divide by 16
for rotations and orientation. The fixed 4140 partitions
are a constant overhead; their weighted graphs may have
articulation points and arbitrary power weights.

For each fixed quotient, join its biconnected blocks along
a rooted block tree. Given unary weights on the child
attachments of a block, evaluating its partition function
conditional on each host image of the parent articulation
provides the parent unary weight. To obtain all those values
at once introduce an independent variable per host vertex
as the weight of the root role. The scalar is linear in this
vector, and its derivatives give the rooted values. Reverse
arithmetic differentiation costs O(1) extra operations per
binary arithmetic gate: initialize the final derivative to 1
and traverse backwards, sending the same adjoint into both
addends, and sending the adjoint times the other factor into
the two multiplicands. There are no input-dependent divides;
fixed constants are allowed. Each underlying circuit is
selected from topology and fixed bounds, not on cancellation
or weights. Thus the same sparse bound holds for rooted
functions. Fold any vertex weights into one edge incident
with that role. A bridge block can be handled in O(m).
The tree integration is valid for *homomorphisms*, because
separate blocks may reuse labels other than the conditioned root.

Exhaustively enumerating all proper loop-free quotients and
cutting at articulation vertices gives exactly these 13
nontrivial simple biconnected supports. Edge multiplicities
and attached unary weights make them weighted but do not
change the list:

* Cycles C3, C4, C5, C6.
* Theta with path lengths (1,2,2) (diamond), (1,2,3), (1,2,4),
  (1,3,3), or (1,2,2,3).
* K4, K2,3, K2,4.
* The triangle with additional internally disjoint length-two
  complements on two incident edges: base (0,1),(0,2),(1,2)
  plus (0,3),(3,1),(0,4),(4,2).

The supplied structural checker records canonical labeled
representatives and a genuine quotient witness for each.
This is finite enumeration over partitions, not a claim about
arbitrary weighted quotient types.

For every theta with a length-one arm, compute all other
path values only on allowed ordered endpoint pairs of that
arm. For a path of length j=2,3,4 insert independent edge
variables on that closing arm and evaluate the colored
length-(j+1) cyclic scalar. Differentiate as above to recover
each required path value in O(m^(5/3+ε)) or better. Multiply
the appropriate path values and the actual closing-arm weight,
then sum. For the triangle with two complements, similarly
compute length-two path values at the two base edges, fold
them into those edge weights and use weighted triangle count.
No distinctness between internal roles is imposed at this
stage: these are the quotient homomorphism sums.

For weighted K4 split the host degree at Δ=√m. If a designated
low role is fixed at v, all three other roles use its relevant
neighbor sets; multiply their weighted triangle on O(d(v))
vertices, absorbing the incident factors into the triangle.
Summing O(d(v)^(9/4+ε)) over low vertices gives
O(m Δ^(5/4+ε))=O(m^(13/8+ε)). Use disjoint role categories
to specify the first low role. On the remaining high core
all role sizes are O(√m). Group roles into one pair plus two
singletons and reduce to weighted triangle of dimensions
(h²,h,h), including the pair internal weight once.
W(2,1,1)=25/8, so the high case costs m^(25/16+ε).
Each transformed dense factor can be directly filled with
the necessary product of original gates and folded unary
weights. This gives ≤m^(13/8+ε) for K4.

For K2,3, if either hub is high at threshold m^(1/3), fix it
and evaluate each of three two-step path rows in O(m). With
both hubs low aggregate weighted hub stars keyed by ordered
leaf triples separately and take their exact dot product.
The bound m²/Δ+mΔ²=O(m^(5/3)) covers both. An ordinary global
threshold for K2,4 alone would give only 7/4; the next
algorithm is needed to transfer the 55/32 result.

## A faster exact K2,4 kernel

Work in six role-specific layers: two hub roles and four
independent leaf roles, with arbitrary weights on their
eight relations. Split by dyadic degrees. Let a≤b denote
the hub degree exponents and d the minimum of the four
leaf degree exponents. Each role has O(m^(1−d_role)) vertices.
Choose the cheapest of five plans:

1. Anchor the high-degree hub class b: all four weighted
   two-step path rows cost O(m) per root; multiply pointwise
   on the other hub and sum. Exponent 2−b.
2. Aggregate both hub 4-star dictionaries over ordered
   leaf quadruples and pair them. Each hub costs at most its
   edge count times three degree factors. Exponent 1+3b.
3. Enumerate the two-step paths using the cheapest leaf d
   to form a wanted **hub pair** list of size O(m^(1+d)).
   On each wanted pair evaluate the other three path sums
   by iterating the smaller hub neighbor list and testing the
   opposite edge. Exponent 1+d+a.
4. Compute four full two-step products, then multiply their
   entries and sum. The largest dense exponent is bounded by
   W(1−a,1−d,1−b); input/output floors include the final scan.
5. Aggregate the lower-degree hub's full weighted 4-star
   dictionary (exponent 1+3a). For the other hub, enumerate
   its weighted 2-stars for leaf roles (1,2) and (3,4)
   (exponent 1+b) and multiply the resulting
   (leaf-pair12)×(hub) and (hub)×(leaf-pair34) matrices.
   This yields the **higher hub's entire 4-star sums**, but
   without enumerating those hub stars. The outer exponent
   of either leaf-pair domain is at most 2(1−d). Pair with
   the lower hub's sparse dictionary. The corresponding
   cost is max{1+3a,1+b,W(2(1−d),1−b,2(1−d))}.

All five use exact weighted sums, and all structural tables
can preserve zero records when differentiating. The hardest
asymmetric regime is handled by plan 5 rather than direct
scanning each high hub neighborhood. The supplied exact
three-dimensional box checker proves that the minimum of
these five expressions is at most 6963/4096=1.699951171875
for the entire continuous domain 0≤a≤b≤1, 0≤d≤1.
It uses the same integer ceilings and covers 201 boxes.
This is strictly below the main exponent and gives a
standalone weighted K2,4 homomorphism upper bound.

A paper-and-pencil exponent 17/10 already suffices for the
C8 transfer. If b≥3/10 use plan 1, and if b≤7/30 use plan 2.
Otherwise plan 3 succeeds when d+a≤7/10. If it fails and
a<1/15, then d>19/30, so plan 5 has axes bounded by
(11/15,23/30,11/15); their curve is 3/2+121/690<17/10
and both construction terms are smaller. For the remaining
a∈[1/15,3/10], plan 4 is bounded by
W(x,y,z)=W(1−a,23/30,3/10+a). The third axis is the
smallest; x+z=13/10 is fixed, and q=xz increases with a.
On the flat branch x+y decreases with a. On the curved
branch the curve is (q+c)^2/(4yq), where c=y(x+z)>q,
so also decreases as q increases. The continuous pieces
therefore attain their maximum at a=1/15, where the curve
is flat and equals 17/10. Thus the transfer does not rely
on the small additional improvement from the book checker.

The same kernel also counts actual simple weighted K2,4
subgraphs at this exponent. In the injectivity Möbius step
loop-free identifications can merge hubs with hubs and leaves
with leaves only, since every cross-side pair is adjacent.
Every proper quotient is therefore a weighted star or K2,q
with q≤3, covered above. Divide the labeled injective count
by 2!4!=48. This standalone corollary is not a priority claim.

## Integer model

All guarantees are deterministic for O(log m)-bit signed inputs.
For each fixed ε and each of the finitely many rational padded
shape plans choose finite rational bilinear schemes with slack.
Select one fixed prime not dividing their finite coefficient
denominators and evaluate the fixed rational identities modulo
a power of that prime larger than twice polynomial answer
bounds. This preserves their algebraic identities, and uses
O(log m)-bit words up to fixed multiple-word constants and
polylogarithmic overhead. No random color or hash decisions
are used. This is a certified asymptotic upper bound rather
than an optimized practical implementation or a Lean proof.
