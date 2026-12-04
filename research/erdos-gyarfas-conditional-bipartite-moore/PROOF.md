# Port-neighborhood girth-ten obstruction through 55 vertices
 
This is a conditional graph-counting result, not a localization theorem:
take a simple bipartite graph on 2m+1 vertices with three same-color
degree-two ports and all other vertices degree three, no 4- or 8-cycle,
and assume every 6-cycle meets a port or a port neighbor. For m from 17
through 27 (orders 35 through 55), the assumptions are incompatible.
The existing [order-39](https://github.com/derekblair/math-proofs/blob/3ff508d78d8897a444aaedac654c15c0b6a582e7/research/erdos-gyarfas-three-port-order39/PROOF.md)
proof establishes its own localization. The counting result here
does not establish localization at other orders.
 
## Min-degree-two core and a part-wise bound
 
Delete the three ports and their at most six minus neighbors. Keep all
m−2 nonport plus vertices and exactly m−6 untouched minus vertices
(each has degree three to the retained plus side). This gives girth at
least ten. Starting with part sizes p0=m−2, q0=m−6 and e0=3q0 edges,
repeatedly remove vertices of degree at most one. The nonempty cyclic
core has part sizes p≤p0 and q≤q0, degrees two or three and edge count
e ≥ e0−(p0−p)−(q0−q). Since initially e0>p0+q0, the excess is strictly
positive and never decreases. Also 2p,2q≤e≤3p,3q.
 
Write x=2^{3(e−2p)/e}, y=2^{3(e−2q)/e}; these are the degree-weighted
geometric means of degree minus one on the two sides. The nonreturning
walk inequalities in [Hoory, The Size of Bipartite Graphs with a Given
Girth, §2, equations (3), (5), (6)](https://doi.org/10.1006/jctb.2002.2123)
give
     
    q ≥ f(x,y), p ≥ f(y,x), f(x,y)=1+x+xy+x²y+x²y².
 
The operand sequence in f(x,y) follows the proof's walk direction:
for the minus endpoints, the odd-length walks start on the plus side.
 
The supplied exact control enumerates the 42 possible (p,q,e) for
each m from 17 through 27. It computes rigorous lower rational bounds
for x,y on a grid of denominator 2^16, with comparison by integer
powers rather than floats. Both part-wise inequalities are tested
using positive-coefficient polynomials. Hoory excludes all triples
for m≤24, and all but the unpruned triple when m is 25 or 26. For m=27,
its only possible triples are (24,21,62) and (25,21,63).
 
## Exact nonreturning moments
 
For an oriented root edge from plus to minus, partition the minus
endpoints of nonreturning walks into depths 0,2,4 from its minus
end and 1,3 from its plus end, in both cases forbidding an initial
step across the root edge. Girth ≥10 makes all these endpoints
distinct. In particular, if T_e counts these endpoints at a root
edge, q ≥ max T_e ≥ average T_e.
 
Let x_a = d(a)−1 for plus vertices, b_v = d(v)−1 for minus vertices,
S = Σ_a d(a) x_a, and
W = Σ_v Σ_{a≠a'∈N(v)} x_a x_a' (ordered pairs). The sums of depth-1
and depth-3 walk counts over all root edges are S and W respectively:
for a depth-3 walk group by its middle minus vertex and its ordered
distinct two plus neighbors, choosing independent endpoint continuations
at those plus vertices. The depth-2 and depth-4 counts are respectively
 
    S2 = Σ_a x_a Σ_{v∈N(a)} b_v,
    W2 = Σ_v Σ_{a≠a'∈N(v)} x_a' Σ_{w∈N(a), w≠v} b_w.
 
For depth 2, fix the middle plus vertex and its incident minus
vertex, then choose among other neighbors at both. For depth 4,
fix the middle minus vertex v and the ordered distinct plus
neighbors a,a'. Start along any incoming edge at a's other
minus neighbor w, excluding the edge from a, and end along any
edge at a' excluding the edge from v. These are all unrestricted
nonreturning paths; girth guarantees they are simple at these depths.
Hence q ≥ 1+(S+S2+W+W2)/e.
 
If the minus side is cubic, S2=2S and W2=2W. Let h=e−2p count
the cubic plus vertices. Then S=e+3h. At a minus vertex v let
k_v be its number of cubic plus neighbors. Its ordered-pair
contribution is 6+4k_v+k_v(k_v−1). Since Σ k_v=3h and
k(k−1)≥2(k−1) for k in 0..3, W≥4q+18h. This gives
     
    q ≥ 8+21h/q.
 
That excludes the last triples at m=25 (q=19,h=11) and m=26
(q=20,h=12).
 
For m=27 with (p,q,e)=(24,21,62), exactly one minus vertex has
degree two. S=104. Relative to 2S, S2 loses at most four (two
neighbors, x_a≤2). Relative to 2W, W2 loses at most 16: a loss
can start only at the exceptional minus; each of its two plus
neighbors has at most two eligible onward minus neighbors, each
contributing at most four from its other two plus neighbors.
If k is the cubic-plus neighbor count of that exceptional minus,
the 20 cubic minus vertices have 42−k cubic-plus incidences. Using
j(j−1) ≥4j−6 on j=0..3, their quadratic contribution is at
least 48−4k. Adding all constant and linear terms and the degree-two
vertex's ordered pairs gives W≥338−6k+k(k−1)≥328 for k in 0..2.
Hence q ≥1+(3·104+3·328−20)/62 >21, contradiction.
 
Finally, for (25,21,63), h=13 and the semiregular inequality
is equality at q=21. Equality requires k_v∈{1,2} at every
minus vertex (where the quadratic estimate is tight) and every
root-edge endpoint count exactly 21. Since Σ k_v=39, there exist
minus vertices v with k_v=1. At such v, summing the exact depths
for an incident root-edge gives
 
    T_e = 1 + Σ_{a∈N(v)} x_a
              + Σ_{a∈N(v)} Σ_{w∈N(a), w≠v}
                          Σ_{a'∈N(w), a'≠a} x_a'.
 
There is one cubic and two degree-two plus neighbors at v.
The first two terms total 5. The cubic plus neighbor has
two other minus neighbors w, and each contributes at most 3
(because k_w≤2 and a itself is cubic). Each degree-two plus
neighbor has one other w contributing at most 4. Hence T_e≤19,
contrary to saturation at 21. This excludes the final core.
 
Replay `python3 control.py | diff -u control.log -`. The arithmetic
is exact integer and rational, not Lean. The moment computation
strengthens the usable conditional endpoint, not the completed
order exclusion for the original arm campaign.
