# Exact directed TSP beyond type classes: a supplied min-plus factor core

**Theorem.** In a complete directed graph with arbitrary signed binary-integer weights, suppose a supplied core U of p=n−m vertices admits the supplied factorization below for all distinct u,v∈U:
```
w'(u,v) = min_{i∈[a]} (F[u,i]+K[i,v]).
```
Here w' is the weight after any supplied per-label additive row and column shifts; the sum of shifts is added back. A factor may be forbidden, but every physical arc has a finite weight consistent with the factor tables. All other arcs have arbitrary weights. For p≥2m and n≥2 the exact optimum is deterministic, polynomial space, and has time bounded by
```
binomial(p,m) · 36^m · 2^O(log²(m+1)) · (n+a+1)^O(a) · poly(input).
```
For fixed a, and even for a log(n+1)=o(n), its time is O*(1.960^n) at p≥.90n, O*(3.951^n) at p≥.75n and O*(3.998^n) at p≥.747n. Independently, for fixed a there is a deterministic 2^O(m) times polynomial-input-time algorithm using polynomial space. For p<2m the exact methods remain valid, but the binomial estimate is not asserted there. The theorem does not find a factorization, and the structured-core estimates do not extend to unrestricted TSP.

This is a factor rank (often called min-plus **Barvinok** rank), not ordinary matrix rank. The case with no outside vertices was already solvable in polynomial time for fixed a via the sign-negated maximum warehouse/tunnel TSP; see [Develin, Santos and Sturmfels §2](https://arxiv.org/abs/math/0312114), [Barvinok, Johnson, Woeginger and Woodroofe](https://sites.lsa.umich.edu/barvinok/wp-content/uploads/sites/1434/2025/05/tsp.pdf), and [the geometric maximum TSP](https://doi.org/10.1145/876638.876640). The statements here concern arbitrary named outside vertices and arbitrary dependence of all crossing arcs on both physical labels. No priority claim.

## 1. Guess just one physical boundary of each outside path

For a strict-majority core and m>0 there is at least one multivertex core run. Let d≥1 be the number of such runs and s the number of singleton core runs. We have d+s≤m and 2d+s≤p. Guess the s named singleton labels C, the d **physical exit labels** E of nonsingleton runs, and a d-element sink set T of outside vertices. An outside path starts at a known physical core exit e∈E, runs through outside vertices and possibly named singletons, and stops at its outside sink y∈T. Its final crossing to the yet-unselected physical core entrance z is not part of the path-cover cost. A residual cover uses all outside, singleton and exit labels once; exits and sinks are disjoint by construction. The direct successor of every exit is outside. Forbid consecutive singleton labels.

For a subset of at most a−1 required exact pairs (e,y), run the same [ordered-source cover recursion](block-additive-core-tsp.md), now with fixed virtual-path sources equal to the physical E labels; the sinks are outside T. The concatenation omitting the sources has q=m+s nonsources. At a sink leaf, its rank determines the exact source which must match any pinned pair. Each split preserves ranks through the number of sinks on its left. The usual deterministic midpoint recursion thus uses 4^q·2^O(log²(q+1)) times polynomial input time with polynomial space. There is no need to enumerate or store all permutations of all path pairings.

## 2. Factor ports and labeled tokens

For any literal tour, choose a factor achieving the minimum on each physical core-to-core arc. Factor choices for these arcs are independent. Each unused middle core label v becomes a token from an incoming chosen factor i to an outgoing chosen factor j, at cost K[i,v]+F[v,j]. Each outside path token begins with e, traverses the known residual path to y, takes the already priced crossing y→z, and ends at its chosen core entrance z. The token's tail i pays K[i,e] and its head j pays F[z,j]. The exit e does not pay its own F, because its next arc is to an outside vertex. A named singleton's arcs are both accounted by the outside cover.

These tokens form a directed multigraph on the a factor ports. Every token is an indivisible edge corresponding to a disjoint nonempty segment of actual vertices. A directed Euler circuit exists exactly when the multigraph is balanced and weakly connected on its nonzero-degree ports. Expanding its tokens creates one literal Hamiltonian tour; adjacent token ports of value i glue at the factor's sum F[u,i]+K[i,v]. When there is a single outside token, its physical exit and entrance are distinct, so its closing arc joins distinct labels. A single all-core label uses the empty-tour convention. With ≥2 tokens all adjoining physical labels are distinct even across the cyclic seam.

A branch may pay a **nonminimizing** factor for a stitched arc. This never undercharges the cost of its actual tour. Conversely an optimum literal tour is represented by independently minimizing factors, so at least one branch charges exactly that optimum. Minimizing those branch costs is therefore exact.

## 3. Pin a tree and let a circulation select all remaining physical choices

Guess the active port subset and an oriented spanning tree of its undirected support. There are at most (a+1)^O(a) choices including the orientations and active set. A connected directed support supplies some such tree. For each tree edge i→j pin one distinct concrete token:
- for a middle token, guess the physical label v∉C∪E and force both its factor ports;
- for an outside token, guess the exact exit e and outside sink y, and the concrete physical entrance z∉C∪E for that witness; force the pair (e,y), the incoming factor i of e, the entrance z for y, and the outgoing factor j of z.

There are no more than n^3 choices per pinned token. Reject collisions between witnesses on middle labels, path exits, path sinks or physical entrances. Only O(a) physical token witnesses are guessed. Unpinned entrances and factor choices remain entirely free.

Construct a minimum-cost integral circulation with nodes for active factor ports, each outside entrance slot y, a reservoir, and two split vertices for each physical v∈U that is not in C. Each split edge v_in→v_out has fixed flow one. The arcs, all unit capacity before lower-bound transformation, are:
- port i→v_in at cost K[i,v], representing a preceding core factor; allowed for exits and middle labels, subject to pins;
- y→v_in at cost w'(y,v), allowed only for a possible physical entrance (nonexit, not a pinned middle); require exactly the physical endpoint on pinned slots, and reserve pinned endpoints for those slots only;
- v_out→j at cost F[v,j] if v is not an exit, subject to pins;
- e_out→reservoir with zero cost for every physical exit e, and reservoir→y with fixed flow one for every entrance slot y.

No factor arc on inactive ports or forbidden factor is present. Conservation makes the multigraph balanced at factor ports, and the pinned tree guarantees connectivity. For a single active port the nonempty physical token set already suffices. Integrality and fixed unit throughput ensure every label is chosen exactly once for a valid role. A given cover for the pinned pairs and a feasible circulation can be combined independently, since roles and type constraints depend on unpinned pairings only through the already-balanced port graph. That graph still contains the pinned tree for every such combination. Thus the minimum branch cost is the sum of a cover oracle optimum and a circulation optimum. Reverse extraction from any literal tour supplies all guessed data, flow and paths.

For signed costs, shift every priced allowed arc by a common nonnegative offset to make its cost nonnegative. Each feasible circulation uses exactly 2(p−s)−d priced arcs, counting one incoming priced arc per physical non-C label and one outgoing priced arc per nonexit non-C label. Subtract the fixed offset afterward. Eliminate the fixed unit lower bounds to form a supply/demand flow and use successive shortest augmenting paths. Total demand is O(n); exact bit time and space are polynomial. No pseudopolynomial dependence on weight magnitude is needed. In the all-core branch, d=s=0 and the same flow/tree construction applies with only middle tokens. When p≤m the ordinary nonmemoized exact directed TSP fallback suffices.

## 4. Binomial bound and explicit bases

For each d,s the physical and outside branch count is
```
C(p,d+s) C(d+s,d) C(m,d),
```
and the cover has q=m+s nonsources. Put h=d+s and assume p≥2m so C(p,h)≤C(p,m). Also C(h,d)≤C(m,d). Then
```
Σ C(p,h) C(h,d) C(m,d) 4^(m+h−d)
 ≤ C(p,m)·4^m·(Σ_{h=0}^m 4^h)·(Σ_{d=0}^m C(m,d)^2/4^d)
 ≤ O(C(p,m)·36^m),
```
using diagonal sum domination by (1+1/2)^(2m). Port subset/tree/witness enumeration adds n^O(a) and at most polynomial space uniformly in a. The q bound absorbs the midpoint recursion's subexponential overhead into 2^O(log²(m+1)).

For x>0, C(p,m)≤(1+x)^p x^(−m). At .90 core use x=1/8 and the strict exact comparison 288(9/8)^9<(1.959)^10. At .75 use x=1/2 and 72(3/2)^3=243<(3.95)^4. At .747 use x=253/494 and (36/x)^253(1+x)^747<(3.995)^1000. The per-outside factor 36/x exceeds the per-core factor 1+x, so each inequality applies when the core is larger too. Strict slack absorbs all subexponential overhead, including n^O(a) when a log(n+1)=o(n).

For the [one-sided typed model](one-sided-core-tsp.md), keeping F[v,i] forbidden off the own row type and zero on it gives the same hybrid. Active ports are then known once C,E are fixed, and one signed integer assignment replaces the general port circulation. The core-exits-only hybrid was inspired by an interactive Gemini 4 Neon XHigh proposal that guessed both physical boundaries and used a spanning-tree connectivity witness. The refinement above leaves physical entrances free and carries the witness through the circulation. Earlier type-dependent bounds remain useful on dense-core cases with very few types; take the better certified bound.

## 5. Singly exponential in the number of outside vertices

Apply the streamed k-perfect family and packed words of the [outside-parameter proof](parameter-outside-spill.md) with k=2d+s and each color used for one physical special label. Assign each color one of 2a+1 role options: singleton, exit with chosen incoming i, or entrance with chosen outgoing j.

As in the [one-sided colored extension](one-sided-core-tsp.md#3-singly-exponential-in-m-with-arbitrary-recipient-profiles), make local charge vectors indexed by the a×a count of middle tokens. For each used color, given its one/two local outside neighbors, enumerate its one special physical label u:
- exit at x costs K[i,u]+w'(u,x);
- entrance after y costs w'(y,u)+F[u,j];
- singleton between x,y costs w'(x,u)+w'(u,y).

Assign every other label v of the same color bucket to demanded middle slots i→j, at signed cost K[i,v]+F[v,j], forbidding unavailable factors. One ordinary integral assignment determines the minimum for each table and candidate u. Minimize over u. Each bucket contributes once. The initial/reset pair, entrance pair, and singleton triple costs now convolve these vectors in the same midpoint recursion. At each entrance add one external token count from its ordered source's i to this entrance's j. At the end the resulting total count table must be balanced and connected. The chosen physical labels and assignments occupy disjoint color buckets, and Euler expansion is exact by the two inequalities in §2.

The packed word has q=m+s+d≤2m. For fixed a the number of possible table entries is polynomial in n and min-plus convolution adds only polynomial work per recursive node. Using the cited exact k-color family gives (16 e² (2a+1)²)^m 2^o(m) times polynomial input and polynomial space. This is additional to the more favorable leading bases above when the core is large but m is a linear fraction. The proof uses a known splitter; no claim of implementing this particular colored factor variant.

## Verification

- `python3 minplus-factor-core-tsp.py --self-test`: 495 literal optima with signed large-bit and forbidden factors, plus deliberate nonminimizing-factor and disconnected-low-cost controls; cost only, no large-instance benchmark or reconstructed tour API.
- `python3 one-sided-hybrid-tsp.py --self-test`: 630 signed literal tour comparisons and three exact rational bases.
- `python3 minplus-factor-independent-replay.py` and `python3 minplus-color-independent-replay.py` independently check 396 and 180 tiny signed optima. The latter uses tiny literal/cached validation, not a scalable colored implementation.
- `CoreOneSidedHybrid.lean` checks diagonal factor bounds, exact rational comparisons and independent factor summation for a fixed list of arcs. The weighted cover, circulation and Euler theorem are written mathematics, not end-to-end formalized.
