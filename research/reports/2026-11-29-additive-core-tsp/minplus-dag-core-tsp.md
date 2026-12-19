# Exact directed TSP with a min-plus core and bounded-depth exceptional arcs

Let U be a supplied core of p=n−m vertices. We have signed binary-integer directed weights and arbitrary weights touching any outside vertex. On U, for distinct u,v:
```
w'(u,v) = min( min_i(F[u,i]+K[i,v]), D[u,v] )
```
where the exceptional price D is available only on arcs of a supplied DAG of maximum path length L (in edges) and the factor width is a. Entrywise unavailable factors are allowed; each physical weight w' is finite. Additive row/column shifts are optional. Unlike a pure factor core, distinct costs on the DAG arcs are completely unrestricted; the DAG may be dense.

**Theorem.** Put h=(L+1)m. For h≤p/2, exact optimum cost uses deterministic polynomial space and time bounded by
```
C(p,h) · 4^(m+h) · (1+t)^h · (1+1/(4t))^m
       · 2^O(log²(n+1)) · (n+a+1)^O(a(L+1)) · poly(input)
```
for any t>0. The leading bound below also applies when a(L+1)log(n+a+1)=o(n). In particular for fixed a and L=1, with an arbitrary bipartite/one-layer directed exceptional overlay, this gives **O*(3.841^n)** at 85% core and **O*(1.968^n)** at 94% core. The special case m=0 uses only the factor-port circulation and bounded-length witness search. There is no assertion about finding a factorization/exceptional overlay or about arbitrary TSP.

## 1. Cut just after the last chosen factor arc in each relevant core run

For a literal Hamilton tour, choose a minimizing realization (exceptional edge or factor) on every core arc. When m>0, the tour has at most m maximal core runs. If p>(L+1)m, at least one of those runs contains a factor arc: a pure exceptional run contains at most L+1 labels. In each of the d factor-containing runs, record the target of its last factor arc as a **physical exit** E. Record also the exceptional suffix labels after each exit, and all labels of the pure exceptional runs, as C. Let s=|C|. Then d+s≤h and 2d+s≤p: every factor-containing run has at least one distinct retained prefix label before its last factor target. The outside sink set T is the set of outside predecessors of those runs' not-yet-guessed physical entrances.

Guess E, C and T, with |E|=|T|=d. The outside cover runs from the known physical E labels to the known outside T labels. Keep all outside vertices and all named C labels. Use arbitrary outside/crossing arcs and only overlay arcs for E/C→C. Record a bounded number of pinned source/sink pairs from the tree witness below. This is the [ordered-source midpoint recursion](minplus-factor-core-tsp.md) on q=m+s nonsources, feasible even when some exits must begin with a short exceptional suffix before they reach an outside vertex. A feasible path must end outside because its sink is T. The rank of a sink leaf determines its exact source for a pinned pair. No arc into any E is in this residual cover.

## 2. Co-optimize the remaining physical labels by integral circulation

Let A=U that excludes E and C. Use the same split-node circulation as for the [plain factor core](minplus-factor-core-tsp.md): every physical label in A or E has one mandated throughput; every outside slot y∈T has one mandatory input from the reservoir. An exit e∈E receives only a factor-port arc at price K[i,e] and goes to the reservoir. Each v∈A can receive from a factor port at price K[i,v] or from an outside entrance slot y at price w'(y,v), and can send to a port at price F[v,j]. **Additionally**, allow an edge v_out→u_in with price D[v,u] when v,u∈A and the exceptional DAG permits it.

Remove the factor ports and cut the reservoir-to-slot connections. The selected unit arcs on A consist solely of vertex-disjoint directed paths or isolated points: one incoming and outgoing selected arc per physical label, and no directed cycle in the DAG. Each path starts at a factor port or a T slot and ends at a port. The latter assertion uses that no overlay arc enters E or goes from A to the reservoir. A path from a T slot joins the already covered path from a physical exit to that slot; this larger token begins and ends at factor ports. Hence every physical label sits in one token and there are no hidden, factor-free subtours.

Guess the active ports and an oriented spanning tree of their undirected support. For each tree edge guess the **entire** corresponding exceptional chain on A (at most L+1 labels), both endpoint ports and, for a token containing outside labels, the exact outside cover pair (e,y). Fix every predecessor/successor along the chain and its role endpoints. This enforces physical witness disjointness and the precise token edge; pinning just the endpoint labels would not suffice. The remaining integral circulation is unconstrained except for these pins. The active-port graph is balanced by conservation and connected by the pinned witness. Its Euler circuit expands to one tour. A single outside token still has distinct physical exit and entrance; if two tokens adjoin they have distinct physical labels. The case n≤1 uses the empty tour convention.

The cover and circulation costs can be minimized independently because only the witnessed outside pairs affect the fixed connectivity certificate. A finite branch may use a more expensive realization than the minimum on an individual arc, but never undercharges the resulting literal tour. A minimizing realization of every arc of an optimum tour produces one branch of exactly its cost. This proves equality of optima. For m=0, acyclicity forbids an overlay-only tour and the same circulation plus full chain witnesses suffices with E,C,T empty. If p≤h, use a generic exact polynomial-space solver instead.

For arbitrary signed prices, shift each priced factor or T-slot arc by Δ large enough to make the prices nonnegative. Shift each priced exceptional circulation arc by **2Δ**, not Δ, because it accounts for both one physical outgoing and one physical incoming choice. Every feasible circulation uses |A|+|E| incoming and |A| outgoing physical choices, so the total shift is fixed. Remove mandatory unit lower bounds and solve the resulting integral demand flow by shortest augmenting paths. Total sent flow is O(n), so the arithmetic cost is polynomial in binary input size. Witnesses and midpoint branches are streamed, retaining polynomial space.

## 3. Count branches and certify bases

The number of physical E,C,T choices at d,s is C(p,d+s) C(d+s,d) C(m,d). The cover costs 4^(m+s) times 2^O(log²(n+1)) and polynomial overhead. If h≤p/2, replace C(p,d+s) by C(p,h), C(d+s,d) by C(h,d), and sum the remaining 4^j geometric terms over j=d+s≤h. The diagonal sum is bounded by the product of its nonnegative binomial sums:
```
Σ_d C(h,d) C(m,d)/4^d ≤ (1+t)^h (1+1/(4t))^m.
```
Witnesses require a−1 concrete chains of length at most L+1, with up to two extra named labels each, plus active subsets and trees. Their cost is (n+a+1)^O(a(L+1)) with polynomial space. These give the displayed theorem.

For L=1 and t=3/10, the factor multiplying C(p,2m) is exactly (14872/75)^m. Use C(p,2m)≤(1+x)^p x^(−2m). At 85% core use x=6/11 for a pre-overhead base below 3.840; at 94% core use x=6/41 for a pre-overhead base below 1.967. In both the per-outside factor exceeds the per-core factor, so a larger core only improves the bound. Strict slack absorbs all named subexponential overheads.

This really permits large actual min-plus rank: take constant base price 1 and a depth-one matching overlay a_i→b_i of price 0. On the cross block, the minimum is 0 on the matched positions and 1 elsewhere. One additive factor cannot simultaneously realize two of these matched zero entries because their two cross prices would sum to zero while both actual minima equal 1. Thus as the matching grows so does the actual min-plus factor width, even though the supplied base has width one. The primary distinction from [sparse digraph ATSP](https://arxiv.org/abs/2007.12120) is that the full graph and overlay may be dense, and the costs are arbitrary signed binary numbers. The earlier all-core warehouse/tunnel literature is credited in the plain factor report. No priority claim.

The bounded-depth overlay idea and cut were proposed in an interactive Gemini 4 Neon XHigh research pass. A separate independent proof audit and literal replay checked the cut/token correspondence, and the production-shape prototype implements flow, midpoint and tree-chain pinning. Lean checks exact rate arithmetic and the two-unit signed shift invariant, not the full algorithm.

Run `python3 minplus-dag-core-tsp.py --self-test` for 495 signed full-tour comparisons (104 positive-outside hybrid cases, 19 with depth at least two), and `python3 minplus-dag-independent-replay.py` for 264 separate signed literal comparisons. These are exact small fixtures, not practical performance benchmarks or a tour-output API.

## 4. If the global factors are given, recover the core and overlay

Suppose instead that F,K and the optional shifts are supplied on every physical label, a depth limit L and maximum outside budget m are given, but U and the overlay are unknown. Let B=F⊗K. On retained labels any arc w'>B is impossible, since taking a minimum with an extra option cannot raise the base. Branch by deleting one of its two physical endpoints. If none remains, the overlay may be chosen to consist exactly of those arcs with w'<B, that is, the mandatory cheap discrepancy graph. Give each its observed price; extra equal-price arcs are unnecessary.

A finite directed graph is a DAG of maximum path length ≤L if and only if it has no directed **walk** of length L+1. In a finite DAG every walk is a path; a directed cycle gives walks of arbitrary length. A simple walk-length dynamic program retaining one witness per endpoint finds such a walk in polynomial time. Clamp a binary-encoded L to n−1: arcs making a cycle would still have a witness of length n, and every finite DAG already has depth at most n−1. Each witness uses at most L+2 distinct physical labels, and every feasible deletion set hits it. Branch on those labels until the budget is exhausted. A depth-first search is polynomial space and O*((L+2)^m) time. A physical finite cost against an unavailable base is always a mandatory exceptional arc.

Feed the first successful decomposition into the exact overlay solver **once** and compute the optimum on the full original matrix, with deleted labels serving as outside vertices. Search and solver time add rather than multiply. For L=1 at the advertised 85% or 94% core ratios the recognition base is below the optimization bound, so both remain valid without a supplied core or explicit overlay, when the **global factors** are given. Factors themselves are not learned. The separate recognition prototype uses 1,152 exact diagnosis comparisons and 61 end-to-end literal tours, including outside deletions.
